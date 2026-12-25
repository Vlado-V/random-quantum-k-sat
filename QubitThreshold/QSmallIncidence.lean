/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSmallCounts

/-!
# Counting small sets with too many incident labels

Put `ρ = L⁻ᵏ`. For a set of at most `ρ ^ 10 * n` sites, a single clause
has probability at most `k * ρ ^ 10` to meet the set. When the number
of incident clauses reaches `ρ ^ 5 * n`, at least twice the site count,
the common weight `ρ ^ 6` absorbs both subset counts.
-/

@[expose] public section

open QubitThreshold Finset Real
namespace RandomQSAT.SmallSets

variable {n m k s t : ℕ} {L : ℝ}

private theorem rare_eq (k : ℕ) (L : ℝ) : rare k L = (1 / L ^ k) ^ 10 := by
  rw [rare, mul_comm, pow_mul, one_div_pow]

private theorem boundary_eq (k : ℕ) (L : ℝ) : boundary k L = (1 / L ^ k) ^ 5 := by
  rw [boundary, mul_comm, pow_mul, one_div_pow]

theorem rare_le_one (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L) : rare k L ≤ 1 := by
  have h : 1 ≤ L := le_trans (by norm_num) (scale_bounds hk hL).1
  exact one_div_le_one_div_of_le one_pos (one_le_pow₀ h) |>.trans (by simp)

private theorem twice_sites_le (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L)
    (hs : (s : ℝ) ≤ rare k L * n) (ht : boundary k L * n ≤ t) :
    2 * s ≤ t := by
  obtain ⟨h₂, _, _⟩ := scale_bounds hk hL
  have h₁ : 1 ≤ L := by linarith
  have h : 2 ≤ L ^ (5 * k) := h₂.trans (le_self_pow₀ h₁ (by omega))
  have hσ : 2 * rare k L ≤ boundary k L := by
    have hτ : 2 * boundary k L ≤ 1 := by
      rw [boundary, ← mul_div_assoc, mul_one]
      exact (div_le_one (by positivity)).2 h
    have hσ : rare k L = boundary k L * boundary k L := by
      rw [rare_eq, boundary_eq, ← pow_add]
    rw [hσ, ← mul_assoc]
    exact mul_le_of_le_one_left (by unfold boundary; positivity) hτ
  have : (2 : ℝ) * s ≤ t := by
    calc
      _ ≤ 2 * (rare k L * n) := by gcongr
      _ = 2 * rare k L * n := by ring
      _ ≤ boundary k L * n := by gcongr
      _ ≤ _ := ht
  exact_mod_cast this

/-- The same small weight can be used to count site sets and label sets. -/
private theorem weighted_choice (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L)
    (hm : (m : ℝ) ≤ L * n) (ht : boundary k L * n ≤ t) (j : ℕ) :
    (m.choose j : ℝ) * ((1 / L ^ k) ^ 6) ^ j ≤ exp t := by
  have h₁ : 1 ≤ L := le_trans (by norm_num) (scale_bounds hk hL).1
  have h : L * (1 / L ^ k) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).2 (le_self_pow₀ h₁ (by omega))
  refine (choose_weighted m j (by positivity)).trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ L * n * (1 / L ^ k) ^ 6 := by gcongr
    _ = L * (1 / L ^ k) * ((1 / L ^ k) ^ 5 * n) := by ring
    _ ≤ (1 / L ^ k) ^ 5 * n := mul_le_of_le_one_left (by positivity) h
    _ ≤ _ := by rwa [← boundary_eq]

private theorem hit_bound (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L)
    (hst : 2 * s ≤ t) :
    (k * rare k L) ^ t ≤ ((1 / L ^ k) ^ 6) ^ s * ((1 / L ^ k) ^ 6) ^ t *
      exp (t * (-3 : ℝ)) := by
  obtain ⟨h₂, hkL, he⟩ := scale_bounds hk hL
  have h₁ : 1 ≤ L := by linarith
  let ρ := 1 / L ^ k
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hu : ρ ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ h₁)
  have hs : (k : ℝ) * ρ ≤ exp (-3) := by
    rw [exp_neg, ← one_div, show ρ = 1 / L ^ k by rfl, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul]
    calc
      _ ≤ L * L := by gcongr
      _ = L ^ 2 := (sq _).symm
      _ ≤ L ^ k := pow_le_pow_right₀ h₁ (by omega)
  calc
    _ = (ρ ^ 9 * (k * ρ)) ^ t := by rw [rare_eq]; unfold ρ; ring
    _ ≤ (ρ ^ 9 * exp (-3)) ^ t := by gcongr
    _ = ρ ^ (9 * t) * exp (t * (-3 : ℝ)) := by rw [mul_pow, pow_mul, exp_nat_mul]
    _ ≤ ρ ^ (6 * s + 6 * t) * exp (t * (-3 : ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hρ hu (by omega)) (exp_pos _).le
    _ = _ := by rw [pow_add, pow_mul, pow_mul]

/-- The full union bound at a fixed choice of site count and incidence threshold. -/
theorem incidence_bound (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L)
    (hm : (m : ℝ) ≤ L * n) (hs : (s : ℝ) ≤ rare k L * n)
    (ht : boundary k L * n ≤ t) :
    (n.choose s : ℝ) * (m.choose t : ℝ) * (k * rare k L) ^ t ≤
      exp (-(boundary k L * n)) := by
  have h₁ : 1 ≤ L := le_trans (by norm_num) (scale_bounds hk hL).1
  have hn : (n : ℝ) ≤ L * n := le_mul_of_one_le_left (by positivity) h₁
  let w := (1 / L ^ k) ^ 6
  have hw : 0 ≤ w := by unfold w; positivity
  calc
    _ ≤ (n.choose s : ℝ) * (m.choose t : ℝ) * (w ^ s * w ^ t * exp (t * (-3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (hit_bound hk hL (twice_sites_le hk hL hs ht)) (by positivity)
    _ = ((n.choose s : ℝ) * w ^ s) * ((m.choose t : ℝ) * w ^ t) *
        exp (t * (-3 : ℝ)) := by ring
    _ ≤ exp t * exp t * exp (t * (-3 : ℝ)) := by
      have ha := weighted_choice hk hL hn ht s
      have hb := weighted_choice hk hL hm ht t
      gcongr
    _ = exp (-(t : ℝ)) := by rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ _ := exp_le_exp.mpr (neg_le_neg ht)

end RandomQSAT.SmallSets
