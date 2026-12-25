/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Finite partitions for the density and dimension variables

On a uniform grid, changing right endpoints to left endpoints changes the
sum by a single endpoint difference times the mesh. This suffices to choose
both partitions before the number of qubits tends to infinity.
-/

@[expose] public section

open Set MeasureTheory

namespace QubitThreshold

private theorem exists_fine_grid {a b ε : ℝ} (hab : a < b) (he : 0 < ε) (M : ℝ) :
    ∃ (n : ℕ) (t : ℕ → ℝ) (h : ℝ), t 0 = a ∧ t (n + 1) = b ∧ StrictMono t ∧
      (∀ i, t (i + 1) - t i = h) ∧ 0 < h ∧ h * M < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) * M / ε)
  have hn₀ : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  let h := (b - a) / ((n + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hn₀
  refine ⟨n, fun i => a + i * h, h, by simp, ?_, ?_, ?_, hh, ?_⟩
  · dsimp [h]
    rw [mul_div_cancel₀ _ hn₀.ne']
    ring
  · intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hh) _
  · intro i
    push_cast
    ring
  · unfold h
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn₀, mul_comm ε, ← div_lt_iff₀ he]
    push_cast
    linarith

private theorem integral_le_right_grid {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b))
    {n : ℕ} {t : ℕ → ℝ} {h : ℝ} (h₀ : t 0 = a) (hn : t n = b)
    (ht : StrictMono t) (hstep : ∀ i, t (i + 1) - t i = h) :
    (∫ x in a..b, f x) ≤ ∑ i ∈ Finset.range n, h * f (t (i + 1)) := by
  have hi : ∀ i < n, Icc (t i) (t (i + 1)) ⊆ Icc a b := by
    intro i hin
    exact Icc_subset_Icc (h₀ ▸ ht.monotone (Nat.zero_le i))
      (hn ▸ ht.monotone (Nat.succ_le_of_lt hin))
  have hint : ∀ i < n, IntervalIntegrable f volume (t i) (t (i + 1)) :=
    fun i hin => (hc.mono (hi i hin)).intervalIntegrable_of_Icc
      (ht.monotone (Nat.le_succ i))
  have he := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [h₀, hn] at he
  rw [← he]
  apply Finset.sum_le_sum
  intro i hi'
  have hin := Finset.mem_range.mp hi'
  have hl := ht.monotone (Nat.le_succ i)
  calc
    _ ≤ ∫ _ in t i..t (i + 1), f (t (i + 1)) :=
      intervalIntegral.integral_mono_on hl (hint i hin) intervalIntegrable_const
        (fun x hx => hm (hi i hin hx) (hi i hin (right_mem_Icc.mpr hl)) hx.2)
    _ = h * f (t (i + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hstep]

private theorem exists_strict_factor {w S : ℝ} (hw : w < S) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ w < c * S := by
  by_cases hS : 0 < S
  · obtain ⟨c, hc, h1⟩ := exists_between (max_lt ((div_lt_one hS).mpr hw) zero_lt_one)
    exact ⟨c, (max_lt_iff.mp hc).2, h1, (div_lt_iff₀ hS).mp (max_lt_iff.mp hc).1⟩
  exact ⟨1/2, by norm_num, by norm_num, by linarith⟩

/-- A strictly feasible lower sum. The first interval is omitted, so even when the
initial rate vanishes the first chosen rate can be strictly positive. -/
theorem exists_lower_partition {s X w : ℝ} {b : ℝ → ℝ}
    (hsX : s < X) (hc : ContinuousOn b (Icc s X)) (hm : MonotoneOn b (Icc s X))
    (hp : ∀ x ∈ Ioc s X, 0 < b x) (hw : w < ∫ x in s..X, b x) :
    ∃ (n : ℕ) (t q : ℕ → ℝ), s < t 0 ∧ t n = X ∧
      (∀ i < n, t i < t (i + 1) ∧ 0 < q i ∧ q i < b (t i)) ∧
      w < ∑ i ∈ Finset.range n, (t (i + 1) - t i) * q i := by
  obtain ⟨n, t, h, h₀, hn, ht, hstep, _, hsmall⟩ :=
    exists_fine_grid hsX (sub_pos.mpr hw) (b X)
  have hi := integral_le_right_grid hc hm h₀ hn ht hstep
  rw [Finset.sum_range_succ, hn] at hi
  have hs : w < ∑ i ∈ Finset.range n, h * b (t (i + 1)) := by linarith
  obtain ⟨c, hcp, hcl, hcs⟩ := exists_strict_factor hs
  refine ⟨n, fun i => t (i + 1), fun i => c * b (t (i + 1)), ?_, hn, ?_, ?_⟩
  · rw [← h₀]
    exact ht (by decide)
  · intro i hin
    have hx : t (i + 1) ∈ Ioc s X := by
      rw [← h₀, ← hn]
      exact ⟨ht (Nat.zero_lt_succ _), ht.monotone (Nat.succ_le_succ hin.le)⟩
    exact ⟨ht (Nat.lt_succ_self _), mul_pos hcp (hp _ hx),
      mul_lt_of_lt_one_left (hp _ hx) hcl⟩
  · rw [Finset.mul_sum] at hcs
    refine hcs.trans_eq (Finset.sum_congr rfl ?_)
    intro i _
    rw [hstep]
    ring

/-- A strictly feasible upper sum for an antitone positive cost. -/
theorem exists_upper_partition {a b Z : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hm : AntitoneOn f (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < f x) (hZ : (∫ x in a..b, f x) < Z) :
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = a ∧ t n = b ∧ (∀ i < n, t i < t (i + 1)) ∧
      (∑ i ∈ Finset.range n, (t (i + 1) - t i) * f (t i)) < Z := by
  rcases hab.eq_or_lt with h | h
  · subst b
    exact ⟨0, fun _ => a, rfl, rfl, by simp, by simpa using hZ⟩
  obtain ⟨n, t, r, h₀, hn, ht, hstep, hr, hsmall⟩ :=
    exists_fine_grid h (sub_pos.mpr hZ) (f a)
  refine ⟨n + 1, t, h₀, hn, fun i _ => ht (Nat.lt_succ_self i), ?_⟩
  have hi := integral_le_right_grid hc.neg hm.neg h₀ hn ht hstep
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, mul_neg, Finset.sum_neg_distrib] at hi
  rw [Finset.sum_range_succ, hn] at hi
  simp_rw [hstep]
  rw [Finset.sum_range_succ', h₀]
  linarith [mul_pos hr (hp b (right_mem_Icc.mpr hab))]

end QubitThreshold
