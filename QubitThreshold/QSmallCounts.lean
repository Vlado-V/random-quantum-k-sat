/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import QubitThreshold.QSmallBounds
public import QubitThreshold.Sparse

/-!
# Counting small sets with too many internal labels

For a set of `s` sites and `r` labels that violate the density bound,
`d = kr - s - r` is positive and `r ≤ 8d`. The probability factor
`(s / n) ^ (kr)` absorbs the two subset counts, leaving a summable
estimate with an explicit factor `1 / n`.
-/

@[expose] public section

open QubitThreshold Finset Real

namespace RandomQSAT.SmallSets

variable {n m k s r : ℕ} {L : ℝ}

/-- Least number of internal clauses violating the first small-set estimate. -/
def demand (k s : ℕ) := (8 * s) ⌈/⌉ (8 * k - 9)

theorem demand_le_iff (hk : 2 ≤ k) :
    demand k s ≤ r ↔ 8 * s ≤ (8 * k - 9) * r :=
  ceilDiv_le_iff_le_mul (by omega)

theorem scale_bounds (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L) :
    2 ≤ L ∧ (k : ℝ) ≤ L ∧ exp 3 ≤ L := by
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have h : exp 3 ≤ 27 := by
    calc
      _ = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ = _ := by norm_num
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem count_surplus (hs : 0 < s) (hr : 8 * s ≤ (8 * k - 9) * r) :
    ∃ d : ℕ, 1 ≤ d ∧ k * r = s + r + d ∧ s + r ≤ 10 * k * d := by
  have h : 0 < r := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hr
    omega
  rw [Nat.sub_mul, Nat.mul_assoc] at hr
  let d := k * r - (s + r)
  have hd : r ≤ 8 * d := by unfold d; omega
  refine ⟨d, by omega, by unfold d; omega, ?_⟩
  calc
    _ ≤ k * r := by omega
    _ ≤ k * (8 * d) := by gcongr
    _ = 8 * k * d := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem absorb_counts {d : ℕ} (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L)
    (hc : s + r ≤ 10 * k * d) :
    exp s * exp s * L ^ r ≤ exp (-(s : ℝ)) * (L ^ (10 * k)) ^ d := by
  obtain ⟨h₂, _, he⟩ := scale_bounds hk hL
  have h₁ : 1 ≤ L := by linarith
  calc
    _ = exp (-(s : ℝ)) * exp (s * 3) * L ^ r := by
      rw [← exp_add, ← exp_add]
      ring_nf
    _ ≤ exp (-(s : ℝ)) * L ^ s * L ^ r := by
      rw [exp_nat_mul]
      gcongr
    _ = exp (-(s : ℝ)) * L ^ (s + r) := by rw [pow_add, mul_assoc]
    _ ≤ _ := by rw [← pow_mul]; gcongr

/-- Sum over every possible pair of a set of sites and a set of labels
of the specified sizes. -/
theorem witness_bound (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L) (hn : 0 < n)
    (hm : (m : ℝ) ≤ L * n) (hs : 0 < s) (hsmall : (s : ℝ) ≤ rare k L * n)
    (hr : 8 * s ≤ (8 * k - 9) * r) :
    (n.choose s : ℝ) * (m.choose r : ℝ) * ((s : ℝ) / n) ^ (k * r)
      ≤ L ^ (10 * k) * ((s : ℝ) * exp (-(s : ℝ))) / n := by
  let z := (s : ℝ) / n
  have hz : 0 ≤ z := by unfold z; positivity
  have hL' : 0 < L := lt_of_lt_of_le (by norm_num) (scale_bounds hk hL).1
  have he : z * L ^ (10 * k) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((div_le_iff₀ (by positivity)).2 hsmall)
  have hzn : (n : ℝ) * z = s := by unfold z; field_simp
  have ha : (n.choose s : ℝ) * z ^ s ≤ exp s :=
    (choose_weighted n s hz).trans (by rw [hzn])
  have hb : (m.choose r : ℝ) * (z / L) ^ r ≤ exp s := by
    refine (choose_weighted m r (z := z / L) (by positivity)).trans ?_
    apply exp_le_exp.mpr
    calc
      _ ≤ L * n * (z / L) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (n : ℝ) * z := by field_simp
      _ = _ := hzn
  obtain ⟨d, hd, hcount, hsur⟩ := count_surplus hs hr
  calc
    _ = ((n.choose s : ℝ) * z ^ s) *
        ((m.choose r : ℝ) * (z / L) ^ r) * L ^ r * z ^ d := by
      change _ * z ^ (k * r) = _
      rw [hcount, pow_add, pow_add, div_pow z L r]
      field_simp
    _ ≤ exp s * exp s * L ^ r * z ^ d := by gcongr
    _ ≤ exp (-(s : ℝ)) * (L ^ (10 * k)) ^ d * z ^ d :=
      mul_le_mul_of_nonneg_right (absorb_counts hk hL hsur) (by positivity)
    _ = exp (-(s : ℝ)) * (z * L ^ (10 * k)) ^ d := by rw [mul_pow]; ring
    _ ≤ exp (-(s : ℝ)) * (z * L ^ (10 * k)) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) he (by omega)) (exp_pos _).le
    _ = _ := by unfold z; ring

/-- The finite constant multiplying the inverse site count in the first estimate. -/
noncomputable def cost (k : ℕ) (L : ℝ) : ℝ :=
  L ^ (10 * k) * ∑' s : ℕ, (s : ℝ) * exp (-(s : ℝ))

theorem sum_witness_bound (hk : 16 ≤ k) (hL : (k : ℝ) ^ 2 ≤ L)
    (hn : 0 < n) (hm : (m : ℝ) ≤ L * n) (S : Finset ℕ)
    (hS : ∀ s ∈ S, 0 < s ∧ (s : ℝ) ≤ rare k L * n) :
    ∑ s ∈ S, (n.choose s : ℝ) * (m.choose (demand k s) : ℝ) *
      ((s : ℝ) / n) ^ (k * demand k s) ≤ cost k L / n := by
  have hsummable : Summable (fun s : ℕ => (s : ℝ) * exp (-(s : ℝ))) := by
    simpa using summable_pow_mul_exp_neg_nat_mul 1 (r := 1) zero_lt_one
  have hL' : 0 < L := lt_of_lt_of_le (by norm_num) (scale_bounds hk hL).1
  calc
    _ ≤ ∑ s ∈ S, L ^ (10 * k) * ((s : ℝ) * exp (-(s : ℝ))) / n := by
      refine sum_le_sum fun s hs => ?_
      exact witness_bound hk hL hn hm (hS s hs).1 (hS s hs).2
        ((demand_le_iff (by omega)).mp le_rfl)
    _ ≤ cost k L / n := by
      rw [← Finset.sum_div, ← Finset.mul_sum, cost]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hsummable.sum_le_tsum S (by intros; positivity)) (by positivity)) (by positivity)

end RandomQSAT.SmallSets
