/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rational bounds for the twelve terms of the arity-three estimate

The substitution `q = 2 ^ d * (1 + y) / (1 - y)` leaves a small positive
remainder, to which the first three terms of the logarithm series apply.
The expression `log 2 / (d * log 2 + t)` increases with `log 2` when
`t ≥ 0`, so a single upper estimate for `log 2` suffices throughout.
-/

@[expose] public section

noncomputable section

open Real Finset
namespace QubitThreshold.ThreeLocal

/-- Quadratic mesh, finer near the singular endpoint. -/
def mesh (j : ℕ) : ℝ := (j : ℝ) ^ 2 / 144

/-- The average of `(1 - s / 2)⁻³` on the `j`th subinterval. -/
def mean (j : ℕ) : ℝ :=
  (1 / (1 - mesh (j + 1) / 2) ^ 2 - 1 / (1 - mesh j / 2) ^ 2) /
    (mesh (j + 1) - mesh j)

def ratio (j : ℕ) : ℝ := mean j / (mean j - 1)

/-- Upper estimate obtained by Jensen's inequality. -/
def price (j : ℕ) : ℝ := (mesh (j + 1) - mesh j) * log 2 / log (ratio j)

private def rem (d : ℕ) (q : ℝ) : ℝ := (q - 2 ^ d) / (q + 2 ^ d)

private def series (y : ℝ) : ℝ := 2 * (y + y ^ 3 / 3 + y ^ 5 / 5)

private theorem rem_nonneg {d : ℕ} {q : ℝ} (hq : 1 < q) (hd : 2 ^ d ≤ q) :
    0 ≤ rem d q := by
  have h : 0 < q := by linarith
  exact div_nonneg (sub_nonneg.mpr hd) (by positivity)

private theorem log_lower {d : ℕ} {q : ℝ} (hq : 1 < q) (hd : 2 ^ d ≤ q) :
    d * log 2 + series (rem d q) ≤ log q := by
  have h : 0 < q := by linarith
  have hy : rem d q < 1 := by
    unfold rem
    apply (div_lt_one (by positivity)).2
    linarith [show (0 : ℝ) < 2 ^ d by positivity]
  have eq : (1 + rem d q) / (1 - rem d q) = q / 2 ^ d := by
    rw [div_eq_iff (sub_pos.mpr hy).ne']
    unfold rem
    field_simp
    ring
  have ht := Real.sum_range_le_log_div (rem_nonneg hq hd) hy 3
  rw [eq, Real.log_div h.ne' (by positivity), Real.log_pow] at ht
  norm_num [sum_range_succ] at ht
  unfold series
  linarith

private theorem row (j d w : ℕ) (hx : 1 < mean j) (hd : 2 ^ d ≤ ratio j)
    (hc : (mesh (j + 1) - mesh j) * 0.69315 ≤
      (w : ℝ) / 100000 * (d * 0.69315 + series (rem d (ratio j)))) :
    1 < mean j ∧ price j ≤ w / 100000 := by
  have hq : 1 < ratio j := by
    unfold ratio
    exact (one_lt_div (sub_pos.mpr hx)).2 (sub_lt_self _ one_pos)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have ht : 0 ≤ series (rem d (ratio j)) := by
    have := rem_nonneg hq hd
    unfold series
    positivity
  have hf : log 2 / 0.69315 ≤ 1 :=
    (div_le_one (by norm_num)).2 (by linarith [Real.log_two_lt_d9])
  refine ⟨hx, (div_le_iff₀ (log_pos hq)).2 ?_⟩
  calc
    _ = (mesh (j + 1) - mesh j) * 0.69315 * (log 2 / 0.69315) := by ring
    _ ≤ w / 100000 * (d * 0.69315 + series (rem d (ratio j))) *
        (log 2 / 0.69315) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = w / 100000 * (d * log 2 + series (rem d (ratio j)) * (log 2 / 0.69315)) := by ring
    _ ≤ w / 100000 * (d * log 2 + series (rem d (ratio j))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_of_le_one_right ht hf) _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_lower hq hd) (by positivity)

/- Each row records the exponent `d` and the numerator of the upper
bound at scale 10⁵. All three hypotheses reduce to rational arithmetic. -/
private theorem row0 : 1 < mean 0 ∧ price 0 ≤ 92 / 100000 := by
  apply row 0 7 92 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row1 : 1 < mean 1 ∧ price 1 ≤ 396 / 100000 := by
  apply row 1 5 396 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row2 : 1 < mean 2 ∧ price 2 ≤ 888 / 100000 := by
  apply row 2 3 888 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row3 : 1 < mean 3 ∧ price 3 ≤ 1620 / 100000 := by
  apply row 3 3 1620 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row4 : 1 < mean 4 ∧ price 4 ≤ 2685 / 100000 := by
  apply row 4 2 2685 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row5 : 1 < mean 5 ∧ price 5 ≤ 4229 / 100000 := by
  apply row 5 1 4229 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row6 : 1 < mean 6 ∧ price 6 ≤ 6493 / 100000 := by
  apply row 6 1 6493 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row7 : 1 < mean 7 ∧ price 7 ≤ 9886 / 100000 := by
  apply row 7 1 9886 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row8 : 1 < mean 8 ∧ price 8 ≤ 15136 / 100000 := by
  apply row 8 0 15136 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row9 : 1 < mean 9 ∧ price 9 ≤ 23624 / 100000 := by
  apply row 9 0 23624 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row10 : 1 < mean 10 ∧ price 10 ≤ 38206 / 100000 := by
  apply row 10 0 38206 <;> norm_num [mesh, mean, ratio, rem, series]

private theorem row11 : 1 < mean 11 ∧ price 11 ≤ 65421 / 100000 := by
  apply row 11 0 65421 <;> norm_num [mesh, mean, ratio, rem, series]

theorem one_lt_mean (j : ℕ) (hj : j < 12) : 1 < mean j := by
  interval_cases j
  · exact row0.1
  · exact row1.1
  · exact row2.1
  · exact row3.1
  · exact row4.1
  · exact row5.1
  · exact row6.1
  · exact row7.1
  · exact row8.1
  · exact row9.1
  · exact row10.1
  · exact row11.1

theorem sum_price_le : ∑ j ∈ range 12, price j ≤ 168676 / 100000 := by
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linarith only [row0.2, row1.2, row2.2, row3.2, row4.2, row5.2,
    row6.2, row7.2, row8.2, row9.2, row10.2, row11.2]

end QubitThreshold.ThreeLocal
