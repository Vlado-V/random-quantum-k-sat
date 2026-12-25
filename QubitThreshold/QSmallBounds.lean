/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Positivity

/-! # A weighted count of subsets for the small-set estimates -/

@[expose] public section

open Real
namespace RandomQSAT

/-- Applying this estimate to several binomial coefficients with compatible
weights allows us to avoid any real powers or Stirling estimates. -/
theorem choose_weighted (n s : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (n.choose s : ℝ) * z ^ s ≤ exp (n * z) := by
  calc
    _ ≤ ((n : ℝ) ^ s / s.factorial) * z ^ s :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div s n) (by positivity)
    _ = ((n : ℝ) * z) ^ s / s.factorial := by rw [mul_pow, div_mul_eq_mul_div]
    _ ≤ _ := pow_div_factorial_le_exp _ (by positivity) s

end RandomQSAT
