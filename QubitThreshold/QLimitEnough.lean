/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import QubitThreshold.EntropyAnalysisFinite

/-!
# Numerical conditions at the exceptional boundary

The endpoint correction to the critical load controls the exceptional
incidence even at equality in the hypothesis on the local dimension.
-/

@[expose] public section

open QubitThreshold
namespace RandomQSAT

/-- The spare factor at the largest admissible value of the ordinary weight. -/
theorem enough_xi {k q : ℕ} {L : ℝ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    (hL : Real.exp 1 * (q : ℝ)^2 ≤ L) :
    ((q : ℝ)^2 / L) * (1 / xi k) ≤ 1 - 1 / (3 * k) := by
  have hk₂ : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k : ℝ) := by positivity
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hqL : (q : ℝ)^2 / L ≤ 1 / Real.exp 1 := by
    rw [div_le_div_iff₀ hL₀ (Real.exp_pos _), one_mul, mul_comm]
    exact hL
  have hc : 0 ≤ 1 - 1 / (3 * (k : ℝ)) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (xi_pos hk)]
  refine hqL.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (xi_lower hk) hc))
  have hd : 0 ≤ ((k : ℝ) - 1) / (6 * Real.exp 1 * (k : ℝ)^2) :=
    div_nonneg (by linarith) (by positivity)
  apply sub_nonneg.mp
  convert hd using 1
  field_simp
  ring

/-- The extra clause incident to an ordinary site fits in the degree margin. -/
theorem enough_margin {k q : ℕ} {L : ℝ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    (hL : Real.exp 1 * (q : ℝ)^2 ≤ L) (hL' : (k : ℝ)^2 ≤ L) :
    4 * (k : ℝ)^2 / L ≤ margin k L := by
  have hq₂ : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL₀).mpr
    ((le_mul_of_one_le_right (Real.exp_pos 1).le (by nlinarith : 1 ≤ (q : ℝ)^2)).trans hL)
  have hs : (k : ℝ) / L ≤ Real.sqrt (Real.log L / L) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    calc
      _ ≤ L / L^2 := div_le_div_of_nonneg_right hL' (sq_nonneg _)
      _ = 1 / L := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hlog hL₀.le
  calc
    _ = 4 * (k : ℝ) * (k / L) := by ring
    _ ≤ 10 * (k : ℝ) * Real.sqrt (Real.log L / L) :=
      mul_le_mul (by gcongr; norm_num) hs (by positivity) (by positivity)

end RandomQSAT
