/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.ThresholdAnalysisJensen
public import QubitThreshold.ThreeArithmetic

/-!
# Numerical bound at arity three

Integrate the reciprocal cube on each of twelve subintervals, then apply
the tangent bound at its average. The rational estimates in
`ThreeArithmetic` bound the sum by `168676 / 100000`.
-/

@[expose] public section

open Set MeasureTheory Finset

namespace QubitThreshold
open ThreeLocal

private theorem reciprocal_deriv {s : ℝ} (hs : s ≤ 1) :
    HasDerivAt (fun x : ℝ => 1 / (1 - x / 2) ^ 2) (1 / (1 - s / 2) ^ 3) s := by
  have h : 0 < 1 - s / 2 := by linarith
  have hd := (((hasDerivAt_id' s).div_const 2).const_sub 1).fun_pow 2
  convert (hasDerivAt_const s (1 : ℝ)).fun_div hd (pow_pos h 2).ne' using 1
  norm_num
  field_simp

private theorem mesh_bounds {j : ℕ} (hj : j < 12) :
    0 ≤ mesh j ∧ mesh j < mesh (j + 1) ∧ mesh (j + 1) ≤ 1 := by
  have hj' : (j : ℝ) + 1 ≤ 12 := by exact_mod_cast hj
  unfold mesh
  rw [Nat.cast_add, Nat.cast_one]
  exact ⟨by positivity, by nlinarith, by nlinarith⟩

private theorem mesh_average {j : ℕ} (hj : j < 12) :
    (∫ s in mesh j..mesh (j + 1), 1 / (1 - s / 2) ^ 3) = (mesh (j + 1) - mesh j) * mean j := by
  obtain ⟨_, hab, hb⟩ := mesh_bounds hj
  have hd : ∀ s ∈ uIcc (mesh j) (mesh (j + 1)),
      HasDerivAt (fun x : ℝ => 1 / (1 - x / 2) ^ 2) (1 / (1 - s / 2) ^ 3) s := by
    rw [uIcc_of_le hab.le]
    exact fun s hs => reciprocal_deriv (hs.2.trans hb)
  have hi : IntervalIntegrable (fun s => 1 / (1 - s / 2) ^ 3)
      volume (mesh j) (mesh (j + 1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    refine continuousOn_const.div (by fun_prop) ?_
    exact fun s hs => (pow_pos (by linarith [hs.2] : 0 < 1 - s / 2) 3).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, mean,
    mul_div_cancel₀ _ (sub_pos.mpr hab).ne']

/-- A rational certificate on the twelve cells of the quadratic mesh. -/
theorem integral_finiteCost_three_le_rational :
    (∫ s in (0 : ℝ)..1, finiteCost 3 s) ≤ 168676 / 100000 := by
  have hi : ∀ j < 12, IntervalIntegrable (finiteCost 3) volume (mesh j) (mesh (j + 1)) := by
    intro j hj
    obtain ⟨ha, hab, hb⟩ := mesh_bounds hj
    exact ContinuousOn.intervalIntegrable_of_Icc hab.le
      ((finiteCost_continuousOn (by decide : 0 < 3)).mono (Icc_subset_Icc ha hb))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show mesh 0 = 0 by norm_num [mesh], show mesh 12 = 1 by norm_num [mesh]] at hsum
  rw [← hsum]
  refine le_trans (Finset.sum_le_sum ?_) sum_price_le
  intro j hj
  have hj' := Finset.mem_range.mp hj
  obtain ⟨ha, hab, hb⟩ := mesh_bounds hj'
  exact integral_finiteCost_three_le ha hab hb (one_lt_mean j hj') (mesh_average hj')

/-- The arity-three cost is strictly less than 1.687. -/
theorem integral_finiteCost_three_lt :
    (∫ s in (0 : ℝ)..1, finiteCost 3 s) < 1687 / 1000 :=
  integral_finiteCost_three_le_rational.trans_lt (by norm_num)

end QubitThreshold
