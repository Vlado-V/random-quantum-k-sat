/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The time change for random quantum satisfiability

The first contraction uses a block of size `m`, and the second uses the remaining
`k - m` sites. At dimension deficit `z`, the best split gives `splitFactor k z`.
The integral of its reciprocal converts this deficit to the corresponding cost.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology

namespace QubitThreshold

/-- Admissible sizes for the first part of a split support. -/
def splitSizes (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter fun m => k ≤ m ^ 2

theorem mem_splitSizes {k m : ℕ} :
    m ∈ splitSizes k ↔ 1 ≤ m ∧ m ≤ k ∧ k ≤ m ^ 2 := by
  simp [splitSizes, and_assoc]

theorem splitSizes_nonempty {k : ℕ} (hk : 1 ≤ k) :
    (splitSizes k).Nonempty :=
  ⟨k, mem_splitSizes.mpr ⟨hk, le_rfl, by nlinarith⟩⟩

/-- Best contraction gain at deficit `z`, over all integral splits `√k ≤ m ≤ k`.
The value at `k = 0` is set to one. -/
def splitFactor (k : ℕ) (z : ℝ) : ℝ :=
  if hk : 1 ≤ k then
    (splitSizes k).sup' (splitSizes_nonempty hk)
      fun m => (m : ℝ) / k * (1 + z / k) ^ (k - m)
  else 1

theorem exists_splitFactor {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ m ^ 2 ∧
      splitFactor k z = (m : ℝ) / k * (1 + z / k) ^ (k - m) := by
  rw [splitFactor, dite_eq_left hk]
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup' (splitSizes_nonempty hk)
    (fun m => (m : ℝ) / k * (1 + z / k) ^ (k - m))
  obtain ⟨ha, hb, hc⟩ := mem_splitSizes.mp hm
  exact ⟨m, ha, hb, hc, he⟩

theorem le_splitFactor {m k : ℕ} (ha : 1 ≤ m) (hb : m ≤ k) (hc : k ≤ m ^ 2) (z : ℝ) :
    (m : ℝ) / k * (1 + z / k) ^ (k - m) ≤ splitFactor k z := by
  rw [splitFactor, dite_eq_left (ha.trans hb)]
  exact Finset.le_sup' (fun t : ℕ => (t : ℝ) / k * (1 + z / k) ^ (k - t))
    (mem_splitSizes.mpr ⟨ha, hb, hc⟩)

theorem one_le_splitFactor {k : ℕ} (hk : 1 ≤ k) (z : ℝ) : 1 ≤ splitFactor k z := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  simpa only [tsub_self, pow_zero, div_self hk', mul_one] using
    le_splitFactor hk le_rfl (by nlinarith) z

theorem splitFactor_pos (k : ℕ) (z : ℝ) : 0 < splitFactor k z := by
  by_cases hk : 1 ≤ k
  · exact zero_lt_one.trans_le (one_le_splitFactor hk z)
  simp [splitFactor, hk]

theorem continuous_splitFactor (k : ℕ) : Continuous (splitFactor k) := by
  unfold splitFactor
  by_cases hk : 1 ≤ k
  · simp only [dite_eq_left hk]
    exact Continuous.finset_sup'_apply (f := fun m : ℕ =>
      fun z : ℝ => (m : ℝ) / k * (1 + z / k) ^ (k - m))
      (splitSizes_nonempty hk) (fun _ _ => by fun_prop)
  simp only [dite_eq_right hk]
  exact continuous_const

theorem monotoneOn_splitFactor (k : ℕ) : MonotoneOn (splitFactor k) (Ici 0) := by
  intro x hx y _ hxy
  by_cases hk : 1 ≤ k
  · obtain ⟨m, ha, hb, hc, hm⟩ := exists_splitFactor hk x
    rw [hm]
    refine le_trans ?_ (le_splitFactor ha hb hc y)
    have hx' : 0 ≤ x := hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right hxy (Nat.cast_nonneg k)) 1) _) (by positivity)
  simp [splitFactor, hk]

/-- Dimension cost in scaled clause density. -/
def thresholdCost (k : ℕ) (z : ℝ) : ℝ :=
  Real.log 2 * ∫ u in (0 : ℝ)..z, (splitFactor k u)⁻¹

theorem continuous_inv_splitFactor (k : ℕ) : Continuous fun z => (splitFactor k z)⁻¹ :=
  (continuous_splitFactor k).inv₀ fun z => (splitFactor_pos k z).ne'

@[simp] theorem thresholdCost_zero (k : ℕ) : thresholdCost k 0 = 0 := by
  simp [thresholdCost]

theorem continuous_thresholdCost (k : ℕ) : Continuous (thresholdCost k) :=
  continuous_const.mul (intervalIntegral.differentiable_integral_of_continuous
    (continuous_inv_splitFactor k)).continuous

theorem thresholdCost_sub (k : ℕ) (a b : ℝ) :
    thresholdCost k b - thresholdCost k a = Real.log 2 * ∫ x in a..b, (splitFactor k x)⁻¹ := by
  have h := continuous_inv_splitFactor k
  unfold thresholdCost
  rw [← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (0:ℝ) a) (h.intervalIntegrable a b), add_sub_cancel_left]

theorem strictMono_thresholdCost (k : ℕ) : StrictMono (thresholdCost k) := by
  intro a b hab
  rw [← sub_pos, thresholdCost_sub]
  exact mul_pos (Real.log_pos (by norm_num)) <|
    intervalIntegral.integral_pos hab (continuous_inv_splitFactor k).continuousOn
      (fun x _ => (inv_pos.mpr (splitFactor_pos k x)).le)
      ⟨a, left_mem_Icc.mpr hab.le, inv_pos.mpr (splitFactor_pos k a)⟩

theorem thresholdCost_nonneg (k : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ thresholdCost k a := by
  simpa only [thresholdCost_zero] using (strictMono_thresholdCost k).monotone ha

/-- The rate available at the scaled clause density `x > 1`. -/
def thresholdRate (x : ℝ) : ℝ := (1 - 1 / x) / 3

theorem continuousOn_thresholdRate : ContinuousOn thresholdRate (Ici 1) := by
  have hid : ContinuousOn (fun x : ℝ => x) (Ici 1) := continuousOn_id
  exact (continuousOn_const.sub (continuousOn_const.div hid fun _ hx =>
    (lt_of_lt_of_le zero_lt_one (mem_Ici.mp hx)).ne')).div_const _

theorem thresholdRate_pos {x : ℝ} (hx : 1 < x) : 0 < thresholdRate x := by
  exact div_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hx)).mpr hx)) (by norm_num)

theorem monotoneOn_thresholdRate : MonotoneOn thresholdRate (Ici 1) := by
  intro x hx y _ hxy
  unfold thresholdRate
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hx) hxy) _) (by norm_num)

theorem integral_thresholdRate {X : ℝ} (hX : 1 ≤ X) :
    (∫ x in (1 : ℝ)..X, thresholdRate x) = (X - 1 - Real.log X) / 3 := by
  have hn : 0 ∉ uIcc (1 : ℝ) X := by simp [uIcc_of_le hX]
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 X :=
    (continuousOn_id.inv₀ fun _ hx he => hn (he ▸ hx)).intervalIntegrable
  simp only [thresholdRate, one_div]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const hinv,
    intervalIntegral.integral_const, integral_inv hn, div_one, smul_eq_mul, mul_one]

private theorem strictMonoOn_costExpression :
    StrictMonoOn (fun x : ℝ => x - 1 - Real.log x) (Ici 1) := by
  intro x hx y _ hxy
  have hx1 : 1 ≤ x := hx
  have hx0 := zero_lt_one.trans_le hx1
  have hy0 := hx0.trans hxy
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hy0 hx0) ((one_lt_div hx0).mpr hxy).ne'
  rw [Real.log_div hy0.ne' hx0.ne'] at hlt
  have hle : y / x - 1 ≤ y - x := by
    rw [sub_le_iff_le_add, div_le_iff₀ hx0]
    nlinarith
  dsimp
  linarith

theorem existsUnique_thresholdConstant :
    ∃! C : ℝ, 1 < C ∧ C - 1 - Real.log C = 9 * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f := fun x : ℝ => x - 1 - Real.log x
  have hc : ContinuousOn f (Icc 1 (2 ^ 5)) :=
    (continuousOn_id.sub continuousOn_const).sub
      (continuousOn_id.log fun _ hx => (zero_lt_one.trans_le hx.1).ne')
  have h1 : f 1 < 9 * Real.log 2 := by simp [f, hlog]
  have h2 : 9 * Real.log 2 ≤ f (2 ^ 5) := by
    unfold f
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨C, hI, he⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2 ^ 5) hc
    (show 9 * Real.log 2 ∈ Icc _ _ from ⟨h1.le, h2⟩)
  have hC : 1 < C := hI.1.lt_of_ne (fun h => h1.ne (h ▸ he : f 1 = _))
  refine ⟨C, ⟨hC, he⟩, ?_⟩
  intro y hy
  exact strictMonoOn_costExpression.injOn hy.1.le hC.le (hy.2.trans he.symm)

theorem integral_thresholdRate_gt {C X : ℝ} (hC : 1 < C)
    (hc : C - 1 - Real.log C = 9 * Real.log 2) (hx : C < X) :
    3 * Real.log 2 < ∫ x in (1 : ℝ)..X, thresholdRate x := by
  rw [integral_thresholdRate (hC.trans hx).le]
  have hlt := strictMonoOn_costExpression hC.le (hC.trans hx).le hx
  dsimp at hlt
  linarith

end QubitThreshold
