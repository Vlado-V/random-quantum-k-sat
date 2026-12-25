/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.FiniteBoundCost
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A Jensen bound for the finite cost

Write the normalized cost as `ψ(x) = 1 / log (x / (x - 1))`, where
`x = (1 - s/2)⁻³`. The denominator of `ψ'` is increasing, so the tangent
line at the average value of `x` bounds `ψ` from above. The integral of
the linear term vanishes, leaving a single logarithm on each interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace QubitThreshold

private def logRatio (x : ℝ) := Real.log x - Real.log (x - 1)

private def psi (x : ℝ) := 1 / logRatio x

private def psiDenom (x : ℝ) := x * (x - 1) * (logRatio x) ^ 2

private theorem logRatio_eq {x : ℝ} (hx : 1 < x) :
    logRatio x = Real.log (x / (x - 1)) :=
  (Real.log_div (by linarith) (by linarith)).symm

private theorem logRatio_pos {x : ℝ} (hx : 1 < x) : 0 < logRatio x := by
  rw [logRatio_eq hx]
  exact Real.log_pos ((one_lt_div (by linarith : 0 < x - 1)).mpr (by linarith))

private theorem logRatio_lower {x : ℝ} (hx : 1 < x) : 2 ≤ (2 * x - 1) * logRatio x := by
  have h₁ : 0 < 2 * x - 1 := by linarith
  have h₂ : 1 / (2 * x - 1) < 1 := by rw [div_lt_one h₁]; linarith
  have h := Real.sum_range_le_log_div (one_div_pos.mpr h₁).le h₂ 1
  have heq : (1 + 1 / (2 * x - 1)) / (1 - 1 / (2 * x - 1)) = x / (x - 1) := by
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    field_simp
    ring
  rw [heq, ← logRatio_eq hx] at h
  norm_num at h
  rw [← one_div] at h
  linarith [(div_le_iff₀ h₁).mp h]

private theorem logRatio_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt logRatio (-(1 / (x * (x - 1)))) x := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := by linarith
  convert ((hasDerivAt_id' x).log hx₀.ne').sub
    (((hasDerivAt_id' x).sub_const 1).log hx₁.ne') using 1
  · rfl
  field_simp
  ring

private theorem psiDenom_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt psiDenom (logRatio x * ((2 * x - 1) * logRatio x - 2)) x := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := by linarith
  have h₁ := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const 1)
  convert h₁.mul ((logRatio_deriv hx).pow 2) using 1
  · rfl
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

private theorem psiDenom_mono : MonotoneOn psiDenom (Ioi 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (f' := fun x => logRatio x * ((2 * x - 1) * logRatio x - 2))
  · exact fun x hx => (psiDenom_deriv hx).continuousAt.continuousWithinAt
  · exact fun x hx => (psiDenom_deriv (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have h : 1 < x := interior_subset hx
    exact mul_nonneg (logRatio_pos h).le (sub_nonneg.mpr (logRatio_lower h))

private theorem psi_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt psi (1 / psiDenom x) x := by
  convert (hasDerivAt_const x (1 : ℝ)).div (logRatio_deriv hx) (logRatio_pos hx).ne' using 1
  · rfl
  rw [psiDenom, div_mul_eq_div_div]
  ring

private theorem psi_secant {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (1 / psiDenom b) * (b - a) ≤ psi b - psi a ∧
    psi b - psi a ≤ (1 / psiDenom a) * (b - a) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope psi (fun x => 1 / psiDenom x) h
    (fun x hx => (psi_deriv (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => psi_deriv (ha.trans hx.1))
  have hc' := ha.trans hc.1
  have hab := sub_pos.mpr h
  have ha' : 0 < a := by linarith
  have h₀ : 0 < psiDenom a :=
    mul_pos (mul_pos ha' (sub_pos.mpr ha)) (pow_pos (logRatio_pos ha) _)
  have h₁ := psiDenom_mono ha hc' hc.1.le
  have h₂ := psiDenom_mono hc' (ha.trans h) hc.2.le
  rw [← le_div_iff₀ hab, ← div_le_iff₀ hab, ← he]
  exact ⟨one_div_le_one_div_of_le (h₀.trans_le h₁) h₂, one_div_le_one_div_of_le h₀ h₁⟩

private theorem psi_tangent {x X : ℝ} (hx : 1 < x) (hX : 1 < X) :
    psi x ≤ psi X + (1 / psiDenom X) * (x - X) := by
  rcases le_total x X with h | h
  · linarith [(psi_secant hx h).1]
  · linarith [(psi_secant hX h).2]

private theorem finiteCost_three_tangent {s X : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hX : 1 < X) :
    finiteCost 3 s ≤ Real.log 2 * (psi X + (1 / psiDenom X) * (1 / (1 - s/2)^3 - X)) := by
  have ht : 0 < (1 - s / 2) ^ 3 := pow_pos (by linarith [hs.2]) _
  have hu := (finite_survival_mem (k := 3) (by decide) hs).1
  have hx : 1 < 1 / (1 - s / 2) ^ 3 := (one_lt_div ht).mpr (by linarith)
  have he : logRatio (1 / (1 - s/2)^3) = -Real.log (1 - (1 - s/2)^3) := by
    rw [logRatio_eq hx, ← Real.log_inv, ← one_div (1 - (1 - s / 2) ^ 3)]
    congr 1
    apply (div_eq_div_iff (by linarith) hu.ne').mpr
    generalize (1 - s / 2)^3 = t at ht ⊢
    field_simp
  calc
    _ = Real.log 2 * psi (1 / (1 - s/2)^3) := by rw [finiteCost, psi, he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (psi_tangent hx hX) (Real.log_pos (by norm_num)).le

/-- A Jensen upper bound on any cell of the partition, including the first one. -/
theorem integral_finiteCost_three_le {a b X : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : 1 < X) (havg : (∫ s in a..b, 1 / (1 - s/2)^3) = (b-a)*X) :
    (∫ s in a..b, finiteCost 3 s) ≤ (b-a) * Real.log 2 / Real.log (X / (X - 1)) := by
  have hf : IntervalIntegrable (finiteCost 3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab.le
      ((finiteCost_continuousOn (by decide : 0 < 3)).mono (Icc_subset_Icc ha hb))
  have hg : IntervalIntegrable (fun s => 1 / (1 - s/2)^3) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    refine continuousOn_const.div (by fun_prop) ?_
    exact fun s hs => (pow_pos (by linarith [hs.2] : 0 < 1 - s / 2) 3).ne'
  have hlin := (hg.sub (intervalIntegrable_const (c := X))).const_mul (1 / psiDenom X)
  have htan := ((intervalIntegrable_const (c := psi X)).add hlin).const_mul (Real.log 2)
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hab.le hf htan ?_).trans_eq ?_
  · intro s hs
    exact finiteCost_three_tangent ⟨ha.trans_lt hs.1, hs.2.le.trans hb⟩ hx
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const hlin, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hg intervalIntegrable_const, havg,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      psi, logRatio_eq hx]
    ring

end QubitThreshold
