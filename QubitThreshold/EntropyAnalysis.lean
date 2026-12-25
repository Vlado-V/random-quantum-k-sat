/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.EntropyDefs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The limiting entropy profile

The increasing branch of `r ↦ r exp(-r)` on the unit interval has a continuous
inverse even at the critical value. The change of variables giving the integrated
rate uses only the derivative of the forward map.
-/

@[expose] public section

open Set Filter Topology
noncomputable section
namespace QubitThreshold

namespace EntropyTools

/-- A continuous, strictly increasing function on the unit interval has a
continuous inverse on its full image, including the endpoints. -/
theorem continuousOn_unitInv {f : ℝ → ℝ} {S : Set ℝ}
    (hc : ContinuousOn f (Icc 0 1)) (hm : StrictMonoOn f (Icc 0 1))
    (hs : SurjOn f (Icc 0 1) S) :
    ContinuousOn (Function.invFunOn f (Icc 0 1)) S := by
  let g : S → Icc (0 : ℝ) 1 :=
    fun y => ⟨Function.invFunOn f (Icc 0 1) y, Function.invFunOn_mem (hs y.property)⟩
  have he := hc.domRestrict.isClosedEmbedding hm.injOn.injective
  have hg : Continuous g := by
    apply he.isEmbedding.continuous_iff.mpr
    convert (continuous_subtype_val : Continuous (fun y : S => (y : ℝ))) using 1
    ext y
    exact Function.invFunOn_eq (hs y.property)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hg)

/-- The change of variables `x = r exp(-r)`. -/
def branch (r : ℝ) : ℝ := r * Real.exp (-r)

theorem branch_deriv (r : ℝ) :
    HasDerivAt branch ((1 - r) * Real.exp (-r)) r := by
  convert (hasDerivAt_id' r).mul (hasDerivAt_id' r).neg.exp using 1
  · rfl
  · simp only [Pi.neg_apply]
    ring

theorem branch_cont : Continuous branch :=
  continuous_iff_continuousAt.mpr fun r => (branch_deriv r).continuousAt

theorem branch_mono : StrictMonoOn branch (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) branch_cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(branch_deriv x).deriv]
  exact mul_pos (sub_pos.mpr hx.2) (Real.exp_pos _)

theorem branch_image : branch '' Icc 0 1 = Icc 0 (1 / Real.exp 1) := by
  rw [branch_cont.continuousOn.image_Icc_of_monotoneOn zero_le_one branch_mono.monotoneOn]
  simp [branch, Real.exp_neg, one_div]

theorem branch_surj : SurjOn branch (Icc 0 1) (Icc 0 (1 / Real.exp 1)) :=
  branch_image.ge

theorem branch_maps : MapsTo branch (Icc 0 1) (Icc 0 (1 / Real.exp 1)) :=
  mapsTo_iff_image_subset.mpr branch_image.le

end EntropyTools

open EntropyTools

theorem entropyU_mem {x : ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1)) :
    entropyU x ∈ Icc (0 : ℝ) 1 :=
  Function.invFunOn_mem (branch_surj hx)

theorem entropyU_spec {x : ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1)) :
    entropyU x * Real.exp (-entropyU x) = x :=
  Function.invFunOn_eq (branch_surj hx)

theorem entropyU_unique {x u : ℝ} (hu : u ∈ Icc 0 1)
    (h : u * Real.exp (-u) = x) : u = entropyU x := by
  subst x
  exact (branch_mono.injOn.leftInvOn_invFunOn hu).symm

@[simp] theorem entropyU_zero : entropyU 0 = 0 :=
  (entropyU_unique ⟨le_rfl, zero_le_one⟩ (zero_mul _)).symm

@[simp] theorem entropyU_critical : entropyU (1 / Real.exp 1) = 1 :=
  (entropyU_unique ⟨zero_le_one, le_rfl⟩ (by rw [Real.exp_neg, one_div, one_mul])).symm

theorem continuousOn_entropyU : ContinuousOn entropyU (Icc 0 (1 / Real.exp 1)) :=
  continuousOn_unitInv branch_cont.continuousOn branch_mono branch_surj

theorem strictMonoOn_entropyU : StrictMonoOn entropyU (Icc 0 (1 / Real.exp 1)) := by
  intro x hx y hy h
  exact (branch_mono.lt_iff_lt (entropyU_mem hx) (entropyU_mem hy)).mp
    (by simpa only [branch, entropyU_spec hx, entropyU_spec hy] using h)

theorem continuousOn_entropyMu : ContinuousOn entropyMu (Icc 0 (1 / Real.exp 1)) :=
  Real.continuous_exp.comp_continuousOn continuousOn_entropyU

theorem strictMonoOn_entropyMu : StrictMonoOn entropyMu (Icc 0 (1 / Real.exp 1)) :=
  Real.exp_strictMono.comp_strictMonoOn strictMonoOn_entropyU

theorem exists_lt_entropyMu {c b : ℝ} (hc : c ∈ Ioc 0 (1 / Real.exp 1))
    (hb : b < entropyMu c) : ∃ c' ∈ Ioo 0 c, b < entropyMu c' := by
  have hi : Icc 0 (1 / Real.exp 1) ∈ 𝓝[<] c :=
    mem_of_superset (Icc_mem_nhdsLT hc.1) (Icc_subset_Icc le_rfl hc.2)
  have ht : Tendsto entropyMu (𝓝[<] c) (𝓝 (entropyMu c)) :=
    (continuousOn_entropyMu c (Ioc_subset_Icc_self hc)).mono_left (nhdsWithin_le_of_mem hi)
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hc.1)).and
    (ht.eventually (lt_mem_nhds hb))).exists

@[simp] theorem entropyMu_zero : entropyMu 0 = 1 := by simp [entropyMu]

theorem one_le_entropyMu {x : ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1)) :
    1 ≤ entropyMu x := Real.one_le_exp (entropyU_mem hx).1

theorem entropyMu_le_exp_one {x : ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1)) :
    entropyMu x ≤ Real.exp 1 := Real.exp_le_exp.mpr (entropyU_mem hx).2

theorem mul_entropyMu_eq {x : ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1)) :
    x * entropyMu x = entropyU x := by
  have h := entropyU_spec hx
  rw [Real.exp_neg, ← div_eq_mul_inv] at h
  exact ((div_eq_iff (Real.exp_pos _).ne').mp h).symm

theorem entropyMu_fix {x : ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1)) :
    Real.exp (x * entropyMu x) = entropyMu x := by
  rw [mul_entropyMu_eq hx]
  rfl

/-- Among fixed points of the exponential recursion, `entropyMu` is the least. -/
theorem entropyMu_le_of_fix {x m : ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1))
    (h : Real.exp (x * m) = m) : entropyMu x ≤ m := by
  have hm : 0 < m := h ▸ Real.exp_pos (x * m)
  have hxm : 0 ≤ x * m := mul_nonneg hx.1 hm.le
  have hbound : entropyU x ≤ x * m := by
    rcases le_total 1 (x * m) with htop | htop
    · exact (entropyU_mem hx).2.trans htop
    · exact (entropyU_unique ⟨hxm, htop⟩ (by
        rw [Real.exp_neg, h, mul_assoc, mul_inv_cancel₀ hm.ne', mul_one])).symm.le
  exact (Real.exp_le_exp.mpr hbound).trans h.le

@[simp] theorem entropyPhi_zero : entropyPhi 0 = 0 := by simp [entropyPhi]

@[simp] theorem entropyPhi_critical : entropyPhi (1 / Real.exp 1) = 1 / 2 := by
  rw [entropyPhi, entropyU_critical]
  norm_num

/-- Integrating the rate gives the closed entropy formula, including at criticality. -/
theorem integral_entropyMu {x : ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1)) :
    (∫ t in (0 : ℝ)..x, entropyMu t) = entropyPhi x := by
  have hu := entropyU_mem hx
  have hsub : uIcc 0 (entropyU x) ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hu.1]
    exact Icc_subset_Icc le_rfl hu.2
  have hmap : branch '' uIcc 0 (entropyU x) ⊆ Icc 0 (1 / Real.exp 1) :=
    (image_mono hsub).trans branch_image.le
  have hs := intervalIntegral.integral_comp_mul_deriv'
    (f := branch) (f' := fun r => (1 - r) * Real.exp (-r)) (a := 0) (b := entropyU x)
    (fun r _ => branch_deriv r) (by fun_prop) (continuousOn_entropyMu.mono hmap)
  have hzero : branch 0 = 0 := by simp [branch]
  have htop : branch (entropyU x) = x := entropyU_spec hx
  rw [hzero, htop] at hs
  rw [← hs]
  calc
    _ = ∫ r in (0 : ℝ)..entropyU x, 1 - r := by
      apply intervalIntegral.integral_congr
      intro r hr
      have h : entropyU (branch r) = r := (entropyU_unique (hsub hr) rfl).symm
      simp only [Function.comp_apply, entropyMu, h]
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = entropyPhi x := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x => x)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _), integral_one, integral_id]
      simp [entropyPhi]

theorem mul_integral_entropyMu {x : ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1)) :
    x * (∫ t in (0 : ℝ)..1, entropyMu (t * x)) = entropyPhi x := by
  rw [intervalIntegral.mul_integral_comp_mul_right, zero_mul, one_mul, integral_entropyMu hx]

end QubitThreshold
end
