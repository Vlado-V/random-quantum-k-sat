/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.EntropyAnalysisFinite
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Limits of the weighted dimension estimate

The logarithmic correction goes to zero uniformly on the parameter interval.
Continuity of the limiting inverse then gives convergence even for sequences
approaching the endpoint. Dominated convergence applies with a common bound
of `2 exp 1` on all the integrands.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
noncomputable section
namespace QubitThreshold

namespace EntropyTools

theorem tendsto_correction {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, r k ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => correction k (r k)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_one_div_atTop_nhds_zero_nat
  · filter_upwards [eventually_ge_atTop 2, hr] with k hk h using correction_nonneg hk h
  · filter_upwards [eventually_ge_atTop 2, hr] with k hk h using correction_upper hk h

theorem tendsto_div_k {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, r k ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => r k / k) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_one_div_atTop_nhds_zero_nat
  · filter_upwards [hr] with k h using div_nonneg h.1 (Nat.cast_nonneg k)
  · filter_upwards [hr] with k h using div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg k)

theorem tendsto_finiteParam {x : ℝ} {y : ℕ → ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1))
    (hy : Tendsto y atTop (𝓝 x)) (hmem : ∀ᶠ k in atTop, y k ∈ Icc 0 (xi k)) :
    Tendsto (fun k => finiteParam k (y k)) atTop (𝓝 (entropyU x)) := by
  let r := fun k => finiteParam k (y k)
  have hr : ∀ᶠ k in atTop, r k ∈ Icc (0 : ℝ) 1 :=
    hmem.mono fun _ h => finiteParam_mem h
  have hlim : Tendsto (fun k => branch (r k)) atTop (𝓝 x) := by
    have h := hy.div (tendsto_correction hr).rexp (Real.exp_pos _).ne'
    rw [Real.exp_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hmem, hr] with k hk hm hr'
    exact (div_eq_iff (Real.exp_pos _).ne').mpr
      ((finiteParam_spec hm).symm.trans (finiteBranch_eq hk hr'))
  have hlim' : Tendsto (fun k => branch (r k)) atTop (𝓝[Icc 0 (1 / Real.exp 1)] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, hr.mono fun _ h => branch_maps h⟩
  have hu : Tendsto entropyU (𝓝[Icc 0 (1 / Real.exp 1)] x) (𝓝 (entropyU x)) :=
    continuousOn_entropyU x hx
  exact (hu.comp hlim').congr' (hr.mono fun _ h => (entropyU_unique h rfl).symm)

end EntropyTools

open EntropyTools

theorem shearerA_pow {k : ℕ} {y : ℝ} (hk : 2 ≤ k) (hy : y ∈ Icc 0 (xi k)) :
    shearerA k y ^ k =
      Real.exp (finiteParam k y - correction k (finiteParam k y)) /
        (1 - finiteParam k y / k) := by
  have hk0 : k ≠ 0 := by omega
  rw [shearerA, div_pow, one_pow, ← pow_sub_one_mul hk0, ← exp_correction hk (finiteParam_mem hy),
    ← div_div, one_div, ← Real.exp_neg, neg_sub]

theorem shearerA_pow_le {k : ℕ} {y : ℝ} (hk : 2 ≤ k) (hy : y ∈ Icc 0 (xi k)) :
    shearerA k y ^ k ≤ 2 * Real.exp 1 := by
  have hr := finiteParam_mem hy
  rw [shearerA_pow hk hy, div_le_iff₀ (base_pos hk hr)]
  calc
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr
      ((sub_le_self _ (correction_nonneg hk hr)).trans hr.2)
    _ = 2 * Real.exp 1 * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (base_ge_half hk hr) (by positivity)

theorem tendsto_shearerA_pow {x : ℝ} {y : ℕ → ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1))
    (hy : Tendsto y atTop (𝓝 x)) (hmem : ∀ᶠ k in atTop, y k ∈ Icc 0 (xi k)) :
    Tendsto (fun k => shearerA k (y k) ^ k) atTop (𝓝 (entropyMu x)) := by
  have hr : ∀ᶠ k in atTop, finiteParam k (y k) ∈ Icc (0 : ℝ) 1 :=
    hmem.mono fun _ h => finiteParam_mem h
  have hu := tendsto_finiteParam hx hy hmem
  have ht : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hf := (hu.sub (tendsto_correction hr)).rexp.div (ht.sub (tendsto_div_k hr)) (by norm_num)
  rw [sub_zero, sub_zero, div_one] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hmem] with k hk h using (shearerA_pow hk h).symm

theorem shearerIntegral_nonneg {k : ℕ} {y : ℝ} (hk : 2 ≤ k) (hy : y ∈ Icc 0 (xi k)) :
    0 ≤ ∫ t in (0 : ℝ)..1, shearerA k (t * y) ^ k := by
  apply intervalIntegral.integral_nonneg zero_le_one
  exact fun t ht => pow_nonneg (zero_le_one.trans ((shearerA_spec hk hy).2.1 t ht)) _

/-- Convergence of the weighted Shearer integral for every admissible sequence of loads. -/
theorem tendsto_shearerIntegral {x : ℝ} {y : ℕ → ℝ} (hx : x ∈ Icc 0 (1 / Real.exp 1))
    (hy : Tendsto y atTop (𝓝 x)) (hmem : ∀ᶠ k in atTop, y k ∈ Icc 0 (xi k)) :
    Tendsto (fun k => ∫ t in (0 : ℝ)..1, shearerA k (t * y k) ^ k)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, entropyMu (t * x))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun k t => shearerA k (t * y k) ^ k) (f := fun t => entropyMu (t * x))
    (fun _ => 2 * Real.exp 1) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [eventually_ge_atTop 2, hmem] with k hk h
    rw [uIoc_of_le zero_le_one]
    exact (((shearerA_spec hk h).1.pow k).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [eventually_ge_atTop 2, hmem] with k hk h
    rw [uIoc_of_le zero_le_one]
    filter_upwards with t ht
    have ht' := unit_mul_mem (Ioc_subset_Icc_self ht) h
    rw [Real.norm_eq_abs, abs_of_nonneg
      (pow_nonneg (zero_le_one.trans (one_le_shearerA hk ht')) _)]
    exact shearerA_pow_le hk ht'
  · rw [uIoc_of_le zero_le_one]
    filter_upwards with t ht
    have hti := Ioc_subset_Icc_self ht
    exact tendsto_shearerA_pow (unit_mul_mem hti hx) (hy.const_mul t)
      (hmem.mono fun _ h => unit_mul_mem hti h)

end QubitThreshold
end
