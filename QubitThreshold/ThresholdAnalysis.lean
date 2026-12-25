/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.ThresholdAnalysisBasic
public import QubitThreshold.ThresholdAnalysisPartition
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Asymptotic cost of the best split

For a fixed deficit `z`, write `a = m / k`. The gain from the split at `m` is
bounded above by `a exp ((1 - a) z)`. Its maximizer is `1` for `z ≤ 1` and
`1 / z` otherwise. Rounding this maximizer down to the grid gives a matching
limit. The fixed split at one half provides an integrable dominating function.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology

namespace QubitThreshold

private theorem splitFactor_upper {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 ≤ z) :
    ∃ a ∈ Icc (0 : ℝ) 1, splitFactor k z ≤ a * Real.exp ((1 - a) * z) := by
  obtain ⟨m, _, hm, _, hme⟩ := exists_splitFactor hk z
  have hk₀ : (0 : ℝ) < k := by positivity
  have ha : 0 ≤ (m : ℝ) / k := by positivity
  refine ⟨m / (k : ℝ), ⟨ha, (div_le_one hk₀).mpr (by exact_mod_cast hm)⟩, ?_⟩
  rw [hme]
  apply mul_le_mul_of_nonneg_left _ ha
  calc
    (1 + z / k) ^ (k - m) ≤ (Real.exp (z / k)) ^ (k - m) := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [add_comm] using Real.add_one_le_exp (z / k)
    _ = Real.exp ((1 - m / (k : ℝ)) * z) := by
      rw [← Real.exp_nat_mul, Nat.cast_sub hm]
      congr 1
      field_simp

theorem splitFactor_eq_one {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : z ∈ Icc 0 1) :
    splitFactor k z = 1 := by
  refine le_antisymm ?_ (one_le_splitFactor hk z)
  obtain ⟨a, ha, ha'⟩ := splitFactor_upper hk hz.1
  have h : a ≤ Real.exp (a - 1) := by simpa using Real.add_one_le_exp (a - 1)
  refine ha'.trans ((mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add, Real.exp_le_one_iff]
  nlinarith [ha.2, hz.2]

theorem splitFactor_le_exp_div {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 1 ≤ z) :
    splitFactor k z ≤ Real.exp (z - 1) / z := by
  obtain ⟨a, _, ha⟩ := splitFactor_upper hk (zero_le_one.trans hz)
  have h : a * z ≤ Real.exp (a * z - 1) := by simpa using Real.add_one_le_exp (a * z - 1)
  refine ha.trans ((le_div_iff₀ (zero_lt_one.trans_le hz)).mpr ?_)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show a * z - 1 + (1 - a) * z = z - 1 by ring]

/-- The admissibility lower bound `k ≤ m²` eventually holds for every fixed positive
fraction of the sites, even after rounding down. -/
private theorem eventually_admissible {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ ⌊a * (k : ℝ)⌋₊ ∧
      ⌊a * (k : ℝ)⌋₊ ≤ k ∧ k ≤ ⌊a * (k : ℝ)⌋₊ ^ 2 := by
  have hr : Tendsto (fun k : ℕ => (⌊a * (k : ℝ)⌋₊ : ℝ) / k) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ k : ℕ in atTop, 1 / (a / 2)^2 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hr.eventually_const_le (half_lt_self ha), hbound, eventually_ge_atTop 1]
    with k hratio hk hk1
  have hk₀ : (0 : ℝ) < k := by positivity
  have hle : a / 2 * k ≤ (⌊a * (k : ℝ)⌋₊ : ℝ) := (le_div_iff₀ hk₀).mp hratio
  have hpos : (0 : ℝ) < (⌊a * (k : ℝ)⌋₊ : ℝ) := lt_of_lt_of_le (by positivity) hle
  refine ⟨Nat.succ_le_of_lt (by exact_mod_cast hpos), Nat.floor_le_of_le ?_, ?_⟩
  · exact mul_le_of_le_one_left hk₀.le ha1
  · have hsq : (k : ℝ) ≤ (a / 2 * k) ^ 2 := by
      have h := (div_le_iff₀ (by positivity : 0 < (a / 2)^2)).mp hk
      calc
        (k : ℝ) = 1 * k := by ring
        _ ≤ (k * (a / 2)^2) * k := mul_le_mul_of_nonneg_right h hk₀.le
        _ = _ := by ring
    exact_mod_cast hsq.trans (pow_le_pow_left₀ (by positivity) hle 2)

private theorem tendsto_split_term {a z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hz : 0 ≤ z) :
    Tendsto (fun k : ℕ => (⌊a * (k : ℝ)⌋₊ : ℝ) / k *
      (1 + z / k) ^ (k - ⌊a * (k : ℝ)⌋₊)) atTop (𝓝 (a * Real.exp ((1 - a) * z))) := by
  have hr : Tendsto (fun k : ℕ => (⌊a * (k : ℝ)⌋₊ : ℝ) / k) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun k : ℕ => (k : ℝ) * Real.log (1 + z / k)) atTop (𝓝 z) :=
    (Real.tendsto_mul_log_one_add_div_atTop z).comp tendsto_natCast_atTop_atTop
  refine (hr.mul (((tendsto_const_nhds.sub hr).mul hl).rexp)).congr' ?_
  filter_upwards [eventually_admissible ha ha1, eventually_ge_atTop 1] with k hm hk
  congr 1
  have hk₀ : (0 : ℝ) < k := by positivity
  have h : 0 < 1 + z / k := by positivity
  rw [← Real.exp_log (pow_pos h (k - ⌊a * (k : ℝ)⌋₊)), Real.log_pow, Nat.cast_sub hm.2.1]
  congr 1
  field_simp

theorem tendsto_splitFactor_of_one_le {z : ℝ} (hz : 1 ≤ z) :
    Tendsto (fun k : ℕ => splitFactor k z) atTop (𝓝 (Real.exp (z - 1) / z)) := by
  have hz₀ := zero_lt_one.trans_le hz
  have ha : 0 < 1 / z := by positivity
  have ha1 := (div_le_one hz₀).mpr hz
  have h := tendsto_split_term ha ha1 hz₀.le
  rw [show (1 - 1 / z) * z = z - 1 by field_simp, one_div, inv_mul_eq_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_admissible ha ha1] with k hm
    simpa only [one_div] using le_splitFactor hm.1 hm.2.1 hm.2.2 z
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact splitFactor_le_exp_div hk hz

/-- The half split supplies a single exponential majorant for the tail. -/
private theorem eventually_inv_splitFactor_le_exp :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ Icc (0 : ℝ) k,
      (splitFactor k z)⁻¹ ≤ 3 * Real.exp ((-1 / 4) * z) := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hr : Tendsto (fun k : ℕ => (⌊1 / 2 * (k : ℝ)⌋₊ : ℝ) / k) atTop (𝓝 (1 / 2)) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_admissible ha ha1, eventually_ge_atTop 1,
    hr.eventually_const_le (by norm_num : (1 : ℝ) / 3 < 1 / 2)] with k hm hk hratio
  intro z hz
  have hk₀ : (0 : ℝ) < k := by positivity
  have hz₀ : 0 ≤ z := hz.1
  have hzt : z / k ≤ 1 := (div_le_one hk₀).mpr hz.2
  have hzp : 0 ≤ z / k := div_nonneg hz₀ hk₀.le
  have ht : 0 < 1 + z / k := by positivity
  have hlower : z / k / 2 ≤ Real.log (1 + z / k) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ht)
    rw [le_sub_comm, ← one_div, div_le_iff₀ ht]
    nlinarith
  have hsize : (k : ℝ) / 2 ≤ ((k - ⌊1 / 2 * (k : ℝ)⌋₊ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm.2.1]
    linarith [Nat.floor_le (show 0 ≤ (1 : ℝ) / 2 * k from by positivity)]
  have hpow : Real.exp (z / 4) ≤ (1 + z / k) ^ (k - ⌊1 / 2 * (k : ℝ)⌋₊) := by
    rw [← Real.exp_log (pow_pos ht (k - ⌊1 / 2 * (k : ℝ)⌋₊)), Real.log_pow, Real.exp_le_exp]
    convert mul_le_mul hsize hlower (by positivity) (by positivity) using 1
    field_simp
    ring
  have hle : (1 : ℝ) / 3 * Real.exp (z / 4) ≤ splitFactor k z :=
    (mul_le_mul hratio hpow (Real.exp_pos _).le (by positivity)).trans
      (le_splitFactor hm.1 hm.2.1 hm.2.2 z)
  have h := one_div_le_one_div_of_le (by positivity) hle
  simp only [one_div, mul_inv, inv_inv] at h
  rwa [show (-1 : ℝ) / 4 * z = -(z / 4) by ring, Real.exp_neg]

private theorem integral_split_tail :
    (∫ z in Ioi (1 : ℝ), z * Real.exp (1 - z)) = 2 := by
  let g := fun z : ℝ => -(z + 1) * Real.exp (1 - z)
  have hd : ∀ z ∈ Ici (1 : ℝ), HasDerivAt g (z * Real.exp (1 - z)) z := by
    intro z _
    have d := ((hasDerivAt_id' z).add_const 1).neg.mul
      ((hasDerivAt_id' z).const_sub 1).exp
    convert d using 1
    simp only [Pi.neg_apply]
    ring
  have hg : Tendsto g atTop (𝓝 0) := by
    have hs := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)).neg.mul_const (Real.exp 1)
    simp only [zero_add, neg_zero, zero_mul] at hs
    apply hs.congr
    intro z
    simp only [g, pow_one, pow_zero, sub_eq_add_neg, Real.exp_add]
    ring
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g' := fun z : ℝ => z * Real.exp (1 - z)) hd
    (fun z hz => mul_nonneg (zero_le_one.trans (mem_Ioi.mp hz).le) (Real.exp_pos _).le) hg
  norm_num [g] at hint
  exact hint

private theorem tendsto_integral_inv_splitFactor_tail :
    Tendsto (fun k : ℕ => ∫ z in (1 : ℝ)..k, (splitFactor k z)⁻¹) atTop (𝓝 2) := by
  let f (k : ℕ) := (Iic (k : ℝ)).indicator fun z => (splitFactor k z)⁻¹
  have lim : Tendsto (fun k : ℕ => ∫ z in Ioi (1 : ℝ), f k z) atTop (𝓝 2) := by
    rw [← integral_split_tail]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ => 3 * Real.exp ((-1 / 4) * z)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun k =>
        (continuous_inv_splitFactor k).aestronglyMeasurable.indicator measurableSet_Iic
    · filter_upwards [eventually_inv_splitFactor_le_exp] with k hk
      refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
      intro z hz
      have hz₀ : 0 ≤ z := zero_le_one.trans (mem_Ioi.mp hz).le
      by_cases hzk : z ∈ Iic (k : ℝ)
      · rw [show f k z = (splitFactor k z)⁻¹ from indicator_of_mem hzk _,
          Real.norm_of_nonneg (inv_pos.mpr (splitFactor_pos k z)).le]
        exact hk z ⟨hz₀, hzk⟩
      rw [show f k z = 0 from indicator_of_notMem hzk _, norm_zero]
      positivity
    · exact (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) / 4 < 0) 1).const_mul 3
    · refine ae_restrict_of_forall_mem measurableSet_Ioi ?_
      intro z hz
      have hz1 : 1 ≤ z := (mem_Ioi.mp hz).le
      have hz₀ := zero_lt_one.trans_le hz1
      have h := (tendsto_splitFactor_of_one_le hz1).inv₀ (by positivity)
      rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_sub] at h
      refine h.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop z)]
        with k hk
      exact (indicator_of_mem (show z ∈ Iic (k : ℝ) from hk)
        (fun x => (splitFactor k x)⁻¹)).symm
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [f, setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hk',
    Ioi_inter_Iic]

/-- The total dimension cost converges to `3 log 2` in scaled density. -/
theorem tendsto_thresholdCost :
    Tendsto (fun k : ℕ => thresholdCost k k) atTop (𝓝 (3 * Real.log 2)) := by
  have ht := (tendsto_integral_inv_splitFactor_tail.const_add 1).const_mul (Real.log 2)
  rw [show Real.log 2 * (1 + 2) = 3 * Real.log 2 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hf := continuous_inv_splitFactor k
  have hu : (∫ z in (0 : ℝ)..1, (splitFactor k z)⁻¹) = 1 := by
    calc
      _ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le zero_le_one]
        intro z hz
        simp [splitFactor_eq_one hk hz]
      _ = 1 := by simp
  unfold thresholdCost
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (0 : ℝ) 1) (hf.intervalIntegrable 1 k), hu]

end QubitThreshold
