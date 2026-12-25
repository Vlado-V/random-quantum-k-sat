/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import QubitThreshold.EntropyAnalysisFinite

/-!
# Scales growing faster than `k² log k`

Both margins go to zero under the same growth condition. Splitting the
logarithm at `k²` gives a single proof covering even very large scales.
-/

@[expose] public section

open QubitThreshold Filter Topology
namespace RandomQSAT

variable {L : ℕ → ℝ}

theorem Growth.div_sq (h : Growth L) :
    Tendsto (fun k => L k / (k : ℝ)^2) atTop atTop := by
  unfold Growth at h
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (h.atTop_mul_atTop₀ hlog).congr' ?_
  filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with k hk
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ hk.ne']

theorem Growth.tendsto (h : Growth L) : Tendsto L atTop atTop := by
  have hs : Tendsto (fun k : ℕ => (k : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine (h.div_sq.atTop_mul_atTop₀ hs).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with k hk
  rw [div_mul_cancel₀ _ hk.ne']

theorem Growth.eventually_sq (h : Growth L) : ∀ᶠ k : ℕ in atTop, (k : ℝ)^2 ≤ L k := by
  filter_upwards [eventually_gt_atTop 0, h.div_sq.eventually (eventually_ge_atTop 1)]
    with k hk hle
  exact (one_le_div (by positivity : 0 < (k : ℝ)^2)).mp hle

theorem Growth.eventually_linear (h : Growth L) : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ L k := by
  filter_upwards [eventually_ge_atTop 1, h.eventually_sq] with k hk hle
  exact (le_self_pow₀ (by exact_mod_cast hk : 1 ≤ (k : ℝ)) (by norm_num : (2 : ℕ) ≠ 0)).trans hle

theorem Growth.sq_log_div (h : Growth L) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * Real.log k / L k) atTop (𝓝 0) := by
  unfold Growth at h
  simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h

/-- For the lower margin, write `log L = 2 log k + log (L / k²)`. -/
theorem Growth.sq_log_scale_div (h : Growth L) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * Real.log (L k) / L k) atTop (𝓝 0) := by
  have hd : Tendsto (fun k => Real.log (L k / (k : ℝ)^2) / (L k / (k : ℝ)^2))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.div_sq
  have ht := (h.sq_log_div.const_mul 2).add hd
  rw [mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h.tendsto.eventually (eventually_gt_atTop 0)]
    with k hk hL
  rw [Real.log_div hL.ne' (by positivity), Real.log_pow, Nat.cast_ofNat, div_div_eq_mul_div]
  ring

theorem Growth.tendsto_margin (h : Growth L) :
    Tendsto (fun k => margin k (L k)) atTop (𝓝 0) := by
  have ht := h.sq_log_scale_div.sqrt.const_mul 10
  rw [Real.sqrt_zero, mul_zero] at ht
  refine ht.congr fun k => ?_
  rw [margin, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
    mul_assoc]

theorem Growth.tendsto_lower (h : Growth L) :
    Tendsto (fun k => xi k - 2 * margin k (L k)) atTop (𝓝 (1 / Real.exp 1)) := by
  simpa only [mul_zero, sub_zero] using tendsto_xi.sub (h.tendsto_margin.const_mul 2)

theorem Growth.tendsto_width (h : Growth L) :
    Tendsto (fun k => width k (L k)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun k : ℕ => Real.log k / k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht := (hlog.sqrt.add h.sq_log_div.sqrt).const_mul (10^6)
  rw [Real.sqrt_zero, add_zero, mul_zero] at ht
  refine ht.congr fun k => ?_
  rw [width, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Bound the rounded number of supports uniformly over subcritical times. -/
theorem count_le {k n : ℕ} {L x : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hL : (k : ℝ)^2 ≤ L) (hx : x ∈ Set.Icc 0 1) : (count n k L x : ℝ) ≤ L * n := by
  have hk₂ : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk' : 2 ≤ (k : ℝ)^2 := by nlinarith
  have hL₀ : 0 < L := by linarith
  have hLn : 2 ≤ L * n :=
    (hk'.trans hL).trans (le_mul_of_one_le_right hL₀.le (by exact_mod_cast hn))
  have hx₀ := hx.1
  refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ x * L * n / (k : ℝ)^2)).le.trans ?_
  have hb : x * L * n / (k : ℝ)^2 ≤ L * n / 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hL₀.le hx.2)
      (Nat.cast_nonneg n)) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hk')
  linarith

end RandomQSAT
