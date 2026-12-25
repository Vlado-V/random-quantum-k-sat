/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QLimitGrowth

/-!
# Fixed local dimension and rank

At fixed dimension and rank the margin is `o(1/k)`, so the endpoint
`1/exp(1)` belongs to the satisfiable interval for all large arities.
-/

@[expose] public section

open QubitThreshold Filter Topology
namespace RandomQSAT

variable {q r : ℕ}

theorem tendsto_pow_div_scale (hq : 2 ≤ q) (r d : ℕ) :
    Tendsto (fun k : ℕ => (k : ℝ)^d / scale q r k) atTop (𝓝 0) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have h := (tendsto_pow_const_div_const_pow_of_one_lt d hq').mul_const (r : ℝ)
  rw [zero_mul] at h
  refine h.congr fun k => ?_
  rw [scale, div_div_eq_mul_div, div_mul_eq_mul_div]

theorem growth_scale (hq : 2 ≤ q) (hr : 1 ≤ r) : Growth (scale q r) := by
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ)^2 * Real.log k / scale q r k := by
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hlog := Real.log_pos (by exact_mod_cast hk : 1 < (k : ℝ))
    unfold scale
    positivity
  have hzero : Tendsto (fun k : ℕ => (k : ℝ)^2 * Real.log k / scale q r k)
      atTop (𝓝 0) := by
    refine squeeze_zero' (hpos.mono fun _ h => h.le) ?_ (tendsto_pow_div_scale hq r 3)
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [show (k : ℝ)^3 = (k : ℝ)^2 * k by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (sq_nonneg _))
      (by unfold scale; positivity)
  have ht := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩)
  simpa only [Growth, Function.comp_def, inv_div] using ht

theorem eventually_scale_ge (hq : 2 ≤ q) (hr : 1 ≤ r) :
    ∀ᶠ k in atTop, Real.exp 1 * (q : ℝ)^2 ≤ scale q r k :=
  (growth_scale hq hr).tendsto.eventually (eventually_ge_atTop _)

theorem tendsto_mul_margin_scale (hq : 2 ≤ q) (hr : 1 ≤ r) :
    Tendsto (fun k : ℕ => (k : ℝ) * margin k (scale q r k)) atTop (𝓝 0) := by
  have hb := (tendsto_pow_div_scale hq r 5).mul_const (Real.log q)
  rw [zero_mul] at hb
  have hs : Tendsto (fun k : ℕ => ((k : ℝ)^2)^2 * (Real.log (scale q r k) / scale q r k))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [(growth_scale hq hr).tendsto.eventually (eventually_ge_atTop 1)] with k hk
      exact mul_nonneg (sq_nonneg _) (div_nonneg (Real.log_nonneg hk) (zero_le_one.trans hk))
    filter_upwards with k
    have hlog : Real.log (scale q r k) ≤ k * Real.log q := by
      rw [scale, Real.log_div (by positivity) (by positivity), Real.log_pow]
      exact sub_le_self _ (Real.log_nonneg (by exact_mod_cast hr))
    calc
      _ ≤ ((k : ℝ)^2)^2 * ((k * Real.log q) / scale q r k) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog (by unfold scale; positivity))
          (sq_nonneg _)
      _ = _ := by ring
  have ht := hs.sqrt.const_mul 10
  rw [Real.sqrt_zero, mul_zero] at ht
  refine ht.congr fun k => ?_
  rw [margin, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  ring

theorem eventually_lower_scale (hq : 2 ≤ q) (hr : 1 ≤ r) :
    ∀ᶠ k in atTop, 1 / Real.exp 1 ≤ xi k - 2 * margin k (scale q r k) := by
  have hs : ∀ᶠ k : ℕ in atTop, (k : ℝ) * margin k (scale q r k) < 1 / Real.exp 1 / 4 :=
    (tendsto_mul_margin_scale hq hr).eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 2, hs] with k hk h
  have hm : 2 * margin k (scale q r k) ≤ (1 / Real.exp 1 / 2) / (k : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [xi_lower hk]

end RandomQSAT
