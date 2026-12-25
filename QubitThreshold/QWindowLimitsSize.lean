/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowLimitsDefs
public import QubitThreshold.RecursionSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common size assumptions in the transition window

The cutoffs are logarithmic. One bound on the fourth power of the logarithm
makes both rounding errors and excluded sites negligible. For the closing
phase we also record a single diagonal coefficient from the exponential
series. Its growth follows by the ratio test.
-/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k p : ℕ} {L : ℝ}

/-- Size conditions independent of the number of sites and alphabet. -/
structure WindowSize (k : ℕ) : Prop where
  large : 2 ≤ k
  log_large : 100 ≤ Real.log k
  seven_le : 7 ≤ earlyCut k
  log_four : 10^12 * (Real.log k)^4 ≤ k
  diagonal : 1 ≤ blockWeight ((101 / 100) / Real.exp 1) (cutoff k) (cutoff k)

private theorem tendsto_rounded {f : ℕ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun k => ⌈f k⌉₊) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [h.eventually (eventually_ge_atTop (m : ℝ))] with k hk
  exact Nat.cast_le.mp (hk.trans (Nat.le_ceil (f k)))

theorem tendsto_cutoff : Tendsto cutoff atTop atTop :=
  tendsto_rounded (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_earlyCut : Tendsto earlyCut atTop atTop :=
  tendsto_rounded ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (by norm_num : (0 : ℝ) < 100))

theorem eventually_windowSize : ∀ᶠ k : ℕ in atTop, WindowSize k := by
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfour : Tendsto (fun k : ℕ => (Real.log k)^4 * Real.exp (-Real.log k))
      atTop (𝓝 0) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hlog
  have hdiag := (tendsto_blockWeight_atTop (show 1 / Real.exp 1 < (101 / 100) / Real.exp 1
    from div_lt_div_of_pos_right (by norm_num) (Real.exp_pos _))).comp tendsto_cutoff
  filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 100),
    tendsto_earlyCut.eventually (eventually_ge_atTop 7),
    hfour.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10^12)),
    hdiag.eventually (eventually_ge_atTop 1)] with k hk hl he hf hd
  refine ⟨hk, hl, he, ?_, hd⟩
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [Real.exp_neg, Real.exp_log hk₀, ← div_eq_mul_inv, div_le_iff₀ hk₀] at hf
  linarith

namespace WindowSize

theorem cutoff_bound (h : WindowSize k) : (cutoff k : ℝ) ≤ 101 / 100 * Real.log k := by
  unfold cutoff
  linarith [h.log_large, Nat.ceil_lt_add_one (Real.log_natCast_nonneg k)]

theorem early_bound (h : WindowSize k) : (earlyCut k : ℝ) ≤ 1 / 50 * Real.log k := by
  unfold earlyCut
  linarith [h.log_large, Nat.ceil_lt_add_one (div_nonneg (Real.log_natCast_nonneg k)
    (by norm_num : (0 : ℝ) ≤ 100))]

theorem small (h : WindowSize k) : 100 * cutoff k ≤ k := by
  have hl := le_self_pow₀ (show 1 ≤ Real.log k by linarith [h.log_large])
    (by decide : (4 : ℕ) ≠ 0)
  have hh : 100 * (cutoff k : ℝ) ≤ k := by
    linarith [h.log_four, h.cutoff_bound, h.log_large]
  exact_mod_cast hh

theorem twice_le (h : WindowSize k) : 2 * cutoff k ≤ k := by
  have := h.small
  omega

theorem cutoff_le (h : WindowSize k) : cutoff k ≤ k := by
  have := h.small
  omega

theorem early_le (h : WindowSize k) : earlyCut k ≤ k :=
  (earlyCut_le_cutoff _).trans h.cutoff_le

theorem early_pos (h : WindowSize k) : 0 < earlyCut k :=
  (by decide : 0 < 7).trans_le h.seven_le

theorem cutoff_pos (h : WindowSize k) : 0 < cutoff k :=
  h.early_pos.trans_le (earlyCut_le_cutoff _)

theorem cutoff_lt (h : WindowSize k) (hn : k ≤ n) : cutoff k < n := by
  have h₁ := h.twice_le
  have h₂ := h.cutoff_pos
  omega

theorem pos (h : WindowSize k) : 0 < (k : ℝ) :=
  Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le h.large)

theorem width_pos (h : WindowSize k) (L : ℝ) : 0 < width k L := by
  have hk := h.pos
  have hl : 0 < Real.log k := by linarith [h.log_large]
  unfold width
  positivity

theorem eligible_loss (h : WindowSize k) (L : ℝ) :
    8000 * (cutoff k : ℝ)^2 / k ≤ width k L / 1000000 := by
  have hk := h.pos
  have hl := h.log_large
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (cutoff k)) h.cutoff_bound 4
  have aux : 8000 * (cutoff k : ℝ)^2 / k ≤ Real.sqrt (Real.log k / k) := by
    apply Real.le_sqrt_of_sq_le
    field_simp
    linarith [h.log_four, mul_le_mul_of_nonneg_right hl hk.le]
  unfold width
  linarith [mul_nonneg hk.le (Real.sqrt_nonneg (Real.log k / L))]

theorem eligible_loss_small (h : WindowSize k) (L : ℝ) :
    8000 * (cutoff k : ℝ)^2 / k ≤ width k L / 1000 := by
  linarith [h.eligible_loss L, h.width_pos L]

end WindowSize

end RandomQSAT
end
