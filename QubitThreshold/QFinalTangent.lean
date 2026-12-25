/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFinalBounds

/-! # The first tangent in the final window

When the scale allows it we take the tangent at twice the logarithm of the
arity. Otherwise we take the largest admissible tangent. The extra factor in
the entropy bound then compensates for the smaller exponential.
-/

@[expose] public section

namespace RandomQSAT.FinalBounds

variable {k q : ℕ} {L c : ℝ}

private theorem factor_pos (k : ℕ) (hq : 2 ≤ q) : 0 < 1 + k * Real.log q := by
  have hl := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ q)
  positivity

variable (h : FinalBounds k L)

include h

private theorem scale_small (hq : 2 ≤ q) (hqL : (q : ℝ) < L)
    (hcap : L < (k : ℝ)^2 * (1 + k * Real.log q)) : L ≤ (k : ℝ)^6 := by
  by_contra! hL
  have hk : 1 ≤ (k : ℝ) := by linarith [h.arity]
  have ht : (k : ℝ)^2 ≤ Real.sqrt L :=
    (pow_le_pow_right₀ hk (by decide : 2 ≤ 3)).trans (large_root hL.le)
  exact hcap.not_ge ((mul_le_mul_of_nonneg_right ht (factor_pos k hq).le).trans
    (h.large_cap hq hqL hL.le))

private theorem factor_bound (hq : 2 ≤ q) (hqL : (q : ℝ) < L) (hL : L ≤ (k : ℝ)^6) :
    1 + k * Real.log q ≤ 7 * k * Real.log k := by
  have ht := mul_le_mul_of_nonneg_left (small_log hq hqL hL) h.arity_pos.le
  linarith only [ht, mul_le_mul_of_nonneg_left h.log_one h.arity_pos.le, h.arity]

private theorem factor_le_scale (hq : 2 ≤ q) (hqL : (q : ℝ) < L) (hL : L ≤ (k : ℝ)^6) :
    1 + k * Real.log q ≤ L := by
  have hk : 1 ≤ (k : ℝ) := by linarith [h.arity]
  have hsq := pow_le_one₀ h.width_pos.le h.width_le (n := 2)
  have ht := mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : (2 : ℕ) ≠ 0)) h.log_pos.le
  have hp := mul_pos h.arity_pos h.log_pos
  linarith only [h.factor_bound hq hqL hL, h.scale_width_sq, ht, hp,
    mul_le_mul_of_nonneg_right hsq h.scale_pos.le]

private theorem low_tangent (hq : 2 ≤ q) (hqL : (q : ℝ) < L) (hL : L ≤ (k : ℝ)^6)
    {t : ℝ} (ht : t ≤ 2 * Real.log k) :
    (k : ℝ)^2 ≤ L / (1 + k * Real.log q) * (1 + (width k L)^2 * k / 10^8 - t) := by
  have hk := h.arity_pos
  have hl := h.log_pos
  have h₁ : (width k L)^2 * k / (2 * 10^8) ≤ 1 + (width k L)^2 * k / 10^8 - t := by
    linarith only [h.width_sq, ht, hl]
  rw [div_mul_eq_mul_div, le_div_iff₀ (factor_pos k hq)]
  have hp : 0 < (k : ℝ)^3 * Real.log k := by positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ h.scale_pos.le,
    mul_le_mul_of_nonneg_left (h.factor_bound hq hqL hL) (sq_nonneg (k : ℝ)),
    mul_le_mul_of_nonneg_right h.scale_width_sq hk.le, hp]

/-- The initial entropy hypothesis supplies a rate of at least half the square
of the arity until the deficit reaches five times the logarithm of the arity. -/
theorem initial_rate (hq : 2 ≤ q) (hqL : (q : ℝ) < L) :
    FinalRate k q L c 0 (5 * Real.log k) ((k : ℝ)^2 / 2) := by
  left
  rcases le_or_gt ((k : ℝ)^2 * (1 + k * Real.log q)) L with hcap | hcap
  · refine ⟨Real.log ((k : ℝ)^2), Real.log_nonneg (one_le_pow₀ (by linarith [h.arity])), ?_, ?_⟩
    · rwa [Real.exp_log (pow_pos h.arity_pos _)]
    · right
      refine ⟨le_rfl, ?_⟩
      rw [Real.exp_log (pow_pos h.arity_pos _), Real.log_pow, Nat.cast_ofNat]
      have hfac : 1 ≤ 1 + (width k L)^2 * k / 10^8 - 2 * Real.log k := by
        linarith only [h.width_sq, h.log_pos]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hfac) (by norm_num)
  · have hL := h.scale_small hq hqL hcap
    have hf := factor_pos k hq
    have hd := div_pos h.scale_pos hf
    have h₁ := (one_le_div hf).mpr (h.factor_le_scale hq hqL hL)
    refine ⟨Real.log (L / (1 + k * Real.log q)), Real.log_nonneg h₁, ?_, ?_⟩
    · rw [Real.exp_log hd, div_mul_cancel₀ _ hf.ne']
    · right
      refine ⟨le_rfl, ?_⟩
      rw [Real.exp_log hd]
      have ht := Real.log_le_log hd ((div_lt_iff₀ hf).mpr hcap).le
      rw [Real.log_pow, Nat.cast_ofNat] at ht
      exact div_le_div_of_nonneg_right (h.low_tangent hq hqL hL ht) (by norm_num)

/-- One width of scaled time pays for the initial stage. -/
theorem initial_time :
    5 * Real.log k * k < (k : ℝ)^2 / 2 * width k L := by
  linarith only [mul_lt_mul_of_pos_right h.log_lt_width h.arity_pos,
    mul_pos h.log_pos h.arity_pos]

end RandomQSAT.FinalBounds
