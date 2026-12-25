/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFinalDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Numerical estimates in the final window

The two summands of the width control the same logarithmic cost at different
scales. For a very large alphabet we compare its logarithm to the square root
of the scale, uniformly over every scale above the sixth power of the arity.
-/

@[expose] public section

namespace RandomQSAT

/-- The fixed-arity bounds needed after the initial entropy estimate. -/
structure FinalBounds (k : ℕ) (L : ℝ) : Prop where
  arity : 2 ≤ (k : ℝ)
  log_one : 1 ≤ Real.log k
  scale_pos : 0 < L
  width_le : width k L ≤ 1

namespace FinalBounds

variable {k q : ℕ} {L c : ℝ} (h : FinalBounds k L)

include h

theorem arity_pos : 0 < (k : ℝ) := by linarith [h.arity]

theorem log_pos : 0 < Real.log k := by linarith [h.log_one]

theorem width_pos : 0 < width k L := by
  have hk := h.arity_pos
  have hl := h.log_pos
  unfold width
  positivity

theorem width_sq : 10^12 * Real.log k ≤ (width k L)^2 * k := by
  have hk := h.arity_pos
  have hlog := h.log_pos
  have hl : 10^6 * Real.sqrt (Real.log k / k) ≤ width k L := by
    unfold width
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  calc
    _ = (10^6 * Real.sqrt (Real.log k / k))^2 * k := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) hk.le

theorem scale_width_sq :
    10^12 * (k : ℝ)^2 * Real.log k ≤ (width k L)^2 * L := by
  have hL := h.scale_pos
  have hlog := h.log_pos
  have hl : 10^6 * (k * Real.sqrt (Real.log k / L)) ≤ width k L := by
    unfold width
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  calc
    _ = (10^6 * (k * Real.sqrt (Real.log k / L)))^2 * L := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) hL.le

theorem log_lt_width : 32 * Real.log k < width k L * k := by
  have hsq := mul_le_of_le_one_left h.width_pos.le h.width_le
  exact lt_of_lt_of_le (by linarith [h.width_sq, h.log_pos] :
      32 * Real.log k < width k L * width k L * k)
    (mul_le_mul_of_nonneg_right hsq h.arity_pos.le)

omit h in
theorem small_log (hq : 2 ≤ q) (hqL : (q : ℝ) < L) (hL : L ≤ (k : ℝ)^6) :
    Real.log q ≤ 6 * Real.log k := by
  have hl := Real.log_le_log (by positivity : 0 < (q : ℝ)) (hqL.le.trans hL)
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  exact hl

theorem small_time (hq : 2 ≤ q) (hqL : (q : ℝ) < L) (hL : L ≤ (k : ℝ)^6)
    (hc : width k L ≤ c) :
    (k : ℝ)^2 * Real.log q < c * min L ((k : ℝ)^3) / 2 * width k L := by
  have hk := h.arity_pos
  have hlog := h.log_pos
  have hm : 0 < min L ((k : ℝ)^3) := lt_min h.scale_pos (by positivity)
  have hmin : 10^12 * (k : ℝ)^2 * Real.log k ≤ (width k L)^2 * min L ((k : ℝ)^3) := by
    rcases le_total L ((k : ℝ)^3) with h1 | h1
    · rw [min_eq_left h1]
      exact h.scale_width_sq
    · rw [min_eq_right h1]
      linarith only [mul_le_mul_of_nonneg_right h.width_sq (sq_nonneg (k : ℝ))]
  have he := mul_le_mul_of_nonneg_right hc (mul_nonneg h.width_pos.le hm.le)
  have hp : 0 < (k : ℝ)^2 * Real.log k := by positivity
  linarith only [mul_le_mul_of_nonneg_left (small_log hq hqL hL) (sq_nonneg (k : ℝ)),
    hmin, hp, he]

omit h in
theorem large_root (hL : (k : ℝ)^6 ≤ L) : (k : ℝ)^3 ≤ Real.sqrt L := by
  apply Real.le_sqrt_of_sq_le
  rwa [← pow_mul]

theorem large_log (hq : 2 ≤ q) (hqL : (q : ℝ) < L) (hL : (k : ℝ)^6 ≤ L) :
    (k : ℝ)^3 * Real.log q ≤ 6 * Real.sqrt L * Real.log k := by
  have hk := h.arity_pos
  have hroot := large_root hL
  have hL₀ : 0 < Real.sqrt L := Real.sqrt_pos.mpr h.scale_pos
  have hq' := Real.log_le_log (by positivity : 0 < (q : ℝ)) hqL.le
  have he : Real.log L = 2 * Real.log (Real.sqrt L) := by
    simpa only [Nat.cast_ofNat, Real.sq_sqrt h.scale_pos.le] using
      Real.log_pow (Real.sqrt L) 2
  rw [he] at hq'
  have hd := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt L / (k : ℝ)^3)
  rw [Real.log_div hL₀.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at hd
  have hd' := (le_div_iff₀ (by positivity : 0 < (k : ℝ)^3)).mp
    ((le_sub_iff_add_le).mp hd)
  have hh := mul_le_mul_of_nonneg_left h.log_one (sub_nonneg.mpr hroot)
  linarith only [mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ (k : ℝ)^3),
    hd', hh, hroot]

theorem large_time (hq : 2 ≤ q) (hqL : (q : ℝ) < L) (hL : (k : ℝ)^6 ≤ L) :
    (k : ℝ)^2 * Real.log q < Real.sqrt L / 2 * (width k L / 2) := by
  apply lt_of_mul_lt_mul_left _ h.arity_pos.le
  have h₀ := mul_lt_mul_of_pos_right h.log_lt_width (Real.sqrt_pos.mpr h.scale_pos)
  have h₁ := mul_pos h.log_pos (Real.sqrt_pos.mpr h.scale_pos)
  linarith only [h.large_log hq hqL hL, h₀, h₁]

theorem large_cap (hq : 2 ≤ q) (hqL : (q : ℝ) < L) (hL : (k : ℝ)^6 ≤ L) :
    Real.sqrt L * (1 + k * Real.log q) ≤ L := by
  have hk : 1 ≤ (k : ℝ) := by linarith [h.arity]
  have hr : 2 ≤ Real.sqrt L :=
    h.arity.trans ((le_self_pow₀ hk (by decide : (3 : ℕ) ≠ 0)).trans (large_root hL))
  have hq' : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have h₁ := mul_le_mul_of_nonneg_left h.width_le (Real.sqrt_nonneg L)
  have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : (2 : ℕ) ≠ 0)) hq'
  have h₃ : 1 + k * Real.log q ≤ Real.sqrt L := by
    linarith only [hr, h₁, h₂, h.large_time hq hqL hL]
  exact (mul_le_mul_of_nonneg_left h₃ (Real.sqrt_nonneg L)).trans_eq
    ((sq (Real.sqrt L)).symm.trans (Real.sq_sqrt h.scale_pos.le))

end FinalBounds
end RandomQSAT
