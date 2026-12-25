/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleLimitsCount
public import QubitThreshold.QEarlySeries

/-!
# Expected marks from the intensity of eligible masks

For the bounded-depth estimate, `b` denotes a lower bound on the comparison
coefficient after reserving two increments of slack. In the transition window
we take `b = 1/e`. At a subcritical target `v` we take `b = v exp (−v)`.
-/

@[expose] public section
noncomputable section
open Finset
namespace RandomQSAT.WindowSize

variable {n k : ℕ} {u a b v w N B L ρ : ℝ}

private theorem linear_arrival {t d : ℝ} (ht : 0 ≤ t) (hd : t ≤ d) (hB : t ≤ B) :
    (1 - d) * t ≤ 1 - Real.exp (-B) := by
  have h₁ : 0 < t + 1 := by linarith
  have h₂ := (Real.add_one_le_exp t).trans (Real.exp_le_exp.mpr hB)
  have hd' : (1 - d) * (t + 1) ≤ 1 := by nlinarith [mul_nonneg ht (ht.trans hd)]
  calc
    _ ≤ t / (t + 1) := by
      rw [le_div_iff₀ h₁]
      linarith only [mul_le_mul_of_nonneg_right hd' ht]
    _ = 1 - 1 / (t + 1) := by field_simp; ring
    _ ≤ _ := by
      rw [Real.exp_neg, ← one_div (Real.exp B)]
      exact sub_le_sub_left (one_div_le_one_div_of_le h₁ h₂) _

private theorem arrival (h : WindowSize k) (hd : width k L ≤ ρ) (hρ : ρ ≤ 1/2)
    (hN : (1 - 8000 * (cutoff k : ℝ)^2 / k) * n ≤ N)
    (hv : 0 ≤ v) (hv' : v ≤ 4 * cutoff k) (hw : w ≤ (1 - ρ / 100) * v)
    (hB : v ≤ k * B) :
    w * n / k ≤ N * (1 - Real.exp (-B)) := by
  have hk := h.pos
  have hpos := (h.width_pos L).trans_le hd
  have ht : 0 ≤ v / k := by positivity
  have hd' : 0 ≤ 1 - ρ / 1000 := by linarith
  have hl := (h.eligible_loss_small L).trans (div_le_div_of_nonneg_right hd (by norm_num))
  have h₁ : v / k ≤ ρ / 1000 := by
    have hcut : 1 ≤ (cutoff k : ℝ) := by exact_mod_cast h.cutoff_pos
    refine le_trans (div_le_div_of_nonneg_right ?_ hk.le) hl
    nlinarith
  have he := linear_arrival ht h₁ ((div_le_iff₀ hk).mpr (by linarith : v ≤ B * k))
  have hn : (1 - ρ / 1000) * n ≤ N :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hl 1) (Nat.cast_nonneg n)).trans hN
  have hweak : 1 - ρ / 100 ≤ (1 - ρ / 1000) * (1 - ρ / 1000) := by nlinarith
  calc
    _ ≤ ((1 - ρ / 1000) * (1 - ρ / 1000) * v) * n / k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hw.trans (mul_le_mul_of_nonneg_right hweak hv)) (Nat.cast_nonneg _)) hk.le
    _ = ((1 - ρ / 1000) * n) * ((1 - ρ / 1000) * (v / k)) := by ring
    _ ≤ _ := mul_le_mul hn he (by positivity) ((by positivity : 0 ≤ (1 - ρ / 1000) * n).trans hn)

private theorem retain_slack (hb : 0 ≤ b) (hb' : b ≤ 1) (hp : 0 < ρ) (hρ : ρ ≤ 1/2) :
    b + 7 * ρ / 4 ≤ (b + 2 * ρ) * ((1 - ρ / 100) * (1 - ρ / 100)) := by
  have h₁ : 1 - ρ / 50 ≤ (1 - ρ / 100) * (1 - ρ / 100) := by nlinarith
  have h₂ : b + 2 * ρ ≤ 2 := by linarith
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ b + 2 * ρ),
    mul_le_mul_of_nonneg_right h₂ hp.le, hp]

/-- Expected marks at bounded depth, with a gap of half an increment
beyond the next target. -/
theorem singleMeanAt_small (h : WindowSize k) (hn : k ≤ n) (hd : width k L ≤ ρ)
    (hρ : ρ ≤ 1/2) (hu : 0 ≤ u) (hu' : u ≤ 3) (hsize : u = 0 ∨ (k : ℝ)^2 ≤ u * n)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hbase : u ≤ b * Real.exp u) (ha : b + 2 * ρ ≤ a)
    (hseries : Real.exp u - width k L / 100 ≤ ∑ s ∈ range (earlyCut k), u^s / (s.factorial : ℝ))
    (hN : (1 - 8000 * (cutoff k : ℝ)^2 / k) * n ≤ N) :
    (u + 3 * ρ / 2) * n / k ≤ N * (1 - Real.exp (-singleMeanAt n k a u)) := by
  have hp := (h.width_pos L).trans_le hd
  have hv : u + 7 * ρ / 4 ≤ 4 * cutoff k := by
    linarith [show 1 ≤ (cutoff k : ℝ) by exact_mod_cast h.cutoff_pos]
  have hw : u + 3 * ρ / 2 ≤ (1 - ρ / 100) * (u + 7 * ρ / 4) := by
    linarith only [mul_le_mul_of_nonneg_right hu' hp.le,
      mul_le_mul_of_nonneg_right hρ hp.le, hp]
  refine h.arrival hd hρ hN (by positivity) hv hw ?_
  have ha' : 0 ≤ a := le_trans (by positivity : 0 ≤ b + 2 * ρ) ha
  have he := Real.one_le_exp hu
  have h₁ : 0 ≤ 1 - ρ / 100 := by linarith
  have h₂ : 1 - ρ / 100 ≤ 1 - width k L / 1000 := by linarith
  have h₃ : (1 - ρ / 100) * Real.exp u ≤ ∑ s ∈ range (earlyCut k), u^s / (s.factorial : ℝ) :=
    le_trans (by linarith only [hd, mul_le_mul_of_nonneg_left he hp.le]) hseries
  calc
    _ ≤ (b + 7 * ρ / 4) * Real.exp u := by
      linarith only [hbase, mul_le_mul_of_nonneg_left he hp.le]
    _ ≤ (b + 2 * ρ) * ((1 - ρ / 100) * (1 - ρ / 100)) * Real.exp u :=
      mul_le_mul_of_nonneg_right (retain_slack hb hb' hp hρ) (Real.exp_pos _).le
    _ = (b + 2 * ρ) * ((1 - ρ / 100) * ((1 - ρ / 100) * Real.exp u)) := by ring
    _ ≤ _ := (mul_le_mul ha (mul_le_mul h₂ h₃ (by positivity) (h₁.trans h₂))
      (by positivity) ha').trans (h.singleMeanAt_lower hn L hu hsize ha')

/-- The first seven mask sizes already give a factor of two at larger depths. -/
theorem singleMeanAt_large (h : WindowSize k) (hn : k ≤ n) (hd : width k L ≤ 1/2)
    (hu : 3 ≤ u) (hu' : u ≤ reach k) (hsize : u = 0 ∨ (k : ℝ)^2 ≤ u * n)
    (ha : 1 / Real.exp 1 ≤ a)
    (hN : (1 - 8000 * (cutoff k : ℝ)^2 / k) * n ≤ N) :
    2 * u * n / k ≤ N * (1 - Real.exp (-singleMeanAt n k a u)) := by
  have h₀ : 0 ≤ u := by linarith
  have hv : 2.1 * u ≤ 4 * cutoff k := by
    rw [reach] at hu'
    have he : Real.log k ≤ cutoff k := Nat.le_ceil _
    linarith
  have hw : 2 * u ≤ (1 - width k L / 100) * (2.1 * u) := by
    linarith only [mul_le_mul_of_nonneg_right hd h₀, h₀]
  refine h.arrival (le_refl (width k L)) hd hN (by positivity) hv hw ?_
  have ha' : 0 ≤ a := le_trans (by positivity : 0 ≤ 1 / Real.exp 1) ha
  have hsum : 2.2 * Real.exp 1 * u ≤ ∑ s ∈ range (earlyCut k), u^s / (s.factorial : ℝ) :=
    (exp_poly_six hu).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono h.seven_le) (fun _ _ _ => by positivity))
  have hfac : (0.99 : ℝ) ≤ 1 - width k L / 1000 := by linarith
  calc
    _ ≤ 2.2 * 0.99 * u := by linarith
    _ = 1 / Real.exp 1 * (0.99 * (2.2 * Real.exp 1 * u)) := by
      field_simp
    _ ≤ _ := (mul_le_mul ha (mul_le_mul hfac hsum (by positivity) (by linarith))
      (by positivity) ha').trans (h.singleMeanAt_lower hn L h₀ hsize ha')

end RandomQSAT.WindowSize
