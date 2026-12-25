/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Targets and means in the single-word comparison process -/

@[expose] public section
noncomputable section

open Finset

namespace RandomQSAT

/-- Scaled number of sites to be processed before a round. -/
def waveDepth (k : ℕ) (L : ℝ) (j : ℕ) : ℝ := min (j * width k L) (reach k)

/-- Number of sites to be processed before a round. -/
def waveTarget (n k : ℕ) (L : ℝ) (j : ℕ) : ℕ := ⌊waveDepth k L j * n / k⌋₊

/-- Total intensity of the masks contributing a mark by the end of round `j`. -/
def waveMean (n k : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  (1 / Real.exp 1 + 2 * width k L) * n / (k : ℝ)^2 *
    ∑ s ∈ range (earlyCut k), ((k.choose (s+1) : ℝ) / n.choose (s+1)) *
      ((waveTarget n k L j).choose s : ℝ)

theorem reach_nonneg (k : ℕ) : 0 ≤ reach k := by
  exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg k)

theorem waveDepth_nonneg (k : ℕ) {L : ℝ} (hd : 0 < width k L) (j : ℕ) :
    0 ≤ waveDepth k L j := le_min (by positivity) (reach_nonneg k)

theorem waveDepth_mono (k : ℕ) {L : ℝ} (hd : 0 < width k L) :
    Monotone (waveDepth k L) := by
  intro i j hij
  exact min_le_min (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd.le) le_rfl

theorem waveTarget_mono (n k : ℕ) {L : ℝ} (hd : 0 < width k L) :
    Monotone (waveTarget n k L) := by
  intro i j hij
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (waveDepth_mono k hd hij) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

@[simp] theorem waveTarget_zero (n k : ℕ) (L : ℝ) : waveTarget n k L 0 = 0 := by
  simp [waveTarget, waveDepth, min_eq_left (reach_nonneg k)]

theorem waveTarget_rounds (n k : ℕ) {L : ℝ} (hd : 0 < width k L) :
    waveTarget n k L (rounds k L) = goalSize n k := by
  have hr : reach k ≤ (rounds k L : ℝ) * width k L := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  rw [waveTarget, waveDepth, min_eq_right hr, goalSize]

theorem waveTarget_succ_le (n k : ℕ) {L : ℝ} (hd : 0 < width k L) (j : ℕ) :
    (waveTarget n k L (j+1) : ℝ) ≤ (waveDepth k L j + width k L) * n / k := by
  have hn := waveDepth_nonneg k hd (j+1)
  have h : waveDepth k L (j+1) ≤ waveDepth k L j + width k L := by
    rw [waveDepth, waveDepth, Nat.cast_succ, add_mul, one_mul, ← min_add_add_right]
    exact min_le_min le_rfl (le_add_of_nonneg_right hd.le)
  exact (Nat.floor_le (by positivity : 0 ≤ waveDepth k L (j+1) * n / k)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end RandomQSAT
