/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleLimitsDefs

/-! # A fixed number of rounds below the entropy transition -/

@[expose] public section
noncomputable section
open Finset
namespace RandomQSAT

def subDepth (v ρ : ℝ) (j : ℕ) : ℝ := min (j * ρ) v

def subTarget (n k : ℕ) (v ρ : ℝ) (j : ℕ) : ℕ := ⌊subDepth v ρ j * n / k⌋₊

def subMean (n k : ℕ) (a v ρ : ℝ) (j : ℕ) : ℝ :=
  a * n / (k : ℝ)^2 * ∑ s ∈ range (earlyCut k),
    ((k.choose (s+1) : ℝ) / n.choose (s+1)) * ((subTarget n k v ρ j).choose s : ℝ)

variable {v ρ : ℝ}

theorem subDepth_nonneg (hv : 0 < v) (hd : 0 < ρ) (j : ℕ) :
    0 ≤ subDepth v ρ j := le_min (by positivity) hv.le

theorem subDepth_mono (v : ℝ) (hd : 0 < ρ) :
    Monotone (subDepth v ρ) := by
  intro i j hij
  exact min_le_min (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd.le) le_rfl

theorem subTarget_mono (n k : ℕ) (v : ℝ) (hd : 0 < ρ) :
    Monotone (subTarget n k v ρ) := by
  intro i j hij
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (subDepth_mono v hd hij) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

@[simp] theorem subTarget_zero (n k : ℕ) (hv : 0 < v) (ρ : ℝ) : subTarget n k v ρ 0 = 0 := by
  simp [subTarget, subDepth, min_eq_left hv.le]

theorem subTarget_rounds (n k : ℕ) (v : ℝ) (hd : 0 < ρ) :
    subTarget n k v ρ ⌈v / ρ⌉₊ = ⌊v * n / k⌋₊ := by
  have hr : v ≤ (⌈v / ρ⌉₊ : ℝ) * ρ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  rw [subTarget, subDepth, min_eq_right hr]

theorem subTarget_succ_le (n k : ℕ) (hv : 0 < v) (hd : 0 < ρ) (j : ℕ) :
    (subTarget n k v ρ (j+1) : ℝ) ≤ (subDepth v ρ j + ρ) * n / k := by
  have hn := subDepth_nonneg hv hd (j+1)
  have h : subDepth v ρ (j+1) ≤ subDepth v ρ j + ρ := by
    rw [subDepth, subDepth, Nat.cast_succ, add_mul, one_mul, ← min_add_add_right]
    exact min_le_min le_rfl (le_add_of_nonneg_right hd.le)
  exact (Nat.floor_le (by positivity : 0 ≤ subDepth v ρ (j+1) * n / k)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end RandomQSAT
