/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleLimits
public import QubitThreshold.QSingleLimitsSubDefs

/-! # Fixed subcritical targets in the single-word comparison process -/

@[expose] public section
open Finset Filter Topology
namespace RandomQSAT

private theorem sub_tangent {u v : ℝ} (hu : u ≤ v) (hv : 0 < v) (hv₁ : v ≤ 1) :
    u ≤ v * Real.exp (-v) * Real.exp u := by
  rw [mul_assoc, ← Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v + u)) hv.le
  linarith only [h, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv₁)]

/-- A strict improvement over the subcritical coefficient allows a fixed
positive increment, hence a bounded number of rounds independent of arity. -/
theorem Growth.subMean_lower {L : ℕ → ℝ} (h : Growth L) {v a : ℝ}
    (hv : 0 < v) (hv₁ : v ≤ 1) (ha : v * Real.exp (-v) < a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/2 ∧
      ∀ᶠ k : ℕ in atTop, ⌈v / ρ⌉₊ ≤ rounds k (L k) ∧
        ∀ᶠ n : ℕ in atTop, ∀ j < ⌈v / ρ⌉₊,
          (subDepth v ρ j + 3 * ρ / 2) * n / k ≤
            n * (1 - Real.exp (-subMean n k a v ρ j)) := by
  let ρ : ℝ := min (1/2) ((a - v * Real.exp (-v)) / 2)
  have hp : 0 < ρ := lt_min (by norm_num) (half_pos (sub_pos.mpr ha))
  have hm : ρ ≤ 1/2 := min_le_left _ _
  have ha' : v * Real.exp (-v) + 2 * ρ ≤ a := by
    linarith only [show ρ ≤ (a - v * Real.exp (-v)) / 2 from min_le_right _ _]
  refine ⟨ρ, hp, hm, ?_⟩
  filter_upwards [eventually_windowSize, h.earlyCut_exp, h.tendsto_width.eventually_le_const hp]
    with k hk hsum hw
  have hr : v ≤ reach k := by rw [reach]; linarith only [hk.log_large, hv₁]
  constructor
  · exact Nat.ceil_mono (div_le_div₀ (hv.le.trans hr) hr (hk.width_pos _) hw)
  filter_upwards [eventually_ge_atTop k, eventually_size_min k hp hv] with n hn hs
  intro j _
  have hu := subDepth_nonneg hv hp j
  have huv : subDepth v ρ j ≤ v := min_le_right _ _
  have hu' : subDepth v ρ j ≤ 3 := by linarith only [huv, hv₁]
  have hbase := sub_tangent huv hv hv₁
  have hb : v * Real.exp (-v) ≤ 1 :=
    (mul_le_of_le_one_right hv.le (Real.exp_le_one_iff.mpr (by linarith))).trans hv₁
  have hN : (1 - 8000 * (cutoff k : ℝ)^2 / k) * n ≤ (n : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (sub_le_self _ (by positivity))
  exact hk.singleMeanAt_small hn hw hm hu hu' (hs j) (by positivity) hb hbase ha'
    (hsum _ hu hu') hN

end RandomQSAT
