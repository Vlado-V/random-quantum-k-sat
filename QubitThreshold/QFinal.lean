/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFinalSteps
public import QubitThreshold.QLimitGrowth

/-! # The last two widths of the upper window -/

@[expose] public section

open Filter Topology

namespace RandomQSAT

/-- An initial entropy bound and the admissible single-interval estimates
suffice for the terminal deficit. The growth hypothesis is uniform in every
alphabet smaller than the scale, and the variance constant may be arbitrary. -/
theorem Growth.final_progress {L : ℕ → ℝ} (h : Growth L) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ q : ℕ, 2 ≤ q → (q:ℝ) < L k →
      ∀ P : ℝ → ℝ → Prop,
      P (1 / Real.exp 1 + 6 * width k (L k)) 0 →
      (∀ x y u v : ℝ, 1 / Real.exp 1 + 6 * width k (L k) ≤ x →
        x ≤ y → v ≤ u → P x u → P y v) →
      (∀ x y u v R : ℝ, 0 ≤ u → u < v → 1 / Real.exp 1 + 6 * width k (L k) ≤ x →
        x < y → 0 < R → (v-u)*k < R*(y-x) →
        FinalRate k q (L k) c u v R → P x u → P y v) →
      P (1 / Real.exp 1 + 8 * width k (L k)) (k * Real.log q) := by
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 1),
    h.tendsto.eventually (eventually_gt_atTop 0), h.tendsto_width.eventually_lt_const
    (lt_min zero_lt_one hc)] with k hk hl hL hd
  intro q hq hqL P init hmono hstep
  have hbounds : FinalBounds k (L k) :=
    ⟨by exact_mod_cast hk, hl, hL, hd.le.trans (min_le_left _ _)⟩
  have flow : FinalFlow k q (L k) c (1 / Real.exp 1 + 6 * width k (L k)) P :=
    ⟨hmono, hstep⟩
  rw [show 1 / Real.exp 1 + 8 * width k (L k) =
    1 / Real.exp 1 + 6 * width k (L k) + 2 * width k (L k) by ring]
  exact flow.reach_end hbounds hq hqL (hd.le.trans (min_le_right _ _)) init

end RandomQSAT
