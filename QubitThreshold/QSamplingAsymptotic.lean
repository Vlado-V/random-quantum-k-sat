/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingDensity
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Threshold asymptotics from a shrinking window

Only the lower bound for general rows and the upper bound for product rows
are required. The two endpoints control both thresholds for both row models
and both laws of the supports, including when dimension and rank vary.
-/

@[expose] public section
open QubitThreshold Filter Topology Asymptotics
namespace RandomQSAT

variable {q r : ℕ → ℕ}

/-- Translate a normalized limit into an asymptotic equivalent for the density. -/
theorem equivalent_of_scaled_limit {f : ℕ → ℝ}
    (hf : Tendsto (fun k : ℕ => (k : ℝ)^2 * f k / scale (q k) (r k) k)
      atTop (𝓝 (1 / Real.exp 1))) :
    f ~[atTop] (fun k : ℕ => (q k : ℝ)^k / (Real.exp 1 * (r k : ℝ) * (k : ℝ)^2)) := by
  have hm := hf.mul_const (Real.exp 1)
  rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hm
  apply isEquivalent_of_tendsto_one
  refine hm.congr fun k => ?_
  rw [Pi.div_apply, scale, div_div_eq_mul_div, div_div_eq_mul_div, div_mul_eq_mul_div]
  ring

section Endpoints

variable {lo hi : ℕ → ℝ}
    (hq : ∀ᶠ k : ℕ in atTop, 2 ≤ q k) (hr : ∀ᶠ k : ℕ in atTop, 1 ≤ r k)
    (hlo : Tendsto lo atTop (𝓝 (1 / Real.exp 1)))
    (hhi : Tendsto hi atTop (𝓝 (1 / Real.exp 1)))
    (hs : ∀ᶠ k : ℕ in atTop, Tendsto (fun n : ℕ =>
      qprob (fun w : Fin (count n k (scale (q k) (r k) k) (lo k)) → Edge n k =>
        0 < gDim (q k) (r k) (supports w))) atTop (𝓝 1))
    (hu : ∀ᶠ k : ℕ in atTop, Tendsto (fun n : ℕ =>
      qprob (fun w : Fin (count n k (scale (q k) (r k) k) (hi k)) → Edge n k =>
        pDim (q k) (r k) (supports w) = 0)) atTop (𝓝 1))

include hq hr hlo hhi hs hu

/-- Both defining sets of densities are nonempty for every sufficiently large
arity. This also verifies the bounds needed for their real suprema and infima. -/
theorem eventually_threshold_membership (s : Sampling) (d : RowModel) :
    ∀ᶠ k : ℕ in atTop,
      lo k * scale (q k) (r k) k / (k : ℝ)^2 ∈ satRegion s d (q k) (r k) k ∧
      hi k * scale (q k) (r k) k / (k : ℝ)^2 ∈ unsatRegion s d (q k) (r k) k := by
  have hp : 0 < 1 / Real.exp 1 := by positivity
  filter_upwards [hq, hr, hlo.eventually_const_lt hp, hhi.eventually_const_lt hp,
    hs, hu, eventually_ge_atTop 3] with k hqk hrk hl hh hsk huk hk
  have hL : 0 ≤ scale (q k) (r k) k := by unfold scale; positivity
  exact ⟨satRegion_of_general hk s d hL hl.le hsk, unsatRegion_of_product hk s d hL hh.le huk⟩

/-- The two normalized thresholds converge to the same constant. -/
theorem threshold_limits (s : Sampling) (d : RowModel) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaSat s d (q k) (r k) k / scale (q k) (r k) k)
      atTop (𝓝 (1 / Real.exp 1)) ∧
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaUnsat s d (q k) (r k) k / scale (q k) (r k) k)
      atTop (𝓝 (1 / Real.exp 1)) := by
  have hm := eventually_threshold_membership hq hr hlo hhi hs hu s d
  have hb := (hm.and ((hq.and hr).and (eventually_ge_atTop 3))).mono fun k hk =>
    scaled_threshold_bounds hk.2.2
      (show 0 < scale (q k) (r k) k from by
        have hqk := hk.2.1.1
        have hrk := hk.2.1.2
        unfold scale
        positivity)
      hk.1.1 hk.1.2
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1.trans h.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hb.mono fun _ h => h.1.trans h.2.1) (hb.mono fun _ h => h.2.2)⟩

/-- The leading density is the same for satisfiability and unsatisfiability. -/
theorem threshold_equivalent (s : Sampling) (d : RowModel) :
    (fun k => alphaSat s d (q k) (r k) k) ~[atTop]
      (fun k : ℕ => (q k : ℝ)^k / (Real.exp 1 * (r k : ℝ) * (k : ℝ)^2)) ∧
    (fun k => alphaUnsat s d (q k) (r k) k) ~[atTop]
      (fun k : ℕ => (q k : ℝ)^k / (Real.exp 1 * (r k : ℝ) * (k : ℝ)^2)) := by
  obtain ⟨h₁, h₂⟩ := threshold_limits hq hr hlo hhi hs hu s d
  exact ⟨equivalent_of_scaled_limit h₁, equivalent_of_scaled_limit h₂⟩

end Endpoints
end RandomQSAT
