/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingAsymptotic
public import QubitThreshold.QLimitFixed

/-!
# The leading threshold at fixed local dimension and clause rank
-/

@[expose] public section
open QubitThreshold Filter Topology Asymptotics
namespace RandomQSAT

/-- The upper endpoint has the same limit as the lower endpoint. -/
theorem tendsto_upper_endpoint {L : ℕ → ℝ} (h : Growth L) :
    Tendsto (fun k => 1 / Real.exp 1 + 8 * width k (L k)) atTop (𝓝 (1 / Real.exp 1)) := by
  simpa only [mul_zero, add_zero] using
    (h.tendsto_width.const_mul 8).const_add (1 / Real.exp 1)

variable {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hs : ∀ᶠ k : ℕ in atTop, Tendsto (fun n : ℕ =>
      qprob (fun w : Fin (count n k (scale q r k) (xi k - 2 * margin k (scale q r k))) →
        Edge n k => 0 < gDim q r (supports w))) atTop (𝓝 1))
    (hu : ∀ᶠ k : ℕ in atTop, Tendsto (fun n : ℕ =>
      qprob (fun w : Fin (count n k (scale q r k) (1 / Real.exp 1 + 8 * width k (scale q r k))) →
        Edge n k => pDim q r (supports w) = 0)) atTop (𝓝 1))

include hq hr hs hu

/-- The scale-normalized thresholds both converge to `1/e`. -/
theorem threshold_limits_fixed (s : Sampling) (d : RowModel) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaSat s d q r k / scale q r k)
      atTop (𝓝 (1 / Real.exp 1)) ∧
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaUnsat s d q r k / scale q r k)
      atTop (𝓝 (1 / Real.exp 1)) := by
  have h := growth_scale hq hr
  exact threshold_limits (q := fun _ => q) (r := fun _ => r)
    (Eventually.of_forall fun _ => hq) (Eventually.of_forall fun _ => hr)
    h.tendsto_lower (tendsto_upper_endpoint h) hs hu s d

/-- The leading coefficient for both thresholds, with general or product
rows and independent or uniformly distinct supports. -/
theorem threshold_equivalent_fixed (s : Sampling) (d : RowModel) :
    alphaSat s d q r ~[atTop] (fun k : ℕ => (q : ℝ)^k / (Real.exp 1 * r * (k : ℝ)^2)) ∧
    alphaUnsat s d q r ~[atTop] (fun k : ℕ => (q : ℝ)^k / (Real.exp 1 * r * (k : ℝ)^2)) := by
  have h := growth_scale hq hr
  exact threshold_equivalent (q := fun _ => q) (r := fun _ => r)
    (Eventually.of_forall fun _ => hq) (Eventually.of_forall fun _ => hr)
    h.tendsto_lower (tendsto_upper_endpoint h) hs hu s d

end RandomQSAT
