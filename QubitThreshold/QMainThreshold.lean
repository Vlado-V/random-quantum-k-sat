/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMainWindow

/-!
# The leading threshold for random quantum satisfiability

The normalized satisfiable and unsatisfiable thresholds are squeezed
between two sequences converging to the reciprocal of Euler's number.
This does not require a sharp transition at any particular finite arity.
-/

@[expose] public section
open QubitThreshold Filter Topology Asymptotics
namespace RandomQSAT

/-- Both normalized thresholds converge to `1 / exp 1` for every fixed
local dimension and rank. This holds for either row model and either
support law. -/
theorem sharp_threshold {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (s : Sampling) (d : RowModel) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaSat s d q r k / scale q r k)
      atTop (𝓝 (1 / Real.exp 1)) ∧
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaUnsat s d q r k / scale q r k)
      atTop (𝓝 (1 / Real.exp 1)) := by
  have h := growth_scale hq hr
  refine threshold_limits_fixed hq hr ?_ ?_ s d
  · filter_upwards [h.eventually_sat_lower, eventually_scale_ge hq hr] with k hs hL
    exact hs q r hq hr rfl hL
  · filter_upwards [h.eventually_unsat] with k hu
    exact hu q r hq hr rfl

/-- Equivalently, the leading clause density at fixed dimension and rank
is `q^k / (e r k²)` for each threshold. -/
theorem threshold_asymptotic {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (s : Sampling) (d : RowModel) :
    alphaSat s d q r ~[atTop] (fun k : ℕ => (q : ℝ)^k / (Real.exp 1 * r * (k : ℝ)^2)) ∧
    alphaUnsat s d q r ~[atTop] (fun k : ℕ => (q : ℝ)^k / (Real.exp 1 * r * (k : ℝ)^2)) := by
  obtain ⟨hs, hu⟩ := sharp_threshold hq hr s d
  exact ⟨equivalent_of_scaled_limit (q := fun _ => q) (r := fun _ => r) hs,
    equivalent_of_scaled_limit (q := fun _ => q) (r := fun _ => r) hu⟩

/-- The leading constant persists for varying dimension and rank if
the inverse relative rank grows faster than `k² log k` and eventually
dominates `e q²`. -/
theorem sharp_threshold_varying {q r : ℕ → ℕ}
    (hq : ∀ᶠ k in atTop, 2 ≤ q k) (hr : ∀ᶠ k in atTop, 1 ≤ r k)
    (h : Growth (fun k => scale (q k) (r k) k))
    (hL : ∀ᶠ k in atTop, Real.exp 1 * (q k : ℝ)^2 ≤ scale (q k) (r k) k)
    (s : Sampling) (d : RowModel) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaSat s d (q k) (r k) k / scale (q k) (r k) k)
      atTop (𝓝 (1 / Real.exp 1)) ∧
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaUnsat s d (q k) (r k) k / scale (q k) (r k) k)
      atTop (𝓝 (1 / Real.exp 1)) := by
  refine threshold_limits hq hr h.tendsto_lower (tendsto_upper_endpoint h) ?_ ?_ s d
  · filter_upwards [h.eventually_sat_lower, hq, hr, hL] with k hs hqk hrk hLk
    exact hs (q k) (r k) hqk hrk rfl hLk
  · filter_upwards [h.eventually_unsat, hq, hr] with k hu hqk hrk
    exact hu (q k) (r k) hqk hrk rfl

/-- Asymptotic equivalence in clauses per site, with varying parameters. -/
theorem threshold_asymptotic_varying {q r : ℕ → ℕ}
    (hq : ∀ᶠ k in atTop, 2 ≤ q k) (hr : ∀ᶠ k in atTop, 1 ≤ r k)
    (h : Growth (fun k => scale (q k) (r k) k))
    (hL : ∀ᶠ k in atTop, Real.exp 1 * (q k : ℝ)^2 ≤ scale (q k) (r k) k)
    (s : Sampling) (d : RowModel) :
    (fun k => alphaSat s d (q k) (r k) k) ~[atTop]
      (fun k : ℕ => (q k : ℝ)^k / (Real.exp 1 * (r k : ℝ) * (k : ℝ)^2)) ∧
    (fun k => alphaUnsat s d (q k) (r k) k) ~[atTop]
      (fun k : ℕ => (q k : ℝ)^k / (Real.exp 1 * (r k : ℝ) * (k : ℝ)^2)) := by
  obtain ⟨hs, hu⟩ := sharp_threshold_varying hq hr h hL s d
  exact ⟨equivalent_of_scaled_limit hs, equivalent_of_scaled_limit hu⟩

end RandomQSAT
