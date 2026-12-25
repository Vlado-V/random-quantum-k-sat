/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleAt
public import QubitThreshold.QSingleLimitsSub

/-! # A single abstract word reaches a subcritical target -/

@[expose] public section
open QubitThreshold Finset Filter Topology
namespace RandomQSAT

/-- Below the transition, a fixed number of certificate levels suffices
for every target v with an arrival parameter strictly above v exp(−v). -/
theorem Growth.eventually_subSingle {L : ℕ → ℝ} (hL : Growth L) {a v : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1) (ha : v * Real.exp (-v) < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      mass (bits (maskRate k (univ : Finset (Fin n))) (a * n / (k : ℝ)^2))
        (fun S => certFail (absRules S) (rounds k (L k)) ⌊v * n / k⌋₊) ≤
        Real.exp (-(c * n / k)) := by
  obtain ⟨ρ, hd, hd', hs⟩ := hL.subMean_lower hv hv' ha
  have ha' : 0 ≤ a := (by positivity : 0 ≤ v * Real.exp (-v)).trans ha.le
  refine ⟨ρ ^ 2 / 500, by positivity, ?_⟩
  filter_upwards [hs, eventually_gt_atTop 0] with k hk hk'
  filter_upwards [hk.2, eventually_shortfall_rounds_gen hk' hd ⌈v / ρ⌉₊] with n hn herr
  exact (Single.subcritical hv hv' ha' hd (by linarith) hk.1 hn).trans herr

end RandomQSAT
