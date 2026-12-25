/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMarkFixed
public import QubitThreshold.QTail

/-! # Exceptional sites for random support histories -/

@[expose] public section
open QubitThreshold Filter Topology
namespace RandomQSAT

/-- For all sufficiently large arities, any scaled density up to one
admits a separated exceptional set with high probability. -/
theorem tendsto_marked {L : ℕ → ℝ} (hL : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ Set.Icc (0:ℝ) 1, Tendsto
      (fun n : ℕ => qprob (fun w : Fin (count n k (L k) x) → Edge n k =>
        ∃ H : Finset (Fin n), Marked (supports w) k (L k) x H)) atTop (𝓝 1) := by
  filter_upwards [eventually_ge_atTop 16, hL.eventually_sq, hL.eventually_high]
    with k hk hs ht
  exact fun x hx => tendsto_marked_of_high hk hs hx (ht x hx)

end RandomQSAT
