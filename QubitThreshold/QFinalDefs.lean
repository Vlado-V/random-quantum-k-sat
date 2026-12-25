/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel

/-! # Rates for the final dimension estimate -/

@[expose] public section

namespace RandomQSAT

/-- An admissible lower bound on the scale times the expected fractional rank
while the dimension deficit is between `u` and `v`. The three estimates use
the deficit itself, the initial entropy condition, or the large-rank estimate. -/
def FinalRate (k q : ℕ) (L c u v R : ℝ) : Prop :=
  (∃ t : ℝ, 0 ≤ t ∧ Real.exp t * (1 + k * Real.log q) ≤ L ∧
    ((t ≤ u ∧ R ≤ Real.exp t / 2) ∨
      (v ≤ 5 * Real.log k ∧
        R ≤ Real.exp t * (1 + (width k L)^2 * k / 10^8 - t) / 2))) ∨
  (L ≤ (k:ℝ)^6 ∧ 5 * Real.log k ≤ u ∧ R ≤ c * min L ((k:ℝ)^3) / 2)

end RandomQSAT
