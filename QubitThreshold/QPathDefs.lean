/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiberDefs

/-! # Entropy required to amplify contraction ranks -/

@[expose] public section

namespace RandomQSAT

/-- Every sufficiently large subfamily loses entropy on a random set of
`k` coordinates. The size cutoff is measured relative to the full cube. -/
def WindowEntropy {q n : ℕ} (A : Finset (Word q (Fin n))) (k : ℕ) (L : ℝ) : Prop :=
  ∀ F ⊆ A, (q : ℝ)^n * Real.exp (-(5 * Real.log k) * n / k) ≤ (F.card : ℝ) →
    width k L ^ 2 * k / 10^8 ≤ avgV F k

end RandomQSAT
