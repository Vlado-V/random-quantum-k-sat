/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs

/-! # The early failure comparison for separated test words -/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
namespace RandomQSAT

/-- The joint failure probability for any sublist of the fixed test words
is controlled by the independent abstract failure probabilities. Eligibility
is still computed from the entire list. -/
def Interpolation (n k : ℕ) (L : ℝ) : Prop :=
  ∀ {q r p : ℕ} [NeZero q] (x : Fin p → Word q (Fin n)) (I : Finset (Fin p)),
    2 ≤ q → 1 ≤ r → L = scale q r k → p ≤ refreshCount k L → SeparatedWords k x →
    let M := count n k L (1 / Real.exp 1 + 4 * width k L)
    let τ := (1 / Real.exp 1 + 3 * width k L) * L * n / (k : ℝ)^2
    let T := (1 / Real.exp 1 + 2 * width k L) * n / (k : ℝ)^2
    (1 - τ / M) * qprob (fun w : Fin M → Clause n k q r =>
      ∀ i ∈ I, certFail (earlyRules w (x i) (eligible k x i)) (rounds k L) (goalSize n k)) ≤
    ∏ i ∈ I, Real.sqrt (mass (bits (maskRate k (eligible k x i)) T)
      (fun S => certFail (absRules S) (rounds k L) (goalSize n k)))

end RandomQSAT
end
