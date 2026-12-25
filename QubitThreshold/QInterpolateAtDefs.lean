/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QInterpolateDefs
public import QubitThreshold.QCompareDefs

/-! # Joint interpolation for arbitrary densities -/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
namespace RandomQSAT

/-- Joint comparison for arbitrary densities, height, and target. -/
def InterpolationAt (n k : ℕ) (L a b y : ℝ) (h m : ℕ) : Prop :=
  ∀ {q r p : ℕ} [NeZero q] (x : Fin p → Word q (Fin n)) (I : Finset (Fin p)),
    2 ≤ q → 1 ≤ r → L = scale q r k → p ≤ refreshCount k L → SeparatedWords k x →
    let M := count n k L y
    let τ := b * L * n / (k : ℝ)^2
    let T := a * n / (k : ℝ)^2
    (1 - τ / M) * qprob (fun w : Fin M → Clause n k q r =>
      ∀ i ∈ I, certFail (earlyRules w (x i) (eligible k x i)) h m) ≤
    ∏ i ∈ I, Real.sqrt (mass (bits (maskRate k (eligible k x i)) T)
      (fun S => certFail (absRules S) h m))

end RandomQSAT
end
