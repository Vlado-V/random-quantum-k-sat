/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCertificateClosing
public import QubitThreshold.QCompareDefs
public import QubitThreshold.QInterpolateDefs
public import QubitThreshold.QSamplingWindow

/-!
# The common event and the early successes

The common event depends only on the supports in the two batches. All
test lists use it, even though the successful sublist and the chosen
sets of marked sites depend on the preferred letters.
-/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT

/-- Fewer exceptional neighborhoods than the target number of closing hits. -/
def WindowGood {n k m q r : ℕ} (L : ℝ) (w : Fin m → Clause n k q r) : Prop :=
  ((badRoots (fun j => (w j).1.val) k ((k + 1) ^ (rounds k L + 1))).card : ℝ) <
    width k L * n / (10 * k)

/-- All words surviving the witnessed elimination in the two batches. -/
noncomputable def windowResidual {n k m q r : ℕ} [NeZero q] (w : Fin m → Clause n k q r) :=
  residualWords (fun j => (w j).1.val) (fun j => (w j).2)

namespace Window

/-- The independent single-word estimate needed by the joint argument. -/
def SingleBound (n k : ℕ) (L : ℝ) : Prop :=
  ∀ U : Finset (Fin n), (1 - 8000 * (cutoff k : ℝ)^2 / k) * n ≤ (U.card : ℝ) →
    mass (bits (maskRate k U) ((1 / Real.exp 1 + 2 * width k L) * n / (k : ℝ)^2))
      (fun S => certFail (absRules S) (rounds k L) (goalSize n k)) ≤
        Real.exp (-(width k L ^ 2 * n / (500 * k)))

/-- At least half the words have enough marked sites for a closing trial. -/
def Enough {n k m q r p : ℕ} [NeZero q] (L : ℝ) (x : Fin p → Word q (Fin n))
    (w : Fin m → Clause n k q r) : Prop :=
  ∃ A : Finset (Fin p), p ≤ 2 * A.card ∧ ∀ i ∈ A,
    ¬ certFail (earlyRules w (x i) (eligible k x i)) (rounds k L) (goalSize n k)

end Window
end RandomQSAT
