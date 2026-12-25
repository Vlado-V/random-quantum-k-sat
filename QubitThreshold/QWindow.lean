/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowLimit
public import QubitThreshold.QCompare
public import QubitThreshold.QSingle
public import QubitThreshold.QInterpolate

/-!
# Survival of separated words and the entropy of the residual family

At fixed arity the first batch uses four widths above `1 / exp 1`. The
second batch takes the combined sample to six widths above this point.
The common event only tests the supports of this combined sample.
-/

@[expose] public section
open QubitThreshold Finset Filter Topology
namespace RandomQSAT

/-- Uniform joint survival bound for separated lists in the two batches. -/
theorem Growth.eventually_windowMany {L : ℕ → ℝ} (hg : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ {q r : ℕ} [NeZero q], 2 ≤ q → 1 ≤ r → L k = scale q r k →
        WindowMany k (L k) (WindowGood (n := n) (k := k) (q := q) (r := r)
          (m := count n k (L k) (1 / Real.exp 1 + 6 * width k (L k))) (L k)) windowResidual :=
  hg.eventually_windowMany_of hg.eventually_interpolation hg.eventually_single
    hg.eventually_closingComparison

/-- With high probability every sufficiently large subfamily of residual
words has the entropy deficit needed for contraction. -/
theorem Growth.windowEntropy_whp {L : ℕ → ℝ} (hg : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ (q r : ℕ) [NeZero q], 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Tendsto (fun n => qprob (fun w : Fin (count n k (L k) (1 / Real.exp 1 + 6 * width k (L k)))
          → Clause n k q r =>
        WindowEntropy (residualWords (fun j => (w j).1.val) (fun j => (w j).2)) k (L k)))
        atTop (𝓝 1) :=
  hg.windowEntropy_whp_of hg.eventually_windowMany

end RandomQSAT
