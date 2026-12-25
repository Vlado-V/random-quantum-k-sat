/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs
public import Mathlib.Algebra.BigOperators.Expect

/-! # The two one-clause comparison estimates -/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace RandomQSAT

/-- The one-clause estimate for the first batch, uniform over laws of
families of masks supported on the eligible sites. -/
def EarlyComparison (n k : ℕ) (L : ℝ) : Prop :=
  ∀ {q r p : ℕ} [NeZero q] (x : Fin p → Word q (Fin n)) (π : Fin p → Masks n → ℝ),
    2 ≤ q → 1 ≤ r → L = scale q r k → p ≤ refreshCount k L → SeparatedWords k x →
    (∀ i, IsLaw (π i)) →
    (∀ i S, 0 < π i S → (∀ W ∈ S, early k (eligible k x i) W) ∧
      ∃ T : Finset (Fin n), T.card ≤ goalSize n k ∧ ∀ W ∈ S, (W \ T).card ≤ 1) →
    (𝔼 B : Clause n k q r, ∏ i, Real.sqrt (1 - mass (π i) (hits B (x i)))) ≤
      1 + (-1 / 2 + width k L / 10) * ∑ i, 𝔼 B : Clause n k q r, linB B (x i) (π i)

/-- One fresh clause can close any one of a designated set of words by
realizing a full-size mask on its marked sites. -/
def ClosingComparison (n k : ℕ) (L : ℝ) : Prop :=
  ∀ {q r p : ℕ} [NeZero q] (x : Fin p → Word q (Fin n))
    (A : Finset (Fin p)) (s : Fin p → Finset (Fin n)),
    2 ≤ q → 1 ≤ r → L = scale q r k → p ≤ refreshCount k L → SeparatedWords k x →
    (∀ i ∈ A, s i ⊆ eligible k x i ∧ (s i).card = goalSize n k) →
    (A.card : ℝ) * k / (2 * L) ≤
      qprob (fun B : Clause n k q r => ∃ i ∈ A, hits B (x i) ((s i).powersetCard (cutoff k)))

end RandomQSAT
end
