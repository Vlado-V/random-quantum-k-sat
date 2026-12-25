/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import QubitThreshold.QProbProduct
public import Mathlib.Data.Nat.Dist

/-! # Paths formed by refreshing successive blocks of sites -/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k P : ℕ}

/-- Number of independent refresh steps in the short transition window. -/
def refreshCount (k : ℕ) (L : ℝ) : ℕ := ⌈10^6 * Real.log k / width k L ^ 2⌉₊

/-- Pairwise distance lower bounds for a list of test words. -/
def SeparatedWords (k : ℕ) {q n p : ℕ} (x : Fin p → Word q (Fin n)) : Prop :=
  ∀ i j : Fin p, i ≠ j → (250:ℝ) * (Nat.dist i.val j.val : ℝ) * n / k ≤
    ((univ.filter fun v => x i v ≠ x j v).card : ℝ)

/-- Replace the letters on one block with a fresh string. -/
def refresh (S : Finset (Fin n)) (x y : Word q (Fin n)) : Word q (Fin n) :=
  fun v => if v ∈ S then y v else x v

/-- Refresh one successive block per step, leaving the endpoint fixed after step `P`. -/
def refreshPath (S : Fin P → Finset (Fin n)) (x : Word q (Fin n))
    (y : Fin P → Word q (Fin n)) : ℕ → Word q (Fin n)
  | 0 => x
  | j + 1 => if h : j < P then refresh (S ⟨j,h⟩) (refreshPath S x y j) (y ⟨j,h⟩)
      else refreshPath S x y j

/-- Probability of staying in the given family from a prescribed starting point. -/
def refreshStayFrom (S : Fin P → Finset (Fin n)) (A : Finset (Word q (Fin n)))
    (x : Word q (Fin n)) : ℝ :=
  qprob (fun y : Fin P → Word q (Fin n) => ∀ j ≤ P, refreshPath S x y j ∈ A)

/-- Probability for a uniform starting point and fixed blocks. -/
def refreshStay (S : Fin P → Finset (Fin n)) (A : Finset (Word q (Fin n))) : ℝ :=
  (∑ x, refreshStayFrom S A x) / (Fintype.card (Word q (Fin n)) : ℝ)

/-- The joint survival bound for every separated list of admissible length. -/
def WindowMany {Ω : Type} [Fintype Ω] (k : ℕ) (L : ℝ) (G : Ω → Prop)
    (A : Ω → Finset (Word q (Fin n))) : Prop :=
  ∀ (p : ℕ), 1 ≤ p → p ≤ refreshCount k L →
    ∀ x : Fin p → Word q (Fin n), SeparatedWords k x →
      qprob (fun w => G w ∧ ∀ i, x i ∈ A w) ≤
        Real.exp (-(p : ℝ) * width k L ^ 2 * n / (3000 * k))

end RandomQSAT
end
