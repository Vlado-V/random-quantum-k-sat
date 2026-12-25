/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel

/-!
# Support laws and threshold densities

The joint law uses the same supports for the two choices of row parameters.
A density counts clauses per site before rounding to an integer.
-/

@[expose] public section
noncomputable section

open QubitThreshold Filter Topology
namespace RandomQSAT

/-- The choice of generic row parameters. -/
inductive RowModel
  | general
  | product

/-- Sampling with replacement or as a uniform set of distinct supports. -/
inductive Sampling
  | independent
  | distinct

def RowModel.select (d : RowModel) (g p : ℕ) : ℕ :=
  match d with
  | .general => g
  | .product => p

/-- Probability of a joint event for the general and product dimensions. -/
def jointProb (s : Sampling) (q r k n m : ℕ) (P : ℕ → ℕ → Prop) : ℝ :=
  match s with
  | .independent => qprob (fun w : Fin m → Edge n k =>
      P (gDim q r (supports w)) (pDim q r (supports w)))
  | .distinct => qprob (fun S : {S : Finset (Edge n k) // S.card = m} =>
      P (gDim q r (fun i : S.1 => i.1.1)) (pDim q r (fun i : S.1 => i.1.1)))

/-- Densities at which solutions exist with probability tending to one. -/
def satRegion (s : Sampling) (d : RowModel) (q r k : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ Tendsto (fun n : ℕ => jointProb s q r k n ⌈a * n⌉₊
    (fun g p => 0 < d.select g p)) atTop (𝓝 1)}

/-- Densities at which the satisfying space vanishes with probability tending to one. -/
def unsatRegion (s : Sampling) (d : RowModel) (q r k : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ Tendsto (fun n : ℕ => jointProb s q r k n ⌈a * n⌉₊
    (fun g p => d.select g p = 0)) atTop (𝓝 1)}

/-- The supremum of the satisfiable region. -/
def alphaSat (s : Sampling) (d : RowModel) (q r k : ℕ) : ℝ := sSup (satRegion s d q r k)

/-- The infimum of the unsatisfiable region. -/
def alphaUnsat (s : Sampling) (d : RowModel) (q r k : ℕ) : ℝ := sInf (unsatRegion s d q r k)

end RandomQSAT
end
