/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scalar parameters for the entropy and finite-arity bounds

The smaller real branch of the equation `u exp(-u) = x` parametrizes the
entropy profile on `0 ≤ x ≤ 1 / exp 1`.
-/

@[expose] public section

noncomputable section
namespace QubitThreshold

/-- Inverse of the increasing branch on the unit interval. -/
def entropyU : ℝ → ℝ :=
  Function.invFunOn (fun u : ℝ => u * Real.exp (-u)) (Set.Icc 0 1)

/-- Limiting rate of growth of the entropy deficit below the transition. -/
def entropyMu (x : ℝ) : ℝ := Real.exp (entropyU x)

/-- The limiting entropy deficit, in natural units. -/
def entropyPhi (x : ℝ) : ℝ := entropyU x - (entropyU x)^2 / 2

/-- Critical weighted load at arity `k`. -/
def xi (k : ℕ) : ℝ := (1 - 1 / (k : ℝ)) ^ (k - 1)

/-- Margin for trimming exceptional sites. -/
def eta (k : ℕ) : ℝ := (k : ℝ)^2 / Real.sqrt ((2 : ℝ)^k)

/-- Density cost per unit decrease of normalized log dimension.
The expression takes its continuous limiting value zero at the origin. -/
def finiteCost (k : ℕ) (s : ℝ) : ℝ :=
  Real.log 2 / (-Real.log (1 - (1 - s / 2) ^ k))

@[simp]
theorem finiteCost_zero (k : ℕ) : finiteCost k 0 = 0 := by
  simp [finiteCost]

end QubitThreshold
end
