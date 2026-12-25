/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The finite-arity density cost -/

@[expose] public section

namespace QubitThreshold

/-- Density cost per unit decrease of normalized log dimension.
The expression takes its continuous limiting value zero at the origin. -/
noncomputable def finiteCost (k : ℕ) (s : ℝ) : ℝ :=
  Real.log 2 / (-Real.log (1 - (1 - s / 2) ^ k))

@[simp]
theorem finiteCost_zero (k : ℕ) : finiteCost k 0 = 0 := by
  simp [finiteCost]

end QubitThreshold
