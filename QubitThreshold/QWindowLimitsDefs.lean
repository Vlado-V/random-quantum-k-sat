/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs

import Mathlib.Tactic.Linarith

/-! # Second-moment bounds for the two batches of clauses -/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k p : ℕ} {L : ℝ}

/-- Common upper bound on the conditional count of early masks. -/
def earlyK (n k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * 20 ^ earlyCut k *
    Real.exp ((1/10 : ℝ) * goalSize n k * k / ((n : ℝ) - cutoff k))

/-- Common upper bound on the conditional count of closing masks. -/
def lateK (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ cutoff k * Real.exp ((goalSize n k : ℝ) * k / ((n : ℝ) - cutoff k))

theorem earlyCut_le_cutoff (k : ℕ) : earlyCut k ≤ cutoff k := by
  apply Nat.ceil_mono
  linarith [Real.log_natCast_nonneg k]

end RandomQSAT
end
