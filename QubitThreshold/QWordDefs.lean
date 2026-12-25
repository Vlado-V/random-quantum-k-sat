/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs
public import QubitThreshold.QWitness
public import QubitThreshold.QCycles
public import QubitThreshold.QChainExpect

/-! # Discounting exceptional roots in the one-word estimate -/
@[expose] public section
open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace RandomQSAT
variable {n k q r m : ℕ} [NeZero q]

/-- Charge surviving words a factor `exp (-k)` per bad root. -/
def wordWeight (L : ℝ) (σ : Word q (Fin n)) (w : Fin m → Clause n k q r) : ℝ :=
  if Witness (fun i => (w i).1.val) (fun i => (w i).2) σ then 0
  else Real.exp (-((k : ℝ) *
    (badRoots (fun i => (w i).1.val) k ((k + 1) ^ (rounds k L + 1))).card))

def wordMean (k r : ℕ) (L : ℝ) (σ : Word q (Fin n)) (m : ℕ) : ℝ :=
  𝔼 w : Fin m → Clause n k q r, wordWeight L σ w

theorem wordWeight_mem (L : ℝ) (σ : Word q (Fin n)) (w : Fin m → Clause n k q r) :
    wordWeight L σ w ∈ Set.Icc (0:ℝ) 1 := by
  unfold wordWeight
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

end RandomQSAT
end
