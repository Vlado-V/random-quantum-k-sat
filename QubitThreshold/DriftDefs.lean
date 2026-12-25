/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Regularity

/-! # Deficit levels and the one-clause estimate -/
@[expose] public section
namespace QubitThreshold
open Filter Topology

/-- At the terminal level we require a zero-dimensional kernel. -/
def Reached (n k : ℕ) (z : ℝ) (D : ℕ) : Prop :=
  D = 0 ∨ (z < k ∧ (D : ℝ) ≤ Real.exp ((1 - z / k) * Real.log 2 * n))

def Progress (k : ℕ) (x z : ℝ) : Prop :=
  Tendsto (fun n : ℕ => qprob fun w : Fin (steps n k x) → Edge n k =>
    Reached n k z (dimAt w)) atTop (𝓝 1)

def CoreAt (k D : ℕ) (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => qprob fun w : Fin (steps n k x) → Edge n k =>
    HasCore (fun i => (w i).1) k D) atTop (𝓝 1)

def SparseAt (k cap : ℕ) (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => qprob fun w : Fin (steps n k x) → Edge n k =>
    tinySparse (fun i => (w i).1) k cap) atTop (𝓝 1)

def Drop (k D cap : ℕ) (X z R : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m ≤ steps n k X, ∀ w : Fin m → Edge n k,
    Regular (fun i => (w i).1) k D cap → 0 < dimAt w →
    (dimAt w : ℝ) ≤ Real.exp ((1 - z / k) * Real.log 2 * n) →
    (∑ T : Edge n k, (dimAt (Fin.snoc w T) : ℝ)) ≤
      Fintype.card (Edge n k) * Real.exp (-R) * dimAt w

end QubitThreshold
