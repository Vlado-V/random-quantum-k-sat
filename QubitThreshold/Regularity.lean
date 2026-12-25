/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Model
public import QubitThreshold.GreedyDefs
public import QubitThreshold.EntropyDefs

/-! # Degree and local sparsity events for a history of clauses -/
@[expose] public section
open Finset Filter Topology
namespace QubitThreshold

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]

def degree (e : I → Finset V) (v : V) : ℕ :=
  (univ.filter fun i => v ∈ e i).card

def internal (e : I → Finset V) (H : Finset V) : Finset I :=
  univ.filter fun i => e i ⊆ H

def sparseOn (e : I → Finset V) (k : ℕ) (L : ℝ) : Prop :=
  ∀ H : Finset V, H.Nonempty → (H.card : ℝ) ≤ L →
    (4 * k - 5) * (internal e H).card < 4 * H.card

noncomputable def smallFrac (k : ℕ) : ℝ := Real.exp (-(k:ℝ)^2)

structure ClosedMark (e : I → Finset V) (H : Finset V) : Prop where
  single : ∀ i, ¬e i ⊆ H → (e i ∩ H).card ≤ 1
  incident : ∀ v ∉ H, (univ.filter fun i => v ∈ e i ∧ (e i ∩ H).Nonempty).card ≤ 2

def HasCore (e : I → Finset V) (k D : ℕ) : Prop :=
  ∃ C : Finset V, (Cᶜ.card : ℝ) ≤ smallFrac k * Fintype.card V ∧
    ∀ v ∈ C, D ≤ (univ.filter fun i => v ∈ e i ∧ e i ⊆ C).card

def Regular (e : I → Finset V) (k D cap : ℕ) : Prop :=
  tinySparse e k cap ∧ HasCore e k D

def FewAtypical (e : I → Finset V) (k : ℕ) (x : ℝ) : Prop :=
  let bad := univ.filter fun v =>
    eta k * 2^k / k < |(degree e v : ℝ) - x * 2^k / k|
  (bad.card : ℝ) ≤ smallFrac k * Fintype.card V / (10 * k)

end QubitThreshold
