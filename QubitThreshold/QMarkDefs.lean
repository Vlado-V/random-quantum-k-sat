/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import QubitThreshold.Regularity

/-!
# Sparsity events and separated exceptional sites

An internal clause lies entirely in the marked set. A boundary clause meets
the marked set and has at least one unmarked site. The near sites are the
unmarked sites belonging to some boundary clause.
-/

@[expose] public section

open QubitThreshold Finset
namespace RandomQSAT

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

def siteSparse (e : I → Finset V) (k : ℕ) (L : ℝ) : Prop :=
  ∀ H : Finset V, H.Nonempty → (H.card : ℝ) ≤ rare k L * Fintype.card V →
    (8 * k - 9) * (internal e H).card < 8 * H.card

def siteIncident (e : I → Finset V) (k : ℕ) (L : ℝ) : Prop :=
  ∀ H : Finset V, (H.card : ℝ) ≤ rare k L * Fintype.card V →
    ((univ.filter fun i => (e i ∩ H).Nonempty).card : ℝ) ≤ boundary k L * Fintype.card V

noncomputable def highSites (e : I → Finset V) (k : ℕ) (L x : ℝ) : Finset V :=
  univ.filter fun v => (x + margin k L) * L / k < (degree e v : ℝ)

def highSmall (e : I → Finset V) (k : ℕ) (L x : ℝ) : Prop :=
  ((highSites e k L x).card : ℝ) ≤ 1 / L ^ (20 * k) * Fintype.card V

def highSparsity (e : I → Finset V) (k : ℕ) (L x : ℝ) : Prop :=
  ∀ H : Finset V, H.Nonempty → (H.card : ℝ) ≤ rare k L * Fintype.card V →
    H.card ≤ 8 * k * (highSites e k L x ∩ H).card →
    (k - 1) * (internal e H).card ≤ H.card

def boundaryClause (e : I → Finset V) (H : Finset V) : Finset I :=
  univ.filter fun i => ¬ e i ⊆ H ∧ (e i ∩ H).Nonempty

def nearSites (e : I → Finset V) (H : Finset V) : Finset V :=
  (boundaryClause e H).biUnion fun i => e i \ H

/-- An exceptional set suitable for gluing the internal solutions to the
solution on the remaining sites. -/
structure Marked (e : I → Finset V) (k : ℕ) (L x : ℝ) (H : Finset V) : Prop where
  assigned : ∃ P : I → Finset V, (∀ i ∈ internal e H, P i ⊆ e i) ∧
    (∀ i ∈ internal e H, (P i).card = k - 1) ∧ (↑(internal e H) : Set I).PairwiseDisjoint P
  size : (H.card : ℝ) ≤ rare k L * Fintype.card V
  single : ∀ i, ¬ e i ⊆ H → (e i ∩ H).card ≤ 1
  few : ((boundaryClause e H).card : ℝ) ≤ boundary k L * Fintype.card V
  separate : (↑(boundaryClause e H) : Set I).PairwiseDisjoint (fun i => e i \ H)
  near : ∀ i, Disjoint (e i) H → (e i ∩ nearSites e H).card ≤ 1
  incident : ∀ v ∉ H ∪ nearSites e H,
    (univ.filter fun i => v ∈ e i ∧ (e i ∩ nearSites e H).Nonempty).card ≤ 1
  degree_le : ∀ v ∉ H, (degree e v : ℝ) ≤ (x + margin k L) * L / k

end RandomQSAT
