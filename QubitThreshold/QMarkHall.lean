/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMarkDefs
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Private sites for clauses in an exceptional set

A subset of the marked sites is *sealed* if each internal clause meeting
it lies wholly in it. The closure process maintains its counting invariant
simultaneously on every sealed subset. Sparsity then gives Hall's inequalities
on these sets. A maximal counterexample would itself be sealed.
-/

@[expose] public section

open QubitThreshold Finset
namespace RandomQSAT.Marking

variable {V I : Type} [DecidableEq V] {e : I → Finset V} {k : ℕ} {L x : ℝ}
  {H S H₀ : Finset V}

/-- Assign distinct representatives to a fixed number of copies of each label. -/
theorem copies [DecidableEq I] {A : Finset I} {r : ℕ}
    (hexp : ∀ B ⊆ A, r * B.card ≤ (B.biUnion e).card) :
    ∃ P : I → Finset V, (∀ i ∈ A, P i ⊆ e i) ∧
      (∀ i ∈ A, (P i).card = r) ∧ (↑A : Set I).PairwiseDisjoint P := by
  let t : ↥A × Fin r → Finset V := fun z => e z.1.val
  have hall (B : Finset (↥A × Fin r)) : B.card ≤ (B.biUnion t).card := by
    let D := B.image fun z => z.1.val
    have hsub : D ⊆ A := by
      intro i hi
      obtain ⟨z, _, rfl⟩ := mem_image.mp hi
      exact z.1.property
    let f : ↥A × Fin r → I × Fin r := fun z => (z.1.val, z.2)
    have hi : Function.Injective f := by
      intro z z' h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h₁) h₂
    have hs : B.image f ⊆ D ×ˢ (univ : Finset (Fin r)) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_univ _⟩
    have hb := card_le_card hs
    rw [card_image_of_injective B hi, card_product, card_univ, Fintype.card_fin,
      Nat.mul_comm] at hb
    exact (hb.trans (hexp D hsub)).trans_eq (congrArg Finset.card image_biUnion)
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let P : I → Finset V := fun i =>
    if hi : i ∈ A then univ.image (fun j => f (⟨i, hi⟩, j)) else ∅
  have heq (i : I) (hi : i ∈ A) : P i = univ.image (fun j => f (⟨i, hi⟩, j)) :=
    dite_eq_left hi
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i hi v hv
    rw [heq i hi] at hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact hmem (⟨i, hi⟩, j)
  · intro i hi
    rw [heq i hi, card_image_of_injective, card_univ, Fintype.card_fin]
    exact fun _ _ h => congrArg Prod.snd (hf h)
  · intro i hi j hj hij
    rw [Function.onFun, heq i hi, heq j hj]
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨a, _, rfl⟩ := mem_image.mp hv
    obtain ⟨b, _, h⟩ := mem_image.mp hv'
    exact hij (congrArg (fun z : ↥A × Fin r => z.1.val) (hf h).symm)

variable [Fintype I]

/-- Unions of components of the internal hypergraph, allowing isolated sites. -/
def Sealed (e : I → Finset V) (H S : Finset V) : Prop :=
  ∀ i ∈ internal e H, (e i ∩ S).Nonempty → e i ⊆ S

/-- Every sealed part has grown by at most k − 5/4 sites per internal clause. -/
def Stage (e : I → Finset V) (k : ℕ) (R : ℝ) (H₀ H : Finset V) : Prop :=
  H₀ ⊆ H ∧ (H.card : ℝ) ≤ R ∧ ∀ S ⊆ H, Sealed e H S →
    4 * S.card ≤ 4 * (H₀ ∩ S).card + (4 * k - 5) * (internal e S).card

/-- A violating subfamily would give a sealed set violating the same inequality. -/
theorem expansion [Fintype V] [DecidableEq I] (hu : ∀ i, (e i).card = k)
    (h : ∀ S ⊆ H, Sealed e H S → (k - 1) * (internal e S).card ≤ S.card) :
    ∀ B ⊆ internal e H, (k - 1) * B.card ≤ (B.biUnion e).card := by
  intro B hB
  by_contra! hbad
  let F := (univ : Finset (Finset V)).filter fun S =>
    S ⊆ H ∧ S.card < (k - 1) * (internal e S).card
  have hne : F.Nonempty := by
    have hs : B.biUnion e ⊆ H := by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp (hB hi)).2 hvi
    have hb : B ⊆ internal e (B.biUnion e) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, subset_biUnion_of_mem e hi⟩
    exact ⟨_, mem_filter.mpr ⟨mem_univ _, hs,
      hbad.trans_le (Nat.mul_le_mul_left _ (card_le_card hb))⟩⟩
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card hne
  obtain ⟨hsub, hlt⟩ := (mem_filter.mp hS).2
  apply hlt.not_ge
  apply h S hsub
  intro i hi hmeet
  by_contra hout
  have hiS : i ∉ internal e S := fun hi' => hout (mem_filter.mp hi').2
  have hmore : insert i (internal e S) ⊆ internal e (S ∪ e i) := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact Finset.subset_union_right
    · exact (mem_filter.mp hj).2.trans Finset.subset_union_left
  have hnum := Nat.mul_le_mul_left (k - 1) (card_le_card hmore)
  rw [card_insert_of_notMem hiS, Nat.mul_succ] at hnum
  have hcard := card_union_add_card_inter S (e i)
  rw [hu, inter_comm] at hcard
  have hpos := card_pos.mpr hmeet
  have hnew : S ∪ e i ∈ F :=
    mem_filter.mpr ⟨mem_univ _, union_subset hsub (mem_filter.mp hi).2, by omega⟩
  have heq := eq_of_subset_of_card_le Finset.subset_union_left (hmax _ hnew)
  exact hout (heq.symm ▸ Finset.subset_union_right)

variable [Fintype V]

/-- The slack in site sparsity forces a fixed fraction of each sealed part to
have been marked at the start. -/
theorem Stage.small (hk : 16 ≤ k) (hs : siteSparse e k L)
    (hm : Stage e k (rare k L * Fintype.card V) H₀ H)
    (hsub : S ⊆ H) (hseal : Sealed e H S) : S.card ≤ 8 * k * (H₀ ∩ S).card := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have hlim : (S.card : ℝ) ≤ rare k L * Fintype.card V :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans hm.2.1
  have hsp := hs S h hlim
  have hpot := hm.2.2 S hsub hseal
  have hgap : (8 * k - 9) * (internal e S).card =
      2 * ((4 * k - 5) * (internal e S).card) + (internal e S).card := by
    rw [show 8 * k - 9 = 2 * (4 * k - 5) + 1 by omega, Nat.add_mul,
      Nat.one_mul, Nat.mul_assoc 2]
  have hnum : (internal e S).card ≤ 8 * (H₀ ∩ S).card := by omega
  have hmul := Nat.mul_le_mul_left (4 * k - 5) hnum
  have harith : (4 * k - 5) * (8 * (H₀ ∩ S).card) + 40 * (H₀ ∩ S).card =
      4 * (8 * k * (H₀ ∩ S).card) := by
    rw [← Nat.mul_assoc, ← Nat.add_mul, show (4 * k - 5) * 8 + 40 = 4 * (8 * k) by omega,
      Nat.mul_assoc 4]
  omega

/-- The high-degree sparsity estimate excludes every sealed violation. -/
theorem Stage.assigned [DecidableEq I] (hk : 16 ≤ k) (hu : ∀ i, (e i).card = k)
    (hs : siteSparse e k L) (hh : highSparsity e k L x)
    (hm : Stage e k (rare k L * Fintype.card V) (highSites e k L x) H) :
    ∃ P : I → Finset V, (∀ i ∈ internal e H, P i ⊆ e i) ∧
      (∀ i ∈ internal e H, (P i).card = k - 1) ∧ (↑(internal e H) : Set I).PairwiseDisjoint P := by
  apply copies
  apply expansion hu
  intro S hsub hseal
  rcases S.eq_empty_or_nonempty with hem | hne
  · have he : internal e S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have hle := card_le_card (mem_filter.mp hi).2
      rw [hu, hem, card_empty] at hle
      omega
    simp [he]
  · exact hh S hne ((Nat.cast_le.mpr (card_le_card hsub)).trans hm.2.1)
      (hm.small hk hs hsub hseal)

end RandomQSAT.Marking
