/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMarkBatch

/-!
# Separation at the boundary of the exceptional set

A list of clauses in which each meets the previously covered sites costs
at most k − 1 new sites per clause. Once the exceptional set is stable,
any further noninternal clause must meet that union at most once, provided
the list has length at most three. This gives all the required separation
properties, including the two layers outside the exceptional set.
-/

@[expose] public section

open QubitThreshold Finset
namespace RandomQSAT

variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {e : I → Finset V} {H : Finset V} {A : Finset I} {k : ℕ} {L x : ℝ} {i j : I}

namespace Marking

private def Touching (e : I → Finset V) (k : ℕ) (H : Finset V) (A : Finset I) : Prop :=
  (∀ i ∈ A, ¬ e i ⊆ H) ∧ (H ∪ A.biUnion e).card ≤ H.card + (k - 1) * A.card

omit [DecidableEq I] in
private theorem empty_touching : Touching e k H ∅ := by simp [Touching]

private theorem Touching.add (ha : Touching e k H A) (hu : ∀ i, (e i).card = k)
    (hi : ¬ e i ⊆ H) (hh : (e i ∩ (H ∪ A.biUnion e)).Nonempty) :
    Touching e k H (insert i A) := by
  by_cases hia : i ∈ A
  · rwa [insert_eq_of_mem hia]
  refine ⟨(forall_mem_insert _ _ _).mpr ⟨hi, ha.1⟩, ?_⟩
  have hc := card_union_add_card_inter (e i) (H ∪ A.biUnion e)
  rw [hu] at hc
  have hpos := card_pos.mpr hh
  have hle := ha.2
  rw [biUnion_insert, Finset.union_left_comm, card_insert_of_notMem hia, Nat.mul_succ]
  omega

private theorem Touching.overlap (ha : Touching e k H A) (hu : ∀ i, (e i).card = k)
    (hst : Stable e k H) (hcap : A.card ≤ 3) (hi : ¬ e i ⊆ H) (hiA : i ∉ A) :
    (e i ∩ (H ∪ A.biUnion e)).card ≤ 1 := by
  have hle := hst (insert i A) (by rw [card_insert_of_notMem hiA]; omega)
    ((forall_mem_insert _ _ _).mpr ⟨hi, ha.1⟩)
  rw [biUnion_insert, Finset.union_left_comm, card_insert_of_notMem hiA, Nat.mul_succ] at hle
  have hc := card_union_add_card_inter (e i) (H ∪ A.biUnion e)
  rw [hu] at hc
  have hprev := ha.2
  omega

private theorem Stable.single (hst : Stable e k H) (hu : ∀ i, (e i).card = k)
    (i : I) (hi : ¬ e i ⊆ H) : (e i ∩ H).card ≤ 1 := by
  simpa using empty_touching.overlap hu hst (by simp) hi (notMem_empty i)

variable [Fintype I]

private theorem Touching.boundary (ha : Touching e k H A) (hu : ∀ i, (e i).card = k)
    (hi : i ∈ boundaryClause e H) : Touching e k H (insert i A) := by
  obtain ⟨h₁, h₂⟩ := (mem_filter.mp hi).2
  exact ha.add hu h₁ (h₂.mono (inter_subset_inter_left Finset.subset_union_left))

private theorem Stable.separate (hst : Stable e k H) (hu : ∀ i, (e i).card = k) :
    (↑(boundaryClause e H) : Set I).PairwiseDisjoint (fun i => e i \ H) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro v hvi hvj
  obtain ⟨hvi', hv⟩ := mem_sdiff.mp hvi
  obtain ⟨hj', x, hx⟩ := (mem_filter.mp hj).2
  obtain ⟨hxj, hxh⟩ := mem_inter.mp hx
  have ha := empty_touching.boundary hu hi
  have hle := ha.overlap hu hst (by simp) hj' (by simpa using hij.symm)
  have heq := card_le_one.mp hle x (mem_inter.mpr ⟨hxj, mem_union_left _ hxh⟩)
    v (mem_inter.mpr ⟨(mem_sdiff.mp hvj).1, mem_union_right _
      (mem_biUnion.mpr ⟨i, mem_insert_self _ _, hvi'⟩)⟩)
  exact hv (heq ▸ hxh)

/-- Two near sites are covered by at most two boundary clauses. These clauses
need not be distinct. -/
private theorem cover_pair (hu : ∀ i, (e i).card = k)
    {v w : V} (hv : v ∈ nearSites e H) (hw : w ∈ nearSites e H) :
    ∃ A : Finset I, Touching e k H A ∧ A.card ≤ 2 ∧ A ⊆ boundaryClause e H ∧
      v ∈ A.biUnion e ∧ w ∈ A.biUnion e := by
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
  obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hw
  refine ⟨insert j (insert i ∅), (empty_touching.boundary hu hi).boundary hu hj,
    ?_, ?_, ?_, ?_⟩
  · exact (card_insert_le j _).trans (by simp)
  · exact insert_subset_iff.mpr ⟨hj, insert_subset_iff.mpr ⟨hi, empty_subset _⟩⟩
  · exact mem_biUnion.mpr ⟨i, mem_insert_of_mem (mem_insert_self _ _), (mem_sdiff.mp hvi).1⟩
  · exact mem_biUnion.mpr ⟨j, mem_insert_self _ _, (mem_sdiff.mp hwj).1⟩

omit [DecidableEq I] in
private theorem near_out {v : V} (hv : v ∈ nearSites e H) : v ∉ H := by
  obtain ⟨_, _, hv'⟩ := mem_biUnion.mp hv
  exact (mem_sdiff.mp hv').2

private theorem Stable.near (hst : Stable e k H) (hu : ∀ i, (e i).card = k)
    (i : I) (hi : Disjoint (e i) H) : (e i ∩ nearSites e H).card ≤ 1 := by
  apply card_le_one.mpr
  intro v hv w hw
  obtain ⟨hvi, hvp⟩ := mem_inter.mp hv
  obtain ⟨hwi, hwp⟩ := mem_inter.mp hw
  obtain ⟨A, ha, hsize, hsub, hvA, hwA⟩ := cover_pair hu hvp hwp
  have hiA : i ∉ A := by
    intro h
    obtain ⟨y, hy⟩ := (mem_filter.mp (hsub h)).2.2
    exact disjoint_left.mp hi (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have hle := ha.overlap hu hst (by omega) (fun h => near_out hvp (h hvi)) hiA
  exact card_le_one.mp hle v (mem_inter.mpr ⟨hvi, mem_union_right _ hvA⟩)
    w (mem_inter.mpr ⟨hwi, mem_union_right _ hwA⟩)

private theorem Stable.incident (hst : Stable e k H) (hu : ∀ i, (e i).card = k)
    (v : V) (hv : v ∉ H ∪ nearSites e H) :
    (univ.filter fun i => v ∈ e i ∧ (e i ∩ nearSites e H).Nonempty).card ≤ 1 := by
  have hvh : v ∉ H := fun h => hv (mem_union_left _ h)
  have hvp : v ∉ nearSites e H := fun h => hv (mem_union_right _ h)
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hij
  obtain ⟨hvi, u, hu'⟩ := (mem_filter.mp hi).2
  obtain ⟨hvj, w, hw'⟩ := (mem_filter.mp hj).2
  obtain ⟨hui, hup⟩ := mem_inter.mp hu'
  obtain ⟨hwj, hwp⟩ := mem_inter.mp hw'
  obtain ⟨A, ha, hsize, hsub, huA, hwA⟩ := cover_pair hu hup hwp
  have hiA : i ∉ insert j A := by
    intro h
    have hia := (mem_insert.mp h).resolve_left hij
    exact hvp (mem_biUnion.mpr ⟨i, hsub hia, mem_sdiff.mpr ⟨hvi, hvh⟩⟩)
  have ha' := ha.add hu (fun h => hvh (h hvj))
    ⟨w, mem_inter.mpr ⟨hwj, mem_union_right _ hwA⟩⟩
  have hle := ha'.overlap hu hst ((card_insert_le j A).trans (by omega))
    (fun h => hvh (h hvi)) hiA
  rw [biUnion_insert] at hle
  have heq := card_le_one.mp hle u
    (mem_inter.mpr ⟨hui, mem_union_right _ (mem_union_right _ huA)⟩)
    v (mem_inter.mpr ⟨hvi, mem_union_right _ (mem_union_left _ hvj)⟩)
  exact hvp (heq ▸ hup)

end Marking

variable [Fintype V] [Fintype I]

/-- Deterministic exceptional-set lemma from four small-set and degree estimates. -/
theorem exists_marked (hk : 16 ≤ k) (hu : ∀ i, (e i).card = k)
    (hL : (k : ℝ)^2 ≤ L) (hb : (8 : ℝ) * k ≤ rare k L * Fintype.card V)
    (hs : siteSparse e k L) (hi : siteIncident e k L)
    (hm : highSmall e k L x) (hh : highSparsity e k L x) :
    ∃ H : Finset V, Marked e k L x H := by
  obtain ⟨H, h, hst⟩ := Marking.exists_stable hk hL hb hs hm
  refine ⟨H, h.assigned hk hu hs hh, h.2.1, hst.single hu, ?_,
    hst.separate hu, hst.near hu, hst.incident hu, ?_⟩
  · apply le_trans _ (hi H h.2.1)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi'
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi').2.2⟩
  · intro v hv
    exact le_of_not_gt fun hgt => hv (h.1 (mem_filter.mpr ⟨mem_univ _, hgt⟩))

end RandomQSAT
