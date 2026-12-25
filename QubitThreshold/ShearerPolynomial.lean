/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The weighted independence polynomial of a family of supports

An independent family of labels has pairwise disjoint supports. Marking a
label in such a family and then removing it gives a smaller independent
family which avoids its entire support. This bijection handles both clique
deletion and differentiation of the polynomial.
-/

@[expose] public section

open Finset

namespace QubitThreshold.Shearer

noncomputable section

variable {V I : Type} (e : I → Finset V) (p : I → ℝ)

/-- Independent subfamilies of the indexed supports. -/
def matchings (S : Finset I) : Finset (Finset I) := by
  classical
  exact S.powerset.filter fun T => (T : Set I).PairwiseDisjoint e

@[simp]
theorem mem_matchings {S T : Finset I} :
    T ∈ matchings e S ↔ T ⊆ S ∧ (T : Set I).PairwiseDisjoint e := by
  classical
  simp only [matchings, mem_filter, mem_powerset]

/-- Evaluation of the independence polynomial at activities `-t * p i`. -/
def Z (S : Finset I) (t : ℝ) : ℝ :=
  ∑ T ∈ matchings e S, ∏ i ∈ T, -t * p i

@[simp]
theorem Z_empty (t : ℝ) : Z e p ∅ t = 1 := by
  classical
  have h : matchings e (∅ : Finset I) = {∅} := by
    ext T
    simp only [mem_matchings, subset_empty, mem_singleton]
    exact ⟨And.left, fun ht => ⟨ht, by simp [ht]⟩⟩
  simp [Z, h]

@[simp]
theorem Z_zero (S : Finset I) : Z e p S 0 = 1 := by
  classical
  unfold Z
  rw [sum_eq_single_of_mem (∅ : Finset I) (by simp)]
  · simp
  · intro T _ hT
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hT
    exact prod_eq_zero hi (by simp)

variable [DecidableEq V]

/-- Labels whose supports avoid the set of vertices `B`. -/
def avoid (S : Finset I) (B : Finset V) : Finset I :=
  S.filter fun j => Disjoint (e j) B

@[simp]
theorem mem_avoid {S : Finset I} {B : Finset V} {j : I} :
    j ∈ avoid e S B ↔ j ∈ S ∧ Disjoint (e j) B := by
  exact mem_filter

theorem avoid_subset (S : Finset I) (B : Finset V) : avoid e S B ⊆ S :=
  filter_subset _ _

theorem avoid_insert (S : Finset I) (B : Finset V) (v : V) :
    avoid e S (insert v B) = avoid e (avoid e S {v}) B := by
  ext i
  simp only [mem_avoid, disjoint_insert_right, disjoint_singleton_right, and_assoc]

@[simp]
theorem avoid_empty (S : Finset I) : avoid e S ∅ = S := by
  ext i
  simp

variable [DecidableEq I]

theorem avoid_subset_erase (S : Finset I) {i : I} (hi : (e i).Nonempty) :
    avoid e S (e i) ⊆ S.erase i := by
  obtain ⟨v, hv⟩ := hi
  apply subset_erase.mpr
  refine ⟨avoid_subset _ _ _, fun h => ?_⟩
  exact disjoint_left.mp (mem_avoid e |>.mp h).2 hv hv

/-- Mark an index of a matching and then erase it. -/
theorem sum_marked (S : Finset I) (he : ∀ i ∈ S, (e i).Nonempty)
    (F : I → Finset I → ℝ) :
    (∑ T ∈ matchings e S, ∑ i ∈ T, F i (T.erase i)) =
      ∑ i ∈ S, ∑ T ∈ matchings e (avoid e S (e i)), F i T := by
  calc
    _ = ∑ T ∈ matchings e S, ∑ i ∈ S, if i ∈ T then F i (T.erase i) else 0 := by
      refine sum_congr rfl fun T hT => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ((mem_matchings e).mp hT).1]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter]
      have hn : ∀ T ∈ matchings e (avoid e S (e i)), i ∉ T := by
        intro T hT
        exact (subset_erase.mp (((mem_matchings e).mp hT).1.trans
          (avoid_subset_erase e S (he i hi)))).2
      refine sum_bij' (fun T _ => T.erase i) (fun U _ => insert i U) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        obtain ⟨hTm, hiT⟩ := mem_filter.mp hT
        obtain ⟨hsub, hpair⟩ := (mem_matchings e).mp hTm
        refine (mem_matchings e).mpr ⟨?_, ?_⟩
        · intro j hj
          obtain ⟨hne, hjT⟩ := mem_erase.mp hj
          exact (mem_avoid e).mpr ⟨hsub hjT, hpair hjT hiT hne⟩
        · intro j hj k hk hne
          exact hpair (erase_subset _ _ hj) (erase_subset _ _ hk) hne
      · intro U hU
        obtain ⟨hsub, hpair⟩ := (mem_matchings e).mp hU
        refine mem_filter.mpr ⟨(mem_matchings e).mpr ⟨insert_subset hi
          (hsub.trans (avoid_subset e _ _)), ?_⟩, mem_insert_self _ _⟩
        rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (show i ∉ (U : Set I) from hn U hU)]
        exact ⟨hpair, fun j hj => ((mem_avoid e).mp (hsub hj)).2.symm⟩
      · exact fun T hT => insert_erase (mem_filter.mp hT).2
      · exact fun U hU => erase_insert (hn U hU)
      · exact fun _ _ => rfl

omit [DecidableEq V] in
theorem matchings_sdiff (S C : Finset I) :
    matchings e (S \ C) = (matchings e S).filter fun T => Disjoint T C := by
  ext T
  simp only [mem_filter, mem_matchings, disjoint_left]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨⟨fun i hi => (mem_sdiff.mp (h hi)).1, hp⟩, fun i hi => (mem_sdiff.mp (h hi)).2⟩
  · rintro ⟨⟨h, hp⟩, hd⟩
    exact ⟨fun i hi => mem_sdiff.mpr ⟨h hi, hd hi⟩, hp⟩

/-- A matching contains at most one member of a clique. -/
theorem Z_clique (S C : Finset I) (hC : C ⊆ S)
    (hcl : ∀ i ∈ C, ∀ j ∈ C, ¬ Disjoint (e i) (e j))
    (he : ∀ i ∈ S, (e i).Nonempty) (t : ℝ) :
    Z e p S t = Z e p (S \ C) t -
      ∑ i ∈ C, t * p i * Z e p (avoid e S (e i)) t := by
  let f (T : Finset I) := ∏ j ∈ T, -t * p j
  let F (i : I) (T : Finset I) := if i ∈ C then (-t * p i) * f T else 0
  have htrim : Z e p (S \ C) t = ∑ T ∈ matchings e S, if Disjoint T C then f T else 0 := by
    rw [Z, matchings_sdiff, sum_filter]
  have hsum : Z e p S t - Z e p (S \ C) t =
      -(∑ i ∈ C, t * p i * Z e p (avoid e S (e i)) t) := by
    calc
      _ = ∑ T ∈ matchings e S, ∑ i ∈ T, F i (T.erase i) := by
        rw [htrim, Z, ← sum_sub_distrib]
        refine sum_congr rfl fun T hT => ?_
        by_cases hd : Disjoint T C
        · rw [ite_eq_left hd]
          change f T - f T = _
          rw [sub_self]
          exact (sum_eq_zero (fun i hi => ite_eq_right (disjoint_left.mp hd hi))).symm
        · obtain ⟨i, hiT, hiC⟩ := not_disjoint_iff.mp hd
          rw [ite_eq_right hd, sub_zero, sum_eq_single_of_mem i hiT]
          · unfold F f
            rw [ite_eq_left hiC, mul_prod_erase T (fun j => -t * p j) hiT]
          · intro j hjT hji
            have hjC : j ∉ C := fun hj =>
              hji (((mem_matchings e).mp hT).2.elim hjT hiT (hcl j hj i hiC))
            exact ite_eq_right hjC
      _ = _ := by
        rw [sum_marked e S he F, ← sum_neg_distrib]
        have hfilter : C = S.filter (fun i => i ∈ C) := by
          rw [filter_mem_eq_inter, inter_eq_right.mpr hC]
        conv_rhs => rw [hfilter, sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ C
        · simp only [F, hi, ite_true, mul_sum, Z, f, neg_mul, sum_neg_distrib]
        · simp [F, hi]
  exact (sub_eq_iff_eq_add.mp hsum).trans (by ring)

theorem Z_delete (S : Finset I) (he : ∀ i ∈ S, (e i).Nonempty) (t : ℝ)
    {i : I} (hi : i ∈ S) :
    Z e p S t = Z e p (S.erase i) t - t * p i * Z e p (avoid e S (e i)) t := by
  have hcl : ∀ r ∈ ({i} : Finset I), ∀ j ∈ ({i} : Finset I), ¬ Disjoint (e r) (e j) := by
    simp only [mem_singleton, forall_eq]
    obtain ⟨v, hv⟩ := he i hi
    exact fun hd => disjoint_left.mp hd hv hv
  simpa only [sdiff_singleton_eq_erase, sum_singleton] using
    Z_clique e p S {i} (singleton_subset_iff.mpr hi) hcl he t

end
end QubitThreshold.Shearer
