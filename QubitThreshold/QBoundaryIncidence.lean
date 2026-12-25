/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QBoundaryActivity
public import QubitThreshold.QIncidenceDefs

/-!
# Incidence bounds after the marked clauses have been removed

At a fixed site we charge one ordinary contribution per incident clause.
There can be at most one additional contribution from an unchanged clause
meeting a different near site, and at most one from a shortened clause.
Omitting that shortened clause therefore restores the ordinary estimate.
-/

@[expose] public section

open QubitThreshold Finset
noncomputable section
namespace RandomQSAT.Boundary

variable {V I : Type} [DecidableEq V] [Fintype I]
    {e : I → Finset V} {H : Finset V} {i j : I} {v : V} {q k : ℕ} {L x t a : ℝ}

variable [DecidableEq I] {S : Finset I}

/-- Unchanged clauses with a near site other than the site being charged. -/
def extra (e : I → Finset V) (H : Finset V) (v : V) (i : I) : Prop :=
  i ∉ boundaryClause e H ∧ ((e i).erase v ∩ nearSites e H).Nonempty

instance extraDecidable (e : I → Finset V) (H : Finset V) (v : V) :
    DecidablePred (extra e H v) := fun _ => by unfold extra; infer_instance

variable [Fintype V]

theorem retained_degree (hm : Marked e k L x H) (h : Budget q k L x t a)
    (hS : S ⊆ (internal e H)ᶜ.filter (fun i => v ∈ e i \ H)) :
    (S.card : ℝ) ≤ (x + margin k L) * L / k := by
  by_cases hv : v ∈ H
  · have hs : S = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (mem_sdiff.mp (mem_filter.mp (hS hi)).2).2 hv
    rw [hs, card_empty, Nat.cast_zero]
    have hx := h.xnonneg
    have hL := h.pos
    unfold margin
    positivity
  apply le_trans _ (hm.degree_le v hv)
  exact Nat.cast_le.mpr (card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp (hS hi)).2).1⟩)

theorem few_extra (hm : Marked e k L x H)
    (hS : S ⊆ (internal e H)ᶜ.filter (fun i => v ∈ e i \ H)) :
    (S.filter (extra e H v)).card ≤ 1 := by
  by_cases hv : v ∈ H ∪ nearSites e H
  · have hs : S.filter (extra e H v) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro i hi
      obtain ⟨hi, hb, he⟩ := mem_filter.mp hi
      obtain ⟨hi, hv'⟩ := mem_filter.mp (hS hi)
      obtain ⟨hvi, hvH⟩ := mem_sdiff.mp hv'
      have hd := ordinary_disjoint hi hb
      exact no_second (hm.near i hd) (mem_inter.mpr ⟨hvi, (mem_union.mp hv).resolve_left hvH⟩)
        he
    simp [hs]
  refine le_trans (card_le_card ?_) (hm.incident v hv)
  intro i hi
  obtain ⟨hi, _, w, hw⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp (hS hi)).2).1, w, ?_⟩
  exact inter_subset_inter_right (erase_subset _ _) hw

theorem few_short (hm : Marked e k L x H)
    (hS : S ⊆ (internal e H)ᶜ.filter (fun i => v ∈ e i \ H)) :
    (S.filter (fun i => i ∈ boundaryClause e H)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨hi, hi'⟩ := mem_filter.mp hi
  obtain ⟨hj, hj'⟩ := mem_filter.mp hj
  exact short_unique hm hi' hj' (mem_filter.mp (hS hi)).2 (mem_filter.mp (hS hj)).2

theorem incidence_term (hm : Marked e k L x H) (hu : ∀ i, (e i).card = k)
    (h : Budget q k L x t a) (hi : i ∈ (internal e H)ᶜ) (hv : v ∈ e i \ H) :
    t * weight e H q L i * (∏ w ∈ (e i \ H).erase v, factor e H k a w i) ≤
      regular k L t a + (if extra e H v i then 4 * k * regular k L t a else 0) +
        (if i ∈ boundaryClause e H then sliced q k L t a else 0) := by
  have hc := h.regular_nonneg
  by_cases hb : i ∈ boundaryClause e H
  · have hne : ¬extra e H v i := fun he => he.1 hb
    rw [weight, ite_eq_left hb, short_prod hm hu hb hv, ite_eq_right hne, ite_eq_left hb,
      add_zero]
    exact le_add_of_nonneg_left hc
  have hd := ordinary_disjoint hi hb
  have he := sdiff_eq_self_of_disjoint hd
  have hs : ((e i).erase v).card = k - 1 := by
    rw [card_erase_of_mem (mem_sdiff.mp hv).1, hu]
  rw [weight, ite_eq_right hb, ite_eq_right hb, add_zero, ordinary_prod hb, he]
  by_cases hx : extra e H v i
  · rw [ite_eq_left hx]
    apply le_trans _ (le_add_of_nonneg_left hc)
    have hnear := (card_le_card (inter_subset_inter_right
      (erase_subset v (e i)))).trans (hm.near i hd)
    have hp := site_prod_le h hnear
    rw [hs] at hp
    apply (mul_le_mul_of_nonneg_left hp (mul_nonneg h.tunit.1 (one_div_nonneg.mpr h.pos.le))).trans
    exact le_of_eq (by unfold regular; ring)
  · have hn : ¬ ((e i).erase v ∩ nearSites e H).Nonempty := fun hne => hx ⟨hb, hne⟩
    rw [ite_eq_right hx, add_zero, site_prod_of_empty k a hn, hs]
    exact le_rfl

/-- Bound a local sum on any subset of the incident clauses. The parameter
`u` may drop to the smaller factor precisely when no shortened clause remains. -/
theorem local_sum {u : ℝ} (hm : Marked e k L x H) (hu : ∀ i, (e i).card = k)
    (h : Budget q k L x t a)
    (hS : S ⊆ (internal e H)ᶜ.filter (fun i => v ∈ e i \ H))
    (hau : a ≤ u) (huA : ∀ i ∈ S, i ∈ boundaryClause e H → u = 4 * k) :
    (∑ i ∈ S, t * weight e H q L i * ∏ w ∈ (e i \ H).erase v, factor e H k a w i) ≤
      1 - 1 / u := by
  refine (sum_le_sum fun i hi => incidence_term hm hu h (mem_filter.mp (hS hi)).1
    (mem_filter.mp (hS hi)).2).trans ?_
  simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have h1 := h.regular_sum (retained_degree hm h hS)
    (by exact_mod_cast few_extra hm hS :
      ((S.filter (extra e H v)).card : ℝ) ≤ 1)
  by_cases hb : (S.filter fun i => i ∈ boundaryClause e H).Nonempty
  · obtain ⟨i, hi⟩ := hb
    obtain ⟨hi, hbi⟩ := mem_filter.mp hi
    rw [huA _ hi hbi]
    apply (add_le_add h1 (h.sliced_sum (by exact_mod_cast few_short hm hS :
      ((S.filter fun i => i ∈ boundaryClause e H).card : ℝ) ≤ 1))).trans
    exact le_of_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hb, card_empty, Nat.cast_zero, zero_mul, add_zero]
    exact h1.trans (sub_le_sub_left (one_div_le_one_div_of_le h.apos hau) _)

theorem incidence (hm : Marked e k L x H) (hu : ∀ i, (e i).card = k)
    (h : Budget q k L x t a) :
    IncidenceBound (fun i => e i \ H) (weight e H q L) (internal e H)ᶜ t
      (site (nearSites e H) k a) (factor e H k a) := by
  have hs (v) : a ≤ site (nearSites e H) k a v := by
    unfold site
    split
    · exact h.upper
    · exact le_rfl
  have hf (v i) : a ≤ factor e H k a v i := by
    unfold factor
    split
    · exact le_rfl
    · exact hs v
  refine ⟨fun v => h.lower.trans (hs v), fun i _ v _ => h.lower.trans (hf v i), ?_, ?_⟩
  · intro v
    refine local_sum hm hu h (Subset.refl _) (hs v) ?_
    intro i hi hb
    exact ite_eq_left (near_of_short hb (mem_filter.mp hi).2)
  · intro i _ v hv
    refine local_sum hm hu h (erase_subset _ _) (hf v i) ?_
    intro j hj hb
    obtain ⟨hne, hs⟩ := mem_erase.mp hj
    have hvj := (mem_filter.mp hs).2
    have hi : i ∉ boundaryClause e H := fun hi => hne (short_unique hm hb hi hvj hv)
    rw [factor, ite_eq_right hi, site, ite_eq_left (near_of_short hb hvj)]

end RandomQSAT.Boundary
end
