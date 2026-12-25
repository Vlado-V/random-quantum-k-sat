/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QIncidenceDefs

/-!
# Shearer ratios with incidence weights

Deleting the first site of a clause removes the clause itself. Every
subsequent site deletion can therefore use the smaller bound available
in the absence of that clause. We prove positivity and both site bounds
simultaneously on all subfamilies.
-/

@[expose] public section

namespace RandomQSAT

open QubitThreshold Finset

variable {V I : Type} [DecidableEq V] [DecidableEq I]

open QubitThreshold.Shearer

/-- Site-removal bounds for an active subfamily. -/
structure IncidenceRatios (e : I → Finset V) (p : I → ℝ) (A : Finset I)
    (t : ℝ) (a : V → ℝ) (b : V → I → ℝ) (S : Finset I) : Prop where
  pos : 0 < Z e p S t
  site : ∀ v, Z e p (avoid e S {v}) t ≤ Z e p S t * a v
  omitted : ∀ i ∈ A, i ∉ S → ∀ v ∈ e i, Z e p (avoid e S {v}) t ≤ Z e p S t * b v i

namespace IncidenceBound

variable {e : I → Finset V} {p : I → ℝ} {A : Finset I}
    {t : ℝ} {a : V → ℝ} {b : V → I → ℝ}

omit [DecidableEq I] in
private theorem avoid_product (z : Finset I → ℝ) (s : V → ℝ) (T : Finset I)
    (B : Finset V) (hs : ∀ v ∈ B, 0 ≤ s v)
    (h : ∀ U ⊆ T, ∀ v ∈ B, z (avoid e U {v}) ≤ z U * s v) :
    z (avoid e T B) ≤ z T * ∏ v ∈ B, s v := by
  induction B using Finset.induction_on generalizing T with
  | empty => simp
  | @insert v B hv ih =>
    have hs' : ∀ w ∈ B, 0 ≤ s w := fun w hw => hs w (mem_insert_of_mem hw)
    rw [avoid_insert, prod_insert hv]
    calc
      _ ≤ z (avoid e T {v}) * ∏ w ∈ B, s w :=
        ih _ hs' (fun U hU w hw => h U (hU.trans (avoid_subset e T _)) w (mem_insert_of_mem hw))
      _ ≤ (z T * s v) * ∏ w ∈ B, s w :=
        mul_le_mul_of_nonneg_right (h T Subset.rfl v (mem_insert_self _ _)) (prod_nonneg hs')
      _ = _ := mul_assoc _ _ _

/-- Once the clique at `v` has been removed, the clause `i` is absent. -/
private theorem after_first (H : IncidenceBound e p A t a b)
    (S : Finset I) {i : I} (hi : i ∈ A) {v : V} (hv : v ∈ e i)
    (h : ∀ U ⊆ avoid e S {v}, IncidenceRatios e p A t a b U) :
    Z e p (avoid e S (e i)) t ≤
      Z e p (avoid e S {v}) t * ∏ w ∈ (e i).erase v, b w i := by
  have heq : avoid e S (e i) = avoid e (avoid e S {v}) ((e i).erase v) := by
    rw [← avoid_insert e S ((e i).erase v) v, insert_erase hv]
  rw [heq]
  refine avoid_product (fun U => Z e p U t) (fun w => b w i) _ _ ?_ ?_
  · exact fun w hw => zero_le_one.trans (H.incidence i hi w (mem_of_mem_erase hw))
  intro U hU w hw
  have hiU : i ∉ U := fun hmem => disjoint_singleton_right.mp ((mem_avoid e).mp (hU hmem)).2 hv
  exact (h U hU).omitted i hi hiU w (mem_of_mem_erase hw)

private theorem clique_step (H : IncidenceBound e p A t a b)
    (he : ∀ i ∈ A, (e i).Nonempty) (hp : ∀ i ∈ A, 0 ≤ p i)
    (ht : 0 ≤ t) (S : Finset I) (hS : S ⊆ A)
    (ih : ∀ T ⊂ S, T ⊆ A → IncidenceRatios e p A t a b T)
    (v : V) (hv : ∃ i ∈ S, v ∈ e i) {r : ℝ} (hr : 1 ≤ r)
    (hl : (∑ j ∈ S.filter (fun j => v ∈ e j),
      t * p j * ∏ w ∈ (e j).erase v, b w j) ≤ 1 - 1 / r) :
    0 < Z e p S t ∧ Z e p (avoid e S {v}) t ≤ Z e p S t * r := by
  let C := S.filter (fun i => v ∈ e i)
  let P := avoid e S {v}
  have hP : P ⊂ S := by
    obtain ⟨i, hi, hvi⟩ := hv
    exact (ssubset_iff_of_subset (avoid_subset e S {v})).mpr
      ⟨i, hi, fun h => disjoint_singleton_right.mp ((mem_avoid e).mp h).2 hvi⟩
  have hprev (U : Finset I) (hU : U ⊆ P) : IncidenceRatios e p A t a b U :=
    ih U (Finset.ssubset_of_subset_of_ssubset hU hP) (hU.trans (hP.1.trans hS))
  have hpos := (hprev P Subset.rfl).pos
  have hsum :
      ∑ i ∈ C, t * p i * Z e p (avoid e S (e i)) t ≤
        (1 - 1 / r) * Z e p P t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hpos.le)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hiS, hvi⟩ := mem_filter.mp hi
    rw [mul_assoc (t * p i), mul_comm _ (Z e p P t)]
    exact mul_le_mul_of_nonneg_left (H.after_first S (hS hiS) hvi hprev)
      (mul_nonneg ht (hp i (hS hiS)))
  have hcl : ∀ i ∈ C, ∀ j ∈ C, ¬ Disjoint (e i) (e j) :=
    fun _ hi _ hj hd =>
      disjoint_left.mp hd (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hC : S \ C = P := by
    ext i
    by_cases hi : i ∈ S <;> simp [C, P, hi]
  have hlow : Z e p P t / r ≤ Z e p S t := by
    calc
      _ = Z e p P t - (1 - 1 / r) * Z e p P t := by ring
      _ ≤ Z e p P t - ∑ i ∈ C, t * p i * Z e p (avoid e S (e i)) t :=
        sub_le_sub_left hsum _
      _ = Z e p S t := by
        rw [Z_clique e p S C (filter_subset _ _) hcl (fun i hi => he i (hS hi)) t, hC]
  have hr' : 0 < r := zero_lt_one.trans_le hr
  exact ⟨(div_pos hpos hr').trans_le hlow, (div_le_iff₀ hr').mp hlow⟩

/-- The activity bounds imply positivity and both site-removal bounds
on every subfamily, including those missing a specified active clause. -/
theorem ratios (H : IncidenceBound e p A t a b)
    (he : ∀ i ∈ A, (e i).Nonempty) (hp : ∀ i ∈ A, 0 ≤ p i) (ht : 0 ≤ t)
    (S : Finset I) (hS : S ⊆ A) : IncidenceRatios e p A t a b S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hnn (v : V) (i : I) (hi : i ∈ A) :
        0 ≤ t * p i * ∏ w ∈ (e i).erase v, b w i :=
      mul_nonneg (mul_nonneg ht (hp i hi))
        (prod_nonneg fun w hw => zero_le_one.trans (H.incidence i hi w (mem_of_mem_erase hw)))
    have hfull (v : V) :
        (∑ j ∈ S.filter (fun j => v ∈ e j),
          t * p j * ∏ w ∈ (e j).erase v, b w j) ≤ 1 - 1 / a v := by
      refine le_trans ?_ (H.full v)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS)
        fun i hi _ => hnn v i (mem_filter.mp hi).1
    have hpos : 0 < Z e p S t := by
      rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · simp [h]
      · obtain ⟨v, hv⟩ := he i (hS hi)
        exact (H.clique_step he hp ht S hS ih v ⟨i, hi, hv⟩ (H.site v) (hfull v)).1
    have hstep (v : V) {r : ℝ} (hr : 1 ≤ r)
        (hl : (∑ j ∈ S.filter (fun j => v ∈ e j),
          t * p j * ∏ w ∈ (e j).erase v, b w j) ≤ 1 - 1 / r) :
        Z e p (avoid e S {v}) t ≤ Z e p S t * r := by
      by_cases hv : ∃ i ∈ S, v ∈ e i
      · exact (H.clique_step he hp ht S hS ih v hv hr hl).2
      have hsame : avoid e S {v} = S := by
        ext i
        rw [mem_avoid, disjoint_singleton_right]
        exact ⟨And.left, fun hi => ⟨hi, fun hv' => hv ⟨i, hi, hv'⟩⟩⟩
      rw [hsame]
      exact le_mul_of_one_le_right hpos.le hr
    refine ⟨hpos, fun v => hstep v (H.site v) (hfull v), ?_⟩
    intro i hi hiS v hv
    apply hstep v (H.incidence i hi v hv)
    refine le_trans ?_ (H.omitted i hi v hv)
    exact sum_le_sum_of_subset_of_nonneg
      (subset_erase.mpr ⟨filter_subset_filter _ hS, fun hi' => hiS (mem_filter.mp hi').1⟩)
      fun j hj _ => hnn v j (mem_filter.mp (mem_of_mem_erase hj)).1

/-- Bound the ratio for a whole support with any choice of first vertex. -/
theorem support (H : IncidenceBound e p A t a b)
    (he : ∀ i ∈ A, (e i).Nonempty) (hp : ∀ i ∈ A, 0 ≤ p i) (ht : 0 ≤ t)
    {i : I} (hi : i ∈ A) {v : V} (hv : v ∈ e i) :
    Z e p (avoid e A (e i)) t ≤ Z e p A t * (a v * ∏ w ∈ (e i).erase v, b w i) := by
  have hprev (U : Finset I) (hU : U ⊆ avoid e A {v}) :=
    H.ratios he hp ht U (hU.trans (avoid_subset _ _ _))
  refine (H.after_first A hi hv hprev).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((H.ratios he hp ht A Subset.rfl).site v)
    (prod_nonneg fun w hw => zero_le_one.trans (H.incidence i hi w (mem_of_mem_erase hw)))

end IncidenceBound

end RandomQSAT
