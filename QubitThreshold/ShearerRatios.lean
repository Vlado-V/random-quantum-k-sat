/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.ShearerPolynomial

/-!
# Clique bounds and comparison with relative dimensions

We bound the change in the independence polynomial when all labels
meeting one vertex are removed. Single-label deletions then compare the
polynomial to any system of relative dimensions satisfying Shearer's
deletion inequality.
-/

@[expose] public section

open Finset

namespace QubitThreshold.Shearer

noncomputable section

variable {V I : Type} (e : I → Finset V) [DecidableEq V]

/-- Remove all cliques through the vertices of a set, one at a time. -/
theorem avoid_many (z : Finset I → ℝ) {a : ℝ} (ha : 0 ≤ a) (T : Finset I)
    (h : ∀ U ⊆ T, ∀ v, z (avoid e U {v}) ≤ z U * a) (B : Finset V) :
    z (avoid e T B) ≤ z T * a ^ B.card := by
  induction B using Finset.induction_on generalizing T with
  | empty => simp
  | @insert v B hv ih =>
    rw [avoid_insert, card_insert_of_notMem hv, pow_succ]
    calc
      _ ≤ z (avoid e T {v}) * a ^ B.card :=
        ih _ (fun U hU => h U (hU.trans (avoid_subset e T _)))
      _ ≤ (z T * a) * a ^ B.card :=
        mul_le_mul_of_nonneg_right (h T Subset.rfl v) (pow_nonneg ha _)
      _ = _ := by ring

variable [DecidableEq I] (p : I → ℝ) (A : Finset I)

private theorem sdiff_site (S : Finset I) (v : V) :
    S \ S.filter (fun i => v ∈ e i) = avoid e S {v} := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- The positivity and site-removal bounds hold simultaneously on all
subfamilies of the active labels. -/
theorem Z_bounds {k : ℕ} {y t a : ℝ}
    (he : ∀ i ∈ A, (e i).Nonempty) (hcard : ∀ i ∈ A, (e i).card ≤ k)
    (hp : ∀ i ∈ A, 0 ≤ p i)
    (hload : ∀ v, (∑ i ∈ A.filter (fun i => v ∈ e i), p i) ≤ y / k)
    (ht : 0 ≤ t) (ha : 1 ≤ a) (hs : 1 / a ≤ 1 - t * (y / k) * a ^ (k - 1))
    (S : Finset I) (hS : S ⊆ A) :
    0 < Z e p S t ∧ ∀ v, Z e p (avoid e S {v}) t ≤ Z e p S t * a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hstep (v : V) (hv : ∃ i ∈ S, v ∈ e i) :
        0 < Z e p S t ∧ Z e p (avoid e S {v}) t ≤ Z e p S t * a := by
      let C := S.filter (fun i => v ∈ e i)
      let P := avoid e S {v}
      have hP : P ⊂ S := by
        obtain ⟨i, hi, hvi⟩ := hv
        exact (ssubset_iff_of_subset (avoid_subset e S {v})).mpr
          ⟨i, hi, fun h => disjoint_singleton_right.mp ((mem_avoid e).mp h).2 hvi⟩
      have hpos : 0 < Z e p P t := (ih P hP (hP.1.trans hS)).1
      have hC : (∑ i ∈ C, p i) ≤ y / k := by
        apply le_trans _ (hload v)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS)
          (fun i hi _ => hp i (mem_filter.mp hi).1)
      have hb (i : I) (hi : i ∈ C) :
          Z e p (avoid e S (e i)) t ≤ Z e p P t * a ^ (k - 1) := by
        obtain ⟨hiS, hvi⟩ := mem_filter.mp hi
        have heq : avoid e S (e i) = avoid e P ((e i).erase v) := by
          rw [← avoid_insert e S ((e i).erase v) v, insert_erase hvi]
        rw [heq]
        have hrem (U : Finset I) (hU : U ⊆ P) :
            ∀ w, Z e p (avoid e U {w}) t ≤ Z e p U t * a :=
          (ih U (Finset.ssubset_of_subset_of_ssubset hU hP) (hU.trans (hP.1.trans hS))).2
        apply le_trans (avoid_many e (fun B => Z e p B t) ha'.le P hrem _)
        apply mul_le_mul_of_nonneg_left _ hpos.le
        apply pow_le_pow_right₀ ha
        rw [card_erase_of_mem hvi]
        exact Nat.sub_le_sub_right (hcard i (hS hiS)) 1
      have hsum :
          ∑ i ∈ C, t * p i * Z e p (avoid e S (e i)) t ≤
            t * (y / k) * a ^ (k - 1) * Z e p P t := by
        calc
          _ ≤ ∑ i ∈ C, t * p i * (Z e p P t * a ^ (k - 1)) :=
            sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hb i hi)
              (mul_nonneg ht (hp i (hS (mem_filter.mp hi).1)))
          _ = t * (∑ i ∈ C, p i) * a ^ (k - 1) * Z e p P t := by
            rw [← sum_mul, ← mul_sum]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hC ht) (pow_nonneg ha'.le _)) hpos.le
      have hcl : ∀ i ∈ C, ∀ j ∈ C, ¬ Disjoint (e i) (e j) :=
        fun _ hi _ hj hd =>
          disjoint_left.mp hd (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have hlow : Z e p P t / a ≤ Z e p S t := by
        calc
          _ = (1 / a) * Z e p P t := by ring
          _ ≤ (1 - t * (y / k) * a ^ (k - 1)) * Z e p P t :=
            mul_le_mul_of_nonneg_right hs hpos.le
          _ = Z e p P t - t * (y / k) * a ^ (k - 1) * Z e p P t := by ring
          _ ≤ Z e p P t - ∑ i ∈ C, t * p i * Z e p (avoid e S (e i)) t :=
            sub_le_sub_left hsum _
          _ = Z e p S t := by
            rw [Z_clique e p S C (filter_subset _ _) hcl (fun i hi => he i (hS hi)) t,
              show S \ C = P from sdiff_site e S v]
      exact ⟨lt_of_lt_of_le (div_pos hpos ha') hlow, (div_le_iff₀ ha').mp hlow⟩
    have hpos : 0 < Z e p S t := by
      rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · simp [h]
      · obtain ⟨v, hv⟩ := he i (hS hi)
        exact (hstep v ⟨i, hi, hv⟩).1
    refine ⟨hpos, fun v => ?_⟩
    by_cases hv : ∃ i ∈ S, v ∈ e i
    · exact (hstep v hv).2
    · have hsame : avoid e S {v} = S := by
        ext i
        rw [mem_avoid, disjoint_singleton_right]
        exact ⟨And.left, fun hi => ⟨hi, fun hv' => hv ⟨i, hi, hv'⟩⟩⟩
      rw [hsame]
      exact le_mul_of_one_le_right hpos.le ha

/-- Shearer's deletion inequality makes the quotient by the independence
polynomial monotone on the active subfamilies. -/
theorem ratio_mono (d : Finset I → ℝ)
    (he : ∀ i ∈ A, (e i).Nonempty) (hp : ∀ i ∈ A, 0 ≤ p i)
    (hd : ∀ S ⊆ A, ∀ i ∈ S,
      d (S.erase i) - p i * d (avoid e S (e i)) ≤ d S)
    (hz : ∀ S ⊆ A, 0 < Z e p S 1) (S : Finset I) (hS : S ⊆ A) (T : Finset I) (hT : T ⊆ S) :
    d T / Z e p T 1 ≤ d S / Z e p S 1 := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    rcases hT.eq_or_ssubset with h | h
    · exact le_of_eq (by rw [h])
    obtain ⟨i, hiS, hiT⟩ := exists_of_ssubset h
    let P := S.erase i
    let B := avoid e S (e i)
    have hPA : P ⊆ A := (erase_subset _ _).trans hS
    have hBP : B ⊆ P := avoid_subset_erase e S (he i (hS hiS))
    have hprev := ih P (erase_ssubset hiS) hPA
    have hB : d B ≤ (d P / Z e p P 1) * Z e p B 1 :=
      (div_le_iff₀ (hz B (hBP.trans hPA))).mp (hprev B hBP)
    have hZ : Z e p S 1 = Z e p P 1 - p i * Z e p B 1 := by
      simpa only [one_mul] using Z_delete e p S (fun j hj => he j (hS hj)) 1 hiS
    apply le_trans (hprev T (subset_erase.mpr ⟨hT, hiT⟩))
    apply (le_div_iff₀ (hz S hS)).mpr
    calc
      _ = d P - p i * (d P / Z e p P 1 * Z e p B 1) := by
        rw [hZ, mul_sub, div_mul_cancel₀ _ (hz P hPA).ne']
        ring
      _ ≤ d P - p i * d B := sub_le_sub_left (mul_le_mul_of_nonneg_left hB (hp i (hS hiS))) _
      _ ≤ d S := hd S hS i hiS

/-- The polynomial at time one is a lower bound on the relative dimension. -/
theorem Z_le_dimension (d : Finset I → ℝ)
    (he : ∀ i ∈ A, (e i).Nonempty) (hp : ∀ i ∈ A, 0 ≤ p i)
    (hd0 : d ∅ = 1)
    (hd : ∀ S ⊆ A, ∀ i ∈ S,
      d (S.erase i) - p i * d (avoid e S (e i)) ≤ d S)
    (hz : ∀ S ⊆ A, 0 < Z e p S 1) :
    Z e p A 1 ≤ d A := by
  have h := ratio_mono e p A d he hp hd hz A Subset.rfl ∅ (empty_subset _)
  rw [hd0, Z_empty, one_div_one, le_div_iff₀ (hz A Subset.rfl), one_mul] at h
  exact h

end
end QubitThreshold.Shearer
