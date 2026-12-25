/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Model
public import Mathlib.Algebra.BigOperators.Field

/-!
# Uniform probability on finite sample spaces

The event probability is a ratio of finite counts. The upper bounds apply
also when the sample space is empty. Normalization and complementation
require a nonempty space.
-/

@[expose] public section

open Finset Filter Topology
namespace QubitThreshold

theorem edge_card (n k : ℕ) : Fintype.card (Edge n k) = n.choose k := by
  unfold Edge
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem edge_nonempty {n k : ℕ} (hk : k ≤ n) : Nonempty (Edge n k) :=
  Fintype.card_pos_iff.mp (by rw [edge_card]; exact Nat.choose_pos hk)

variable {Ω I A : Type} [Fintype Ω] {P Q : Ω → Prop}

theorem qprob_eq_sum (P : Ω → Prop) [DecidablePred P] :
    qprob P = (∑ w, if P w then (1:ℝ) else 0) / Fintype.card Ω := by
  unfold qprob
  congr 1
  refine sum_congr rfl fun w _ => ?_
  by_cases h : P w <;> simp [h]

theorem qprob_eq_card_filter (P : Ω → Prop) [DecidablePred P] :
    qprob P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  rw [qprob_eq_sum, sum_boole]

theorem qprob_eq_card (P : Ω → Prop) [DecidablePred P] :
    qprob P = (Fintype.card {w // P w} : ℝ) / Fintype.card Ω := by
  rw [qprob_eq_card_filter, Fintype.card_subtype]

theorem qprob_nonneg (P : Ω → Prop) : 0 ≤ qprob P := by
  classical
  rw [qprob_eq_card_filter]
  positivity

theorem qprob_le_one (P : Ω → Prop) : qprob P ≤ 1 := by
  classical
  rw [qprob_eq_card_filter]
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)

@[simp] theorem qprob_false : qprob (fun _ : Ω => False) = 0 := by
  simp [qprob_eq_sum]

@[simp] theorem qprob_true [Nonempty Ω] : qprob (fun _ : Ω => True) = 1 := by
  rw [qprob_eq_sum]
  simp

theorem qprob_not [Nonempty Ω] (P : Ω → Prop) : qprob (fun w => ¬ P w) = 1 - qprob P := by
  classical
  rw [eq_sub_iff_add_eq, qprob_eq_sum, qprob_eq_sum, ← add_div, ← sum_add_distrib]
  have hi (w : Ω) : (if ¬P w then (1 : ℝ) else 0) + (if P w then 1 else 0) = 1 := by
    by_cases h : P w <;> simp [h]
  simp_rw [hi]
  simp

theorem qprob_mono (h : ∀ w, P w → Q w) : qprob P ≤ qprob Q := by
  classical
  rw [qprob_eq_card_filter, qprob_eq_card_filter]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨mem_univ w, h w (mem_filter.mp hw).2⟩

theorem qprob_congr (h : ∀ w, P w ↔ Q w) : qprob P = qprob Q :=
  congrArg _ (funext fun w => propext (h w))

theorem qprob_or_le (P Q : Ω → Prop) :
    qprob (fun w => P w ∨ Q w) ≤ qprob P + qprob Q := by
  classical
  rw [qprob_eq_sum, qprob_eq_sum, qprob_eq_sum, ← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  by_cases hP : P w <;> by_cases hQ : Q w <;> norm_num [hP, hQ]

theorem qprob_and_ge [Nonempty Ω] (P Q : Ω → Prop) :
    qprob P + qprob Q - 1 ≤ qprob (fun w => P w ∧ Q w) := by
  have h := qprob_or_le (fun w => ¬P w) (fun w => ¬Q w)
  rw [qprob_congr (Q := fun w => ¬(P w ∧ Q w)) (fun w => by tauto),
    qprob_not, qprob_not, qprob_not] at h
  linarith

theorem qprob_eq_zero_iff (P : Ω → Prop) : qprob P = 0 ↔ ∀ w, ¬ P w := by
  classical
  constructor
  · intro h w hw
    have : Nonempty Ω := ⟨w⟩
    have hpos : 0 < (univ.filter P).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
    rw [qprob_eq_card_filter] at h
    exact (div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card Ω : ℝ))).ne' h
  · intro h
    exact (qprob_congr (Q := fun _ => False) fun w => by simp [h w]).trans qprob_false

theorem qprob_exists_mem_le (s : Finset I) (P : I → Ω → Prop) :
    qprob (fun w => ∃ i ∈ s, P i w) ≤ ∑ i ∈ s, qprob (P i) := by
  classical
  simp_rw [qprob_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm (s := s)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  split
  · rename_i h
    obtain ⟨i, hi, hw⟩ := h
    simpa only [ite_eq_left hw] using
      (single_le_sum (f := fun i => if P i w then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hi)
  · exact sum_nonneg fun i _ => by split <;> norm_num

theorem qprob_exists_le [Fintype I] (P : I → Ω → Prop) :
    qprob (fun w => ∃ i, P i w) ≤ ∑ i, qprob (P i) := by
  simpa using qprob_exists_mem_le univ P

theorem qprob_equiv [Fintype A] (e : Ω ≃ A) (P : A → Prop) :
    qprob (fun w => P (e w)) = qprob P := by
  classical
  rw [qprob_eq_sum, qprob_eq_sum, Fintype.card_congr e]
  exact congrArg (· / (Fintype.card A : ℝ)) (e.sum_comp (fun a => if P a then (1:ℝ) else 0))

theorem qprob_le_sum (P : Ω → Prop) (f : Ω → ℝ) (h : ∀ w, 0 ≤ f w) (hp : ∀ w, P w → 1 ≤ f w) :
    qprob P ≤ (∑ w, f w) / Fintype.card Ω := by
  classical
  rw [qprob_eq_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  split
  · exact hp w ‹P w›
  · exact h w

/-- Markov's inequality for the uniform distribution on a finite set. -/
theorem qprob_markov (f : Ω → ℝ) (h : ∀ w, 0 ≤ f w) {t : ℝ} (ht : 0 < t) :
    qprob (fun w => t ≤ f w) ≤ ((∑ w, f w) / Fintype.card Ω) / t := by
  rw [div_right_comm, Finset.sum_div]
  exact qprob_le_sum _ _ (fun w => div_nonneg (h w) ht.le)
    (fun w hw => (one_le_div ht).mpr hw)

end QubitThreshold
