/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QBitsAvoid
public import QubitThreshold.QQueryMoment

/-! # Avoiding queries chosen by an independent part of the sample

After observing the bits outside a reserved set, the probability that
every bit of a selected subfamily of the reserved set is absent is the
exponential of minus its total arrival rate. The shortfall estimate can
therefore use queries chosen from certificates on the other sites.
-/

@[expose] public section

open Finset
open scoped Classical
namespace RandomQSAT

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem mass_split_outside (p : Finset α → ℝ) (A : Finset α) (P : Finset α → Prop) :
    mass p P = ∑ X, mass p (fun S => S \ A = X ∧ P S) := by
  simp only [mass_eq_sum]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_eq_single (S \ A)]
  · simp
  · intro X hX
    simp [Ne.symm hX]

/-- The query is chosen from the bits outside `A`, and all its coordinates
belong to `A`. This estimate includes the requirement on its intensity in
the event, so the bound does not require a deterministic intensity. -/
theorem mass_bits_slice (b : α → ℝ) (hb : ∀ a, 0 ≤ b a) {t : ℝ} (ht : 0 ≤ t)
    (z : ℝ) (A : Finset α) (Q : Finset α → Finset α) (hQ : ∀ S, Q S ⊆ A) :
    mass (bits b t) (fun S => z ≤ t * ∑ a ∈ Q (S \ A), b a ∧ Disjoint S (Q (S \ A))) ≤
      Real.exp (-z) := by
  have hp := isLaw_bits b hb ht
  let R := fun X S : Finset α => S \ A = X
  have hR (X S S' : Finset α) (ha : ∀ a ∉ Q X, a ∈ S ↔ a ∈ S') :
      R X S ↔ R X S' := by
    have h : S \ A = S' \ A := by
      ext a
      by_cases hm : a ∈ A
      · simp [hm]
      · simp only [mem_sdiff, ha a (fun h => hm (hQ X h))]
    unfold R
    rw [h]
  have hsum : ∑ X, mass (bits b t) (R X) = 1 := by
    simpa only [R, and_true] using
      (mass_split_outside (bits b t) A (fun _ => True)).symm.trans (mass_true hp)
  rw [mass_split_outside _ A]
  refine le_trans (b := ∑ X, Real.exp (-z) * mass (bits b t) (R X)) (sum_le_sum ?_) ?_
  · intro X _
    by_cases hz : z ≤ t * ∑ a ∈ Q X, b a
    · refine le_trans (b := mass (bits b t) (fun S => R X S ∧ Disjoint S (Q X))) ?_ ?_
      · refine mass_mono hp fun S h => ⟨h.1, ?_⟩
        rw [← h.1]
        exact h.2.2
      rw [mass_bits_avoid b t (R X) (Q X) (hR X)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hz)) (mass_nonneg hp _)
    · rw [mass_eq_zero]
      · exact mul_nonneg (Real.exp_pos _).le (mass_nonneg hp _)
      · intro S h
        exact False.elim (hz (h.1 ▸ h.2.1))
  · rw [← mul_sum, hsum, mul_one]

end RandomQSAT
