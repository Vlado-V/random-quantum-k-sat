/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QRefreshDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite averaging on the event of good data -/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k P : ℕ}

namespace Refresh

open scoped Classical
variable {Ω Y : Type} [Fintype Ω] [Fintype Y] {a : ℝ}

lemma avg_le (f : Y → ℝ) (ha : 0 ≤ a) (h : ∀ y, f y ≤ a) :
    (∑ y, f y) / (Fintype.card Y : ℝ) ≤ a := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simpa only [Fintype.card_eq_zero, Nat.cast_zero, div_zero] using ha
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun y _ => h y)

lemma avg_le_qprob_add (E : Y → Prop) (f : Y → ℝ) (ha : 0 ≤ a)
    (h₁ : ∀ y, f y ≤ 1) (h₂ : ∀ y, ¬ E y → f y ≤ a) :
    (∑ y, f y) / (Fintype.card Y : ℝ) ≤ qprob E + a := by
  rw [qprob_eq_sum, add_comm, ← sub_le_iff_le_add, ← sub_div, ← sum_sub_distrib]
  apply avg_le _ ha
  intro y
  by_cases h : E y
  · rw [ite_eq_left h]
    exact (sub_nonpos.mpr (h₁ y)).trans ha
  · rw [ite_eq_right h, sub_zero]
    exact h₂ y h

lemma gated_swap (G : Ω → Prop) (f : Ω → Y → ℝ) :
    (∑ w, if G w then (∑ y, f w y) / (Fintype.card Y : ℝ) else 0) / (Fintype.card Ω : ℝ) =
    (∑ y, (∑ w, if G w then f w y else 0) / (Fintype.card Ω : ℝ)) / (Fintype.card Y : ℝ) := by
  have he (w : Ω) : (if G w then (∑ y, f w y) / (Fintype.card Y : ℝ) else 0) =
      (∑ y, if G w then f w y else 0) / (Fintype.card Y : ℝ) := by
    by_cases h : G w <;> simp [h]
  simp_rw [he, ← Finset.sum_div]
  rw [sum_comm, div_right_comm]

lemma gated_qprob (G : Ω → Prop) (F : Ω → Y → Prop) :
    (∑ w, if G w then qprob (F w) else 0) / (Fintype.card Ω : ℝ) =
      (∑ y, qprob (fun w => G w ∧ F w y)) / (Fintype.card Y : ℝ) := by
  simp_rw [qprob_eq_sum]
  rw [gated_swap G (fun w y => if F w y then 1 else 0)]
  simp only [ite_and]

lemma gated_markov (G : Ω → Prop) (f : Ω → ℝ) (hf : ∀ w, 0 ≤ f w)
    (ha : 0 < a) (h : (∑ w, if G w then f w else 0) / (Fintype.card Ω : ℝ) ≤ a * a) :
    qprob G - a ≤ qprob (fun w => G w ∧ f w ≤ a) := by
  let g := fun w => if G w then f w else 0
  have hg (w) : 0 ≤ g w := by unfold g; split <;> simp [hf]
  have hm : qprob (fun w => a ≤ g w) ≤ a :=
    (qprob_markov g hg ha).trans ((div_le_iff₀ ha).mpr h)
  rw [sub_le_iff_le_add]
  refine le_trans (qprob_mono (Q := fun w => (G w ∧ f w ≤ a) ∨ a ≤ g w) ?_)
    ((qprob_or_le _ _).trans (add_le_add_right hm _))
  intro w hw
  rcases le_total (f w) a with h | h
  · exact Or.inl ⟨hw, h⟩
  · exact Or.inr (by simpa only [g, ite_eq_left hw] using h)

end Refresh

end RandomQSAT
end
