/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingSplit

/-!
# Joining independent samples with a conditional upper bound
-/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT

variable {A B : Type} {m b : ℕ}

/-- Indices in the first and second batches of the combined sample. -/
def batchIndex (hmb : m ≤ b) : Fin m ⊕ Fin (b-m) ≃ Fin b :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmb))

def joinSample (hmb : m ≤ b) (w : Fin m → A) (v : Fin (b-m) → A) : Fin b → A :=
  Sum.elim w v ∘ (batchIndex hmb).symm

@[simp] theorem joinSample_inl (hmb : m ≤ b) (w : Fin m → A) (v : Fin (b-m) → A) (i : Fin m) :
    joinSample hmb w v (batchIndex hmb (Sum.inl i)) = w i := by
  simp [joinSample]

@[simp] theorem joinSample_inr (hmb : m ≤ b) (w : Fin m → A) (v : Fin (b-m) → A) (i : Fin (b-m)) :
    joinSample hmb w v (batchIndex hmb (Sum.inr i)) = v i := by
  simp [joinSample]

variable [Fintype A] [Fintype B]

theorem qprob_joinSample (hmb : m ≤ b) (P : (Fin b → A) → Prop) :
    qprob (fun t : (Fin m → A) × (Fin (b-m) → A) => P (joinSample hmb t.1 t.2)) = qprob P := by
  let e := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin (b-m)) A).symm.trans
    (Equiv.arrowCongr (batchIndex hmb) (Equiv.refl A))
  exact qprob_equiv e P

/-- Bound by the probability of a bad history plus a uniform failure bound
conditional on any good history. -/
theorem qprob_product_le (G : A → Prop) (P : A → B → Prop) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, G a → qprob (P a) ≤ c) :
    qprob (fun t : A × B => P t.1 t.2) ≤ qprob (fun a => ¬ G a) + c := by
  classical
  rw [qprob_product, qprob_eq_sum (fun a => ¬ G a)]
  have hu (a : A) : qprob (P a) ≤ (if ¬ G a then 1 else 0) + c := by
    by_cases ha : G a
    · simpa [ha] using h a ha
    · simpa [ha] using (qprob_le_one (P a)).trans (le_add_of_nonneg_right hc)
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun a _ => hu a) (by positivity)) ?_
  rw [sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  by_cases hA : Fintype.card A = 0
  · simpa [hA] using hc
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hA)]

theorem qprob_joinSample_le (hmb : m ≤ b) (G : (Fin m → A) → Prop)
    (P : (Fin b → A) → Prop) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, G w → qprob (fun v => P (joinSample hmb w v)) ≤ c) :
    qprob P ≤ qprob (fun w => ¬ G w) + c := by
  rw [← qprob_joinSample hmb P]
  exact qprob_product_le G (fun w v => P (joinSample hmb w v)) hc h

end RandomQSAT
