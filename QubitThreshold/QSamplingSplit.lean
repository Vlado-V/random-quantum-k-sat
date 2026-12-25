/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingLaws
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# Removing auxiliary labels and joining two batches

Temporary independent marks on the first batch are useful for constructing
a witness. The second batch can then be sampled independently of both the
first supports and their marks. We remove the auxiliary randomness and
concatenate the two batches in the original support space.
-/

@[expose] public section
open QubitThreshold Filter Topology Finset
namespace RandomQSAT

variable {A B M I : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I] [Fintype M]

theorem qprob_product (P : A → B → Prop) :
    qprob (fun t : A × B => P t.1 t.2) = (∑ a, qprob (P a)) / Fintype.card A := by
  classical
  rw [qprob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_comm,
    ← div_div, Finset.sum_div]
  apply congrArg (fun x => x / (Fintype.card A : ℝ))
  exact sum_congr rfl fun a _ => (qprob_eq_sum _).symm

/-- If success has probability at least `c` above each good first sample,
its unconditional probability is at least `c` times the good probability. -/
theorem qprob_product_ge (G : A → Prop) (P : A → B → Prop) {c : ℝ}
    (h : ∀ a, G a → c ≤ qprob (P a)) :
    c * qprob G ≤ qprob (fun t : A × B => P t.1 t.2) := by
  classical
  rw [qprob_product, qprob_eq_sum, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (by positivity)
  by_cases ha : G a
  · simpa [ha] using h a ha
  · simpa [ha] using qprob_nonneg (P a)

theorem qprob_forget_marks [Nonempty M] (P : (I → A) → Prop) :
    qprob (fun w : I → A × M => P (fun i => (w i).1)) = qprob P := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => M)
  exact (qprob_equiv e (fun t => P t.1)).trans (qprob_left (A := I → M) P)

theorem qprob_forget_marks_prod [Nonempty M] (P : (I → A) → B → Prop) :
    qprob (fun w : (I → A × M) × B => P (fun i => (w.1 i).1) w.2) =
      qprob (fun w : (I → A) × B => P w.1 w.2) := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => M)
  let u : ((I → A × M) × B) ≃ ((I → A) × B) × (I → M) :=
    (Equiv.prodCongr e (Equiv.refl B)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm
  exact (qprob_equiv u (fun t => P t.1.1 t.1.2)).trans
    (qprob_left (A := I → M) (fun t : (I → A) × B => P t.1 t.2))

variable {q r k n m b : ℕ}

/-- A pair of independent support samples gives the law of a single sample
of their total length, with the same joint generic dimension event. -/
theorem jointProb_split_eq (hmb : m ≤ b) (q r n k : ℕ) (P : ℕ → ℕ → Prop) :
    qprob (fun t : (Fin m → Edge n k) × (Fin (b-m) → Edge n k) =>
      P (gDim q r (Sum.elim (supports t.1) (supports t.2)))
        (pDim q r (Sum.elim (supports t.1) (supports t.2)))) =
      jointProb .independent q r k n b P := by
  let u : Fin m ⊕ Fin (b-m) ≃ Fin b := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmb))
  let e := (Equiv.arrowCongr u.symm (Equiv.refl (Edge n k))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [← qprob_equiv e]
  unfold jointProb
  apply qprob_congr
  intro w
  have he : Sum.elim (supports (e w).1) (supports (e w).2) = supports w ∘ u := by
    funext i
    cases i <;> rfl
  rw [he, gDim_reindex, pDim_reindex]

/-- A lower probability bound for events constructed using marks and fresh
clauses, expressed on the unmarked support space. -/
theorem jointProb_of_marked_split [Nonempty M] (hmb : m ≤ b) (q r : ℕ)
    (G : (Fin m → Edge n k × M) → Prop) (P : ℕ → ℕ → Prop) {c : ℝ}
    (h : ∀ w, G w → c ≤ qprob (fun v : Fin (b-m) → Edge n k =>
      P (gDim q r (Sum.elim (fun i => (w i).1.1) (supports v)))
        (pDim q r (Sum.elim (fun i => (w i).1.1) (supports v))))) :
    c * qprob G ≤ jointProb .independent q r k n b P := by
  let H (w : Fin m → Edge n k) (v : Fin (b-m) → Edge n k) :=
    P (gDim q r (Sum.elim (supports w) (supports v)))
      (pDim q r (Sum.elim (supports w) (supports v)))
  refine (qprob_product_ge G (fun w => H (fun i => (w i).1)) h).trans_eq ?_
  exact (qprob_forget_marks_prod (M := M) H).trans (jointProb_split_eq hmb q r n k P)

/-- A product-row specialization on the joined batches proves the required
vanishing probability for the original unmarked instance. -/
theorem qprob_pDim_of_marked_split [Nonempty M] (hmb : m ≤ b) (q r : ℕ)
    (G : (Fin m → Edge n k × M) → Prop) {c : ℝ}
    (h : ∀ w, G w → c ≤ qprob (fun v : Fin (b-m) → Edge n k =>
      pDim q r (Sum.elim (fun i => (w i).1.1) (supports v)) = 0)) :
    c * qprob G ≤ qprob (fun w : Fin b → Edge n k => pDim q r (supports w) = 0) :=
  jointProb_of_marked_split hmb q r G (fun _ p => p = 0) h

/-- Close an asymptotic two-batch argument with a conditional error bound
uniform over all good marked histories. -/
theorem tendsto_pDim_of_marked_split {M : ℕ → Type} [∀ n, Fintype (M n)]
    [∀ n, Nonempty (M n)] {m b : ℕ → ℕ} {δ : ℕ → ℝ}
    (hmb : ∀ᶠ n : ℕ in atTop, m n ≤ b n) (q r : ℕ)
    (G : (n : ℕ) → (Fin (m n) → Edge n k × M n) → Prop)
    (hG : Tendsto (fun n => qprob (G n)) atTop (𝓝 1))
    (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, ∀ w, G n w → 1 - δ n ≤
      qprob (fun v : Fin (b n - m n) → Edge n k =>
        pDim q r (Sum.elim (fun i => (w i).1.1) (supports v)) = 0)) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin (b n) → Edge n k =>
      pDim q r (supports w) = 0)) atTop (𝓝 1) := by
  have ht := (hδ.const_sub 1).mul hG
  rw [sub_zero, one_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  filter_upwards [hmb, h] with n hn hlocal
  exact qprob_pDim_of_marked_split hn q r (G n) hlocal

end RandomQSAT
