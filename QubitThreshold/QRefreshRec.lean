/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QRefreshDefs

/-! # First-step decomposition of the block refresh process -/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k P : ℕ}

theorem refreshStayFrom_nonneg (S : Fin P → Finset (Fin n))
    (A : Finset (Word q (Fin n))) (x : Word q (Fin n)) : 0 ≤ refreshStayFrom S A x :=
  qprob_nonneg _

theorem refreshStay_mono (S : Fin P → Finset (Fin n))
    {A B : Finset (Word q (Fin n))} (h : A ⊆ B) : refreshStay S A ≤ refreshStay S B :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => qprob_mono fun _ hy j hj =>
    h (hy j hj)) (Nat.cast_nonneg _)

theorem refreshStayFrom_zero (S : Fin 0 → Finset (Fin n)) (A : Finset (Word q (Fin n)))
    (x : Word q (Fin n)) : refreshStayFrom S A x = if x ∈ A then 1 else 0 := by
  by_cases h : x ∈ A <;> simp [refreshStayFrom, refreshPath, h]

private theorem refreshPath_succ (S : Fin (P + 1) → Finset (Fin n))
    (x : Word q (Fin n)) (y : Fin (P + 1) → Word q (Fin n)) (j : ℕ) :
    refreshPath S x y (j + 1) =
      refreshPath (fun i : Fin P => S i.succ) (refresh (S 0) x (y 0))
        (fun i => y i.succ) j := by
  induction j with
  | zero => simp [refreshPath]
  | succ j ih =>
    rw [refreshPath, ih]
    conv_rhs => rw [refreshPath]
    by_cases hj : j < P
    · rw [dite_eq_left (Nat.succ_lt_succ hj), dite_eq_left hj]
      rfl
    · rw [dite_eq_right (Nat.succ_lt_succ_iff.not.mpr hj), dite_eq_right hj]

private theorem qprob_cons {α : Type} [Fintype α] (p : (Fin (P + 1) → α) → Prop) :
    qprob p =
      (∑ y, qprob (fun z : Fin P → α => p (Fin.cons (α := fun _ => α) y z))) /
        (Fintype.card α : ℝ) := by
  classical
  rw [← qprob_equiv (Fin.consEquiv fun _ => α) p]
  simp_rw [qprob_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm (Fintype.card α : ℝ)]
  rfl

theorem refreshStayFrom_succ (S : Fin (P + 1) → Finset (Fin n))
    (A : Finset (Word q (Fin n))) (x : Word q (Fin n)) :
    refreshStayFrom S A x = if x ∈ A then
      (∑ y, refreshStayFrom (fun j : Fin P => S j.succ) A (refresh (S 0) x y)) /
        (Fintype.card (Word q (Fin n)) : ℝ) else 0 := by
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx, refreshStayFrom, qprob_cons]
    refine congrArg (· / (Fintype.card (Word q (Fin n)) : ℝ)) (sum_congr rfl fun y _ => ?_)
    unfold refreshStayFrom
    refine qprob_congr fun z => ⟨fun hz j hj => ?_, fun hz j hj => ?_⟩
    · simpa only [refreshPath_succ S, Fin.cons_zero, Fin.cons_succ] using
        hz (j + 1) (Nat.succ_le_succ hj)
    · cases j with
      | zero => exact hx
      | succ j =>
        simpa only [refreshPath_succ S, Fin.cons_zero, Fin.cons_succ] using
          hz j (Nat.le_of_succ_le_succ hj)
  · rw [ite_eq_right hx, refreshStayFrom, qprob_eq_zero_iff]
    exact fun _ h => hx (h 0 (Nat.zero_le _))

end RandomQSAT
end
