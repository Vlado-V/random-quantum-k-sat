/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs

/-! # Mixed failure and pivotal masks -/

@[expose] public section
open Finset
namespace RandomQSAT

variable {n k q r j h m : ℕ} [NeZero q]
  {active : Prop} {w : Fin j → Clause n k q r} {B : Clause n k q r}
  {x : Word q (Fin n)} {U W : Finset (Fin n)} {S T : Masks n}

/-- Distinct labels for actual sampled clauses and the possible added masks. -/
def mixedRules (w : Fin j → Clause n k q r) (x : Word q (Fin n)) (U : Finset (Fin n))
    (S : Masks n) : Fin j ⊕ Finset (Fin n) → Finset (Fin n) → Prop :=
  Sum.elim (earlyRules w x U) (absRules S)

/-- An inactive test word contributes the certain event. -/
def mixedFail (active : Prop) (h m : ℕ) (w : Fin j → Clause n k q r)
    (x : Word q (Fin n)) (U : Finset (Fin n)) (S : Masks n) : Prop :=
  active → certFail (mixedRules w x U S) h m

/-- Exactly the admissible insertions that change failure to success. -/
noncomputable def pivotMasks (active : Prop) (h m : ℕ) (w : Fin j → Clause n k q r)
    (x : Word q (Fin n)) (U : Finset (Fin n)) (S : Masks n) : Masks n := by
  classical
  exact univ.filter fun W => early k U W ∧ mixedFail active h m w x U S ∧
    ¬ mixedFail active h m w x U (insert W S)

theorem mixedFail.inactive (ha : ¬ active) : mixedFail active h m w x U S :=
  fun h => (ha h).elim

@[simp] theorem mem_pivotMasks :
    W ∈ pivotMasks active h m w x U S ↔ early k U W ∧ mixedFail active h m w x U S ∧
      ¬ mixedFail active h m w x U (insert W S) := by
  classical
  simp [pivotMasks]

theorem pivotMasks_empty_of_inactive (ha : ¬ active) :
    pivotMasks active h m w x U S = ∅ := by
  refine eq_empty_of_forall_notMem fun W hw => ?_
  exact (mem_pivotMasks.mp hw).2.2 (.inactive ha)

theorem maskRate_mass_pivot (active : Prop) (h m : ℕ) (w : Fin j → Clause n k q r)
    (x : Word q (Fin n)) (U : Finset (Fin n)) (μ : Masks n → ℝ) :
    (∑ W, maskRate k U W * mass μ (fun S => mixedFail active h m w x U S ∧
      ¬ mixedFail active h m w x U (insert W S))) =
      ∑ W, maskRate k U W * mass μ (fun S => mixedFail active h m w x U S ∧
        W ∈ pivotMasks active h m w x U S) := by
  classical
  apply sum_congr rfl
  intro W _
  by_cases he : early k U W
  · congr 1
    apply congrArg (mass μ)
    funext S
    exact propext (by simp only [mem_pivotMasks, he, true_and, and_self_left])
  · simp only [maskRate, ite_eq_right he, zero_mul]

end RandomQSAT
