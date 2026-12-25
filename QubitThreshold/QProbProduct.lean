/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QProb

/-!
# Independent uniform labels

Uniform maps from a finite label set have the product law, including on
every selected subset of labels. In particular, two specified distinct
labels agree with probability at most the reciprocal alphabet size.
-/

@[expose] public section

open Finset Filter Topology
namespace QubitThreshold

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

theorem qprob_pi_product (f : I → Ω → ℝ) :
    (∑ w : I → Ω, ∏ i, f i (w i)) / (Fintype.card (I → Ω) : ℝ) =
    ∏ i, ((∑ a : Ω, f i a) / (Fintype.card Ω : ℝ)) := by
  rw [← Fintype.prod_sum (κ := fun _ : I => Ω) f, Fintype.card_fun, Nat.cast_pow,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

theorem qprob_pi_prod (I : Type) [Fintype I] [DecidableEq I] (f : Ω → ℝ) :
    (∑ w : I → Ω, ∏ i, f (w i)) / (Fintype.card (I → Ω) : ℝ) =
      ((∑ w : Ω, f w) / (Fintype.card Ω : ℝ)) ^ Fintype.card I := by
  simpa only [Finset.prod_const, Finset.card_univ] using
    (qprob_pi_product (fun _ : I => f))

theorem qprob_fin_prod (m : ℕ) (f : Ω → ℝ) :
    (∑ w : Fin m → Ω, ∏ i, f (w i)) / (Fintype.card (Fin m → Ω) : ℝ) =
      ((∑ w : Ω, f w) / (Fintype.card Ω : ℝ)) ^ m := by
  simpa only [Fintype.card_fin] using qprob_pi_prod (Fin m) f

theorem qprob_pi (P : I → Ω → Prop) :
    qprob (fun w : I → Ω => ∀ i, P i (w i)) = ∏ i, qprob (P i) := by
  classical
  simp_rw [qprob_eq_sum]
  simpa only [Finset.prod_boole, Finset.mem_univ, forall_true_left] using
    (qprob_pi_product (fun i a => if P i a then (1 : ℝ) else 0))

theorem qprob_all_mem [Nonempty Ω] (s : Finset I) (P : I → Ω → Prop) :
    qprob (fun w : I → Ω => ∀ i ∈ s, P i (w i)) = ∏ i ∈ s, qprob (P i) := by
  change qprob (fun w : I → Ω => ∀ i, (fun i a => i ∈ s → P i a) i (w i)) = _
  rw [qprob_pi (fun i a => i ∈ s → P i a)]
  have he (i : I) : qprob (fun a => i ∈ s → P i a) = if i ∈ s then qprob (P i) else 1 := by
    by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [he]
  rw [← Finset.prod_filter]
  simp

theorem qprob_forall_mem [Nonempty Ω] (s : Finset I) (P : Ω → Prop) :
    qprob (fun w : I → Ω => ∀ i ∈ s, P (w i)) = qprob P ^ s.card := by
  simpa only [Finset.prod_const] using qprob_all_mem s (fun _ => P)

theorem qprob_coord [Nonempty Ω] (i : I) (P : Ω → Prop) :
    qprob (fun w : I → Ω => P (w i)) = qprob P := by
  simpa using qprob_forall_mem {i} P

theorem qprob_eq_value (a : Ω) :
    qprob (fun b => b = a) = 1 / (Fintype.card Ω : ℝ) := by
  classical
  simp [qprob_eq_sum]

theorem qprob_pair_eq_le (Ω : Type) [Fintype Ω] (i j : I) :
    qprob (fun w : I → Ω => i ≠ j ∧ w i = w j) ≤ 1 / (Fintype.card Ω : ℝ) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have hz : qprob (fun w : I → Ω => i ≠ j ∧ w i = w j) = 0 :=
      (qprob_eq_zero_iff _).mpr (fun w => isEmptyElim (w i))
    rw [hz]
    positivity
  by_cases hij : i = j
  · simp [hij]
  let E (a : Ω) (w : I → Ω) := ∀ l ∈ ({i, j} : Finset I), w l = a
  have he (a : Ω) : qprob (E a) = (1 / (Fintype.card Ω : ℝ)) ^ 2 := by
    rw [← qprob_eq_value a]
    simpa [E, hij] using qprob_forall_mem {i, j} (fun b => b = a)
  calc
    _ ≤ qprob (fun w => ∃ a, E a w) := by
      apply qprob_mono
      intro w hw
      exact ⟨w j, by simp [E, hw.2]⟩
    _ ≤ ∑ a, qprob (E a) := qprob_exists_le E
    _ = 1 / (Fintype.card Ω : ℝ) := by
      have h : (Fintype.card Ω : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

theorem qprob_not_injective_le (I Ω : Type) [Fintype I] [DecidableEq I] [Fintype Ω] :
    qprob (fun w : I → Ω => ¬Function.Injective w) ≤
      (Fintype.card I : ℝ)^2 / Fintype.card Ω := by
  let E (i j : I) (w : I → Ω) := i ≠ j ∧ w i = w j
  calc
    _ ≤ qprob (fun w => ∃ i, ∃ j, E i j w) := by
      apply qprob_mono
      intro w hw
      by_contra h
      exact hw fun i j he => by_contradiction fun h' => h ⟨i, j, h', he⟩
    _ ≤ ∑ i, qprob (fun w => ∃ j, E i j w) := qprob_exists_le _
    _ ≤ ∑ _i : I, ∑ _j : I, (1 : ℝ) / Fintype.card Ω := by
      exact Finset.sum_le_sum fun i _ => (qprob_exists_le (E i)).trans
        (Finset.sum_le_sum fun j _ => qprob_pair_eq_le Ω i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
      ring

end QubitThreshold
