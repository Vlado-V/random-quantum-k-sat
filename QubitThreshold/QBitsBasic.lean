/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMass

/-!
# Finite laws of independent arrivals

At time `t`, coordinate `a` is present with probability
`1 - Real.exp (-(t * b a))`. The product identities also hold for signed
parameters, allowing ordinary differentiation at the endpoints.
-/

@[expose] public section

open Finset Filter Topology
open scoped Classical

namespace RandomQSAT

variable {α : Type} [Fintype α] [DecidableEq α]

theorem bits_nonneg (b : α → ℝ) (hb : ∀ a, 0 ≤ b a) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset α) : 0 ≤ bits b t S := by
  refine prod_nonneg fun a _ => ite_nonneg ?_ (Real.exp_pos _).le
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (hb a))))

theorem sum_bits (b : α → ℝ) (t : ℝ) : ∑ S, bits b t S = 1 := by
  let d := fun a => Real.exp (-(t * b a))
  calc
    _ = ∑ S : Finset α, (∏ a ∈ S, (1 - d a)) * ∏ a ∈ Sᶜ, d a := by
      refine sum_congr rfl fun S _ => ?_
      rw [bits, prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff,
        compl_eq_univ_sdiff]
    _ = _ := by rw [← Fintype.prod_add]; simp

theorem isLaw_bits (b : α → ℝ) (hb : ∀ a, 0 ≤ b a) {t : ℝ} (ht : 0 ≤ t) :
    IsLaw (bits b t) := ⟨bits_nonneg b hb ht, sum_bits b t⟩

theorem bits_empty (b : α → ℝ) (t : ℝ) : bits b t ∅ = Real.exp (-(t * ∑ a, b a)) := by
  simp only [bits, notMem_empty, ite_false, mul_sum, ← sum_neg_distrib, Real.exp_sum]

theorem bits_empty_pos (b : α → ℝ) (t : ℝ) : 0 < bits b t ∅ := by
  rw [bits_empty]
  exact Real.exp_pos _

theorem bits_zero (b : α → ℝ) (S : Finset α) : bits b 0 S = if S = ∅ then 1 else 0 := by
  by_cases h : S = ∅
  · simp [h, bits_empty]
  · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr h
    rw [ite_eq_right h, bits]
    exact prod_eq_zero (mem_univ a) (by simp [ha])

theorem mass_bits_zero (b : α → ℝ) (F : Finset α → Prop) [Decidable (F ∅)] :
    mass (bits b 0) F = if F ∅ then 1 else 0 := by
  rw [show bits b 0 = pointLaw ∅ by
    funext S
    by_cases hS : S = ∅ <;> simp [bits_zero, pointLaw, hS]]
  by_cases h : F ∅ <;> simp [mass_pointLaw, h]

theorem mass_bits_pos (b : α → ℝ) (hb : ∀ a, 0 ≤ b a) {t : ℝ} (ht : 0 ≤ t)
    (F : Finset α → Prop) (hF : F ∅) : 0 < mass (bits b t) F := by
  refine sum_pos' (fun S _ => ite_nonneg (bits_nonneg b hb ht S) le_rfl)
    ⟨∅, mem_univ _, ?_⟩
  rw [ite_eq_left hF]
  exact bits_empty_pos b t

theorem continuous_bits (b : α → ℝ) (S : Finset α) : Continuous (fun t => bits b t S) := by
  unfold bits
  apply continuous_finsetProd
  intro a _
  by_cases h : a ∈ S <;> simp only [h, ite_true, ite_false] <;> fun_prop

theorem continuous_mass_bits (b : α → ℝ) (F : Finset α → Prop) :
    Continuous (fun t => mass (bits b t) F) := by
  unfold mass
  apply continuous_finsetSum
  intro S _
  by_cases h : F S
  · simp only [h, ite_true]
    exact continuous_bits b S
  · simp only [h, ite_false]
    exact continuous_const

theorem continuous_mass_bits_completion (b : α → ℝ) (T : ℝ) (F : Finset α → Prop) :
    Continuous (fun t => mass (bits b (T * (1 - t))) F) :=
  (continuous_mass_bits b F).comp (show Continuous (fun t => T * (1 - t)) by fun_prop)

end RandomQSAT
