/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QBitsPair
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Derivatives of independent completion probabilities

Time runs from `T` down to zero. Differentiating the finite product and
pairing the two states of each coordinate expresses the derivative by
single insertions. The proof divides by no probabilities, so the formula
applies also at zero time and at zero rates.
-/

@[expose] public section

open Finset Filter Topology
open scoped Classical

namespace RandomQSAT

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The signed change in the weight of one fixed configuration. -/
theorem hasDerivAt_bits (b : α → ℝ) (T t : ℝ) (S : Finset α) :
    HasDerivAt (fun s => bits b (T * (1 - s)) S)
      (∑ a, T * b a * (if a ∈ S then -bits b (T * (1 - t)) (S.erase a)
        else bits b (T * (1 - t)) S)) t := by
  let d := fun (a : α) (s : ℝ) => Real.exp (-(T * (1 - s) * b a))
  let g := fun a s => if a ∈ S then 1 - d a s else d a s
  let g' := fun a => if a ∈ S then -(d a t * (T * b a)) else d a t * (T * b a)
  have hd (a : α) : HasDerivAt (d a) (d a t * (T * b a)) t := by
    have h := (((((hasDerivAt_id' t).const_sub 1).const_mul T).mul_const (b a)).neg).exp
    simpa [d] using h
  have hg (a : α) (_ : a ∈ univ) : HasDerivAt (g a) (g' a) t := by
    by_cases ha : a ∈ S
    · simpa only [g, g', ha, ite_true] using (hd a).const_sub 1
    · simpa only [g, g', ha, ite_false] using hd a
  have he (a : α) : (∏ j ∈ univ.erase a, g j t) • g' a =
      T * b a * (if a ∈ S then -bits b (T * (1 - t)) (S.erase a)
        else bits b (T * (1 - t)) S) := by
    rw [smul_eq_mul]
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha, bits_erase]
      simp only [g', ha, ite_true, g, d]
      ring
    · have h := bits_erase b (T * (1 - t)) a S
      rw [erase_eq_of_notMem ha] at h
      rw [ite_eq_right ha, h]
      simp only [g', ha, ite_false, g, d]
      ring
  have h := HasDerivAt.fun_finsetProd hg
  simp_rw [he] at h
  exact h

private theorem pair_bits_change (p v : Finset α → ℝ) (a : α) :
    (∑ S : Finset α, (if a ∈ S then -p (S.erase a) else p S) * v S) =
      ∑ S, p S * (v S - v (insert a S)) := by
  rw [sum_finset_pairs a, sum_finset_pairs a (fun S => p S * (v S - v (insert a S)))]
  refine sum_congr rfl fun S hS => ?_
  have ha := (mem_filter.mp hS).2
  simp [ha, erase_insert ha, mul_add, sub_eq_add_neg]

/-- Differentiating an arbitrary score gives the expected loss from switching
on one additional coordinate, summed against the arrival rates. -/
theorem hasDerivAt_bits_score (b : α → ℝ) (T t : ℝ) (v : Finset α → ℝ) :
    HasDerivAt (fun s => ∑ S, bits b (T * (1 - s)) S * v S)
      (T * ∑ a, b a * ∑ S, bits b (T * (1 - t)) S * (v S - v (insert a S))) t := by
  have h := HasDerivAt.fun_sum (u := univ) fun (S : Finset α) _ =>
    (hasDerivAt_bits b T t S).mul_const (v S)
  simp_rw [sum_mul, mul_assoc] at h
  rw [sum_comm] at h
  simp_rw [← mul_sum, pair_bits_change] at h
  exact h

/-- For a decreasing event, the derivative counts precisely the insertions
that change its truth value. -/
theorem hasDerivAt_mass_bits (b : α → ℝ) (T t : ℝ) (F : Finset α → Prop) (hF : Antitone F) :
    HasDerivAt (fun s => mass (bits b (T * (1 - s))) F)
      (T * ∑ a, b a * mass (bits b (T * (1 - t))) (fun S => F S ∧ ¬ F (insert a S))) t := by
  let v := fun S => if F S then (1 : ℝ) else 0
  have he (u : ℝ) : (∑ S, bits b u S * v S) = mass (bits b u) F := by
    simp [mass, v, mul_ite]
  have hs (a : α) : (∑ S, bits b (T * (1 - t)) S * (v S - v (insert a S))) =
      mass (bits b (T * (1 - t))) (fun S => F S ∧ ¬ F (insert a S)) := by
    refine sum_congr rfl fun S _ => ?_
    by_cases h : F (insert a S)
    · have h₁ : F S := hF (subset_insert a S) h
      simp [v, h, h₁]
    · by_cases h₁ : F S <;> simp [v, h, h₁]
  have h := hasDerivAt_bits_score b T t v
  simp_rw [he, hs] at h
  exact h

end RandomQSAT
