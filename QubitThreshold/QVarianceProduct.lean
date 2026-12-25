/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QVariancePrefix

/-!
# A prediction bound on each fiber

In a family with fixed exterior letters the earliest free position has a common
past. Split the family according to this letter and iterate on the remaining
positions. This proves the product bound directly on the family, so no transition
probabilities at prefixes of zero mass are needed.
-/

@[expose] public section

open Finset

namespace RandomQSAT.Predictor

variable {q n : ℕ} {F B : Finset (Word q (Fin n))} {x : Word q (Fin n)}

/-- The predictor is a subprobability on every fiber. -/
theorem product_le (T : Finset (Fin n)) (hB : B ⊆ F)
    (hag : ∀ x ∈ B, ∀ y ∈ B, Agrees Tᶜ x y) :
    (∑ x ∈ B, ∏ i ∈ T, nextProb F i x) ≤ 1 := by
  induction T using Finset.induction_on_min generalizing B with
  | empty =>
    have hc : B.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      funext fun j => hag x hx y hy j (by simp)
    simpa using (Nat.cast_le.mpr hc : (B.card : ℝ) ≤ ↑(1 : ℕ))
  | insert i S hi ih =>
    obtain h | ⟨y, hy⟩ := B.eq_empty_or_nonempty
    · simp [h]
    have hiS : i ∉ S := fun h => lt_irrefl _ (hi i h)
    let A := past F i.val y
    let w (a : Fin q) := ((A.filter fun z => z i = a).card : ℝ) / A.card
    have hw : ∑ a, w a = 1 := by
      have hsum := sum_fiberwise A (fun z => z i) (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
      unfold w
      rw [← sum_div, hsum, div_self (past_pos _ (hB hy)).ne']
    have hprob (z : Word q (Fin n)) (hz : z ∈ B) : nextProb F i z = w (z i) := by
      have hp : past F i.val z = A := by
        refine past_eq fun j hj => hag z hz y hy j (mem_compl.mpr ?_)
        intro h
        have hji : j < i := hj
        rcases mem_insert.mp h with rfl | h'
        · exact lt_irrefl _ hji
        · exact (hi j h').not_ge hji.le
      rw [nextProb, past_succ, hp]
    rw [← sum_fiberwise B (fun x => x i), ← hw]
    refine sum_le_sum fun a _ => ?_
    let C := B.filter fun z => z i = a
    have hC : C ⊆ F := (filter_subset _ _).trans hB
    have hCS : ∀ x ∈ C, ∀ y ∈ C, Agrees Sᶜ x y := by
      intro u hu v hv j hj
      obtain ⟨huB, hu'⟩ := mem_filter.mp hu
      obtain ⟨hvB, hv'⟩ := mem_filter.mp hv
      by_cases hji : j = i
      · exact hji.symm ▸ hu'.trans hv'.symm
      exact hag u huB v hvB j (mem_compl.mpr fun h =>
        (mem_compl.mp hj) ((mem_insert.mp h).resolve_left hji))
    calc
      _ = w a * ∑ z ∈ C, ∏ j ∈ S, nextProb F j z := by
        rw [mul_sum]
        refine sum_congr rfl fun z hz => ?_
        obtain ⟨hzB, hz'⟩ := mem_filter.mp hz
        rw [prod_insert hiS, hprob z hzB, hz']
      _ ≤ w a := mul_le_of_le_one_right (by unfold w; positivity) (ih hC hCS)

theorem exp_sample_sub (hq : 0 < q) (T : Finset (Fin n)) (hx : x ∈ F) :
    Real.exp (sample F T x - fiberV F T x) =
      (wordFiber F T x).card * ∏ i ∈ T, nextProb F i x := by
  have he : Real.exp (sample F T x) = (q : ℝ)^T.card * ∏ i ∈ T, nextProb F i x := by
    rw [sample, Real.exp_sum, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    exact Real.exp_log (mul_pos (by positivity) (nextProb_pos i hx))
  rw [Real.exp_sub, he, exp_fiberV hq T hx, div_div_eq_mul_div]
  have h : (q : ℝ)^T.card ≠ 0 := by positivity
  field_simp

/-- The conditional expectation of the exponential likelihood ratio given the
exterior letters is at most one, separately on every nonempty fiber. -/
theorem exp_sample_sub_conditional (hq : 0 < q) (T : Finset (Fin n)) (hx : x ∈ F) :
    (∑ y ∈ wordFiber F T x, Real.exp (sample F T y - fiberV F T y)) /
      (wordFiber F T x).card ≤ 1 := by
  have h₀ : 0 < ((wordFiber F T x).card : ℝ) := Nat.cast_pos.mpr (wordFiber_pos T hx)
  rw [div_le_one h₀]
  have he (y : Word q (Fin n)) (hy : y ∈ wordFiber F T x) :
      Real.exp (sample F T y - fiberV F T y) =
        (wordFiber F T x).card * ∏ i ∈ T, nextProb F i y := by
    rw [exp_sample_sub hq T (mem_wordFiber.mp hy).1, wordFiber_eq hy]
  rw [sum_congr rfl he, ← mul_sum]
  refine mul_le_of_le_one_right h₀.le (product_le T (filter_subset _ _) ?_)
  intro u hu v hv i hi
  exact ((mem_wordFiber.mp hu).2 i hi).trans ((mem_wordFiber.mp hv).2 i hi).symm

/-- Averaging the exponential likelihood ratio under the uniform word law. -/
theorem exp_sample_sub_mean_le (hq : 0 < q) (T : Finset (Fin n)) :
    (∑ x ∈ F, Real.exp (sample F T x - fiberV F T x)) ≤ F.card := by
  have hs : ∀ x ∈ F, wordFiber F T x ⊆ F := fun _ _ => filter_subset _ _
  have hr : ∀ x ∈ F, ∀ y ∈ F, y ∈ wordFiber F T x ↔ x ∈ wordFiber F T y := by
    intro u hu v hv
    rw [mem_wordFiber, mem_wordFiber]
    exact ⟨fun h => ⟨hu, fun i hi => (h.2 i hi).symm⟩,
      fun h => ⟨hv, fun i hi => (h.2 i hi).symm⟩⟩
  rw [sum_congr rfl (fun x hx => exp_sample_sub hq T hx), sum_swap_class _ hs hr]
  calc
    _ ≤ ∑ _ ∈ F, (1 : ℝ) := by
      refine sum_le_sum fun y hy => product_le T (hs y hy) ?_
      intro u hu v hv i hi
      exact ((mem_wordFiber.mp hu).2 i hi).trans ((mem_wordFiber.mp hv).2 i hi).symm
    _ = _ := by simp

end RandomQSAT.Predictor
