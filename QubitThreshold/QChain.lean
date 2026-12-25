/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite differential comparison for the interpolation

An exponential integrating factor propagates nonnegativity back along the
chain. The affine function `1 - (j + τ * (1 - t)) / M` solves the interior
equations exactly. It is nonpositive at index `M` and at most one at time
one, so it gives a lower bound for every index by finite backward induction.
-/

@[expose] public section
namespace RandomQSAT
open Set

/-- The scalar comparison used at each step. -/
private theorem backward_nonneg {v : ℝ → ℝ} {τ : ℝ}
    (hc : ContinuousOn v (Icc 0 1)) (h1 : 0 ≤ v 1)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ z, HasDerivAt v z t ∧ z ≤ τ * v t) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ v t := by
  let g (t : ℝ) := Real.exp (-τ * t) * v t
  have hgc : ContinuousOn g (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
  have hgd (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
      ∃ z, HasDerivAt g z t ∧ z ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨z, hz, hle⟩ := hd t ht
    have he := ((hasDerivAt_id' t).const_mul (-τ)).exp
    refine ⟨_, he.mul hz, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (-τ * t)).le]
  have ha : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hgc ?_ ?_
    · intro t ht
      obtain ⟨_, hz, _⟩ := hgd t ht
      exact hz.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨_, hz, hle⟩ := hgd t ht
      exact hz.deriv.le.trans hle
  intro t ht
  have h : 0 ≤ g 1 := mul_nonneg (Real.exp_pos _).le h1
  exact nonneg_of_mul_nonneg_right (h.trans (ha ht (right_mem_Icc.mpr zero_le_one) ht.2))
    (Real.exp_pos _)

/-- A terminal lower bound of zero propagates to the whole finite chain.
Only continuity at the time endpoints is needed. -/
theorem chain_nonneg {M : ℕ} {τ : ℝ} (V : ℕ → ℝ → ℝ) (hτ : 0 ≤ τ)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ V M t)
    (ht : ∀ j < M, 0 ≤ V j 1)
    (hc : ∀ j < M, ContinuousOn (V j) (Icc 0 1))
    (hd : ∀ j < M, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ z, HasDerivAt (V j) z t ∧
      z ≤ τ * (V j t - V (j + 1) t)) :
    ∀ j ≤ M, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ V j t := by
  intro j hj
  refine Nat.decreasingInduction' (motive := fun i => ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ V i t)
    (fun i hi _ ih => ?_) hj hn
  refine backward_nonneg (τ := τ) (hc i hi) (ht i hi) ?_
  intro t h
  obtain ⟨z, hz, hle⟩ := hd i hi t h
  exact ⟨z, hz, hle.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (ih t (Ioo_subset_Icc_self h))) hτ)⟩

/-- Finite interpolation with an explicit loss from truncating after `M`
physical clauses. The derivative inequalities are required only in the
open time interval. -/
theorem chain_comparison {M : ℕ} {τ : ℝ} (U : ℕ → ℝ → ℝ) (hτ : 0 < τ) (hM : τ < M)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ U M t)
    (ht : ∀ j < M, U M 1 ≤ U j 1)
    (hc : ∀ j < M, ContinuousOn (U j) (Icc 0 1))
    (hd : ∀ j < M, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ z, HasDerivAt (U j) z t ∧
      z ≤ τ * (U j t - U (j + 1) t)) :
    (1 - τ / M) * U M 1 ≤ U 0 0 := by
  let c := U M 1 / M
  let V (j : ℕ) (t : ℝ) := U j t - U M 1 + (j + τ * (1 - t)) * c
  have hm := hτ.trans hM
  have hc₀ : 0 ≤ c := div_nonneg (hn 1 (right_mem_Icc.mpr zero_le_one)) hm.le
  have hvn (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : 0 ≤ V M t := by
    have he : (M : ℝ) * c = U M 1 := mul_div_cancel₀ _ hm.ne'
    unfold V
    rw [add_mul, he, ← add_assoc, sub_add_cancel]
    exact add_nonneg (hn t h) (mul_nonneg (mul_nonneg hτ.le (sub_nonneg.mpr h.2)) hc₀)
  have hvt (j) (hj : j < M) : 0 ≤ V j 1 := by
    simp only [V, sub_self, mul_zero, add_zero]
    exact add_nonneg (sub_nonneg.mpr (ht j hj)) (mul_nonneg (Nat.cast_nonneg j) hc₀)
  have hvc (j) (hj : j < M) : ContinuousOn (V j) (Icc 0 1) :=
    ((hc j hj).sub continuousOn_const).add
      ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.sub continuousOn_id))).mul continuousOn_const)
  have hvd (j) (hj : j < M) (t : ℝ) (h : t ∈ Ioo (0 : ℝ) 1) :
      ∃ z, HasDerivAt (V j) z t ∧ z ≤ τ * (V j t - V (j + 1) t) := by
    obtain ⟨z, hz, hle⟩ := hd j hj t h
    have ha := ((((hasDerivAt_id' t).const_sub 1).const_mul τ).const_add (j : ℝ)).mul_const c
    refine ⟨_, (hz.sub_const (U M 1)).add ha, ?_⟩
    simp only [V, Nat.cast_add, Nat.cast_one]
    linarith only [hle]
  have h := chain_nonneg V hτ.le hvn hvt hvc hvd 0 (Nat.zero_le _) 0
    (left_mem_Icc.mpr zero_le_one)
  simp only [V, c, Nat.cast_zero, zero_add, sub_zero, mul_one, div_eq_mul_inv] at h
  rw [div_eq_mul_inv]
  linarith only [h]

end RandomQSAT
