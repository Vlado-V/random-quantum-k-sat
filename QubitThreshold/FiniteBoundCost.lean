/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.EntropyDefs
public import Mathlib.Tactic.Linarith

/-!
# Regularity of the finite-arity cost

The denominator diverges as the normalized log dimension approaches
zero from above. The resulting quotient extends continuously to zero.
-/

@[expose] public section

open Set Filter Topology

namespace QubitThreshold

variable {k : ℕ} {s : ℝ}

/-- A nonterminal log dimension gives a survival fraction strictly between
zero and one. -/
theorem finite_survival_mem (hk : 0 < k) (hs : s ∈ Ioc (0 : ℝ) 1) :
    1 - (1 - s / 2) ^ k ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < 1 - s / 2 := by linarith [hs.2]
  exact ⟨sub_pos.mpr (pow_lt_one₀ h.le (by linarith [hs.1]) hk.ne'),
    sub_lt_self _ (pow_pos h _)⟩

theorem finite_rate_pos (hk : 0 < k) (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 < -Real.log (1 - (1 - s / 2) ^ k) := by
  obtain ⟨h₀, h₁⟩ := finite_survival_mem hk hs
  exact neg_pos.mpr (Real.log_neg h₀ h₁)

theorem finiteCost_pos (hk : 0 < k) (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 < finiteCost k s :=
  div_pos (Real.log_pos (by norm_num)) (finite_rate_pos hk hs)

theorem finiteCost_nonneg (hk : 0 < k) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ finiteCost k s := by
  rcases hs.1.eq_or_lt with rfl | hs'
  · simp
  exact (finiteCost_pos hk ⟨hs', hs.2⟩).le

theorem finiteCost_monotoneOn (hk : 0 < k) :
    MonotoneOn (finiteCost k) (Icc 0 1) := by
  intro s hs t ht hst
  rcases hs.1.eq_or_lt with rfl | hs'
  · rw [finiteCost_zero]
    exact finiteCost_nonneg hk ht
  apply div_le_div_of_nonneg_left (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    (finite_rate_pos hk ⟨hs'.trans_le hst, ht.2⟩)
  apply neg_le_neg
  apply Real.log_le_log (finite_survival_mem hk ⟨hs', hs.2⟩).1
  exact sub_le_sub_left (pow_le_pow_left₀ (by linarith [ht.2]) (by linarith) _) _

private theorem continuousAt_div_neg_log_zero :
    ContinuousAt (fun y : ℝ => Real.log 2 / (-Real.log y)) 0 := by
  rw [continuousAt_iff_punctured_nhds]
  simpa only [Real.log_zero, neg_zero, div_zero, div_neg, Pi.neg_apply] using
    (Real.tendsto_log_nhdsNE_zero.const_div_atBot (Real.log 2)).neg

theorem finiteCost_continuousOn (hk : 0 < k) :
    ContinuousOn (finiteCost k) (Icc 0 1) := by
  let g (t : ℝ) := 1 - (1 - t / 2) ^ k
  have hg : Continuous g :=
    continuous_const.sub ((continuous_const.sub (continuous_id.div_const _)).pow _)
  intro s hs
  apply ContinuousAt.continuousWithinAt
  rcases hs.1.eq_or_lt with rfl | hs'
  · have h : ContinuousAt (fun y : ℝ => Real.log 2 / (-Real.log y)) (g 0) := by
      simpa [g] using continuousAt_div_neg_log_zero
    exact h.comp hg.continuousAt
  · have hg' : g s ≠ 0 := (finite_survival_mem hk ⟨hs', hs.2⟩).1.ne'
    have h' : -Real.log (g s) ≠ 0 := (finite_rate_pos hk ⟨hs', hs.2⟩).ne'
    exact continuousAt_const.div (hg.continuousAt.log hg').neg h'

end QubitThreshold
