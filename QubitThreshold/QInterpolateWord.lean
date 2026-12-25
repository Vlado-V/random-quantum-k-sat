/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QInterpolateWordDefs
public import QubitThreshold.QBits
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The derivative for one test word

The conditional law of pivotal sets appears twice. It gives the exact
derivative for the abstract completion and bounds the ratio after one
fresh physical clause. A successful history has identically zero factor,
so in this case an empty pivotal family suffices.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
namespace RandomQSAT

namespace Interpolation

variable {n k q r j : ℕ} [NeZero q]

private theorem sqrt_deriv_eq {u : ℝ} (hu : 0 < u) (T R : ℝ) :
    T * (u * R) / (2 * Real.sqrt u) = Real.sqrt u * (T / 2 * R) := by
  rw [div_eq_iff (by positivity)]
  calc
    _ = T * ((Real.sqrt u * Real.sqrt u) * R) := by rw [Real.mul_self_sqrt hu.le]
    _ = _ := by ring

variable (active : Prop) (h m : ℕ) (x : Word q (Fin n)) (U : Finset (Fin n)) {T t : ℝ}
    (w : Fin j → Clause n k q r)

/-- Recover the abstract logarithmic derivative, in multiplication form. -/
private theorem factor_deriv
    (π : Masks n → ℝ)
    (hF : 0 < mass (bits (maskRate k U) (T * (1 - t))) (mixedFail active h m w x U))
    (hπ : ∀ Q : Masks n → Prop,
      mass (bits (maskRate k U) (T * (1 - t)))
        (fun S => mixedFail active h m w x U S ∧ Q (pivotMasks active h m w x U S)) =
        mass (bits (maskRate k U) (T * (1 - t))) (mixedFail active h m w x U) * mass π Q) :
    HasDerivAt (factor active h m x U T w)
      (factor active h m x U T w t * (T / 2 * rate k U π)) t := by
  let μ := bits (maskRate k U) (T * (1 - t))
  let F := mixedFail active h m w x U
  have hsum : (∑ W, maskRate k U W * mass μ (fun S => F S ∧ ¬ F (insert W S))) =
      mass μ F * rate k U π := by
    unfold F
    rw [maskRate_mass_pivot active h m w x U μ, rate, mul_sum]
    refine sum_congr rfl fun W _ => ?_
    rw [hπ (fun E => W ∈ E), mul_left_comm]
  have hd := hasDerivAt_mass_bits (maskRate k U) T t F
    (fun _ _ hST hfail => hfail.mono hST)
  rw [hsum] at hd
  have h := hd.sqrt hF.ne'
  rw [sqrt_deriv_eq hF] at h
  exact h

/-- One conditional law controls both the derivative and every possible
extension by a fresh physical clause. -/
theorem word_step (hT : 0 ≤ T) (ht : t ≤ 1) :
    ∃ π : Masks n → ℝ, IsLaw π ∧
      (∀ E, 0 < π E → (∀ W ∈ E, early k U W) ∧
        ∃ M : Finset (Fin n), M.card ≤ m ∧ ∀ W ∈ E, (W \ M).card ≤ 1) ∧
      HasDerivAt (factor active h m x U T w)
        (factor active h m x U T w t * (T / 2 * rate k U π)) t ∧
      ∀ B : Clause n k q r, factor active h m x U T (Fin.snoc w B) t ≤
        factor active h m x U T w t * Real.sqrt (1 - mass π (hits B x)) := by
  by_cases hf : mixedFail active h m w x U ∅
  · let μ := bits (maskRate k U) (T * (1 - t))
    have htime : 0 ≤ T * (1 - t) := mul_nonneg hT (sub_nonneg.mpr ht)
    have hμ : IsLaw μ := isLaw_bits _ (maskRate_nonneg k U) htime
    have hpos : 0 < mass μ (mixedFail active h m w x U) :=
      mass_bits_pos _ (maskRate_nonneg k U) htime _ hf
    obtain ⟨π, hπ, hs, heq⟩ := conditionalLaw hμ hpos (pivotMasks active h m w x U)
    refine ⟨π, hπ, ?_, factor_deriv active h m x U w π hpos heq, ?_⟩
    · intro E hE
      obtain ⟨S, _, rfl⟩ := hs E hE
      obtain ⟨M, hM, hall⟩ := pivotMasks_geometry active h m w x U S
      exact ⟨fun W hW => (hall W hW).1, M, hM, fun W hW => (hall W hW).2⟩
    · intro B
      unfold factor
      rw [← Real.sqrt_mul hpos.le, ← mass_compl hπ, ← heq]
      refine Real.sqrt_le_sqrt (mass_mono hμ ?_)
      intro S hS
      exact ⟨hS.snoc, fun hh => not_mixedFail_snoc_of_hits hh hS⟩
  · refine ⟨pointLaw ∅, isLaw_pointLaw ∅, ?_, ?_, ?_⟩
    · intro E hE
      have : E = ∅ := by
        by_contra h
        simp [pointLaw, h] at hE
      subst E
      exact ⟨by simp, ∅, by simp⟩
    · rw [factor_vanish active h m x U w hf, zero_mul]
      exact hasDerivAt_const _ _
    · intro B
      have hf' : ¬ mixedFail active h m (Fin.snoc w B) x U ∅ := fun h => hf h.snoc
      rw [factor_vanish active h m x U w hf, factor_vanish active h m x U _ hf', zero_mul]

end Interpolation

end RandomQSAT
end
