/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMass

/-!
# Conditional law of the pivotal family

The completion is sampled conditional on failure, then mapped to the
family of masks whose insertion would restore success.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
namespace RandomQSAT

namespace Interpolation

variable {α β : Type} [Fintype α] [Fintype β]

/-- Conditional pushforward law of a finite experiment. -/
theorem conditionalLaw {μ : α → ℝ} (hμ : IsLaw μ) {F : α → Prop} (hF : 0 < mass μ F)
    (f : α → β) :
    ∃ π : β → ℝ, IsLaw π ∧ (∀ b, 0 < π b → ∃ a, F a ∧ f a = b) ∧
      ∀ Q : β → Prop, mass μ (fun a => F a ∧ Q (f a)) = mass μ F * mass π Q := by
  let ν (b : β) := mass μ (fun a => F a ∧ f a = b)
  have hν (Q : β → Prop) : mass ν Q = mass μ (fun a => F a ∧ Q (f a)) := by
    calc
      _ = ∑ b, ∑ a, if Q b then (if F a ∧ f a = b then μ a else 0) else 0 := by
        unfold mass
        refine sum_congr rfl fun b _ => ?_
        by_cases hb : Q b
        · simp only [hb, ite_true]
          exact mass_eq_sum μ (fun a => F a ∧ f a = b)
        · simp [hb]
      _ = _ := by
        rw [sum_comm, mass]
        refine sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_eq_single (f a)]
        · by_cases h : Q (f a) <;> simp [h]
        · intro b h
          simp [Ne.symm h]
  let π (b : β) := ν b / mass μ F
  refine ⟨π, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun b => div_nonneg (mass_nonneg hμ _) hF.le
  · have h : (∑ b, ν b) = mass μ F := by simpa [mass] using hν (fun _ => True)
    unfold π
    rw [← sum_div, h]
    exact div_self hF.ne'
  · intro b hb
    by_contra h
    have heq : ν b = 0 := mass_eq_zero (fun a ha => False.elim (h ⟨a, ha⟩))
    simp [π, heq] at hb
  · intro Q
    rw [← hν Q, mass_eq_sum ν Q, mass_eq_sum π Q, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : Q b
    · simp only [hb, ite_true, π, mul_div_cancel₀ _ hF.ne']
    · simp [hb]

end Interpolation

end RandomQSAT
end
