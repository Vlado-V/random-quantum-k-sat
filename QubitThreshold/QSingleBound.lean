/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleSlice
public import QubitThreshold.QShortfall

/-! # A failure estimate for any sequence of targets -/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT.Single

variable {n k J h : ℕ} {δ t : ℝ}

private theorem first_shortfall (M target : ℕ → ℕ) (h₀ : target 0 = 0)
    (hJ : M J < target J) :
    ∃ j < J, target j ≤ M j ∧ M (j+1) < target (j+1) := by
  induction J with
  | zero => omega
  | succ J ih =>
    rcases le_or_gt (target J) (M J) with h | h
    · exact ⟨J, Nat.lt_succ_self _, h, hJ⟩
    obtain ⟨j, hj, hw⟩ := ih h
    exact ⟨j, Nat.lt_succ_of_lt hj, hw⟩

/-- Apply the factorial-moment estimate to each possible failure. No
independence between successive heights is needed. -/
theorem shortfall (U : Finset (Fin n)) (target : ℕ → ℕ) (depth : ℕ → ℝ)
    (ht : 0 ≤ t) (hd : 0 < δ) (hd' : δ ≤ 1) (hh : J ≤ h)
    (h₀ : target 0 = 0) (hu : ∀ j, 0 ≤ depth j)
    (hm : ∀ j, (target (j+1) : ℝ) ≤ (depth j + δ) * n / k)
    (havg : ∀ j < J, (if depth j ≤ 3 then depth j + 3 * δ / 2 else 2 * depth j) * n / k ≤
      U.card * (1 - Real.exp (-intensity n k (target j) t))) :
    mass (bits (maskRate k U) t) (fun S => certFail (absRules S) h (target J)) ≤
      J * Real.exp (-(δ ^ 2 * n / (100 * k))) := by
  let P := fun (j : ℕ) (S : Masks n) =>
    target j ≤ (marks U j S).card ∧ (marks U (j+1) S).card < target (j+1)
  have hp := isLaw_bits _ (rate_nonneg k U) ht
  apply mass_shortfall_union hp P
  · intro S hS
    have hsub : marks U J S ⊆ certSites (absRules S) h :=
      inter_subset_left.trans (certSites_mono (fun _ _ h => h) hh)
    exact first_shortfall (fun j => (marks U j S).card) target h₀
      ((card_le_card hsub).trans_lt hS)
  · intro j hj
    exact shortfall_mass _ hp U (marks U (j+1)) (fun S => target j ≤ (marks U j S).card)
      (intensity_nonneg n k (target j) ht) (hu j) hd hd' (hm j) (havg j hj)
      (avoid k (target j) j ht)

end RandomQSAT.Single
