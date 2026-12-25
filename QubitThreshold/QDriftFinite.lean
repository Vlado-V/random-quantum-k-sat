/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDriftBasic
import QubitThreshold.DriftFinite

/-!
# Iteration on a fixed interval of deficit levels

A history contributes its residual dimension until it passes the target
level. Only histories which already passed the starting level at the start
of the interval are counted. Thus the one-clause bound is only needed
between the two levels.
-/

@[expose] public section
noncomputable section
open QubitThreshold Finset
namespace RandomQSAT.FinalDrift

variable {q r n k m a b : ℕ} {u v ρ : ℝ} {A : Finset (Word q (Fin n))}

def event (r : ℕ) (A : Finset (Word q (Fin n))) (u : ℝ) (w : Fin m → Edge n k) : Prop :=
  Past q n k u (residual r A w)

theorem event_snoc (hvu : v ≤ u) {w : Fin m → Edge n k} (hw : event r A u w)
    (T : Edge n k) : event r A v (Fin.snoc w T) :=
  Past.mono hw hvu (residual_snoc_le r A w T)

theorem event_mono [Nonempty (Edge n k)] (r : ℕ) (A : Finset (Word q (Fin n)))
    (hab : a ≤ b) (hvu : v ≤ u) :
    qprob (event (m := a) (k := k) r A u) ≤ qprob (event (m := b) (k := k) r A v) := by
  induction b, hab using Nat.le_induction with
  | base => exact qprob_mono fun _ h => Past.mono h hvu le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    rw [← Drift.qprob_init (event (m := b) (k := k) r A v)]
    refine qprob_mono ?_
    intro w
    cases w using Fin.snocCases with
    | snoc w T =>
      rw [Fin.init_snoc]
      exact fun h => event_snoc le_rfl h T

/-- A conditional estimate averaged over the next independent support. -/
def OneStep (r k : ℕ) (A : Finset (Word q (Fin n))) (u v ρ : ℝ) : Prop :=
  ∀ ⦃m : ℕ⦄ (w : Fin m → Edge n k),
    (residual r A w : ℝ) ≤ cut q n k u → cut q n k v ≤ (residual r A w : ℝ) →
    (∑ T : Edge n k, (residual r A (Fin.snoc w T) : ℝ)) ≤
      Fintype.card (Edge n k) * Real.exp (-ρ) * residual r A w

open scoped Classical in
def weight (r : ℕ) (A : Finset (Word q (Fin n))) (v : ℝ)
    (P : (Fin m → Edge n k) → Prop) (w : Fin m → Edge n k) : ℝ :=
  if P w ∧ ¬event r A v w then residual r A w else 0

theorem weight_nonneg (r : ℕ) (A : Finset (Word q (Fin n))) (v : ℝ)
    (P : (Fin m → Edge n k) → Prop) (w : Fin m → Edge n k) : 0 ≤ weight r A v P w := by
  unfold weight
  split <;> positivity

theorem step_weight (hd : OneStep r k A u v ρ) (P : (Fin m → Edge n k) → Prop)
    (hP : ∀ w, P w → event r A u w) (w : Fin m → Edge n k) :
    (∑ T : Edge n k, weight r A v (fun q => P (Fin.init q)) (Fin.snoc w T)) ≤
      Fintype.card (Edge n k) * Real.exp (-ρ) * weight r A v P w := by
  by_cases hw : P w ∧ ¬event r A v w
  · have he : weight r A v P w = residual r A w := ite_eq_left hw
    rw [he]
    refine le_trans ?_ (hd w (Past.le (hP w hw.1)) (le_of_not_gt fun h => hw.2 (Or.inl h)))
    apply sum_le_sum
    intro T _
    unfold weight
    split
    · exact le_rfl
    · positivity
  · have hz (T : Edge n k) :
        weight r A v (fun q => P (Fin.init q)) (Fin.snoc w T) = 0 := by
      refine ite_eq_right ?_
      rintro ⟨h, hs⟩
      rw [Fin.init_snoc] at h
      exact hw ⟨h, fun hv => hs (event_snoc le_rfl hv T)⟩
    have he : weight r A v P w = 0 := ite_eq_right hw
    simp only [hz, sum_const_zero, he, mul_zero, le_refl]

/-- Lift the event at time `a` to all extensions of length `b`. -/
theorem cumulative_weight [Nonempty (Edge n k)] (hab : a ≤ b)
    (hd : OneStep r k A u v ρ) :
    ∃ P : (Fin b → Edge n k) → Prop,
      qprob P = qprob (event (m := a) (k := k) r A u) ∧
      (∀ w, P w → event r A u w) ∧
      (∑ w, weight r A v P w) ≤ (Fintype.card (Fin b → Edge n k) : ℝ) *
        (cut q n k u * Real.exp (-ρ) ^ (b-a)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    refine ⟨event r A u, rfl, fun _ hw => hw, ?_⟩
    rw [Nat.sub_self, pow_zero, mul_one]
    have h (w : Fin a → Edge n k) : weight r A v (event r A u) w ≤ cut q n k u := by
      unfold weight
      split
      · exact Past.le (show event r A u w ∧ ¬event r A v w from by assumption).1
      · unfold cut
        positivity
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun w _ => h w)
  | succ b hab ih =>
    obtain ⟨P, he, hP, hsum⟩ := ih
    refine ⟨fun w => P (Fin.init w), (Drift.qprob_init P).trans he, ?_, ?_⟩
    · intro w
      cases w using Fin.snocCases with
      | snoc w T =>
        intro hw
        rw [Fin.init_snoc] at hw
        exact event_snoc le_rfl (hP w hw) T
    · rw [Drift.sum_snoc]
      refine (sum_le_sum (s := univ) fun w _ => step_weight hd P hP w).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hsum (by positivity :
        0 ≤ (Fintype.card (Edge n k) : ℝ) * Real.exp (-ρ))).trans ?_
      rw [Drift.card_snoc, Nat.cast_mul, show b+1-a=b-a+1 by omega, pow_succ]
      exact le_of_eq (by ring)

theorem finite_progress [Nonempty (Edge n k)] (hq : 0 < q) (hab : a ≤ b)
    (hd : OneStep r k A u v ρ) :
    qprob (event (m := a) (k := k) r A u) -
      cut q n k u * Real.exp (-ρ) ^ (b-a) / cut q n k v ≤
    qprob (event (m := b) (k := k) r A v) := by
  obtain ⟨P, he, _, hsum⟩ := cumulative_weight hab hd
  rw [← he]
  let target := event (m := b) (k := k) r A v
  let large := fun w => cut q n k v ≤ weight r A v P w
  have hsub : ∀ w, P w → target w ∨ large w := by
    intro w hw
    by_cases h : target w
    · exact Or.inl h
    · right
      change cut q n k v ≤ weight r A v P w
      rw [weight, ite_eq_left (show P w ∧ ¬event r A v w from ⟨hw, h⟩)]
      exact le_of_not_gt fun hlt => h (Or.inl hlt)
  have hmass := (qprob_mono hsub).trans (qprob_or_le target large)
  have hmarkov := qprob_markov _ (weight_nonneg r A v P) (cut_pos hq n k v)
  apply sub_le_iff_le_add.mpr
  refine hmass.trans (add_le_add le_rfl (hmarkov.trans ?_))
  refine div_le_div_of_nonneg_right ?_ (cut_pos hq n k v).le
  rw [div_le_iff₀ (by positivity)]
  exact hsum.trans_eq (mul_comm _ _)

end RandomQSAT.FinalDrift
end
