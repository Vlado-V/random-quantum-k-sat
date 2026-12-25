/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.DriftBasic
public import Mathlib.Tactic.Positivity.Finset

/-!
# Finite drift estimate

The event tracked at the beginning of a stage is pulled back along the map
forgetting its most recent clause. Sparse histories can leave the tracked
population, but a nonsparse history cannot return. This makes it possible
to use the conditional one-step bound without conditioning on a future event.
-/
@[expose] public section

noncomputable section
open Finset
namespace QubitThreshold.Drift

variable {Ω : Type} [Fintype Ω] {m n k a b D cap : ℕ} {u v R : ℝ}

/-- Expose the last sample after the prefix. -/
theorem sum_snoc (f : (Fin (m+1) → Ω) → ℝ) :
    (∑ w, f w) = ∑ w : Fin m → Ω, ∑ t : Ω, f (Fin.snoc w t) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => Ω)).sum_comp f,
      Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem card_snoc (Ω : Type) [Fintype Ω] (m : ℕ) :
    Fintype.card (Fin (m+1) → Ω) = Fintype.card Ω * Fintype.card (Fin m → Ω) :=
  (Fintype.card_congr (Fin.snocEquiv (fun _ : Fin (m+1) => Ω)).symm).trans
    (Fintype.card_prod _ _)

/-- Forgetting the final uniformly sampled support preserves every event
that depends only on the prefix. -/
theorem qprob_init [Nonempty Ω] (P : (Fin m → Ω) → Prop) :
    qprob (fun w : Fin (m+1) → Ω => P (Fin.init w)) = qprob P := by
  classical
  rw [qprob_eq_sum, qprob_eq_sum, sum_snoc, card_snoc, Nat.cast_mul]
  simp only [Fin.init_snoc, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  exact mul_div_mul_left _ _ (by positivity)

def Good (D : ℕ) (u : ℝ) (w : Fin m → Edge n k) : Prop :=
  HasCore (fun i => (w i).1) k D ∧ Reached n k u (dimAt w)

def Sparse (cap : ℕ) (w : Fin m → Edge n k) : Prop :=
  tinySparse (fun i => (w i).1) k cap

theorem Good.snoc {w : Fin m → Edge n k} (h : Good D u w) (T : Edge n k) :
    Good D u (Fin.snoc w T) :=
  ⟨h.1.snoc T, h.2.mono (dimAt_snoc_le w T)⟩

open scoped Classical in
def weight (cap : ℕ) (P : (Fin m → Edge n k) → Prop) (w : Fin m → Edge n k) : ℝ :=
  if P w ∧ Sparse cap w then dimAt w else 0

theorem weight_nonneg (cap : ℕ) (P : (Fin m → Edge n k) → Prop) (w : Fin m → Edge n k) :
    0 ≤ weight cap P w := by
  unfold weight
  split <;> positivity

theorem weight_le (cap : ℕ) (P : (Fin m → Edge n k) → Prop) (w : Fin m → Edge n k) :
    weight cap P w ≤ dimAt w := by
  unfold weight
  split
  · exact le_rfl
  · positivity

def OneStep (n k D cap m : ℕ) (u R : ℝ) : Prop :=
  ∀ w : Fin m → Edge n k, Regular (fun i => (w i).1) k D cap → 0 < dimAt w →
    (dimAt w : ℝ) ≤ Real.exp ((1 - u / k) * Real.log 2 * n) →
    (∑ T : Edge n k, (dimAt (Fin.snoc w T) : ℝ)) ≤
      Fintype.card (Edge n k) * Real.exp (-R) * dimAt w

theorem step_weight (hd : OneStep n k D cap m u R)
    (P : (Fin m → Edge n k) → Prop) (hP : ∀ w, P w → Good D u w)
    (w : Fin m → Edge n k) :
    (∑ T : Edge n k, weight cap (fun q => P (Fin.init q)) (Fin.snoc w T)) ≤
      Fintype.card (Edge n k) * Real.exp (-R) * weight cap P w := by
  classical
  by_cases hw : P w ∧ Sparse cap w
  · have he : weight cap P w = (dimAt w : ℝ) := ite_eq_left hw
    rw [he]
    refine (sum_le_sum (fun T _ => weight_le _ _ (Fin.snoc w T))).trans ?_
    by_cases hdim : 0 < dimAt w
    · exact hd w ⟨hw.2, (hP w hw.1).1⟩ hdim (hP w hw.1).2.le
    · have hz (T : Edge n k) := Nat.eq_zero_of_le_zero
        ((dimAt_snoc_le w T).trans (Nat.le_of_not_lt hdim))
      simp [hz, Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hdim)]
  · have hz (T : Edge n k) :
        weight cap (fun q => P (Fin.init q)) (Fin.snoc w T) = 0 := by
      refine ite_eq_right ?_
      rintro ⟨h, hs⟩
      rw [Fin.init_snoc] at h
      exact hw ⟨h, tinySparse.init hs⟩
    have he : weight cap P w = 0 := ite_eq_right hw
    simp only [hz, sum_const_zero, he, mul_zero, le_refl]

/-- Extend exactly the starting histories satisfying the core and dimension
conditions. At the final stage the sum counts only the sparse extensions. -/
theorem cumulative_weight [Nonempty (Edge n k)] (hab : a ≤ b)
    (hd : ∀ m < b, OneStep n k D cap m u R) :
    ∃ P : (Fin b → Edge n k) → Prop,
      qprob P = qprob (Good (n := n) (k := k) (m := a) D u) ∧
      (∀ w, P w → Good D u w) ∧
      (∑ w, weight cap P w) ≤ (Fintype.card (Fin b → Edge n k) : ℝ) *
        (Real.exp ((1 - u / k) * Real.log 2 * n) * Real.exp (-R) ^ (b-a)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    refine ⟨Good D u, rfl, fun _ hw => hw, ?_⟩
    rw [Nat.sub_self, pow_zero, mul_one]
    let M := Real.exp ((1 - u / k) * Real.log 2 * n)
    have h (w : Fin a → Edge n k) : weight cap (Good D u) w ≤ M := by
      unfold weight
      split
      · exact (show Good D u w ∧ Sparse cap w from by assumption).1.2.le
      · exact (Real.exp_pos _).le
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun w _ => h w)
  | succ b hab ih =>
    obtain ⟨P, he, hP, hsum⟩ := ih (fun m hm => hd m (by omega))
    refine ⟨fun w => P (Fin.init w), (qprob_init P).trans he, ?_, ?_⟩
    · intro w
      cases w using Fin.snocCases with
      | snoc w T =>
        intro hw
        rw [Fin.init_snoc] at hw
        exact (hP w hw).snoc T
    · rw [sum_snoc]
      refine (sum_le_sum (s := univ) fun w _ =>
        step_weight (hd b (by omega)) P hP w).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hsum (by positivity :
        0 ≤ (Fintype.card (Edge n k) : ℝ) * Real.exp (-R))).trans ?_
      rw [card_snoc, Nat.cast_mul, show b+1-a=b-a+1 by omega, pow_succ]
      exact le_of_eq (by ring)

/-- Markov's bound includes the final level `v = k`, where the threshold
in the denominator is one and every positive dimension is an integer. -/
theorem finite_progress [Nonempty (Edge n k)] (hk : 0 < k) (hv : v ≤ k)
    (hab : a ≤ b) (hd : ∀ m < b, OneStep n k D cap m u R) :
    qprob (Good (n := n) (k := k) (m := a) D u) +
      qprob (Sparse (n := n) (k := k) (m := b) cap) - 1 -
      Real.exp ((1 - u / k) * Real.log 2 * n) * Real.exp (-R) ^ (b-a) /
        Real.exp ((1 - v / k) * Real.log 2 * n) ≤
    qprob (fun w : Fin b → Edge n k => Reached n k v (dimAt w)) := by
  obtain ⟨P, he, _, hsum⟩ := cumulative_weight hab hd
  rw [← he]
  let M := Real.exp ((1 - v / k) * Real.log 2 * n)
  let target := fun w : Fin b → Edge n k => Reached n k v (dimAt w)
  let large := fun w : Fin b → Edge n k => M ≤ weight cap P w
  have hsub : ∀ w, P w ∧ Sparse cap w → target w ∨ large w := by
    intro w hw
    by_cases h : target w
    · exact Or.inl h
    · right
      change M ≤ weight cap P w
      rw [weight, ite_eq_left hw]
      exact le_of_not_reached hv h hk
  have hmass := (qprob_and_ge P (Sparse cap)).trans
    ((qprob_mono hsub).trans (qprob_or_le target large))
  have hmarkov := qprob_markov _ (weight_nonneg cap P) (show 0 < M from Real.exp_pos _)
  apply sub_le_iff_le_add.mpr
  refine hmass.trans (add_le_add le_rfl (hmarkov.trans ?_))
  refine div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [div_le_iff₀ (by positivity)]
  exact hsum.trans_eq (mul_comm _ _)

end QubitThreshold.Drift
end
