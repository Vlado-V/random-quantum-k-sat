/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPathStep
public import QubitThreshold.QFiberLog

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A lower bound for survival under successive refreshes

Use Jensen's inequality from the final refresh backwards. Uniform resampling
within each fiber preserves the uniform law on the family. Thus at each step
the only cost in the lower bound is that block's mean entropy deficit.
-/

@[expose] public section
namespace RandomQSAT
open QubitThreshold Finset
variable {n q P : ℕ}

private theorem mean_log_le {α : Type} {S : Finset α} (hS : S.Nonempty)
    (u : α → ℝ) (hu : ∀ x ∈ S, 0 < u x) :
    (∑ x ∈ S, Real.log (u x)) / S.card ≤ Real.log ((∑ x ∈ S, u x) / S.card) := by
  let m := (∑ x ∈ S, u x) / S.card
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hm : 0 < m := div_pos (sum_pos hu hS) hc
  have h (x) (hx : x ∈ S) : Real.log (u x) - Real.log m ≤ u x / m - 1 := by
    rw [← Real.log_div (hu x hx).ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hu x hx) hm)
  have hs := sum_le_sum h
  rw [sum_sub_distrib, sum_sub_distrib, ← Finset.sum_div, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, show (∑ x ∈ S, u x) / m = S.card from
      (div_eq_iff hm.ne').mpr (by rw [mul_comm, div_mul_cancel₀ _ hc.ne'])] at hs
  exact (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact sub_nonpos.mp (hs.trans (sub_self _).le))

/-- Jensen's inequality with an ambient normalization. This also records the
positivity needed to take logs at the previous step. -/
private theorem log_normalized_sum {α : Type} {S : Finset α} (hS : S.Nonempty)
    (u : α → ℝ) (hu : ∀ x ∈ S, 0 < u x) {D p : ℝ} (hD : 0 < D)
    (hp : (∑ x ∈ S, u x) / D ≤ p) :
    0 < p ∧ (∑ x ∈ S, Real.log (u x)) / S.card -
      (Real.log D - Real.log S.card) ≤ Real.log p := by
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hs := sum_pos hu hS
  have hl := mean_log_le hS u hu
  have h0 := div_pos hs hD
  refine ⟨h0.trans_le hp, le_trans ?_ (Real.log_le_log h0 hp)⟩
  rw [Real.log_div hs.ne' hD.ne']
  rw [Real.log_div hs.ne' hc.ne'] at hl
  linarith

variable {F A : Finset (Word q (Fin n))}

/-- The cost of a single refresh is the mean fiber deficit. -/
private theorem log_refresh_step (hq : 0 < q) (hsub : F ⊆ A)
    (S : Fin (P + 1) → Finset (Fin n))
    (hu : ∀ y ∈ F, 0 < refreshStayFrom (fun i : Fin P => S i.succ) A y)
    (x : Word q (Fin n)) (hx : x ∈ F) :
    0 < refreshStayFrom S A x ∧
      (∑ y ∈ wordFiber F (S 0) x,
        Real.log (refreshStayFrom (fun i : Fin P => S i.succ) A y)) /
          (wordFiber F (S 0) x).card - fiberV F (S 0) x ≤ Real.log (refreshStayFrom S A x) := by
  let u := refreshStayFrom (fun i : Fin P => S i.succ) A
  have hl := wordFiber_sum_le_refresh_average hq F (S 0) x u
    (refreshStayFrom_nonneg _ A)
  have h := log_normalized_sum (card_pos.mp (wordFiber_pos (S 0) hx))
    u (fun y hy => hu y (mem_wordFiber.mp hy).1) (by positivity) hl
  rw [refreshStayFrom_succ, ite_eq_left (hsub hx), fiberV, ← Real.log_pow]
  exact h

private theorem refreshStayFrom_log_sum (hq : 0 < q) (hsub : F ⊆ A)
    (S : Fin P → Finset (Fin n)) :
    (∀ x ∈ F, 0 < refreshStayFrom S A x) ∧
      -(∑ i, ∑ x ∈ F, fiberV F (S i) x) ≤
        ∑ x ∈ F, Real.log (refreshStayFrom S A x) := by
  induction P with
  | zero =>
    have he (x) (hx : x ∈ F) : refreshStayFrom S A x = 1 := by
      rw [refreshStayFrom_zero, ite_eq_left (hsub hx)]
    refine ⟨fun x hx => by rw [he x hx]; exact one_pos, ?_⟩
    rw [sum_eq_zero (f := fun x => Real.log (refreshStayFrom S A x))
      (fun x hx => by rw [he x hx, Real.log_one])]
    simp
  | succ P ih =>
    obtain ⟨hu, hl⟩ := ih (fun i : Fin P => S i.succ)
    have hstep := log_refresh_step hq hsub S hu
    refine ⟨fun x hx => (hstep x hx).1, ?_⟩
    have h := sum_le_sum fun x hx => (hstep x hx).2
    rw [sum_sub_distrib, sum_wordFiber_average] at h
    rw [Fin.sum_univ_succ, neg_add_rev, ← sub_eq_add_neg]
    exact (sub_le_sub hl le_rfl).trans h

/-- Jensen lower bound for a fixed sequence of refreshes, including the cost
of initializing at a uniform member of the smaller family. -/
theorem refreshStay_log_lower (hq : 0 < q) (hsub : F ⊆ A) (hF : F.Nonempty)
    (S : Fin P → Finset (Fin n)) :
    0 < refreshStay S A ∧ Real.log ((F.card : ℝ) / (q : ℝ)^n) -
      (∑ i, (∑ x ∈ F, fiberV F (S i) x) / F.card) ≤ Real.log (refreshStay S A) := by
  obtain ⟨hu, hl⟩ := refreshStayFrom_log_sum hq hsub S
  have hc : (Fintype.card (Word q (Fin n)) : ℝ) = (q : ℝ)^n := by
    simp [Word]
  have hp : (∑ x ∈ F, refreshStayFrom S A x) / (q : ℝ)^n ≤ refreshStay S A := by
    rw [refreshStay, hc]
    refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ F)
      (fun x _ _ => refreshStayFrom_nonneg S A x)) (by positivity)
  obtain ⟨hpos, hlog⟩ := log_normalized_sum hF _ hu (by positivity) hp
  refine ⟨hpos, le_trans ?_ hlog⟩
  have hf : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hF)
  have havg := div_le_div_of_nonneg_right hl hf.le
  rw [neg_div] at havg
  rw [← Finset.sum_div, Real.log_div hf.ne' (by positivity)]
  linarith

/-- Averaging over the sequence of blocks costs only the average of its
deficits. No independence of these blocks is needed. -/
theorem refreshStay_log_mean_lower {I : Type} [Fintype I] [Nonempty I]
    (hq : 0 < q) (hsub : F ⊆ A) (hF : F.Nonempty)
    (S : I → Fin P → Finset (Fin n)) {a : ℝ}
    (h : (∑ i, refreshStay (S i) A) / Fintype.card I ≤ Real.exp a) :
    Real.log ((F.card : ℝ) / (q : ℝ)^n) -
      (∑ i, ∑ j, (∑ x ∈ F, fiberV F (S i j) x) / F.card) / Fintype.card I ≤ a := by
  have hi (i : I) := refreshStay_log_lower hq hsub hF (S i)
  have hu (i : I) (_ : i ∈ univ) := (hi i).1
  have hj := mean_log_le univ_nonempty (fun i => refreshStay (S i) A) hu
  rw [card_univ] at hj
  have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr := Real.log_le_log (div_pos (sum_pos hu univ_nonempty) hc) h
  rw [Real.log_exp] at hr
  refine le_trans ?_ (hj.trans hr)
  have hl := sum_le_sum (s := univ) fun i _ => (hi i).2
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hl
  have hmean := div_le_div_of_nonneg_right hl hc.le
  rwa [sub_div, mul_comm (Fintype.card I : ℝ), mul_div_cancel_right₀ _ hc.ne'] at hmean

end RandomQSAT
