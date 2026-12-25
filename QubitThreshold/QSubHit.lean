/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSubHitMoments
public import QubitThreshold.QSubHitRow
public import QubitThreshold.QSamplingSplit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Closing a single word from a supply of marked sites

A fresh clause may use any mismatch subset of the marks, including the
empty set. After averaging over its support the loss from the quadratic
term is at most `exp 3 / Λ²`. The first term approaches `exp v / Λ` at
the mark density `v / k`.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT
open SubHit

/-- Finite lower bound for an arbitrary set with at most `n / k` marks. -/
theorem qprob_hits_ge {n k q : ℕ} [NeZero q] (hq : 2 ≤ q) (r : ℕ)
    (hk : k ≤ n) (hn : 0 < n) (x : Word q (Fin n)) (S : Finset (Fin n))
    {a : ℝ} (ha : 0 ≤ a) (hs : a * n + k ≤ (S.card : ℝ) + 1)
    (hs' : (S.card : ℝ) * k ≤ n) :
    ((1 + a) ^ k - Real.exp 3 / scale q r k) / scale q r k ≤
      qprob (fun B : Clause n k q r => hits B x S.powerset) := by
  have hL : 0 ≤ scale q r k := by unfold scale; positivity
  calc
    _ = (1 + a) ^ k / scale q r k - Real.exp 3 / (scale q r k) ^ 2 := by
      rw [sub_div, div_div, sq]
    _ ≤ ((∑ f : Edge n k, (2 : ℝ) ^ (f.1 ∩ S).card) / Fintype.card (Edge n k)) /
          scale q r k -
        ((∑ f : Edge n k, (4 : ℝ) ^ (f.1 ∩ S).card) / Fintype.card (Edge n k)) /
          (scale q r k) ^ 2 :=
      sub_le_sub (div_le_div_of_nonneg_right (first_moment_ge hk hn S ha hs) hL)
        (div_le_div_of_nonneg_right (second_moment_le hk hn S hs') (sq_nonneg _))
    _ = (∑ f : Edge n k, ((2 : ℝ) ^ (f.1 ∩ S).card / scale q r k -
        (4 : ℝ) ^ (f.1 ∩ S).card / (scale q r k) ^ 2)) / Fintype.card (Edge n k) := by
      rw [sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, sub_div,
        div_right_comm _ _ (scale q r k), div_right_comm _ _ ((scale q r k) ^ 2)]
    _ ≤ (∑ f : Edge n k, qprob (fun a : Fin r → Word q (Fin n) =>
        hits (f, a) x S.powerset)) / Fintype.card (Edge n k) :=
      div_le_div_of_nonneg_right (sum_le_sum fun f _ => hit_given_support hq r f x S)
        (by positivity)
    _ = _ := (qprob_product (fun (f : Edge n k) (a : Fin r → Word q (Fin n)) =>
      hits (f, a) x S.powerset)).symm

private theorem hit_rate_limit (w : ℝ) :
    Tendsto (fun k : ℕ => (1 + w / k) ^ k - Real.exp 3 / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.exp w)) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun k : ℕ => Real.exp 3 / (k : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  simpa only [sub_zero] using (Real.tendsto_one_add_div_pow_exp w).sub he

/-- At least `⌊v n/k⌋` marks give any fixed closing rate below `exp v`,
uniformly over the alphabet, the row count, the word, and the marked sites. -/
theorem eventually_qprob_hits_ge {v b : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1) (hb : 0 < b) (hb' : b < Real.exp v) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (q r : ℕ) [NeZero q], 2 ≤ q → 0 < r →
      (k : ℝ) ^ 2 ≤ scale q r k → ∀ (σ : Word q (Fin n)) (S : Finset (Fin n)),
      ⌊v * n / k⌋₊ ≤ S.card → b / scale q r k ≤
        qprob (fun B : Clause n k q r => hits B σ S.powerset) := by
  obtain ⟨w, hw, hwv⟩ := exists_between (max_lt hv ((Real.log_lt_iff_lt_exp hb).2 hb'))
  obtain ⟨hw₀, hw₁⟩ := max_lt_iff.mp hw
  have hbw := (Real.log_lt_iff_lt_exp hb).1 hw₁
  filter_upwards [eventually_gt_atTop 0,
    (hit_rate_limit w).eventually (lt_mem_nhds hbw)] with k hk hkRate
  have hk' : 0 < (k : ℝ) := by positivity
  have hnlim : Tendsto (fun n : ℕ => (v - w) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hwv)
  filter_upwards [eventually_ge_atTop k, hnlim.eventually (eventually_ge_atTop ((k : ℝ) ^ 2))]
    with n hn hgap
  intro q r _ hq _hr hL σ S hS
  have hL' : 0 < scale q r k := lt_of_lt_of_le (by positivity) hL
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq hS
  have hlo : w / k * n + k ≤ (T.card : ℝ) + 1 := by
    rw [hT]
    apply le_trans _ (Nat.lt_floor_add_one _).le
    field_simp
    linarith
  have hhi : (T.card : ℝ) * k ≤ n := by
    rw [hT]
    apply le_trans ((le_div_iff₀ hk').mp (Nat.floor_le (by positivity : 0 ≤ v * n / k)))
    exact mul_le_of_le_one_left (by positivity) hv'
  refine le_trans ?_ ((qprob_hits_ge hq r hn (hk.trans_le hn) σ T
    (by positivity : 0 ≤ w / k) hlo hhi).trans ?_)
  · apply div_le_div_of_nonneg_right _ hL'.le
    exact le_trans hkRate.le (sub_le_sub_left (div_le_div_of_nonneg_left
      (Real.exp_pos 3).le (by positivity) hL) _)
  · refine qprob_mono fun B h => ?_
    obtain ⟨l, W, hW, hm⟩ := h
    exact ⟨l, W, mem_powerset.mpr ((mem_powerset.mp hW).trans hTS), hm⟩

/-- The same strict lower rate holds with the penalty for exceptional roots. -/
theorem eventually_qprob_hits_discount {v b : ℝ}
    (hv : 0 < v) (hv' : v ≤ 1) (hb : 0 < b) (hb' : b < Real.exp v) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (q r : ℕ) [NeZero q], 2 ≤ q → 0 < r →
      (k : ℝ) ^ 2 ≤ scale q r k → ∀ (σ : Word q (Fin n)) (S : Finset (Fin n)),
      ⌊v * n / k⌋₊ ≤ S.card → b / scale q r k ≤
        (1 - Real.exp (-(k : ℝ))) * qprob (fun B : Clause n k q r => hits B σ S.powerset) := by
  obtain ⟨c, hbc, hc⟩ := exists_between hb'
  have he : Tendsto (fun k : ℕ => (1 - Real.exp (-(k : ℝ))) * c) atTop (𝓝 c) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_sub 1).mul_const c
  filter_upwards [he.eventually (lt_mem_nhds hbc),
    eventually_qprob_hits_ge hv hv' (hb.trans hbc) hc] with k hlow hhit
  filter_upwards [hhit] with n hn
  intro q r _ hq hr hL σ S hS
  refine (div_le_div_of_nonneg_right hlow.le ((sq_nonneg _).trans hL)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hn q r hq hr hL σ S hS)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp)))

end RandomQSAT
