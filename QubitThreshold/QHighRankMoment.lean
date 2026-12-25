/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QHighRankPair
public import QubitThreshold.QProbTendsto

/-!
# A common site with high probability

The number of sites covered by all batches has variance at most the number
of sites. A linear lower bound on the size of each batch gives a uniform
positive lower bound on the probability of covering a given site.
-/

@[expose] public section
open QubitThreshold Finset Filter Topology
namespace RandomQSAT.HighRank

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {n k q b : ℕ} {p c : ℝ}

private theorem variance (P : Fin n → Ω → Prop) [∀ v, DecidablePred (P v)]
    (h : ∀ v, qprob (P v) = p) (hp : ∀ u v, u ≠ v → NegPair (P u) (P v)) :
    (∑ w, (∑ v, ((if P v w then (1 : ℝ) else 0) - p)) ^ 2) / Fintype.card Ω ≤ n := by
  let X (v : Fin n) (w : Ω) := (if P v w then (1 : ℝ) else 0) - p
  have he (u v : Fin n) (w : Ω) : X u w * X v w =
      (if P u w ∧ P v w then (1 : ℝ) else 0) -
      p * (if P u w then 1 else 0) - p * (if P v w then 1 else 0) + p^2 := by
    by_cases hu : P u w <;> by_cases hv : P v w <;> simp [X, hu, hv] <;> ring
  have hc (u v : Fin n) : (∑ w, X u w * X v w) / Fintype.card Ω =
      qprob (fun w => P u w ∧ P v w) - p^2 := by
    simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, add_div, sub_div,
      mul_div_assoc, ← qprob_eq_sum, h]
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]
    ring
  have hb (u v : Fin n) : (∑ w, X u w * X v w) / Fintype.card Ω ≤
      if u = v then (1 : ℝ) else 0 := by
    rw [hc]
    by_cases huv : u = v
    · rw [ite_eq_left huv]
      exact (sub_le_self _ (sq_nonneg p)).trans (qprob_le_one _)
    · rw [ite_eq_right huv, sub_nonpos, sq]
      simpa only [NegPair, h] using hp u v huv
  change (∑ w, (∑ v, X v w)^2) / Fintype.card Ω ≤ _
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm, sum_div]
  calc
    _ ≤ ∑ u : Fin n, ∑ v : Fin n, if u = v then (1 : ℝ) else 0 := by
      refine sum_le_sum fun u _ => ?_
      rw [sum_comm, sum_div]
      exact sum_le_sum fun v _ => hb u v
    _ = _ := by simp

private theorem miss_le (P : Fin n → Ω → Prop) (hn : 0 < n) (hp : 0 < p)
    (h : ∀ v, qprob (P v) = p) (hpair : ∀ u v, u ≠ v → NegPair (P u) (P v)) :
    qprob (fun w => ¬∃ v, P v w) ≤ (1 : ℝ) / n / p^2 := by
  classical
  let X (w : Ω) := (∑ v, ((if P v w then (1 : ℝ) else 0) - p))^2
  have ht : 0 < ((n : ℝ) * p)^2 := by positivity
  have hm := qprob_markov X (fun _ => sq_nonneg _) ht
  calc
    _ ≤ qprob (fun w => ((n : ℝ) * p)^2 ≤ X w) := by
      refine qprob_mono fun w hw => ?_
      have he (v : Fin n) : ¬ P v w := fun hv => hw ⟨v, hv⟩
      simp [X, he]
    _ ≤ n / ((n : ℝ) * p)^2 := hm.trans (div_le_div_of_nonneg_right (variance P h hpair) ht.le)
    _ = _ := by field_simp

private theorem cover_lb (hkn : k ≤ n) (hk : 2 ≤ k) (hb : c * n ≤ (b : ℝ)) :
    (1 - Real.exp (-c)) ≤ 1 - (1 - (k : ℝ) / n)^b := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have he : 1 - (k : ℝ) / n ≤ Real.exp (-(k : ℝ) / n) := by
    rw [neg_div, sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  apply sub_le_sub_left
  refine (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn).mpr hkn')) he b).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hn]
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  nlinarith [Nat.cast_nonneg (α := ℝ) b]

/-- A fixed number of batches of linear size have a common site with high
probability. Each sample within each batch is an independent uniform edge. -/
theorem covered_limit (q : ℕ) (hk : 2 ≤ k) (hc : 0 < c) (m : ℕ → ℕ)
    (hm : ∀ n, c * n ≤ (m n : ℝ)) :
    Tendsto (fun n => qprob (fun w : Fin q → Fin (m n) → Edge n k =>
      ∃ v, covered v w)) atTop (𝓝 1) := by
  let d := (1 - Real.exp (-c))^q
  have hd : 0 < d := pow_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))) _
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / n / d^2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (d^2)
  let P (n : ℕ) (w : Fin q → Fin (m n) → Edge n k) := ¬∃ v, covered v w
  have hp : Tendsto (fun n => qprob (P n)) atTop (𝓝 0) := by
    refine qprob_tendsto_zero ?_ ht
    filter_upwards [eventually_ge_atTop k] with n hn
    have := edge_nonempty hn
    have hl : d ≤ (1 - (1 - (k : ℝ) / n) ^ m n)^q :=
      pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)).le)
        (cover_lb hn hk (hm n)) q
    refine (miss_le (covered (k := k) (q := q) (b := m n)) (by omega) (hd.trans_le hl)
      (qprob_covered hn) (fun _ _ huv => negPair_covered hk hn huv)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hd.le hl _)
  have hΩ : ∀ᶠ n : ℕ in atTop, Nonempty (Fin q → Fin (m n) → Edge n k) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact ⟨fun _ _ => Classical.choice (edge_nonempty hn)⟩
  simpa only [P, not_not] using qprob_tendsto_not hΩ hp

end RandomQSAT.HighRank
