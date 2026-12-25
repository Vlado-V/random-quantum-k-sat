/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QTailJoint
public import QubitThreshold.QProbTendsto

/-!
# Number of initially high sites

Charge each candidate set of high sites its joint upper tail. A binomial
sum then bounds the probability of having too many high sites by an
exponential in minus the expected scale of the exceptional set.
-/

@[expose] public section

noncomputable section
open Finset Real Filter Topology QubitThreshold
namespace RandomQSAT

namespace QTail

variable {k n : ℕ} {x L : ℝ}

private theorem charge_le (hk : 4 ≤ k) (hL : 1 ≤ L) (hl : 20 ≤ log L)
    {s : ℕ} (hs : 1 / L ^ (20 * k) * n < (s : ℝ)) :
    exp (-24 * k * log L * s) ≤
      exp (-2 * (1 / L ^ (20 * k)) * n) * (1 / L ^ (20 * k)) ^ s := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hL' : 0 < L := by linarith
  have hkl : (2 : ℝ) ≤ 4 * k * log L := by nlinarith only [hk', hl]
  have hp : 1 / L ^ (20 * k) = exp (-20 * k * log L) := by
    rw [show -20 * (k : ℝ) * log L = -(((20 * k : ℕ) : ℝ) * log L) by
      push_cast; ring, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hL', one_div]
  rw [show (1 / L ^ (20 * k)) ^ s = exp (-20 * k * log L) ^ s by rw [hp],
    ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hs, mul_le_mul_of_nonneg_right hkl (Nat.cast_nonneg s)]

private theorem powerset_bound (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (∑ H ∈ (univ : Finset (Fin n)).powerset,
      exp (-2 * p * n) * p^H.card) ≤ exp (-(n * p)) := by
  rw [← Finset.mul_sum]
  have hsum : (∑ H ∈ (univ : Finset (Fin n)).powerset, p^H.card) ≤
      exp ((n : ℝ) * p) := by
    calc
      _ = ∏ _v : Fin n, (1 + p) := by
        rw [Finset.prod_one_add (f := fun _ => p)]
        simp only [Finset.prod_const]
      _ = (1 + p)^n := by simp
      _ ≤ _ := by
        rw [Real.exp_nat_mul]
        apply pow_le_pow_left₀ (by positivity)
        simpa only [add_comm] using Real.add_one_le_exp p
  refine (mul_le_mul_of_nonneg_left hsum (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem initial_bound (hk : 4 ≤ k) (hn : k ≤ n) (hL : 1 ≤ L) (hl : 20 ≤ log L)
    (hη : margin k L ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    qprob (fun w : Fin (count n k L x) → Edge n k =>
      ¬ highSmall (supports w) k L x) ≤ exp (-(n * (1 / L ^ (20 * k)))) := by
  let P (H : Finset (Fin n)) (w : Fin (count n k L x) → Edge n k) :=
    1 / L ^ (20 * k) * n < (H.card : ℝ) ∧ H ⊆ highSites (supports w) k L x
  have hL' : 0 < L := by linarith
  refine le_trans ?_ (le_trans (qprob_exists_mem_le univ.powerset P) ?_)
  · apply qprob_mono
    intro w hw
    refine ⟨highSites (supports w) k L x, mem_powerset.mpr (subset_univ _), ?_, Subset.rfl⟩
    simpa only [highSmall, Fintype.card_fin, not_le] using hw
  refine le_trans (Finset.sum_le_sum ?_) (powerset_bound n (p := 1 / L ^ (20 * k))
    (by positivity))
  intro H _
  by_cases hs : 1 / L ^ (20 * k) * n < (H.card : ℝ)
  · have hb := joint_bound hk hn hL hl hη hx ∅ ∅ H
    simp only [empty_subset, true_and, card_empty, Nat.cast_zero, mul_zero, pow_zero, one_mul,
      zero_sub] at hb
    refine le_trans (qprob_mono (fun _ hw => hw.2)) (hb.trans ?_)
    simpa only [neg_mul] using charge_le hk hL hl hs
  · rw [(qprob_eq_zero_iff (P H)).mpr (fun _ hw => hs hw.1)]
    positivity

end QTail

theorem tendsto_highSmall {k : ℕ} {L x : ℝ}
    (hk : 4 ≤ k) (hL : 1 ≤ L) (hl : 20 ≤ Real.log L)
    (hη : margin k L ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k L x) → Edge n k =>
      highSmall (supports w) k L x)) atTop (𝓝 1) := by
  have hL' : 0 < L := by linarith
  have hp : 0 < 1 / L ^ (20 * k) := by positivity
  have ht : Tendsto (fun n : ℕ => exp (-(n * (1 / L ^ (20 * k))))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hp))
  have hlim : Tendsto (fun n : ℕ => 1 - exp (-(n * (1 / L ^ (20 * k))))) atTop (𝓝 1) := by
    simpa using ht.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  filter_upwards [eventually_ge_atTop k] with n hn
  have := edge_nonempty hn
  have hbound := QTail.initial_bound hk hn hL hl hη hx
  rw [qprob_not] at hbound
  exact sub_le_comm.mp hbound

end RandomQSAT
end
