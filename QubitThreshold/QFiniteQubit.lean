/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiniteQubitRank
public import QubitThreshold.QDriftProgress
public import QubitThreshold.FiniteBoundProgress
public import QubitThreshold.QSamplingDensity

/-!
# Finite-arity integral bound for qubits

The logarithmic survival estimate for a rank-one product constraint
integrates to a bound in both row models. We first work with independent
supports, then transfer to uniformly chosen distinct supports.
-/

@[expose] public section
open QubitThreshold Filter Topology Finset
namespace RandomQSAT

open FinalDrift

variable {k : ℕ} {a x y u v R : ℝ}

private def qubitProgress (k : ℕ) (x u : ℝ) : Prop :=
  Tendsto (fun n => qprob (event (m := count n k (2^k) x) (k := k) 1
    (univ : Finset (Word 2 (Fin n))) (u * Real.log 2))) atTop (𝓝 1)

private theorem qubitProgress_zero (k : ℕ) : qubitProgress k 0 0 := by
  unfold qubitProgress
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have := edge_nonempty hn
  symm
  refine le_antisymm (qprob_le_one _) ?_
  rw [← qprob_true (Ω := Fin (count n k (2^k) 0) → Edge n k), zero_mul]
  exact qprob_mono fun w _ => past_zero _ _ w

private theorem qubitProgress_step (hk : 0 < k) (hx : 0 ≤ x) (hxy : x < y)
    (hu : 0 ≤ u) (huk : u < k) (hR : 0 < R)
    (hr : 1 - Real.exp (-R) < ((1 + u / k) / 2)^k)
    (hcost : (v - u) * Real.log 2 * k < (y - x) * 2^k * R)
    (hp : qubitProgress k x u) : qubitProgress k y v := by
  have hL : 0 < (2 : ℝ)^k := by positivity
  have ht : (v * Real.log 2 - u * Real.log 2) * k < R * 2^k * (y - x) := by
    rw [← sub_mul]
    exact hcost.trans_eq (by ring)
  have he := FinalDrift.tendsto_error (by decide : 0 < 2) hk hL hx hxy.le (mul_pos hR hL) ht
  unfold qubitProgress at hp ⊢
  have h := hp.sub he
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  filter_upwards [eventually_ge_atTop k, BinaryProjection.eventually_step hk hu huk hr v]
    with n hn hstep
  have := edge_nonempty hn
  dsimp only [FinalDrift.error]
  rw [mul_div_cancel_right₀ _ hL.ne']
  exact finite_progress (by decide : 0 < 2) (count_mono n k hL.le hxy.le) (hstep univ)

private theorem qubitProgress_terminal (hk : 0 < k)
    (ha : (∫ t in (0 : ℝ)..1, finiteCost k t) < a) :
    qubitProgress k (a * (k : ℝ)^2 / 2^k) k := by
  refine finiteCost_induction hk ha (P := qubitProgress k) (qubitProgress_zero k) ?_
  intro x y u v R hx hxy _ hu huv hv hR hr hcost hp
  exact qubitProgress_step hk hx hxy hu (huv.trans_le hv) hR hr hcost hp

private theorem residual_full {n m : ℕ} (w : Fin m → Edge n k) :
    residual 1 (univ : Finset (Word 2 (Fin n))) w = pDim 2 1 (supports w) := by
  have h : coordPlane (univ : Finset (Word 2 (Fin n))) = ⊤ := by
    ext ψ
    simp [mem_coordPlane]
  unfold FinalDrift.residual pDim
  congr 2
  funext f
  rw [h, top_inf_eq]

/-- For every positive arity and every density above the integral, the
generic product model with independent supports has zero satisfying
dimension with probability tending to one. -/
theorem finite_qubit_product (hk : 0 < k)
    (ha : (∫ t in (0 : ℝ)..1, finiteCost k t) < a) :
    Tendsto (fun n => qprob (fun w : Fin (count n k (2^k) (a * (k : ℝ)^2 / 2^k)) → Edge n k =>
      pDim 2 1 (supports w) = 0)) atTop (𝓝 1) := by
  have hp := qubitProgress_terminal hk ha
  unfold qubitProgress at hp
  refine qprob_tendsto_mono ?_ hp
  filter_upwards with n w hw
  rw [← residual_full w]
  exact Past.eq_zero (q := 2) le_rfl hk (by rw [Nat.cast_ofNat]; exact hw)

/-- The same conclusion in both row and support sampling models. -/
theorem finite_qubit_unsat (hk : 3 ≤ k) (s : Sampling) (d : RowModel)
    (ha : (∫ t in (0 : ℝ)..1, finiteCost k t) < a) :
    a ∈ unsatRegion s d 2 1 k := by
  have hk' : 0 < k := by omega
  have ha' : 0 < a := (intervalIntegral.integral_nonneg zero_le_one
    (fun _ hs => finiteCost_nonneg hk' hs)).trans_lt ha
  have h := unsatRegion_of_product hk s d (by positivity) (by positivity)
    (finite_qubit_product hk' ha)
  rwa [div_mul_cancel₀ _ (by positivity : (2 : ℝ)^k ≠ 0),
    mul_div_cancel_right₀ _ (by positivity : (k : ℝ)^2 ≠ 0)] at h

/-- The finite-arity upper bound for rank-one qubit clauses, uniform over
the general and product models and both support sampling conventions. -/
theorem finite_qubit_bound (hk : 3 ≤ k) (s : Sampling) (d : RowModel) :
    alphaUnsat s d 2 1 k ≤ ∫ t in (0 : ℝ)..1, finiteCost k t := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  exact ha'.not_ge (csInf_le (unsatRegion_bddBelow s d 2 1 k)
    (finite_qubit_unsat hk s d ha))

end RandomQSAT
