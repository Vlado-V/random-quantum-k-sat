/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QHighRankStar
public import QubitThreshold.QHighRankMoment
public import QubitThreshold.QSamplingUniform
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# Vanishing at fixed positive density for large ranks

When the local rank is at least `q^(k-1)`, a single star of degree `q`
suffices. Divide a linear number of clauses into `q` independent batches,
discarding surplus clauses. With high probability one site occurs in every
batch and supplies the star.
-/

@[expose] public section
open QubitThreshold Finset Filter Topology
namespace RandomQSAT

namespace HighRank

variable {q r k n m b : ℕ} {a : ℝ}

private theorem split_le (hkn : k ≤ n) (hr : q ^ (k - 1) ≤ r) (hm : q * b ≤ m) :
    qprob (fun w : Fin q → Fin b → Edge n k => ∃ v, covered v w) ≤
    qprob (fun w : Fin m → Edge n k => pDim q r (supports w) = 0) := by
  have := edge_nonempty hkn
  let u : (Fin q × Fin b) ⊕ Fin (m - q * b) ≃ Fin m :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm)))
  let e := (Equiv.arrowCongr u.symm (Equiv.refl (Edge n k))).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))
  rw [← qprob_left (A := Fin (m - q * b) → Edge n k), ← qprob_equiv e]
  refine qprob_mono ?_
  rintro w ⟨v, hv⟩
  have hh : ∀ i : Fin q, ∃ j : Fin b, v ∈ (w (u (.inl (i, j)))).1 := by
    intro i
    by_contra! hn
    exact hv i hn
  choose j hj using hh
  let g : Fin q ↪ Fin m :=
    ⟨fun i => u (.inl (i, j i)), fun _ _ h => congrArg Prod.fst (Sum.inl.inj (u.injective h))⟩
  exact pDim_zero_of_star (supports w) g v hj (fun i => (w (g i)).property) hr

/-- At any fixed positive density, already product equations have zero
generic solution dimension with high probability. -/
theorem at_density (hk : 2 ≤ k) (hq : 0 < q) (hr : q ^ (k - 1) ≤ r) (ha : 0 < a) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin ⌈a * n⌉₊ → Edge n k =>
      pDim q r (supports w) = 0)) atTop (𝓝 1) := by
  let c := a / (2 * q)
  have hc : 0 < c := by unfold c; positivity
  let b (n : ℕ) := ⌈c * n⌉₊
  have hb := covered_limit q hk hc b (fun _ => Nat.le_ceil _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 / c ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop k, hlarge] with n hn h
  apply split_le hn hr
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  have h₁ : 1 ≤ c * n := by rw [mul_comm]; exact (div_le_iff₀ hc).mp h
  calc
    _ ≤ (q : ℝ) * (c * n + 1) :=
      mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le (by positivity)
    _ ≤ (q : ℝ) * (c * n + c * n) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h₁ _) (by positivity)
    _ = a * n := by unfold c; field_simp; ring
    _ ≤ _ := Nat.le_ceil _

end HighRank

/-- The regime `scale ≤ q` follows for each arity at least two, without
needing an asymptotic estimate on the scale. -/
theorem Growth.eventually_high_rank {L : ℕ → ℝ} (_h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 0 < r → L k = scale q r k →
      L k ≤ q →
      Tendsto (fun n => qprob (fun w :
        Fin (count n k (L k) (1 / Real.exp 1 + 8 * width k (L k))) → Edge n k =>
        pDim q r (supports w) = 0)) atTop (𝓝 1) := by
  filter_upwards [eventually_ge_atTop 2] with k hk
  intro q r hq hr hL hqL
  have hq' : 0 < q := by omega
  have hk' : 1 ≤ k := by omega
  have hdim : q ^ (k - 1) ≤ r := by
    rw [hL, scale, div_le_iff₀ (by positivity), ← Nat.sub_add_cancel hk', pow_succ,
      mul_comm (q : ℝ) (r : ℝ)] at hqL
    exact_mod_cast le_of_mul_le_mul_right hqL (by positivity)
  have hpos : 0 < L k := by rw [hL, scale]; positivity
  let x := 1 / Real.exp 1 + 8 * width k (L k)
  have hx : 0 < x := by unfold x width; positivity
  have ha : 0 < x * L k / (k : ℝ)^2 := by positivity
  refine (HighRank.at_density hk hq' hdim ha).congr' (Eventually.of_forall fun n => ?_)
  have he : ⌈x * L k / (k : ℝ)^2 * n⌉₊ = count n k (L k) x := by
    rw [div_mul_eq_mul_div, count]
  exact congrArg (fun m => qprob (fun w : Fin m → Edge n k =>
    pDim q r (supports w) = 0)) he

end RandomQSAT
