/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiniteQubitAverage
public import QubitThreshold.QDriftFinite
public import QubitThreshold.QPivot

/-!
# The sharp finite-arity one-step estimate for product rows

With one row per clause, the pivot estimate counts each exterior fiber
once. The exact survival factor is used here, keeping the logarithmic
rate in the finite-arity integral.
-/

@[expose] public section
open QubitThreshold Finset Module Filter Topology
namespace RandomQSAT.BinaryProjection
open FinalDrift

variable {k n m : ℕ} {z R t : ℝ}

private theorem pivot_count (F : Finset (Word 2 (Fin n))) (E : Finset (Fin n)) :
    (∑ x ∈ F, min (scale 2 1 E.card) (Real.exp (fiberV F E x))) =
      scale 2 1 E.card * (proj F E).card := by
  rw [proj_card, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [exp_fiberV (by decide) E hx, scale, Nat.cast_one, div_one, mul_one_div]
  exact min_eq_right (div_le_self (by positivity) (by exact_mod_cast wordFiber_pos E hx))

/-- The pivot family is chosen before the new support. For each support
one product row removes at least as many dimensions as the number of
different exterior words. -/
theorem exists_residual_pivots (A : Finset (Word 2 (Fin n))) (w : Fin m → Edge n k) :
    ∃ F ⊆ A, F.card = residual 1 A w ∧
      ∀ T : Edge n k, ((proj F T.1).card : ℝ) ≤
        F.card - (residual 1 A (Fin.snoc w T) : ℝ) := by
  obtain ⟨f, hf⟩ := attained 1 A w
  let W := coordPlane A ⊓ solution (supports w) (prodRows (supports w) f)
  have hW : W ≤ coordPlane A := inf_le_left
  obtain ⟨F, hFA, hcard, hpivot⟩ := exists_pivots_exp le_rfl hW
  refine ⟨F, hFA, hcard.trans hf, fun T => ?_⟩
  obtain ⟨g, hg⟩ := hpivot T.1 1 (by decide)
  rw [pivot_count, ← hcard] at hg
  have hpos : 0 < scale 2 1 T.1.card := by unfold scale; positivity
  exact (le_of_mul_le_mul_left hg hpos).trans (sub_le_sub le_rfl
    (Nat.cast_le.mpr (residual_snoc_le_trial A w f T g)))

private theorem exists_cost (hk : 0 < k) (hz : 0 ≤ z) (hzk : z < k)
    (hr : 1 - Real.exp (-R) < ((1 + z / k) / 2)^k) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1 - z / k) / 2 < t ∧
      1 - Real.exp (-R) < (1 - t)^k := by
  let a := (1 - z / k) / 2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr
    ((div_lt_one (Nat.cast_pos.mpr hk)).mpr hzk).le) (by norm_num)
  have ha' : a < 1 := by
    have hl := div_nonneg hz (Nat.cast_nonneg k (α := ℝ))
    unfold a
    linarith
  have hf : Continuous (fun t : ℝ => (1 - t)^k) := by fun_prop
  have hqa : 1 - Real.exp (-R) < (1 - a)^k := by
    rwa [show 1 - a = (1 + z / k) / 2 by unfold a; ring]
  have hnear : ∀ᶠ t in 𝓝 a, 1 - Real.exp (-R) < (1 - t)^k :=
    hf.continuousAt.eventually (eventually_gt_nhds hqa)
  have habove : ∀ᶠ t in 𝓝[>] a, a < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hu, hv⟩ := (habove.and
    ((hnear.and (eventually_lt_nhds ha')).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t, ha.trans ht.le, hv.le, ht, hu⟩

private theorem eventually_cut (ht : (1 - z / k) / 2 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d →
      (d : ℝ) ≤ cut 2 n k (z * Real.log 2) →
      Real.log d ≤ 2 * Real.log 2 * ((n : ℝ) - k) * t := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (k * t / (t - (1 - z / k) / 2)))] with n hn d hd hdim
  refine (Real.log_le_log (Nat.cast_pos.mpr hd) hdim).trans ?_
  rw [cut, Nat.cast_ofNat, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp]
  have h := (div_le_iff₀ (sub_pos.mpr ht)).mp hn
  rw [show - (z * Real.log 2) * (n : ℝ) / k = - (z / k) * Real.log 2 * n by ring]
  linarith only [mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

/-- The bound is uniform in all histories and in the initial coordinate plane. -/
theorem eventually_step (hk : 0 < k) (hz : 0 ≤ z) (hzk : z < k)
    (hr : 1 - Real.exp (-R) < ((1 + z / k) / 2)^k) (v : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Word 2 (Fin n)),
      OneStep 1 k A (z * Real.log 2) (v * Real.log 2) R := by
  obtain ⟨t, ht, ht', hcost, hrate⟩ := exists_cost hk hz hzk hr
  filter_upwards [eventually_ge_atTop k, eventually_cut hcost] with n hnk hn
  intro A m w hu hv
  obtain ⟨F, _, hcard, hpivot⟩ := exists_residual_pivots A w
  rw [← hcard] at hu hv ⊢
  have hpos : 0 < F.card := by
    exact_mod_cast (cut_pos (by decide : 0 < 2) n k (v * Real.log 2)).trans_le hv
  have hsum := (sum_proj_edges (card_pos.mp hpos) hnk ht ht' (hn _ hpos hu)).trans
    (sum_le_sum (s := univ) fun T _ => hpivot T)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrate.le (Nat.cast_nonneg (Fintype.card (Edge n k))))
    (Nat.cast_nonneg F.card)
  linarith only [hsum, hl]

end RandomQSAT.BinaryProjection
