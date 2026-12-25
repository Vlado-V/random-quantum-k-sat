/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QInterpolateAtDefs
public import QubitThreshold.QPathBudget
public import QubitThreshold.QSamplingMonotone
public import QubitThreshold.QCertificateBasic
public import QubitThreshold.QLimitGrowth
public import QubitThreshold.QWindowLimitsSize

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-word marking below the critical density

A singleton list has no separation constraints and all sites are eligible.
The two intermediate densities leave a positive margin in the interpolation
inequality even after rounding the number of physical clauses.
-/

@[expose] public section

open QubitThreshold Filter Topology Finset
namespace RandomQSAT

variable {n k q r h m : ℕ} {L a b y v c : ℝ}

private theorem comparison_fraction (hk : 0 < k) (hn : 0 < n) (hL : 0 < L)
    (hb : 0 < b) (hby : b < y) :
    b * L * n / (k : ℝ)^2 / count n k L y ≤ b / y := by
  have hy := hb.trans hby
  have hc : y * L * n / (k : ℝ)^2 ≤ count n k L y := Nat.le_ceil _
  have ht : 0 < y * L * n / (k : ℝ)^2 := by positivity
  refine (div_le_div_of_nonneg_left (by positivity) ht hc).trans_eq ?_
  field_simp

/-- A fixed abstract failure exponent survives interpolation. The square root
halves it and the fixed prefactor costs at most another half. -/
theorem InterpolationAt.subMark [NeZero q] (hi : InterpolationAt n k L a b y h m)
    (hk : 0 < k) (hn : 0 < n) (hL : 0 < L) (hb : 0 < b) (hby : b < y)
    (hp : 1 ≤ refreshCount k L)
    (hg : Real.exp (-(c / 4 * n / k)) ≤ 1 - b / y)
    (hs : mass (bits (maskRate k (univ : Finset (Fin n))) (a * n / (k : ℝ)^2))
        (fun S => certFail (absRules S) h m) ≤ Real.exp (-(c * n / k)))
    (hq : 2 ≤ q) (hr : 1 ≤ r) (he : L = scale q r k) (x : Word q (Fin n)) :
    qprob (fun w : Fin (count n k L y) → Clause n k q r =>
      certFail (earlyRules w x univ) h m) ≤ Real.exp (-(c / 4 * n / k)) := by
  let X : Fin 1 → Word q (Fin n) := fun _ => x
  have hsep : SeparatedWords k X := fun i j hij => (hij (Subsingleton.elim i j)).elim
  have hel (i : Fin 1) : eligible k X i = univ := by
    ext u
    simp [eligible, X]
  have h := hi X {0} hq hr he hp hsep
  simp only [mem_singleton, forall_eq, prod_singleton, hel, X] at h
  have hf := hg.trans (sub_le_sub_left (comparison_fraction hk hn hL hb hby) 1)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(c / 4 * n / k)))
  refine (mul_le_mul_of_nonneg_right hf (qprob_nonneg _)).trans
    (h.trans ((Real.sqrt_le_sqrt hs).trans_eq ?_))
  rw [← Real.exp_half, ← Real.exp_add]
  congr 1
  ring

/-- There is room for the comparison and physical densities between the
inverse of the target and the prescribed density, including at criticality. -/
theorem subMark_densities (hy : y ∈ Set.Ioc 0 (1 / Real.exp 1))
    (hv : v ∈ Set.Ioo 0 (entropyU y)) :
    v ≤ 1 ∧ ∃ a b : ℝ, v * Real.exp (-v) < a ∧ a < b ∧ b < y := by
  have hy' := Set.Ioc_subset_Icc_self hy
  have hu := entropyU_mem hy'
  have hv₁ := hv.2.le.trans hu.2
  have hlt : v * Real.exp (-v) < y :=
    (EntropyTools.branch_mono ⟨hv.1.le, hv₁⟩ hu hv.2).trans_eq (entropyU_spec hy')
  obtain ⟨a, ha, hay⟩ := exists_between hlt
  obtain ⟨b, hab, hby⟩ := exists_between hay
  exact ⟨hv₁, a, b, ha, hab, hby⟩

/-- At fixed `k`, the prefactor is absorbed uniformly in every word. -/
theorem eventually_subMark_gap (hk : 0 < k) (hc : 0 < c) (hb : 0 < b) (hby : b < y) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(c / 4 * n / k)) ≤ 1 - b / y := by
  have ht : Tendsto (fun n : ℕ => c / 4 * n / k) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity :
      0 < c / 4)).atTop_div_const (by positivity)
  have hg := sub_pos.mpr ((div_lt_one (hb.trans hby)).mpr hby)
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).eventually (ge_mem_nhds hg)

/-- Additional clauses retain every previous certificate, so a bound at a
fixed density applies at all subsequent times. -/
theorem qprob_certFail_antitone [NeZero q] (hk : k ≤ n) (r h m : ℕ)
    (x : Word q (Fin n)) (U : Finset (Fin n)) :
    Antitone (fun t : ℕ => qprob (fun w : Fin t → Clause n k q r =>
      certFail (earlyRules w x U) h m)) := by
  let _ := edge_nonempty hk
  refine antitone_nat_of_succ_le fun t => ?_
  rw [← qprob_prefix (m := t)]
  refine qprob_mono fun w hw => ?_
  exact lt_of_le_of_lt (card_le_card (certSites_map Fin.castSuccEmb
    (B := earlyRules w x U) (fun _ _ h => h))) hw

end RandomQSAT
