/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QChain
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Averaging a finite differential chain over successive independent clauses -/

@[expose] public section
namespace RandomQSAT
open Finset
open scoped BigOperators

variable {Ω : Type} [Fintype Ω]

/-- Split the last draw from the preceding independent draws. -/
theorem chain_expect_snoc {j : ℕ} (f : (Fin (j + 1) → Ω) → ℝ) :
    (𝔼 w, f w) = 𝔼 w : Fin j → Ω, 𝔼 B : Ω, f (Fin.snoc w B) := by
  let e : (Fin j → Ω) × Ω ≃ (Fin (j + 1) → Ω) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Ω)
  symm
  rw [← Finset.expect_product', Finset.univ_product_univ]
  exact Fintype.expect_equiv e _ _ fun _ => rfl

private theorem chain_expect_continuous (f : Ω → ℝ → ℝ)
    (h : ∀ w, ContinuousOn (f w) (Set.Icc 0 1)) :
    ContinuousOn (fun t => 𝔼 w, f w t) (Set.Icc 0 1) := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (continuousOn_finsetSum _ (fun i _ => h i)).div_const _

private theorem chain_expect_deriv (f : Ω → ℝ → ℝ) (z : Ω → ℝ) {t : ℝ}
    (h : ∀ w, HasDerivAt (f w) (z w) t) :
    HasDerivAt (fun s => 𝔼 w, f w s) (𝔼 w, z w) t := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (HasDerivAt.fun_sum (fun i _ => h i)).div_const _

/-- Average the pointwise differential inequalities and apply the finite
chain comparison. Appending one independent sample decreases the terminal
value, so its expectation is antitone in the length of the sample. -/
theorem chain_comparison_expect [Nonempty Ω] {M : ℕ} {τ : ℝ}
    (U : (j : ℕ) → (Fin j → Ω) → ℝ → ℝ) (hτ : 0 < τ) (hM : τ < M)
    (hn : ∀ j w t, 0 ≤ U j w t)
    (hm : ∀ j w B, U (j + 1) (Fin.snoc w B) 1 ≤ U j w 1)
    (hc : ∀ j w, ContinuousOn (U j w) (Set.Icc 0 1))
    (hd : ∀ j w t, t ∈ Set.Ioo (0 : ℝ) 1 → ∃ z, HasDerivAt (U j w) z t ∧
      z ≤ τ * (U j w t - 𝔼 B, U (j + 1) (Fin.snoc w B) t)) :
    (1 - τ / M) * (𝔼 w, U M w 1) ≤ 𝔼 w, U 0 w 0 := by
  let V (j : ℕ) (t : ℝ) := 𝔼 w, U j w t
  have hv : Antitone (fun j => V j 1) := by
    refine antitone_nat_of_succ_le fun j => ?_
    change (𝔼 w, U (j + 1) w 1) ≤ 𝔼 w, U j w 1
    rw [chain_expect_snoc]
    refine expect_le_expect fun w _ => ?_
    calc
      _ ≤ 𝔼 _B : Ω, U j w 1 := expect_le_expect fun B _ => hm j w B
      _ = U j w 1 := Fintype.expect_const _
  refine chain_comparison V hτ hM (fun t _ => expect_nonneg fun w _ => hn _ w t)
    (fun j hj => hv hj.le) (fun j _ => chain_expect_continuous _ (hc j)) ?_
  intro j _ t ht
  let z (w : Fin j → Ω) := (hd j w t ht).choose
  refine ⟨𝔼 w, z w, chain_expect_deriv (U j) z (fun w => (hd j w t ht).choose_spec.1), ?_⟩
  unfold V
  rw [chain_expect_snoc (j := j), ← expect_sub_distrib, mul_expect]
  exact expect_le_expect fun w _ => (hd j w t ht).choose_spec.2

end RandomQSAT
