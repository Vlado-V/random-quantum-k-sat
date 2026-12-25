/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QInterpolateWord
public import QubitThreshold.QInterpolateProduct
public import QubitThreshold.QPattern
public import QubitThreshold.QChainExpect

/-!
# Interpolation between independent completions and a common history

Inactive words have factor one. Their inclusion in the product keeps
the original eligible sets and distance inequalities fixed when only
a sublist of the words is tested.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
namespace RandomQSAT

namespace Interpolation

variable {n k q r p h m : ℕ} [NeZero q] {T τ L : ℝ}

/-- Conditional product at a history of length `j`. -/
def profile (k r h m : ℕ) (x : Fin p → Word q (Fin n)) (I : Finset (Fin p))
    (T : ℝ) (j : ℕ) (w : Fin j → Clause n k q r) (t : ℝ) : ℝ :=
  ∏ i, factor (i ∈ I) h m (x i) (eligible k x i) T w t

variable (x : Fin p → Word q (Fin n)) (I : Finset (Fin p))

theorem profile_nonneg (j : ℕ) (w : Fin j → Clause n k q r) (t : ℝ) :
    0 ≤ profile k r h m x I T j w t :=
  prod_nonneg fun _ _ => Real.sqrt_nonneg _

theorem profile_continuous (j : ℕ) (w : Fin j → Clause n k q r) :
    Continuous (profile k r h m x I T j w) :=
  continuous_finsetProd _ fun i _ => factor_continuous (i ∈ I) h m (x i) (eligible k x i) w

theorem profile_snoc_le (j : ℕ) (w : Fin j → Clause n k q r) (B : Clause n k q r) :
    profile k r h m x I T (j + 1) (Fin.snoc w B) 1 ≤ profile k r h m x I T j w 1 :=
  prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
    (fun i _ => factor_snoc_le (i ∈ I) h m (x i) (eligible k x i) w B)

/-- At time zero, all active words use purely abstract clauses. -/
theorem profile_zero (hT : 0 ≤ T) :
    (𝔼 w, profile k r h m x I T 0 w 0) =
      ∏ i ∈ I, Real.sqrt (mass (bits (maskRate k (eligible k x i)) T)
        (fun S => certFail (absRules S) h m)) := by
  let _ : Nonempty (Fin 0 → Clause n k q r) := ⟨Fin.elim0⟩
  simp only [profile, factor_zero _ _ _ _ _ hT, Fintype.expect_const]
  rw [← Fintype.prod_ite_mem I]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I <;> simp [hi]

/-- At time one the completion is empty, and the product is exactly
the indicator of joint physical failure. -/
theorem profile_one (M : ℕ) :
    (𝔼 w, profile k r h m x I T M w 1) =
      qprob (fun w : Fin M → Clause n k q r =>
        ∀ i ∈ I, certFail (earlyRules w (x i) (eligible k x i)) h m) := by
  rw [Fintype.expect_eq_sum_div_card, qprob_eq_sum]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  unfold profile
  by_cases hfail : ∀ i ∈ I, certFail (earlyRules w (x i) (eligible k x i)) h m
  · rw [ite_eq_left hfail]
    exact prod_eq_one fun i _ => by rw [factor_one, ite_eq_left (hfail i)]
  · rw [ite_eq_right hfail]
    push Not at hfail
    obtain ⟨i, hi, hne⟩ := hfail
    exact prod_eq_zero (mem_univ i) (by rw [factor_one, ite_eq_right (fun h => hne (h hi))])

/-- The differential inequality at one fixed physical history. -/
theorem profile_step (HC : EarlyComparison n k L) (hn : k ≤ n) (hL : 0 < L)
    (hT : 0 ≤ T) (hτ : 0 ≤ τ) (hc : T * L / 2 ≤ τ * -(-1 / 2 + width k L / 10))
    (hm : m ≤ goalSize n k) (hq : 2 ≤ q) (hr : 1 ≤ r) (hscale : L = scale q r k)
    (hp : p ≤ refreshCount k L) (hx : SeparatedWords k x)
    (j : ℕ) (w : Fin j → Clause n k q r) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ z, HasDerivAt (profile k r h m x I T j w) z t ∧
      z ≤ τ * (profile k r h m x I T j w t -
        𝔼 B, profile k r h m x I T (j + 1) (Fin.snoc w B) t) := by
  choose π hπ hgeom hd htrial using fun i =>
    word_step (i ∈ I) h m (x i) (eligible k x i) w hT ht.2.le
  have hcmp := HC x π hq hr hscale hp hx hπ fun i E hE => by
    obtain ⟨he, M, hM, hs⟩ := hgeom i E hE
    exact ⟨he, M, hM.trans hm, hs⟩
  let D (i : Fin p) := 𝔼 B : Clause n k q r, linB B (x i) (π i)
  have hD (i : Fin p) : D i = 1 / L * rate k (eligible k x i) (π i) := by
    rw [hscale]
    exact expect_linB_early hq hn (x i) (π i) (eligible k x i)
      (fun E hE => (hgeom i E (lt_of_le_of_ne ((hπ i).1 E) (Ne.symm hE))).1)
  refine product_step (fun i => factor (i ∈ I) h m (x i) (eligible k x i) T w)
    (fun B i => factor (i ∈ I) h m (x i) (eligible k x i) T (Fin.snoc w B) t)
    (fun B i => Real.sqrt (1 - mass (π i) (hits B (x i)))) D hτ hc
    (fun _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _) ?_ ?_
    (fun B i => htrial i B) hcmp
  · intro i
    rw [hD]
    exact mul_nonneg (by positivity) (rate_nonneg _ _ _ (hπ i))
  · intro i
    have heq : T * L / 2 * D i = T / 2 * rate k (eligible k x i) (π i) := by
      rw [hD]
      field_simp
    rw [heq]
    exact hd i

end Interpolation

end RandomQSAT
end
