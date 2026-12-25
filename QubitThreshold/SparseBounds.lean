/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Regularity
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The small-set union bound

If a set of `s` sites violates sparsity, it contains at least
`r = ⌈4s / (4k-5)⌉` whole clauses. For each witness formed by these sites
and labels, the probability of containment is bounded by `(s/n)^(k * r)`.
The following estimates count all such witnesses and leave a summable
factor with an explicit inverse power of the number of sites.
-/

@[expose] public section
open Finset Real

namespace QubitThreshold.Sparsity

/-- The least number of internal edges witnessing failure on `s` sites. -/
def demand (k s : ℕ) := (4 * s) ⌈/⌉ (4 * k - 5)

/-- A witness has enough labels exactly when it violates the strict density bound. -/
theorem demand_le_iff {k s r : ℕ} (hk : 2 ≤ k) :
    demand k s ≤ r ↔ 4 * s ≤ (4 * k - 5) * r :=
  ceilDiv_le_iff_le_mul (by omega)

private theorem count_surplus {k s r : ℕ} (hs : 0 < s)
    (hr : 4 * s ≤ (4 * k - 5) * r) :
    ∃ d : ℕ, 1 ≤ d ∧ k * r = s + r + d ∧ r ≤ 4 * d := by
  have h : 0 < r := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hr
    omega
  rw [Nat.sub_mul, Nat.mul_assoc] at hr
  exact ⟨k * r - (s + r), by omega, by omega, by omega⟩

private theorem choose_weighted (n s : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (n.choose s : ℝ) * z ^ s ≤ exp (n * z) := by
  calc
    _ ≤ ((n : ℝ) ^ s / s.factorial) * z ^ s :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div s n) (by positivity)
    _ = ((n : ℝ) * z) ^ s / s.factorial := by rw [mul_pow, div_mul_eq_mul_div]
    _ ≤ _ := pow_div_factorial_le_exp _ (by positivity) s

private theorem exponent_bound {k s r d : ℕ} (hk : 16 ≤ k)
    (hs : k * r = s + r + d) (hr : r ≤ 4 * d) :
    2 * (s : ℝ) + (k : ℝ) * r - (k : ℝ)^2 * d ≤ -(s : ℝ) := by
  have ht : 3 * s + k * r ≤ k ^ 2 * d := by
    calc
      _ ≤ 4 * (k * r) := by omega
      _ ≤ 4 * (k * (4 * d)) := by gcongr
      _ = 16 * k * d := by ring
      _ ≤ k * k * d := by gcongr
      _ = _ := by ring
  have ht' : 3 * (s : ℝ) + (k : ℝ) * r ≤ (k : ℝ)^2 * d := by exact_mod_cast ht
  linarith

/-- For each admitted size `s`, the cost of a union bound over all
sets of `s` sites and all sets of `r` distinct labels.
Scaling the two binomial factors by `z` and `z/2^k`, respectively,
leaves a factor `z^d` for `d = kr - s - r ≥ 1`. One power of `z = s/n`
provides the inverse factor in `n`. -/
theorem witness_bound {n m k s r : ℕ} (hk : 16 ≤ k) (hn : 0 < n)
    (hm : m ≤ 2 ^ k * n) (hs : 0 < s) (hsmall : (s : ℝ) ≤ smallFrac k * n)
    (hr : 4 * s ≤ (4 * k - 5) * r) :
    (n.choose s : ℝ) * (m.choose r : ℝ) * ((s : ℝ) / n) ^ (k * r)
      ≤ exp ((k : ℝ)^2) * ((s : ℝ) * exp (-(s : ℝ))) / n := by
  let z := (s : ℝ) / n
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z ≤ exp (-(k : ℝ)^2) := (div_le_iff₀ (by positivity)).2 hsmall
  have hzn : (n : ℝ) * z = s := by unfold z; field_simp
  have ha : (n.choose s : ℝ) * z ^ s ≤ exp s :=
    (choose_weighted n s hz).trans (by rw [hzn])
  have hb : (m.choose r : ℝ) * (z / 2 ^ k) ^ r ≤ exp s := by
    refine (choose_weighted m r (z := z / 2 ^ k) (by positivity)).trans ?_
    apply exp_le_exp.mpr
    calc
      _ ≤ ((2 : ℝ) ^ k * n) * (z / 2 ^ k) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
      _ = (n : ℝ) * z := by field_simp
      _ = _ := hzn
  obtain ⟨d, hd, hcount, hsur⟩ := count_surplus hs hr
  have hpow : ((2 : ℝ)^k)^r ≤ exp ((k : ℝ) * r) := by
    rw [mul_comm, exp_nat_mul, ← mul_one (k : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) exp_one_gt_two.le _) _
  have hc : z ^ d ≤ exp (-(k : ℝ)^2) ^ (d - 1) * z := by
    calc
      _ = z ^ (d - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel hd]
      _ ≤ _ := by gcongr
  calc
    _ = ((n.choose s : ℝ) * z ^ s) *
        ((m.choose r : ℝ) * (z / 2 ^ k) ^ r) * ((2 : ℝ)^k)^r * z ^ d := by
      change _ * z ^ (k * r) = _
      rw [hcount, pow_add, pow_add, div_pow z ((2 : ℝ)^k) r]
      field_simp
    _ ≤ exp s * exp s * exp ((k : ℝ) * r) * (exp (-(k : ℝ)^2) ^ (d - 1) * z) := by
      gcongr
    _ = exp ((k : ℝ)^2) * exp (2 * (s : ℝ) + k * r - (k : ℝ)^2 * d) * z := by
      rw [← exp_nat_mul, Nat.cast_sub hd, Nat.cast_one, ← exp_add, ← exp_add, ← mul_assoc,
        ← exp_add, ← exp_add]
      congr 2
      ring
    _ ≤ exp ((k : ℝ)^2) * exp (-(s : ℝ)) * z := by
      gcongr
      exact exponent_bound hk hcount hsur
    _ = _ := by unfold z; ring

/-- The constant in the finite-size sparsity estimate. -/
noncomputable def sparsityCost (k : ℕ) : ℝ :=
  exp ((k : ℝ)^2) * ∑' s : ℕ, (s : ℝ) * exp (-(s : ℝ))

/-- Summing the bounds over an arbitrary family of allowed sizes. -/
theorem sum_witness_bound {n m k : ℕ} (hk : 16 ≤ k) (hn : 0 < n)
    (hm : m ≤ 2 ^ k * n) (S : Finset ℕ)
    (hS : ∀ s ∈ S, 0 < s ∧ (s : ℝ) ≤ smallFrac k * n) :
    ∑ s ∈ S, (n.choose s : ℝ) * (m.choose (demand k s) : ℝ) *
      ((s : ℝ) / n) ^ (k * demand k s) ≤ sparsityCost k / n := by
  have hsummable : Summable (fun s : ℕ => (s : ℝ) * exp (-(s : ℝ))) := by
    simpa using summable_pow_mul_exp_neg_nat_mul 1 (r := 1) zero_lt_one
  calc
    _ ≤ ∑ s ∈ S, exp ((k : ℝ)^2) * ((s : ℝ) * exp (-(s : ℝ))) / n := by
      refine sum_le_sum fun s hs => ?_
      exact witness_bound hk hn hm (hS s hs).1 (hS s hs).2
        ((demand_le_iff (by omega)).mp le_rfl)
    _ ≤ sparsityCost k / n := by
      rw [← Finset.sum_div, ← Finset.mul_sum, sparsityCost]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hsummable.sum_le_tsum S (by intros; positivity)) (exp_pos _).le) (by positivity)

end QubitThreshold.Sparsity
