/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QTailScalar
public import QubitThreshold.QSmallBounds

/-!
# Counting witnesses with many high sites

A violation on `s` sites requires only the first `s / (k-1) + 1` internal
labels. This minimal choice pays at most `k + 2s` in the conditional
exponent. It also leaves at least one power of `s/n` after both binomial
coefficients are absorbed.
-/

@[expose] public section

open Real
namespace RandomQSAT.QTail

variable {n m k s r : ℕ} {L : ℝ}

/-- Smallest number of labels violating the assignment bound. -/
def demand (k s : ℕ) := s / (k - 1) + 1

theorem demand_le_iff (hk : 4 ≤ k) :
    demand k s ≤ r ↔ s < (k - 1) * r := by
  rw [demand, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega), mul_comm r]

theorem demand_le (hk : 4 ≤ k) (hs : 0 < s) : demand k s ≤ s :=
  Nat.div_lt_self hs (by omega)

theorem demand_lower (hk : 4 ≤ k) :
    s + demand k s + 1 ≤ k * demand k s := by
  have h : s < (k - 1) * demand k s := (demand_le_iff hk).mp le_rfl
  rw [Nat.sub_mul, one_mul] at h
  omega

theorem demand_upper (hk : 4 ≤ k) (hs : 0 < s) :
    k * demand k s ≤ k + 2 * s := by
  have h : (k - 1) * demand k s ≤ s + (k - 1) := by
    rw [demand, mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  rw [Nat.sub_mul, one_mul] at h
  have hd := demand_le hk hs
  omega

theorem joint_cost (hk : 4 ≤ k) (hs : 0 < s) (hr : s ≤ 8 * k * r) (hl : 20 ≤ log L) :
    (k : ℝ) * demand k s - 24 * k * log L * r ≤ k + 2 * s - 3 * s * log L := by
  have hkr : (k : ℝ) * demand k s ≤ k + 2 * s := by exact_mod_cast demand_upper hk hs
  have hsr : (s : ℝ) ≤ 8 * k * r := by exact_mod_cast hr
  linarith only [hkr, mul_le_mul_of_nonneg_right hsr (show 0 ≤ log L by linarith)]

private theorem absorb (hL : 1 ≤ L) (hl : 20 ≤ log L) (hr : r ≤ s) :
    exp s * exp s * L ^ r * (2 : ℝ) ^ s * exp (k + 2 * s - 3 * s * log L) ≤
      exp k * exp (-(s : ℝ)) := by
  have hL' : 0 < L := by linarith
  have hpow : L ^ r ≤ exp (s * log L) := by
    rw [Real.exp_nat_mul, Real.exp_log hL']
    exact pow_le_pow_right₀ hL hr
  have htwo : (2 : ℝ) ^ s ≤ exp s := by
    calc
      _ ≤ exp 1 ^ s := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
      _ = exp s := by rw [← Real.exp_nat_mul, mul_one]
  calc
    _ ≤ exp s * exp s * exp (s * log L) * exp s * exp (k + 2 * s - 3 * s * log L) := by
      gcongr
    _ ≤ _ := by
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg s), Nat.cast_nonneg (α := ℝ) s]

/-- Simultaneous cost of choosing sites, internal labels, and a high-degree
subset of the chosen sites. -/
theorem witness_bound (hk : 4 ≤ k) (hL : 1 ≤ L) (hl : 20 ≤ log L)
    (hm : (m : ℝ) ≤ L * n) (hs : 0 < s) (hsn : s ≤ n) :
    (n.choose s : ℝ) * (m.choose (demand k s) : ℝ) * (2 : ℝ)^s *
        ((s : ℝ) / n) ^ (k * demand k s) * exp (k + 2 * s - 3 * s * log L) ≤
      exp k * ((s : ℝ) * exp (-(s : ℝ))) / n := by
  let z := (s : ℝ) / n
  let r := demand k s
  have hn := hs.trans_le hsn
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := (div_le_one (by positivity : 0 < (n : ℝ))).mpr (by exact_mod_cast hsn)
  have hL' : 0 < L := by linarith
  have hzn : (n : ℝ) * z = s := by unfold z; field_simp
  have ha : (n.choose s : ℝ) * z ^ s ≤ exp s :=
    (choose_weighted n s hz).trans (by rw [hzn])
  have hb : (m.choose r : ℝ) * (z / L) ^ r ≤ exp s := by
    refine (choose_weighted m r (z := z / L) (by positivity)).trans ?_
    apply exp_le_exp.mpr
    calc
      _ ≤ L * n * (z / L) := by gcongr
      _ = (n : ℝ) * z := by field_simp
      _ = _ := hzn
  have hpow : z ^ (k * r) ≤ z ^ (s + r + 1) :=
    pow_le_pow_of_le_one hz hz' (demand_lower hk)
  let E := exp (k + 2 * s - 3 * s * log L)
  have hE : 0 ≤ E := (exp_pos _).le
  calc
    _ ≤ (n.choose s : ℝ) * (m.choose r : ℝ) * (2 : ℝ)^s * z ^ (s + r + 1) * E := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hE
    _ = ((n.choose s : ℝ) * z ^ s) *
        ((m.choose r : ℝ) * (z / L) ^ r) * L ^ r * (2 : ℝ)^s * E * z := by
      rw [pow_succ, pow_add, div_pow z L r]
      field_simp
    _ ≤ exp s * exp s * L ^ r * (2 : ℝ)^s * E * z := by gcongr
    _ ≤ exp k * exp (-(s : ℝ)) * z :=
      mul_le_mul_of_nonneg_right (absorb hL hl (demand_le hk hs)) hz
    _ = _ := by unfold z; ring

end RandomQSAT.QTail
