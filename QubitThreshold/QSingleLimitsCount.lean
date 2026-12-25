/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleLimitsDefs
public import QubitThreshold.QWindowLimitsSize
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# A finite lower bound for the mask intensity

At positive depth `u` we take the number of sites large enough that
`u * n ≥ k²`. Each falling-factorial and rounding loss then costs at most
a factor `1 - H/k` per site, where `H` is the logarithmic cutoff.
-/

@[expose] public section
noncomputable section
open Finset
namespace RandomQSAT

/-- Intensity for a depth and a comparison parameter, before choosing a schedule. -/
def singleMeanAt (n k : ℕ) (a u : ℝ) : ℝ :=
  a * n / (k : ℝ)^2 * ∑ s ∈ range (earlyCut k),
    ((k.choose (s+1) : ℝ) / n.choose (s+1)) * (⌊u * n / k⌋₊.choose s : ℝ)

namespace WindowSize

variable {n k s : ℕ} {u a L : ℝ}

private theorem ratio_bound (hsn : s + 1 ≤ n)
    {x : ℝ} (hx : 0 ≤ x) (hxk : x ≤ ((k + 1 - (s + 1) : ℕ) : ℝ)) :
    (x / n)^(s+1) ≤ (k.choose (s+1) : ℝ) / n.choose (s+1) := by
  have hf : 0 < ((s + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hcn : 0 < (n.choose (s+1) : ℝ) := by exact_mod_cast Nat.choose_pos hsn
  have hleft : x^(s+1) / (s+1).factorial ≤ (k.choose (s+1) : ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxk _) hf.le).trans
      (Nat.pow_le_choose _ _)
  calc
    _ = (x^(s+1) / (s+1).factorial) / ((n : ℝ)^(s+1) / (s+1).factorial) := by
      rw [div_div_div_cancel_right₀ hf.ne', div_pow]
    _ ≤ _ := div_le_div₀ (by positivity) hleft hcn (Nat.choose_le_pow_div _ _)

private theorem floor_bound (h : WindowSize k) (hs : s < cutoff k)
    (hsize : u = 0 ∨ (k : ℝ)^2 ≤ u * n) :
    u * n / k * (1 - (cutoff k : ℝ) / k) ≤ ((⌊u * n / k⌋₊ + 1 - s : ℕ) : ℝ) := by
  rcases hsize with rfl | hsize
  · simp
  have hk := h.pos
  have h₁ : (k : ℝ) ≤ u * n / k := by rw [le_div_iff₀ hk]; linarith
  have h₂ : (s : ℝ) ≤ cutoff k := by exact_mod_cast hs.le
  have h₃ : (s : ℝ) ≤ u * n / k :=
    (h₂.trans (by exact_mod_cast h.cutoff_le)).trans h₁
  have hf := Nat.lt_floor_add_one (u * n / k)
  have hs' : s ≤ ⌊u * n / k⌋₊ + 1 := by
    exact_mod_cast (h₃.trans hf.le)
  rw [Nat.cast_sub hs', Nat.cast_add, Nat.cast_one]
  have he : (k : ℝ) * ((cutoff k : ℝ) / k) = cutoff k := by field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (cutoff k : ℝ) / k),
    he, h₂, hf]

private theorem loss_bound (h : WindowSize k) (hs : s < cutoff k) (L : ℝ) :
    1 - width k L / 1000 ≤ (1 - (cutoff k : ℝ) / k)^(s+1+s) := by
  have hk := h.pos
  have hh : (cutoff k : ℝ) / k ≤ 1 :=
    (div_le_one hk).mpr (by exact_mod_cast h.cutoff_le)
  have hs' : ((s+1+s : ℕ) : ℝ) ≤ 2 * (cutoff k : ℝ) :=
    by exact_mod_cast (by omega : s+1+s ≤ 2*cutoff k)
  have hbern := one_add_mul_le_pow (by linarith : -2 ≤ -((cutoff k : ℝ) / k)) (s+1+s)
  rw [sub_eq_add_neg]
  refine le_trans ?_ hbern
  have hl := h.eligible_loss_small L
  have he : 8000 * (cutoff k : ℝ)^2 / k =
      8000 * (cutoff k : ℝ) * ((cutoff k : ℝ) / k) := by ring
  rw [he] at hl
  have hm := mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ (cutoff k : ℝ) / k)
  linarith only [hl, hm, show 0 ≤ (cutoff k : ℝ) * ((cutoff k : ℝ) / k) by positivity]

private theorem term_lower (h : WindowSize k) (hn : k ≤ n) (L : ℝ) (hu : 0 ≤ u)
    (hsize : u = 0 ∨ (k : ℝ)^2 ≤ u * n) (hs : s < cutoff k) :
    (1 - width k L / 1000) * (u^s / (s.factorial : ℝ)) ≤
      (n : ℝ) / k * (((k.choose (s+1) : ℝ) / n.choose (s+1)) *
        (⌊u * n / k⌋₊.choose s : ℝ)) := by
  let r := 1 - (cutoff k : ℝ) / k
  have hk := h.pos
  have hn₀ : 0 < (n : ℝ) := hk.trans_le (by exact_mod_cast hn)
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hk).mpr (by exact_mod_cast h.cutoff_le))
  have hsk : s + 1 ≤ k := hs.trans_le h.cutoff_le
  have hc : k * r ≤ ((k + 1 - (s + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : s+1 ≤ k+1), Nat.cast_add, Nat.cast_one, Nat.cast_add,
      Nat.cast_one]
    have hr' : k * r = (k : ℝ) - cutoff k := by
      dsimp only [r]
      field_simp
    rw [hr']
    linarith [show (s : ℝ) ≤ cutoff k by exact_mod_cast hs.le]
  have hx := ratio_bound (hsk.trans hn) (by positivity : 0 ≤ k * r) hc
  have hy : (u * n / k * r)^s / (s.factorial : ℝ) ≤ (⌊u * n / k⌋₊.choose s : ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (h.floor_bound hs hsize) _) (by positivity)).trans (Nat.pow_le_choose _ _)
  calc
    _ ≤ r^(s+1+s) * (u^s / (s.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (h.loss_bound hs L) (by positivity)
    _ = (n : ℝ) / k * ((k * r / n)^(s+1) * ((u * n / k * r)^s / (s.factorial : ℝ))) := by
      rw [pow_add, pow_succ, pow_succ]
      simp only [div_pow, mul_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hx hy (by positivity) (by positivity))
      (by positivity)

/-- Lower bound valid for every round, including depth zero. -/
theorem singleMeanAt_lower (h : WindowSize k) (hn : k ≤ n) (L : ℝ) (hu : 0 ≤ u)
    (hsize : u = 0 ∨ (k : ℝ)^2 ≤ u * n) (ha : 0 ≤ a) :
    a * ((1 - width k L / 1000) *
      (∑ s ∈ range (earlyCut k), u^s / (s.factorial : ℝ))) ≤ k * singleMeanAt n k a u := by
  have hs := sum_le_sum (s := range (earlyCut k)) fun s hs =>
    h.term_lower hn L hu hsize ((mem_range.mp hs).trans_le (earlyCut_le_cutoff k))
  rw [← mul_sum, ← mul_sum] at hs
  refine (mul_le_mul_of_nonneg_left hs ha).trans_eq ?_
  have hk := h.pos
  unfold singleMeanAt
  field_simp

end WindowSize
end RandomQSAT
