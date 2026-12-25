/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import Mathlib.Analysis.Complex.Exponential

/-!
# Cost of the upper degree tilt

The margin gives a saving of `25 k log L` in the exponent for every site
required to have high degree. Reserving `k log L` pays for the rounding
of the number of labels, uniformly for densities between zero and one.
-/

@[expose] public section

noncomputable section
open Real
namespace RandomQSAT.QTail

variable {k n : ℕ} {x L : ℝ}

def tilt (k : ℕ) (L : ℝ) : ℝ := margin k L / 2

theorem tilt_interval (hη : margin k L ≤ 1) :
    tilt k L ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tilt
  exact ⟨by unfold margin; positivity, by linarith⟩

theorem labels_le (hk : 4 ≤ k) (hn : k ≤ n) (hL : 1 ≤ L) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (count n k L x : ℝ) ≤ L * n := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hk.trans hn
  have hx0 := hx.1
  have hL' : 0 < L := by linarith
  have hprod : 4 ≤ L * n := by
    calc
      _ = (1 : ℝ) * 4 := by norm_num
      _ ≤ _ := by gcongr
  have hsq : 2 ≤ (k : ℝ)^2 := by nlinarith only [hk']
  have he : x * L * n / (k : ℝ)^2 ≤ L * n / 2 := by
    calc
      _ ≤ 1 * L * n / 2 := by gcongr; exact hx.2
      _ = _ := by rw [one_mul]
  exact (Nat.ceil_lt_add_one (show 0 ≤ x * L * n / (k : ℝ)^2 by positivity)).le.trans
    (by linarith only [he, hprod])

private theorem incidence_le (hk : 0 < k) (hn : k ≤ n)
    (hL : 1 ≤ L) (hx : 0 ≤ x) :
    (count n k L x : ℝ) * k / n ≤ x * L / k + 1 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hn
  have hL' : 0 < L := by linarith
  let y := x * L * n / (k : ℝ)^2
  have h0 : 0 ≤ y := by unfold y; positivity
  have hb : (count n k L x : ℝ) ≤ y + 1 := (Nat.ceil_lt_add_one h0).le
  calc
    _ ≤ (y + 1) * k / n := by gcongr
    _ = x * L / k + (k : ℝ) / n := by unfold y; field_simp
    _ ≤ _ := add_le_add_right ((div_le_one hn').mpr (by exact_mod_cast hn)) _

private theorem tilt_sq (hk : 0 < k) (hL : 1 ≤ L) :
    tilt k L ^ 2 * L / k = 25 * k * Real.log L := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hL' : 0 < L := by linarith
  have hlog := log_nonneg hL
  rw [tilt, margin, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem tilt_cost (hk : 4 ≤ k) (hn : k ≤ n) (hL : 1 ≤ L) (hl : 20 ≤ log L)
    (hη : margin k L ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (tilt k L + tilt k L ^ 2) * ((count n k L x : ℝ) * k / n) -
      tilt k L * ((x + margin k L) * L / k) ≤ -24 * k * log L := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < k := by omega
  have hL' : 0 < L := by linarith
  have hsave : (2 : ℝ) ≤ k * log L := by
    nlinarith only [hk', hl]
  obtain ⟨ht, ht'⟩ := tilt_interval hη
  have hsmall : tilt k L + tilt k L ^ 2 ≤ 2 := by nlinarith
  have hvar : tilt k L ^ 2 * (x * L / k) ≤ 25 * k * log L := by
    rw [← tilt_sq hk0 hL]
    calc
      _ ≤ tilt k L ^ 2 * (1 * L / k) := by gcongr; exact hx.2
      _ = _ := by rw [one_mul, mul_div_assoc]
  have hinc := mul_le_mul_of_nonneg_left (incidence_le hk0 hn hL hx.1)
    (show 0 ≤ tilt k L + tilt k L ^ 2 by positivity)
  have he : tilt k L * ((x + margin k L) * L / k) =
      tilt k L * (x * L / k) + 2 * (25 * k * log L) := by
    rw [← tilt_sq hk0 hL, tilt]
    ring
  linarith only [hinc, hvar, he, hsmall, hsave]

end RandomQSAT.QTail
end
