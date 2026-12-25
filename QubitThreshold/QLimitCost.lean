/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QLimitGrowth
public import QubitThreshold.EntropyAnalysisLimit

/-!
# The logarithmic cost for a moving density

The exceptional costs are bounded uniformly in the dimension and rank.
The rounding cost is at most `k²/L` after normalization, even before
letting the number of vertices go to infinity.
-/

@[expose] public section

open QubitThreshold Filter Topology
noncomputable section
namespace RandomQSAT

theorem margin_nonneg (k : ℕ) (L : ℝ) : 0 ≤ margin k L := by
  unfold margin
  positivity

theorem shifted_mem {k : ℕ} {x L : ℝ}
    (hx : x ∈ Set.Icc 0 (xi k - 2 * margin k L)) :
    x + 2 * margin k L ∈ Set.Icc 0 (xi k) :=
  ⟨add_nonneg hx.1 (mul_nonneg (by norm_num) (margin_nonneg _ _)), le_sub_iff_add_le.mp hx.2⟩

theorem subcritical_mem {k : ℕ} {x L : ℝ} (hk : 2 ≤ k)
    (hx : x ∈ Set.Icc 0 (xi k - 2 * margin k L)) : x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.1, hx.2.trans ((sub_le_self _ (mul_nonneg (by norm_num) (margin_nonneg _ _))).trans
    (xi_le_one hk))⟩

namespace LowerCost

def allowance (k : ℕ) : ℝ := (1 + 4 * (4 * (k : ℝ)) * (1 + k)) / 2^k

def envelope (k : ℕ) (L x : ℝ) : ℝ :=
  (k : ℝ)^2 * allowance k +
    (x + (k : ℝ)^2 / L) *
      (∫ t in (0 : ℝ)..1, (shearerA k (t * (x + 2 * margin k L)))^k)

theorem tendsto_allowance :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * allowance k) atTop (𝓝 0) := by
  have h d := tendsto_pow_const_div_const_pow_of_one_lt d one_lt_two
  have ht := (h 2).add (((h 3).add (h 4)).const_mul 16)
  rw [add_zero, mul_zero, add_zero] at ht
  refine ht.congr fun k => ?_
  unfold allowance
  ring

theorem le_allowance {q k : ℕ} {L : ℝ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    (hL : Real.exp 1 * (q : ℝ)^2 ≤ L) :
    rare k L * Real.log q + 4 * (4 * (k : ℝ)) * (1 + k) * boundary k L ≤ allowance k := by
  have hq₂ : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq₁ : 1 ≤ (q : ℝ) := by linarith
  have hqL : (q : ℝ) ≤ L :=
    (le_self_pow₀ hq₁ (by norm_num : (2 : ℕ) ≠ 0)).trans
      ((le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp zero_le_one)).trans hL)
  have hL₁ := hq₁.trans hqL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hbase : 1 / L^k ≤ 1 / (2 : ℝ)^k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (hq₂.trans hqL) _)
  have hr : rare k L * Real.log q ≤ 1 / (2 : ℝ)^k := by
    calc
      _ ≤ 1 / L^(k+1) * L :=
        mul_le_mul (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ hL₁ (by omega : k + 1 ≤ 10 * k)))
          ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
          (Real.log_nonneg hq₁) (by positivity)
      _ = 1 / L^k := by rw [pow_succ, div_mul_eq_div_div, div_mul_cancel₀ _ hL₀.ne']
      _ ≤ _ := hbase
  have hb : boundary k L ≤ 1 / (2 : ℝ)^k :=
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hL₁ (by omega : k ≤ 5 * k))).trans hbase
  refine (add_le_add hr (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_
  unfold allowance
  ring

/-- Convert the finite deterministic cost to a bound independent of the
number of sites and the separate values of `q` and `r`. -/
theorem scaled_le {q k n : ℕ} {L x g : ℝ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hL : Real.exp 1 * (q : ℝ)^2 ≤ L) (hx : x ∈ Set.Icc 0 (xi k - 2 * margin k L))
    (hg : g ≤ rare k L * n * Real.log q +
      (x * n / (k : ℝ)^2 + 1 / L) *
        (∫ t in (0 : ℝ)..1, (shearerA k (t * (x + 2 * margin k L)))^k) +
      4 * (4 * (k : ℝ)) * (1 + k) * boundary k L * n) :
    (k : ℝ)^2 * g / n ≤ envelope k L x := by
  let A := ∫ t in (0 : ℝ)..1, (shearerA k (t * (x + 2 * margin k L)))^k
  have ha : 0 ≤ A := shearerIntegral_nonneg hk (shifted_mem hx)
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_right (le_allowance hk hq hL) (Nat.cast_nonneg n)
  have hr : 1 / L ≤ n / L := div_le_div_of_nonneg_right hn' hL₀.le
  have hc := mul_le_mul_of_nonneg_right (add_le_add_right hr (x * n / (k : ℝ)^2)) ha
  have hg' : g ≤ allowance k * n + (x * n / (k : ℝ)^2 + n / L) * A := by
    change g ≤ rare k L * n * Real.log q + (x * n / (k : ℝ)^2 + 1 / L) * A +
      4 * (4 * (k : ℝ)) * (1 + k) * boundary k L * n at hg
    linarith only [hg, ht, hc]
  calc
    _ ≤ (k : ℝ)^2 * (allowance k * n + (x * n / (k : ℝ)^2 + n / L) * A) / n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg' (sq_nonneg _)) (Nat.cast_nonneg n)
    _ = envelope k L x := by
      change _ = (k : ℝ)^2 * allowance k + (x + (k : ℝ)^2 / L) * A
      field_simp

end LowerCost

variable {L X : ℕ → ℝ} {x : ℝ}

theorem Growth.tendsto_shearer (h : Growth L)
    (hx : x ∈ Set.Icc 0 (1 / Real.exp 1)) (hX : Tendsto X atTop (𝓝 x))
    (hm : ∀ᶠ k : ℕ in atTop, X k ∈ Set.Icc 0 (xi k - 2 * margin k (L k))) :
    Tendsto (fun k => ∫ t in (0 : ℝ)..1,
      (shearerA k (t * (X k + 2 * margin k (L k))))^k) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, entropyMu (t * x))) := by
  have hy := hX.add (h.tendsto_margin.const_mul 2)
  rw [mul_zero, add_zero] at hy
  exact tendsto_shearerIntegral hx hy (hm.mono fun _ hk => shifted_mem hk)

theorem Growth.tendsto_envelope (h : Growth L)
    (hx : x ∈ Set.Icc 0 (1 / Real.exp 1)) (hX : Tendsto X atTop (𝓝 x))
    (hm : ∀ᶠ k : ℕ in atTop, X k ∈ Set.Icc 0 (xi k - 2 * margin k (L k))) :
    Tendsto (fun k => LowerCost.envelope k (L k) (X k)) atTop (𝓝 (entropyPhi x)) := by
  have hr : Tendsto (fun k : ℕ => (k : ℝ)^2 / L k) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp h.div_sq
  have ht := LowerCost.tendsto_allowance.add ((hX.add hr).mul (h.tendsto_shearer hx hX hm))
  rw [add_zero, zero_add, mul_integral_entropyMu hx] at ht
  exact ht

end RandomQSAT
end
