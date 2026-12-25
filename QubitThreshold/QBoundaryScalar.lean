/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import QubitThreshold.EntropyAnalysisFinite
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar bounds for sites adjacent to the marked set

An ordinary incidence uses a factor `a` from the smaller solution of
the weighted clique equation. A site in a shortened clause may use `4k`
while that clause is present. Its additional load fits between these
two reciprocal factors.
-/

@[expose] public section

open QubitThreshold Finset
noncomputable section
namespace RandomQSAT.Boundary

variable {q r k : ℕ} {L x t a : ℝ}

/-- The interpolation parameter and the bounds needed at one time. -/
structure Budget (q k : ℕ) (L x t a : ℝ) : Prop where
  hk : 2 ≤ k
  pos : 0 < L
  xnonneg : 0 ≤ x
  low : x + margin k L ≤ 1
  tunit : t ∈ Set.Icc 0 1
  lower : 1 ≤ a
  upper : a ≤ 4 * k
  tight : a ≤ 4 / 3
  power : a^(k-1) ≤ 4
  small : (q : ℝ)^2 / L ≤ 1
  spare : 4 * (k : ℝ)^2 / L ≤ margin k L
  enough : ((q : ℝ)^2 / L) * a^(k-1) ≤ 1 - 1 / (3 * k)
  eqn : 1 - t * (x + 2 * margin k L) / k * a^(k-1) = 1 / a

theorem load_mem (hx : x ∈ Set.Icc 0 (xi k - 2 * margin k L)) :
    x + 2 * margin k L ∈ Set.Icc 0 (xi k) :=
  ⟨add_nonneg hx.1 (by unfold margin; positivity), by linarith [hx.2]⟩

theorem scale_gt (hq : 2 ≤ q) (hqL : Real.exp 1 * (q : ℝ)^2 ≤ L) :
    (q : ℝ)^2 < L := by
  have h : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left (by positivity) (Real.one_lt_exp_iff.mpr
    (by norm_num))) hqL

/-- An assigned block has more unknowns than coefficient slices. -/
theorem block_room (hk : 1 ≤ k) (hq : 2 ≤ q) (hr : 1 ≤ r) (hL : L = scale q r k)
    (hqL : Real.exp 1 * (q : ℝ)^2 ≤ L) :
    r * q < q ^ (k - 1) := by
  have h := scale_gt hq hqL
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [hL, scale, lt_div_iff₀ hr', ← Nat.sub_add_cancel hk, pow_succ _ (k-1), sq,
    mul_comm _ (r : ℝ), ← mul_assoc] at h
  exact_mod_cast lt_of_mul_lt_mul_right h hq'.le

open EntropyTools in
theorem shearerA_power {z : ℝ} (hk : 2 ≤ k) (hz : z ∈ Set.Icc 0 (xi k)) :
    (shearerA k z)^(k-1) ≤ 1 / xi k := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := Set.right_mem_Icc.mpr zero_le_one
  have hb := base_pos hk h1
  rw [shearerA, div_pow, one_pow, xi]
  exact one_div_le_one_div_of_le (pow_pos hb _) (pow_le_pow_left₀ hb.le
    (sub_le_sub_left (div_le_div_of_nonneg_right (finiteParam_mem hz).2 (by positivity)) _) _)

theorem budget (hk4 : 4 ≤ k) (hq : 2 ≤ q) (hqL : Real.exp 1 * (q : ℝ)^2 ≤ L)
    (hs : 4 * (k : ℝ)^2 / L ≤ margin k L)
    (hb : ((q : ℝ)^2 / L) * (1 / xi k) ≤ 1 - 1 / (3 * k))
    (hx : x ∈ Set.Icc 0 (xi k - 2 * margin k L)) (ht : t ∈ Set.Icc 0 1) :
    Budget q k L x t (shearerA k (t * (x + 2 * margin k L))) := by
  have hk : 2 ≤ k := by omega
  have hy := load_mem hx
  have hz := EntropyTools.unit_mul_mem ht hy
  have hp := shearerA_power hk hz
  have hq' := scale_gt hq hqL
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hq'
  have hm : 0 ≤ margin k L := by unfold margin; positivity
  have hk' := EntropyTools.cast_ge_two hk
  have h1 := one_le_shearerA hk hz
  have h4 : (shearerA k (t * (x + 2 * margin k L)))^(k-1) ≤ 4 := by
    have hu : 1 / Real.exp 1 ≤ xi k :=
      (le_add_of_nonneg_right (by positivity)).trans (xi_lower hk)
    apply hp.trans
    have h := one_div_le_one_div_of_le (by positivity) hu
    rw [one_div_one_div] at h
    exact h.trans (by linarith [Real.exp_one_lt_d9])
  have hsmall : shearerA k (t * (x + 2 * margin k L)) ≤ 4 / 3 := by
    have hk4' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have hr := EntropyTools.finiteParam_mem hz
    have hp : 0 < (k : ℝ) := by linarith
    rw [shearerA, div_le_iff₀ (EntropyTools.base_pos hk hr)]
    field_simp
    linarith [hr.2]
  exact ⟨hk, hL, hx.1, by linarith [hy.2, xi_le_one hk], ht, h1,
    by linarith, hsmall, h4,
    (div_le_one hL).mpr hq'.le, hs, (mul_le_mul_of_nonneg_left hp (by positivity)).trans hb,
    shearerA_eq hk hz⟩

/-- A regular incidence with no exceptional site left in the product. -/
def regular (k : ℕ) (L t a : ℝ) : ℝ := t * (1 / L) * a^(k-1)

/-- Contribution from a shortened clause at one of its retained sites. -/
def sliced (q k : ℕ) (L t a : ℝ) : ℝ := t * ((q : ℝ)^2 / L) * a^(k-2)

namespace Budget

variable (h : Budget q k L x t a)
include h

theorem apos : 0 < a := zero_lt_one.trans_le h.lower

theorem kpos : 0 < (k : ℝ) := lt_of_lt_of_le (by norm_num) (EntropyTools.cast_ge_two h.hk)

theorem regular_nonneg : 0 ≤ regular k L t a :=
  mul_nonneg (mul_nonneg h.tunit.1 (one_div_nonneg.mpr h.pos.le)) (pow_nonneg h.apos.le _)

theorem sliced_nonneg : 0 ≤ sliced q k L t a :=
  mul_nonneg (mul_nonneg h.tunit.1 (div_nonneg (sq_nonneg _) h.pos.le))
    (pow_nonneg h.apos.le _)

/-- The margin pays for one unchanged clause touching the boundary. -/
theorem regular_sum {m j : ℝ} (hm : m ≤ (x + margin k L) * L / k) (hj : j ≤ 1) :
    m * regular k L t a + j * (4 * k * regular k L t a) ≤ 1 - 1 / a := by
  have hL := h.pos
  have hk := h.kpos
  have htu := h.tunit.1
  have ha := h.apos
  calc
    _ ≤ (x + margin k L) * L / k * regular k L t a + 1 * (4 * k * regular k L t a) :=
      add_le_add (mul_le_mul_of_nonneg_right hm h.regular_nonneg)
        (mul_le_mul_of_nonneg_right hj (mul_nonneg (by positivity) h.regular_nonneg))
    _ = (x + margin k L + 4 * (k : ℝ)^2 / L) * (t / k * a^(k-1)) := by
      unfold regular
      field_simp
    _ ≤ (x + 2 * margin k L) * (t / k * a^(k-1)) :=
      mul_le_mul_of_nonneg_right (by linarith [h.spare]) (by positivity)
    _ = 1 - 1 / a := by rw [← h.eqn]; ring

/-- The single shortened clause consumes only the extra allowance at
one of its sites. -/
theorem sliced_sum {j : ℝ} (hj : j ≤ 1) :
    j * sliced q k L t a ≤ 1 / a - 1 / (4 * k) := by
  have ha := h.apos
  have hL := h.pos
  have hk := h.kpos
  have ht := h.tunit.1
  calc
    _ ≤ 1 * sliced q k L t a := mul_le_mul_of_nonneg_right hj h.sliced_nonneg
    _ ≤ (1 - 1 / (3 * k)) / a := by
      rw [one_mul, le_div_iff₀ ha, sliced, mul_assoc, ← pow_succ,
        show k-2+1 = k-1 by have := h.hk; omega, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) h.tunit.2).trans h.enough
    _ ≤ 1 / a - 1 / (4 * k) := by
      field_simp
      linarith [h.tight]

end Budget

end RandomQSAT.Boundary
end
