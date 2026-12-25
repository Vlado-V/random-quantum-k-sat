/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential estimates for shortfalls in the independent marking process

Use one exponential parameter for all rounds. Up to depth three the
available margin in the mean is at least half the step size. Above depth
three the mean grows at least twice as fast as the target.
-/

@[expose] public section
open QubitThreshold Filter Finset Topology
namespace RandomQSAT

variable {n k : ℕ} {m δ u μ L p : ℝ}

/-- A lower bound for the gain in the binomial exponential moment. -/
theorem shortfall_gain {s : ℝ} (hs : 0 ≤ s) :
    s * (1 - s) ≤ 1 - Real.exp (-s) := by
  rw [le_sub_comm, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have h : 0 ≤ 1 - s * (1 - s) := by nlinarith [sq_nonneg (s - 1/2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) h)
  nlinarith [show 0 ≤ s^3 by positivity]

private theorem shortfall_margin (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (u : ℝ) :
    (u + δ) - (1 - δ/20) * (if u ≤ 3 then u + 3 * δ / 2 else 2 * u) ≤ -δ/5 := by
  split
  · rename_i h
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr h), mul_nonneg hδ (sub_nonneg.mpr hδ')]
  · rename_i h
    have hu : 3 < u := lt_of_not_ge h
    nlinarith [mul_nonneg (show 0 ≤ u by linarith) (sub_nonneg.mpr hδ')]

theorem shortfall_exp (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hm : m ≤ (u + δ) * n / k)
    (hμ : (if u ≤ 3 then u + 3 * δ / 2 else 2 * u) * n / k ≤ μ) :
    Real.exp (δ / 20 * m - (1 - Real.exp (-(δ / 20))) * μ) ≤
      Real.exp (-(δ ^ 2 * n / (100 * k))) := by
  let b := if u ≤ 3 then u + 3 * δ / 2 else 2 * u
  have hb : 0 ≤ b := by unfold b; split <;> positivity
  have hs : 0 ≤ δ / 20 := by positivity
  have hg : 0 ≤ 1 - Real.exp (-(δ / 20)) := by
    simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ δ/20 * ((u + δ) * n / k) - (δ/20 * (1 - δ/20)) * (b * n / k) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hm hs)
        (mul_le_mul (shortfall_gain hs) hμ (by positivity) hg)
    _ = ((u + δ) - (1 - δ/20) * b) * (δ/20 * n / k) := by ring
    _ ≤ -δ/5 * (δ/20 * n / k) := mul_le_mul_of_nonneg_right
      (shortfall_margin hδ hδ' u) (by positivity)
    _ = _ := by ring

theorem shortfall_chernoff (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hm : m ≤ (u + δ) * n / k)
    (hμ : (if u ≤ 3 then u + 3 * δ / 2 else 2 * u) * n / k ≤ μ)
    (h : ∀ s : ℝ, 0 ≤ s → p ≤ Real.exp (s * m - (1 - Real.exp (-s)) * μ)) :
    p ≤ Real.exp (-(δ ^ 2 * n / (100 * k))) :=
  (h (δ / 20) (by positivity)).trans (shortfall_exp hu hδ hδ' hm hμ)

/-- The number of rounds is fixed when the number of sites tends to infinity. -/
theorem eventually_shortfall_finite (J : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, J * Real.exp (-(δ ^ 2 * n / (100 * k))) ≤
      Real.exp (-(δ ^ 2 * n / (500 * k))) := by
  let a := δ ^ 2 / (125 * k)
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto (fun n : ℕ => a * n) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (J : ℝ))] with n hn
  have hle : (J : ℝ) ≤ Real.exp (a * n) :=
    hn.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  unfold a
  ring

theorem eventually_shortfall_rounds_gen (hk : 0 < k) {δ : ℝ} (hd : 0 < δ) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, J * Real.exp (-(δ ^ 2 * n / (100 * k))) ≤
      Real.exp (-((δ ^ 2 / 500) * n / k)) := by
  filter_upwards [eventually_shortfall_finite J hk hd] with n hn
  exact hn.trans_eq (by congr 2; ring)

theorem eventually_shortfall_rounds (hk : 0 < k) (hd : 0 < width k L) :
    ∀ᶠ n : ℕ in atTop, rounds k L * Real.exp (-(width k L ^ 2 * n / (100 * k))) ≤
      Real.exp (-(width k L ^ 2 * n / (500 * k))) :=
  eventually_shortfall_finite _ hk hd

theorem mass_shortfall_union {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p)
    {Q : Ω → Prop} (P : ℕ → Ω → Prop) {J : ℕ} {c : ℝ}
    (h : ∀ w, Q w → ∃ j < J, P j w) (hb : ∀ j < J, mass p (P j) ≤ c) :
    mass p Q ≤ J * c := by
  classical
  calc
    _ ≤ ∑ j ∈ range J, mass p (P j) := by
      unfold mass
      rw [sum_comm (s := range J)]
      refine sum_le_sum fun w _ => ?_
      by_cases hw : Q w
      · obtain ⟨j, hj, hpw⟩ := h w hw
        rw [ite_eq_left hw]
        refine le_trans ?_ (single_le_sum (f := fun i => if P i w then p w else 0)
          (fun _ _ => ite_nonneg (hp.1 _) le_rfl) (mem_range.mpr hj))
        exact (ite_eq_left hpw).symm.le
      · rw [ite_eq_right hw]
        exact sum_nonneg fun _ _ => ite_nonneg (hp.1 _) le_rfl
    _ ≤ ∑ _j ∈ range J, c := sum_le_sum fun j hj => hb j (mem_range.mp hj)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end RandomQSAT
