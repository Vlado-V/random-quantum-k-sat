/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFinalTangent

/-! # Crossing the last dimension levels

The time assigned to a unit increase at deficit `u` is proportional to
`exp (−u) − exp (−(u+1))`. These differences telescope. Consequently we may
take any finite number of steps without a uniform bound on the alphabet.
-/

@[expose] public section

namespace RandomQSAT

/-- Evolution of a predicate on time and deficit, given the single-interval
drift implication. The terminal deficit is `k * log q`. -/
structure FinalFlow (k q : ℕ) (L c x₀ : ℝ) (P : ℝ → ℝ → Prop) : Prop where
  mono : ∀ x y u v : ℝ, x₀ ≤ x → x ≤ y → v ≤ u → P x u → P y v
  step : ∀ x y u v R : ℝ, 0 ≤ u → u < v → x₀ ≤ x → x < y → 0 < R →
    (v-u)*k < R*(y-x) → FinalRate k q L c u v R → P x u → P y v

namespace FinalFlow

variable {k q : ℕ} {L c x₀ : ℝ} {P : ℝ → ℝ → Prop}

private theorem cost_unit {x a u : ℝ} (hk : 0 < (k : ℝ)) :
    (u + 1 - u) * k < Real.exp u / 2 *
      ((x + 4 * k * (Real.exp (-a) - Real.exp (-(u + 1)))) -
        (x + 4 * k * (Real.exp (-a) - Real.exp (-u)))) := by
  have he : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h₁ : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₂ : Real.exp u * Real.exp (-(u + 1)) < 1 / 2 := by
    rw [← Real.exp_add, show u + -(u+1) = -1 by ring]
    exact he
  linarith only [congrArg (fun z : ℝ => (k : ℝ) * z) h₁, mul_lt_mul_of_pos_left h₂ hk]

private theorem cost_total (h : FinalBounds k L) :
    4 * k * Real.exp (-(5 * Real.log k)) < width k L / 2 := by
  have hk := h.arity_pos
  have he : 5 * Real.log k = Real.log ((k : ℝ)^5) := by rw [Real.log_pow, Nat.cast_ofNat]
  rw [he, Real.exp_neg, Real.exp_log (by positivity)]
  have ht : 8 * k < width k L * (k : ℝ)^5 := by
    have h₁ : 8 < width k L * k := by linarith [h.log_one, h.log_lt_width]
    have h₂ := mul_lt_mul_of_pos_right h₁ hk
    have h₃ := pow_le_pow_right₀ (by linarith [h.arity] : 1 ≤ (k : ℝ)) (by decide : 2 ≤ 5)
    linarith only [h₂, mul_le_mul_of_nonneg_left h₃ h.width_pos.le]
  rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith only [ht]

private theorem advance {x a b : ℝ} (flow : FinalFlow k q L c x₀ P)
    (hx : x₀ ≤ x) (hk : 0 < (k : ℝ)) (ha : 0 ≤ a)
    (hcap : Real.exp b * (1 + k * Real.log q) ≤ L)
    (hf : 0 ≤ 1 + k * Real.log q)
    (hcost : 4 * k * Real.exp (-a) < width k L / 2)
    (hstart : P x a) :
    P (x + width k L / 2) b := by
  let time : ℝ → ℝ := fun u => x + 4 * k * (Real.exp (-a) - Real.exp (-u))
  have ht {u : ℝ} (hu : a ≤ u) : x₀ ≤ time u := by
    refine hx.trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hu)))
  have hmax (u : ℝ) : time u ≤ x + width k L / 2 := by
    apply add_le_add_right
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
      (by positivity : 0 ≤ 4 * (k : ℝ))).trans hcost.le
  have walk (n : ℕ) : P (time (a + n)) (a + n) ∨ P (x + width k L / 2) b := by
    induction n with
    | zero => left; simpa only [Nat.cast_zero, add_zero, time, sub_self, mul_zero]
    | succ n ih =>
      rcases ih with hnow | hdone
      · have hun : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg _)
        rcases lt_or_ge (a + (n : ℝ)) b with hu | hu
        · left
          rw [Nat.cast_succ, ← add_assoc]
          have hstep : (a + n + 1 - (a + n)) * k <
              Real.exp (a + n) / 2 * (time (a + n + 1) - time (a + n)) := cost_unit hk
          have hpos : time (a + n) < time (a + n + 1) := by
            apply sub_pos.mp
            apply pos_of_mul_pos_right _ (by positivity : 0 ≤ Real.exp (a + n) / 2)
            exact (mul_pos (sub_pos.mpr (by linarith)) hk).trans hstep
          refine flow.step _ _ _ _ _ (ha.trans hun) (by linarith) (ht hun) hpos
            (by positivity) hstep ?_ hnow
          exact Or.inl ⟨_, ha.trans hun, (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr hu.le) hf).trans hcap, Or.inl ⟨le_rfl, le_rfl⟩⟩
        · exact Or.inr (flow.mono _ _ _ _ (ht hun) (hmax _) hu hnow)
      · exact Or.inr hdone
  obtain ⟨n, hn⟩ := exists_nat_gt (b - a)
  rcases walk n with hnow | hdone
  · exact flow.mono _ _ _ _ (ht (le_add_of_nonneg_right (Nat.cast_nonneg _)))
      (hmax _) (by linarith) hnow
  · exact hdone

private theorem finish {x y u R : ℝ} (flow : FinalFlow k q L c x₀ P)
    (hx : x₀ ≤ x) (hxy : x < y) (hu : 0 ≤ u) (hR : 0 < R)
    (hrate : FinalRate k q L c u (k * Real.log q) R)
    (hcost : (k : ℝ)^2 * Real.log q < R * (y - x)) (hstart : P x u) :
    P y (k * Real.log q) := by
  rcases lt_or_ge (u : ℝ) (k * Real.log q) with h | h
  · refine flow.step _ _ _ _ _ hu h hx hxy hR ?_ hrate hstart
    linarith only [hcost, mul_nonneg hu (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  · exact flow.mono _ _ _ _ hx hxy.le h hstart

/-- Two widths of scaled time suffice to take the deficit from zero to
the endpoint. This requires no uniform bound on the number of steps. -/
theorem reach_end (flow : FinalFlow k q L c x₀ P) (h : FinalBounds k L)
    (hq : 2 ≤ q) (hqL : (q : ℝ) < L) (hc : width k L ≤ c) (init : P x₀ 0) :
    P (x₀ + 2 * width k L) (k * Real.log q) := by
  have hd := h.width_pos
  have hk := h.arity_pos
  have hz : 0 < 5 * Real.log k := by linarith [h.log_pos]
  have hnext : P (x₀ + width k L) (5 * Real.log k) := by
    refine flow.step _ _ _ _ _ le_rfl hz le_rfl (by linarith) (by positivity : 0 < (k : ℝ)^2 / 2)
      ?_ (h.initial_rate hq hqL) init
    simpa only [sub_zero, add_sub_cancel_left] using h.initial_time
  rcases le_total L ((k : ℝ)^6) with hL | hL
  · have hm : 0 < min L ((k : ℝ)^3) := lt_min h.scale_pos (by positivity)
    have hp := hd.trans_le hc
    refine flow.finish (R := c * min L ((k : ℝ)^3) / 2) (by linarith) (by linarith)
      hz.le (by positivity) (Or.inr ⟨hL, le_rfl, le_rfl⟩) ?_ hnext
    rw [show x₀ + 2 * width k L - (x₀ + width k L) = width k L by ring]
    exact h.small_time hq hqL hL hc
  · have hs := Real.sqrt_pos.mpr h.scale_pos
    have hs₁ : 1 ≤ Real.sqrt L := (one_le_pow₀ (by linarith [h.arity] : 1 ≤ (k : ℝ))).trans
      (FinalBounds.large_root hL)
    have hcap : Real.exp (Real.log (Real.sqrt L)) * (1 + k * Real.log q) ≤ L := by
      rw [Real.exp_log hs]
      exact h.large_cap hq hqL hL
    have hqlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hi := flow.advance (by linarith : x₀ ≤ x₀ + width k L) hk hz.le hcap
      (by positivity) (cost_total h) hnext
    refine flow.finish (R := Real.sqrt L / 2) (by linarith) (by linarith)
      (Real.log_nonneg hs₁) (by positivity) ?_ ?_ hi
    · exact Or.inl ⟨_, Real.log_nonneg hs₁, hcap, Or.inl ⟨le_rfl, by rw [Real.exp_log hs]⟩⟩
    · rw [show x₀ + 2 * width k L - (x₀ + width k L + width k L / 2) = width k L / 2
        by ring]
      exact h.large_time hq hqL hL

end FinalFlow
end RandomQSAT
