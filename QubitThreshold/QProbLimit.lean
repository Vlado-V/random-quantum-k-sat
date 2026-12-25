/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QProbTendsto
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Data.Fintype.EquivFin

/-!
# Uniformly distinct supports

Conditioning the independent sample on having no collision gives the
uniform embedding model. For fixed clause width at least three, the
collision probability vanishes at every fixed scaled density.
-/

@[expose] public section

open Finset Filter Topology
namespace QubitThreshold

open Asymptotics

theorem qprob_collision_le (n k m : ℕ) :
    qprob (fun w : Fin m → Edge n k => ¬Function.Injective w) ≤
      (m : ℝ)^2 / n.choose k := by
  simpa only [Fintype.card_fin, edge_card] using qprob_not_injective_le (Fin m) (Edge n k)

theorem tendsto_sq_div_choose {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 / n.choose k) atTop (𝓝 0) := by
  have hzero := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (k - 2)
  have hmul := hzero.const_mul (k.factorial : ℝ)
  rw [zero_pow (by omega : k - 2 ≠ 0), mul_zero] at hmul
  have ratio :
      (fun n : ℕ => (n : ℝ)^2 / n.choose k) ~[atTop]
      (fun n : ℕ => (n : ℝ)^2 / ((n : ℝ)^k / k.factorial)) :=
    IsEquivalent.refl.div (isEquivalent_choose k)
  apply ratio.tendsto_nhds_iff.mpr
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have he : (n : ℝ)^k = (n : ℝ)^(k-2) * (n : ℝ)^2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]
  rw [he, div_pow, one_pow]
  field_simp

theorem tendsto_steps_sq_div_choose {k : ℕ} (hk : 3 ≤ k) (x : ℝ) :
    Tendsto (fun n : ℕ => (steps n k x : ℝ)^2 / n.choose k) atTop (𝓝 0) := by
  let a := |x| * 2^k / (k:ℝ)^2
  have ht := (tendsto_sq_div_choose hk).const_mul ((a+1)^2)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hc : (steps n k x : ℝ) ≤ (a+1)*n := by
    have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha : 0 ≤ a := by unfold a; positivity
    calc
      _ ≤ (⌈a * (n:ℝ)⌉₊ : ℝ) := by
        apply Nat.cast_le.mpr
        apply Nat.ceil_mono
        unfold a
        rw [div_mul_eq_mul_div]
        gcongr
        exact le_abs_self x
      _ ≤ a * (n:ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ _ := by linarith
  rw [← mul_div_assoc, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) (by positivity)

/-- Sampling with replacement gives an injective support sequence with high probability. -/
theorem qprob_tendsto_injective {k : ℕ} (hk : 3 ≤ k) (x : ℝ) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin (steps n k x) → Edge n k =>
      Function.Injective w)) atTop (𝓝 1) := by
  have hf : Tendsto (fun n : ℕ => qprob (fun w : Fin (steps n k x) → Edge n k =>
      ¬Function.Injective w)) atTop (𝓝 0) :=
    qprob_tendsto_zero (Eventually.of_forall fun n => qprob_collision_le n k (steps n k x))
      (tendsto_steps_sq_div_choose hk x)
  have hn : ∀ᶠ n : ℕ in atTop, Nonempty (Fin (steps n k x) → Edge n k) := by
    filter_upwards [eventually_ge_atTop k] with n h
    exact ⟨fun _ => Classical.choice (edge_nonempty h)⟩
  simpa only [not_not] using qprob_tendsto_not hn hf

theorem qprob_tendsto_distinct {k : ℕ} (hk : 3 ≤ k) (x : ℝ)
    (P : (n : ℕ) → (Fin (steps n k x) → Edge n k) → Prop)
    (h : Tendsto (fun n => qprob (P n)) atTop (𝓝 1)) :
    Tendsto (fun n => qprob (fun w => Function.Injective w ∧ P n w) /
      qprob (fun w : Fin (steps n k x) → Edge n k => Function.Injective w)) atTop (𝓝 1) :=
  qprob_tendsto_inter_div (qprob_tendsto_injective hk x) h

theorem qprob_subtype {Ω : Type} [Fintype Ω] [Nonempty Ω] (P Q : Ω → Prop)
    [Fintype {w // P w}] :
    qprob (fun w : {w // P w} => Q w.1) = qprob (fun w => P w ∧ Q w) / qprob P := by
  classical
  rw [qprob_eq_sum, qprob_eq_sum, qprob_eq_card_filter, Fintype.card_subtype P,
    div_div_div_cancel_right₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card Ω).ne']
  congr 1
  have h := (univ.filter P).sum_subtype (p := P) (F := inferInstance) (fun w => by simp)
    (fun w => if Q w then (1:ℝ) else 0)
  rw [← h, Finset.sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases hp : P w <;> simp [hp]

/-- An event holding with high probability for independent supports also
holds for a uniform ordered sample without replacement. -/
theorem qprob_tendsto_embedding {k : ℕ} (hk : 3 ≤ k) (x : ℝ)
    (P : (n : ℕ) → (Fin (steps n k x) → Edge n k) → Prop)
    (h : Tendsto (fun n => qprob (P n)) atTop (𝓝 1)) :
    Tendsto (fun n => qprob (fun w : Fin (steps n k x) ↪ Edge n k => P n w)) atTop (𝓝 1) := by
  refine (qprob_tendsto_distinct hk x P h).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have : Nonempty (Fin (steps n k x) → Edge n k) := ⟨fun _ => Classical.choice (edge_nonempty hn)⟩
  let e := Equiv.subtypeInjectiveEquivEmbedding (Fin (steps n k x)) (Edge n k)
  rw [← qprob_equiv e (fun w => P n w)]
  exact (qprob_subtype Function.Injective (P n)).symm

end QubitThreshold
