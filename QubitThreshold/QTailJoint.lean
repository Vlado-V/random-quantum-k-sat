/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QTailScalar
public import QubitThreshold.QMarkDefs
public import QubitThreshold.Hypergeom
public import QubitThreshold.QProbProduct

/-!
# Conditioning the upper degree bound on internal labels

For each prescribed internal label we pay its containment probability and
allow it to contribute the largest possible number of incidences. The
remaining labels retain their original hypergeometric exponential moments.
This gives a joint estimate without assuming independence between the two
events.
-/

@[expose] public section

noncomputable section
open Finset Real QubitThreshold
namespace RandomQSAT.QTail

variable {n m k : ℕ} {x L t : ℝ}

private def weight (B : Finset (Fin m)) (S H : Finset (Fin n))
    (t : ℝ) (i : Fin m) (e : Edge n k) : ℝ :=
  if i ∈ B then
    if e.1 ⊆ S then exp k else 0
  else exp (t * ((e.1 ∩ H).card : ℝ))

private theorem weight_nonneg (B : Finset (Fin m)) (S H : Finset (Fin n))
    (t : ℝ) (i : Fin m) (e : Edge n k) : 0 ≤ weight B S H t i e := by
  unfold weight
  split_ifs <;> positivity

private theorem degree_sum (w : Fin m → Edge n k) (H : Finset (Fin n)) :
    (∑ v ∈ H, (degree (supports w) v : ℝ)) =
      ∑ i, (((w i).1 ∩ H).card : ℝ) := by
  simp only [degree, ← Finset.sum_boole]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_boole]
  congr 2
  ext v
  simp [supports, and_comm]

private theorem weight_large (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {B : Finset (Fin m)} {S H : Finset (Fin n)} {w : Fin m → Edge n k}
    (hB : B ⊆ internal (supports w) S) (hH : H ⊆ highSites (supports w) k L x) :
    exp (H.card * (t * ((x + margin k L) * L / k))) ≤ ∏ i, weight B S H t i (w i) := by
  have hdeg (v : Fin n) (hv : v ∈ H) :
      (x + margin k L) * L / k ≤ (degree (supports w) v : ℝ) :=
    ((mem_filter.mp (hH hv)).2).le
  have hsum := Finset.sum_le_sum hdeg
  rw [sum_const, nsmul_eq_mul, degree_sum] at hsum
  calc
    _ ≤ exp (∑ i, t * (((w i).1 ∩ H).card : ℝ)) := by
      rw [← mul_sum, mul_left_comm]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum ht.1)
    _ ≤ _ := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
      intro i _
      by_cases hi : i ∈ B
      · have he : (w i).1 ⊆ S := (mem_filter.mp (hB hi)).2
        rw [weight, ite_eq_left hi, ite_eq_left he]
        apply exp_le_exp.mpr
        refine (mul_le_of_le_one_left (by positivity) ht.2).trans ?_
        exact_mod_cast (card_le_card (inter_subset_left (s₁ := (w i).1) (s₂ := H))).trans_eq
          (w i).2
      · rw [weight, ite_eq_right hi]

private theorem mean_weight (hkn : k ≤ n) (hn : 0 < n) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (B : Finset (Fin m)) (S H : Finset (Fin n)) (i : Fin m) :
    (∑ e : Edge n k, weight B S H t i e) / Fintype.card (Edge n k) ≤
    exp (k * ((H.card : ℝ) / n * (t + t^2))) *
      (if i ∈ B then ((S.card : ℝ) / n)^k * exp k else 1) := by
  have ht0 := ht.1
  by_cases hi : i ∈ B
  · have he : 1 ≤ exp (k * ((H.card : ℝ) / n * (t + t^2))) :=
      Real.one_le_exp_iff.mpr (by positivity)
    rw [ite_eq_left hi]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) he)
    calc
      _ = qprob (fun e : Edge n k => e.1 ⊆ S) * exp k := by
        rw [qprob_eq_sum, div_mul_eq_mul_div, Finset.sum_mul]
        simp [weight, hi, ite_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (qprob_edge_subset_le hkn hn S) (exp_pos _).le
  · simp only [weight, ite_eq_right hi, mul_one]
    let u := (H.card : ℝ) / n
    have hu : 0 ≤ u := by unfold u; positivity
    have hex : 1 + u * (exp t - 1) ≤ exp (u * (t + t^2)) := by
      have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht.2
      have h₁ := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le ht')
      linarith only [mul_le_mul_of_nonneg_left h₁ hu, Real.add_one_le_exp (u * (t + t^2))]
    rw [Real.exp_nat_mul]
    exact (hypergeom_mgf hkn hn H t).trans
      (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hu
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht0)))) hex k)

private theorem mean_product (hkn : k ≤ n) (hn : 0 < n) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (B : Finset (Fin m)) (S H : Finset (Fin n)) :
    (∑ w : Fin m → Edge n k, ∏ i, weight B S H t i (w i)) /
      Fintype.card (Fin m → Edge n k) ≤
    ((S.card : ℝ) / n)^(k * B.card) *
      exp (k * (B.card : ℝ) + H.card * ((t + t^2) * ((m : ℝ) * k / n))) := by
  rw [qprob_pi_product (fun i (e : Edge n k) => weight B S H t i e)]
  refine le_trans (Finset.prod_le_prod₀
    (fun i _ => div_nonneg (sum_nonneg (fun e _ => weight_nonneg B S H t i e)) (by positivity))
    (fun i _ => mean_weight hkn hn ht B S H i)) ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, univ_inter, prod_const, prod_const,
    card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← exp_nat_mul, ← exp_nat_mul,
    mul_left_comm, ← exp_add]
  apply le_of_eq
  congr 2
  ring

/-- A joint Chernoff bound for a prescribed set of internal labels and a
prescribed set of high-degree sites. Both sets may be empty. -/
theorem joint_bound (hk : 4 ≤ k) (hn : k ≤ n) (hL : 1 ≤ L) (hl : 20 ≤ log L)
    (hη : margin k L ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (B : Finset (Fin (count n k L x))) (S H : Finset (Fin n)) :
    qprob (fun w : Fin (count n k L x) → Edge n k =>
      B ⊆ internal (supports w) S ∧ H ⊆ highSites (supports w) k L x) ≤
      ((S.card : ℝ) / n)^(k * B.card) * exp (k * (B.card : ℝ) - 24 * k * log L * H.card) := by
  let t := tilt k L
  let f := fun w : Fin (count n k L x) → Edge n k => ∏ i, weight B S H t i (w i)
  have ht := tilt_interval hη
  have hf : ∀ w, 0 ≤ f w := fun w =>
    Finset.prod_nonneg (fun i _ => weight_nonneg B S H t i (w i))
  have hcut := exp_pos (H.card * (t * ((x + margin k L) * L / k)))
  refine le_trans (qprob_mono (Q := fun w => _ ≤ f w)
    (fun w hw => weight_large ht hw.1 hw.2)) ?_
  refine (qprob_markov f hf hcut).trans ?_
  refine (div_le_div_of_nonneg_right
    (mean_product hn (by omega) ht B S H) hcut.le).trans ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  unfold t
  linarith only [mul_le_mul_of_nonneg_left (tilt_cost hk hn hL hl hη hx) (Nat.cast_nonneg H.card)]

end RandomQSAT.QTail
end
