/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWordDefs
public import QubitThreshold.QWitnessMap
public import QubitThreshold.QCertificateBatch

/-! # Each closing hit discounts a surviving word -/

@[expose] public section
open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace RandomQSAT
variable {n k q r m : ℕ} [NeZero q]

/-- A hit on certified sites either eliminates the word or adds a new bad root. -/
private theorem snoc_hit {σ : Word q (Fin n)} {h : ℕ} (w : Fin m → Clause n k q r)
    (B : Clause n k q r) (hh : hits B σ (certSites (earlyRules w σ univ) h).powerset)
    (hs : ¬ Witness (fun i => ((Fin.snoc w B : Fin (m+1) → Clause n k q r) i).1.val) (fun i => ((Fin.snoc w B : Fin (m+1) → Clause n k q r) i).2) σ) :
    Fin.last m ∈ badRoots (fun i => ((Fin.snoc w B : Fin (m+1) → Clause n k q r) i).1.val) k ((k+1)^(h+1)) := by
  obtain ⟨l, W, hW, he, hl⟩ := hh
  refine closing_subset_badRoots (A := earlyRules w σ univ) (S := {Fin.last m})
    (fun i => ((Fin.snoc w B : Fin (m+1) → Clause n k q r) i).1.property) (h := h) le_rfl Fin.castSucc
    ?_ ?_ ?_ ?_ hs (mem_singleton_self _)
  · rintro j R ⟨_, a, ha, ha'⟩
    simp only [realMask, Fin.snoc_castSucc]
    exact ⟨ha, a, ha'⟩
  · exact fun _ _ _ _ _ _ hij => fun h' => hij (Fin.castSucc_injective _ h')
  · intro i _ _
    simp
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    refine ⟨W, ?_, mem_powerset.mp hW⟩
    simp only [realMask, Fin.snoc_last]
    exact ⟨he, l, hl⟩

theorem wordWeight_snoc (L : ℝ) (σ : Word q (Fin n)) (w : Fin m → Clause n k q r)
    (B : Clause n k q r) :
    wordWeight L σ (Fin.snoc w B) ≤ wordWeight L σ w *
      (if hits B σ (certSites (earlyRules w σ univ) (rounds k L)).powerset
        then Real.exp (-(k:ℝ)) else 1) := by
  have hw := (wordWeight_mem L σ w).1
  let z : Fin (m+1) → Clause n k q r := Fin.snoc w B
  let K := (k+1)^(rounds k L+1)
  change wordWeight L σ z ≤ _
  rw [wordWeight]
  split
  · exact mul_nonneg hw (by split <;> positivity)
  next hs =>
    have hσ : ¬ Witness (fun i => (w i).1.val) (fun i => (w i).2) σ := by
      intro h
      apply hs
      exact h.map Fin.castSuccEmb (by simp [z]) (by simp [z])
    rw [wordWeight, ite_eq_right hσ]
    have he : (fun i => (z i).1.val) ∘ (Fin.castSuccEmb : Fin m ↪ Fin (m+1)) =
        fun i => (w i).1.val := by ext; simp [Function.comp, z]
    split
    next hh =>
      have hlast : Fin.last m ∈ badRoots (fun i => (z i).1.val) k K := snoc_hit w B hh hs
      have hlt := card_badRoots_comp_lt Fin.castSuccEmb hlast (by simp)
      rw [he] at hlt
      rw [← Real.exp_add, Real.exp_le_exp, ← neg_add]
      rw [← mul_add_one]
      apply neg_le_neg
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hlt)
        (Nat.cast_nonneg _)
    next =>
      have hle := card_badRoots_comp_le (e := fun i => (z i).1.val) (k := k) (K := K)
        (Fin.castSuccEmb : Fin m ↪ Fin (m+1))
      rw [he] at hle
      rw [mul_one, Real.exp_le_exp]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (Nat.cast_nonneg _))

private theorem mean_discount {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) (t : ℝ) :
    (𝔼 a, if P a then t else 1) = 1 - (1 - t) * qprob P := by
  have h : (𝔼 _a : A, (1:ℝ)) = 1 := Fintype.expect_const _
  rw [qprob_eq_sum, ← Fintype.expect_eq_sum_div_card, mul_expect]
  conv_rhs => lhs; rw [← h]
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun a _ => ?_
  split <;> simp

theorem wordMean_snoc (hn : k ≤ n) (L : ℝ) (σ : Word q (Fin n))
    (w : Fin m → Clause n k q r) :
    (𝔼 B : Clause n k q r, wordWeight L σ (Fin.snoc w B)) ≤
      wordWeight L σ w * (1 - (1 - Real.exp (-(k:ℝ))) *
        qprob (fun B : Clause n k q r =>
          hits B σ (certSites (earlyRules w σ univ) (rounds k L)).powerset)) := by
  have := edge_nonempty hn
  rw [← mean_discount, mul_expect]
  exact expect_le_expect (fun B _ => wordWeight_snoc L σ w B)

theorem wordMean_antitone (hn : k ≤ n) (r : ℕ) (L : ℝ) (σ : Word q (Fin n)) :
    Antitone (wordMean k r L σ) := by
  have := edge_nonempty hn
  apply antitone_nat_of_succ_le
  intro m
  unfold wordMean
  rw [chain_expect_snoc]
  refine expect_le_expect fun w _ => (wordMean_snoc hn L σ w).trans ?_
  apply mul_le_of_le_one_right (wordWeight_mem _ _ _).1
  exact sub_le_self _ (mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp))) (qprob_nonneg _))

/-- A uniform bound on the probability of a low conditional closing rate
translates to an additive error in the expectation recursion. -/
theorem wordMean_step (hn : k ≤ n) (L : ℝ) (σ : Word q (Fin n)) {b η : ℝ}
    (h : qprob (fun w : Fin m → Clause n k q r =>
        (1 - Real.exp (-(k : ℝ))) * qprob (fun B : Clause n k q r =>
          hits B σ (certSites (earlyRules w σ univ) (rounds k L)).powerset) < b / L) ≤ η) :
    wordMean k r L σ (m+1) ≤ wordMean k r L σ m * Real.exp (-(b/L)) + η := by
  have := edge_nonempty hn
  refine le_trans ?_ (add_le_add_right h _)
  unfold wordMean
  rw [chain_expect_snoc, qprob_eq_sum, ← Fintype.expect_eq_sum_div_card,
    expect_mul, ← expect_add_distrib]
  refine expect_le_expect fun w _ => ?_
  obtain ⟨h0, h1⟩ := wordWeight_mem L σ w
  split
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg h0 (Real.exp_pos _).le))
    exact (expect_le_expect fun B _ => (wordWeight_mem L σ (Fin.snoc w B)).2).trans_eq
      (Fintype.expect_const _)
  next hlow =>
    rw [add_zero]
    refine (wordMean_snoc hn L σ w).trans (mul_le_mul_of_nonneg_left ?_ h0)
    exact le_trans (sub_le_sub_left (le_of_not_gt hlow) 1)
      (by linarith only [Real.add_one_le_exp (-(b/L))])

end RandomQSAT
end
