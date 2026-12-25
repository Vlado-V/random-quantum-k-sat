/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPatternBasic

/-!
# The uniform law of a preferred row

Conditional on the support, each prescribed local pattern has probability
`q ^ (-k)` and distinct rows are independent. The single-row identity also
permits an arbitrary weight depending on the random support.
-/

@[expose] public section

open QubitThreshold Finset
open scoped Classical BigOperators

namespace RandomQSAT

variable {n k q r : ℕ}

/-- A fresh clause can be sampled by first choosing a support and then
independently sampling all of its preferred rows. -/
theorem expect_clause (g : Clause n k q r → ℝ) :
    (𝔼 B, g B) = 𝔼 f : Edge n k, 𝔼 a : Fin r → Word q (Fin n), g (f,a) := by
  simpa only [univ_product_univ] using expect_product univ univ g

private theorem qprob_two_coords {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]
    {i j : I} (h : i ≠ j) (P Q : Ω → Prop) :
    qprob (fun w : I → Ω => P (w i) ∧ Q (w j)) = qprob P * qprob Q := by
  let R (t : I) := if t = i then P else Q
  calc
    _ = qprob (fun w : I → Ω => ∀ t ∈ ({i,j} : Finset I), R t (w t)) := by
      apply qprob_congr
      intro w
      simp [R, h.symm]
    _ = _ := by
      rw [qprob_all_mem {i,j} R, prod_pair h]
      simp [R, h.symm]

private theorem expect_event {Ω : Type} [Fintype Ω] (P : Ω → Prop) [DecidablePred P]
    (t : ℝ) : (𝔼 w, if P w then t else 0) = qprob P * t := by
  rw [Fintype.expect_eq_sum_div_card, qprob_eq_sum, div_mul_eq_mul_div, sum_mul]
  simp only [ite_mul, one_mul, zero_mul]

variable [NeZero q]

private def localMatch (f : Edge n k) (x : Word q (Fin n)) (W : Finset (Fin n))
    (u : Word q (Fin n)) : Prop :=
  W ⊆ f.1 ∧ ∀ v ∈ f.1, u v = if v ∈ W then x v - 1 else x v

private theorem qprob_localMatch (f : Edge n k) (x : Word q (Fin n)) (W : Finset (Fin n)) :
    qprob (localMatch f x W) = if W ⊆ f.1 then 1 / (q : ℝ)^k else 0 := by
  by_cases hw : W ⊆ f.1
  · let u : Word q (Fin n) := fun v => if v ∈ W then x v - 1 else x v
    rw [ite_eq_left hw]
    calc
      _ = qprob (fun w : Word q (Fin n) => ∀ v ∈ f.1, w v = u v) :=
        qprob_congr fun w => and_iff_right hw
      _ = _ := by
        rw [qprob_all_mem f.1 (fun v a => a = u v)]
        simp only [qprob_eq_value, Fintype.card_fin, prod_const, f.2, one_div, inv_pow]
  · rw [ite_eq_right hw]
    exact (qprob_eq_zero_iff _).mpr fun _ h => hw h.1

theorem expect_ite_matchMask_fixed (f : Edge n k) (x : Word q (Fin n)) (l : Fin r)
    (W : Finset (Fin n)) (t : ℝ) :
    (𝔼 a : Fin r → Word q (Fin n), if matchMask (f,a) x l W then t else 0) =
      (if W ⊆ f.1 then t else 0) / (q : ℝ)^k := by
  rw [expect_event]
  change qprob (fun a : Fin r → Word q (Fin n) => localMatch f x W (a l)) * t = _
  rw [qprob_coord l (localMatch f x W), qprob_localMatch]
  split <;> simp [div_eq_mul_inv, mul_comm]

theorem expect_ite_matchMask (x : Word q (Fin n)) (l : Fin r) (W : Finset (Fin n))
    (d : Edge n k → ℝ) :
    (𝔼 B : Clause n k q r, if matchMask B x l W then d B.1 else 0) =
      (𝔼 f : Edge n k, if W ⊆ f.1 then d f else 0) / (q:ℝ)^k := by
  rw [expect_clause, expect_div]
  exact expect_congr rfl fun f _ => expect_ite_matchMask_fixed f x l W (d f)

private theorem matchMask_pair (f : Edge n k) (x y : Word q (Fin n)) {l j : Fin r}
    (h : l ≠ j) (W Y : Finset (Fin n)) (u v : ℝ) :
    (𝔼 a : Fin r → Word q (Fin n),
      (if matchMask (f,a) x l W then u else 0) * (if matchMask (f,a) y j Y then v else 0)) =
    (𝔼 a : Fin r → Word q (Fin n), if matchMask (f,a) x l W then u else 0) *
    (𝔼 a : Fin r → Word q (Fin n), if matchMask (f,a) y j Y then v else 0) := by
  let P := localMatch f x W
  let Q := localMatch f y Y
  calc
    _ = 𝔼 a : Fin r → Word q (Fin n), if P (a l) ∧ Q (a j) then u * v else 0 := by
      apply expect_congr rfl
      intro a _
      change (if P (a l) then u else 0) * (if Q (a j) then v else 0) = _
      by_cases hp : P (a l) <;> by_cases hq : Q (a j) <;> simp [hp, hq]
    _ = _ := by
      simp only [expect_event]
      change _ = qprob (fun a : Fin r → Word q (Fin n) => P (a l)) * u *
        (qprob (fun a : Fin r → Word q (Fin n) => Q (a j)) * v)
      rw [qprob_two_coords h P Q, qprob_coord l P, qprob_coord j Q, mul_mul_mul_comm]

theorem expect_rowWeight (f : Edge n k) (x : Word q (Fin n)) (b : Finset (Fin n) → ℝ)
    (l : Fin r) :
    (𝔼 a : Fin r → Word q (Fin n), rowWeight (f,a) x l b) =
      (∑ W ∈ f.val.powerset, b W) / (q:ℝ)^k := by
  simp only [rowWeight, expect_sum_comm, expect_ite_matchMask_fixed, ← sum_div]
  rw [← sum_filter]
  congr 2
  ext W
  simp

/-- Two distinct preferred rows are independent after fixing the support. -/
theorem expect_rowWeight_mul_rowWeight (f : Edge n k) (x y : Word q (Fin n))
    (b c : Finset (Fin n) → ℝ) {l l' : Fin r} (h : l ≠ l') :
    (𝔼 a : Fin r → Word q (Fin n), rowWeight (f,a) x l b * rowWeight (f,a) y l' c) =
      (∑ W ∈ f.val.powerset, b W) * (∑ W ∈ f.val.powerset, c W) / ((q:ℝ)^k)^2 := by
  rw [sq, ← div_mul_div_comm, ← expect_rowWeight f x b l, ← expect_rowWeight f y c l']
  simp only [rowWeight, sum_mul_sum, expect_sum_comm, matchMask_pair f x y h]

end RandomQSAT
