/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QProbProduct
public import QubitThreshold.Hypergeom

/-!
# Common sites of independent batches

For two distinct sites the indicators of membership in one uniform edge
are negatively correlated. Simultaneous complements and intersections over
independent samples preserve this inequality. Thus sites hit in each batch
still have pairwise nonpositive covariances.
-/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT.HighRank

variable {Ω : Type} [Fintype Ω] {n k q b : ℕ}

def NegPair (P Q : Ω → Prop) : Prop :=
  qprob (fun w => P w ∧ Q w) ≤ qprob P * qprob Q

private theorem NegPair.compl [Nonempty Ω] {P Q : Ω → Prop} (h : NegPair P Q) :
    NegPair (fun w => ¬P w) (fun w => ¬Q w) := by
  classical
  have he : qprob (fun w => ¬P w ∧ ¬Q w) + qprob P + qprob Q =
      qprob (fun _ : Ω => True) + qprob (fun w => P w ∧ Q w) := by
    simp_rw [qprob_eq_sum, ← add_div, ← sum_add_distrib]
    refine congrArg (fun x => x / (Fintype.card Ω : ℝ)) (sum_congr rfl fun w _ => ?_)
    by_cases hp : P w <;> by_cases hq : Q w <;> norm_num [hp, hq]
  rw [qprob_true] at he
  unfold NegPair at *
  rw [qprob_not, qprob_not]
  linarith

private theorem qprob_all (b : ℕ) (P : Ω → Prop) :
    qprob (fun w : Fin b → Ω => ∀ i, P (w i)) = qprob P ^ b := by
  simpa using qprob_pi (fun _ : Fin b => P)

private theorem NegPair.all {P Q : Ω → Prop} (h : NegPair P Q) (b : ℕ) :
    NegPair (fun w : Fin b → Ω => ∀ i, P (w i)) (fun w => ∀ i, Q (w i)) := by
  unfold NegPair
  simp only [← forall_and]
  rw [qprob_all b (fun w => P w ∧ Q w), qprob_all b P, qprob_all b Q, ← mul_pow]
  exact pow_le_pow_left₀ (qprob_nonneg _) h _

private theorem negPair_edge (hk : 2 ≤ k) (hkn : k ≤ n) {u v : Fin n} (huv : u ≠ v) :
    NegPair (fun e : Edge n k => u ∈ e.1) (fun e => v ∈ e.1) := by
  have he (e : Edge n k) : (if u ∈ e.1 ∧ v ∈ e.1 then (1 : ℝ) else 0) =
      ((e.1 ∩ {u, v}).card.choose 2 : ℝ) := by
    by_cases hu : u ∈ e.1 <;> by_cases hv : v ∈ e.1 <;> simp [hu, hv, huv]
  unfold NegPair
  rw [qprob_mem_edge hkn, qprob_mem_edge hkn, ← sq, qprob_eq_sum]
  simp_rw [he]
  rw [hypergeom_choose_mean hkn _ hk, card_pair huv, Nat.choose_self, Nat.cast_one,
    one_div, inv_mul_eq_div]
  exact choose_ratio_le_pow hkn (hk.trans hkn) u.pos

/-- A vertex is represented in at least one support of every batch. -/
def covered (v : Fin n) (w : Fin q → Fin b → Edge n k) : Prop :=
  ∀ i, ¬∀ j, v ∉ (w i j).1

theorem negPair_covered (hk : 2 ≤ k) (hkn : k ≤ n) {u v : Fin n} (huv : u ≠ v) :
    NegPair (covered (k := k) (q := q) (b := b) u) (covered v) := by
  have := edge_nonempty hkn
  exact (((negPair_edge hk hkn huv).compl.all b).compl.all q)

theorem qprob_covered (hkn : k ≤ n) (v : Fin n) :
    qprob (covered (k := k) (q := q) (b := b) v) =
      (1 - (1 - (k : ℝ) / n)^b)^q := by
  have := edge_nonempty hkn
  unfold covered
  rw [qprob_all q (fun w : Fin b → Edge n k => ¬∀ j, v ∉ (w j).1),
    qprob_not, qprob_all b (fun e : Edge n k => v ∉ e.1), qprob_not, qprob_mem_edge hkn]

end RandomQSAT.HighRank
