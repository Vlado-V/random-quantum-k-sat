/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingLaws
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Monotonicity in the number of clauses

Couple successive independent samples by forgetting their last support. Both
generic dimensions decrease along this coupling, for arbitrary arity and rank.
-/

@[expose] public section
open QubitThreshold Filter Topology
namespace RandomQSAT

variable {q r k n m : ℕ}

/-- The first `m` coordinates of the uniform sample of length `m+1` are uniform. -/
theorem qprob_prefix {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : (Fin m → Ω) → Prop) :
    qprob (fun w : Fin (m+1) → Ω => P (Fin.init w)) = qprob P := by
  let e := (Equiv.prodComm (Fin m → Ω) Ω).trans (Fin.snocEquiv (fun _ : Fin (m+1) => Ω))
  rw [← qprob_equiv e, ← qprob_left (A := Ω) P]
  apply qprob_congr
  rintro ⟨w, t⟩
  change P (Fin.init (α := fun _ : Fin (m+1) => Ω) (Fin.snoc w t)) ↔ P w
  rw [Fin.init_snoc]

/-- The probability of any event preserved under dimension loss is nondecreasing. -/
theorem jointProb_mono_clauses (hk : k ≤ n) (q r : ℕ) (P : ℕ → ℕ → Prop)
    (hp : ∀ {g p g' p' : ℕ}, g ≤ g' → p ≤ p' → P g' p' → P g p) :
    Monotone (fun m => jointProb .independent q r k n m P) := by
  let _ := edge_nonempty hk
  refine monotone_nat_of_le_succ fun m => ?_
  unfold jointProb
  rw [← qprob_prefix (m := m)]
  refine qprob_mono fun w hw => ?_
  exact hp (gDim_le_comp q r (supports w) Fin.castSuccEmb)
    (pDim_le_comp q r (supports w) Fin.castSuccEmb) hw

/-- The probability of any event preserved under dimension increase is nonincreasing. -/
theorem jointProb_antitone_clauses (hk : k ≤ n) (q r : ℕ) (P : ℕ → ℕ → Prop)
    (hp : ∀ {g p g' p' : ℕ}, g ≤ g' → p ≤ p' → P g p → P g' p') :
    Antitone (fun m => jointProb .independent q r k n m P) := by
  let _ := edge_nonempty hk
  refine antitone_nat_of_succ_le fun m => ?_
  unfold jointProb
  rw [← qprob_prefix (m := m)]
  refine qprob_mono fun w hw => ?_
  exact hp (gDim_le_comp q r (supports w) Fin.castSuccEmb)
    (pDim_le_comp q r (supports w) Fin.castSuccEmb) hw

theorem satProb_antitone (hk : k ≤ n) (q r : ℕ) (d : RowModel) :
    Antitone (fun m => jointProb .independent q r k n m (fun g p => 0 < d.select g p)) := by
  refine jointProb_antitone_clauses hk q r _ ?_
  intro g p g' p' hg hp ht
  cases d
  · exact lt_of_lt_of_le ht hg
  · exact lt_of_lt_of_le ht hp

theorem unsatProb_mono (hk : k ≤ n) (q r : ℕ) (d : RowModel) :
    Monotone (fun m => jointProb .independent q r k n m (fun g p => d.select g p = 0)) := by
  refine jointProb_mono_clauses hk q r _ ?_
  intro g p g' p' hg hp ht
  cases d
  · exact Nat.eq_zero_of_le_zero (hg.trans_eq ht)
  · exact Nat.eq_zero_of_le_zero (hp.trans_eq ht)

variable {s : Sampling} {d : RowModel} {a b : ℝ}

/-- Decreasing the density preserves satisfiability with high probability. -/
theorem satRegion_down (hk : 3 ≤ k) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ∈ satRegion s d q r k) :
    a ∈ satRegion s d q r k := by
  rw [satRegion_eq hk] at hb ⊢
  refine ⟨ha, tendsto_of_tendsto_of_tendsto_of_le_of_le' hb.2 tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop k] with n hn
    exact satProb_antitone hn q r d (Nat.ceil_mono (mul_le_mul_of_nonneg_right hab (by positivity)))
  · exact Eventually.of_forall fun _ => qprob_le_one _

/-- Increasing the density preserves unsatisfiability with high probability. -/
theorem unsatRegion_up (hk : 3 ≤ k) (ha : a ∈ unsatRegion s d q r k) (hab : a ≤ b) :
    b ∈ unsatRegion s d q r k := by
  rw [unsatRegion_eq hk] at ha ⊢
  refine ⟨ha.1.trans hab, tendsto_of_tendsto_of_tendsto_of_le_of_le' ha.2
    tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop k] with n hn
    exact unsatProb_mono hn q r d (Nat.ceil_mono (mul_le_mul_of_nonneg_right hab (by positivity)))
  · exact Eventually.of_forall fun _ => qprob_le_one _

theorem satRegion_lt_unsatRegion (hk : 3 ≤ k) (ha : a ∈ satRegion s d q r k)
    (hb : b ∈ unsatRegion s d q r k) : a < b := by
  by_contra! h
  have hu := unsatRegion_up hk hb h
  rw [satRegion_eq hk] at ha
  rw [unsatRegion_eq hk] at hu
  have hs := ha.2
  have hu' := hu.2
  unfold jointProb at hs hu'
  have hboth := qprob_tendsto_and hs hu'
  obtain ⟨n, hn⟩ := (hboth.eventually_ne one_ne_zero).exists
  exact hn ((qprob_eq_zero_iff _).mpr fun _ hw => hw.1.ne' hw.2)

end RandomQSAT
