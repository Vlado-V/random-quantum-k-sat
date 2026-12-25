/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.DriftDefs
public import QubitThreshold.PencilModel
public import QubitThreshold.QProb

/-!
# Monotonicity along a clause history

Adding a clause can only decrease the satisfying dimension. A core at an
earlier step persists, and sparsity at a later step holds at every earlier
step. Both statements concern a single deterministic list of supports.
-/
@[expose] public section

open Filter Topology Finset Module

namespace QubitThreshold

variable {n k m D cap : ℕ} {z : ℝ}

/-- The dimension of the full state space bounds every kernel. -/
theorem dimAt_le (w : Fin m → Edge n k) : dimAt w ≤ 2 ^ n := by
  let e : Fin m → Finset (Fin n) := fun i => (w i).1
  have h := (genericDim_le e 0).trans (ground e 0).finrank_le
  simpa only [dimAt, e, Ket, finrank_pi, Fintype.card_finset, Fintype.card_fin] using h

theorem dimAt_snoc (w : Fin m → Edge n k) (T : Edge n k) :
    dimAt (Fin.snoc w T) = genericDim (Option.elim' T.1 fun i => (w i).1) := by
  rw [← genericDim_snoc]
  unfold dimAt
  congr 1
  funext i
  cases i using Fin.lastCases <;> simp

theorem dimAt_snoc_le (w : Fin m → Edge n k) (T : Edge n k) :
    dimAt (Fin.snoc w T) ≤ dimAt w := by
  let e : Fin m → Finset (Fin n) := fun i => (w i).1
  obtain ⟨c, hc⟩ := exists_genericDim e
  rw [dimAt_snoc]
  exact (Nat.le_add_right _ _).trans (genericDim_option_add_maxRank_le e T.1 c hc)

theorem steps_mono (n k : ℕ) {x y : ℝ} (h : x ≤ y) : steps n k x ≤ steps n k y := by
  apply Nat.ceil_mono
  gcongr

theorem HasCore.snoc {w : Fin m → Edge n k}
    (h : HasCore (fun i => (w i).1) k D) (T : Edge n k) :
    HasCore (fun i => (Fin.snoc (α := fun _ : Fin (m + 1) => Edge n k) w T i).1) k D := by
  obtain ⟨C, hC, hd⟩ := h
  refine ⟨C, hC, fun v hv => (hd v hv).trans ?_⟩
  refine card_le_card_of_injOn Fin.castSucc ?_ (Fin.castSucc_injective m).injOn
  intro i hi
  simpa only [mem_coe, mem_filter, mem_univ, true_and, Fin.snoc_castSucc] using hi

theorem tinySparse.init {w : Fin m → Edge n k} {T : Edge n k}
    (h : tinySparse (fun i => (Fin.snoc (α := fun _ : Fin (m + 1) => Edge n k) w T i).1) k cap) :
    tinySparse (fun i => (w i).1) k cap := by
  intro B hB hc
  have he : (B.image Fin.castSucc).card = B.card :=
    card_image_of_injective B (Fin.castSucc_injective m)
  have hu : (B.image Fin.castSucc).biUnion (fun i => (Fin.snoc (α := fun _ : Fin (m + 1) => Edge n k) w T i).1) =
      B.biUnion (fun i => (w i).1) := by
    ext j
    simp [mem_biUnion]
  simpa only [he, hu] using
    h (B.image Fin.castSucc) (hB.image _) (le_trans he.le hc)

theorem Reached.mono {d d' : ℕ} (h : Reached n k z d) (hle : d' ≤ d) :
    Reached n k z d' := by
  rcases h with rfl | ⟨hz, hd⟩
  · exact Or.inl (Nat.eq_zero_of_le_zero hle)
  exact Or.inr ⟨hz, (Nat.cast_le.mpr hle).trans hd⟩

theorem Reached.le {d : ℕ} (h : Reached n k z d) :
    (d : ℝ) ≤ Real.exp ((1 - z / k) * Real.log 2 * n) := by
  rcases h with rfl | ⟨_, hd⟩
  · exact_mod_cast (Real.exp_pos _).le
  exact hd

theorem le_of_not_reached {d : ℕ} (hz : z ≤ k) (h : ¬ Reached n k z d) (hk : 0 < k) :
    Real.exp ((1 - z / k) * Real.log 2 * n) ≤ (d : ℝ) := by
  rcases hz.eq_or_lt with rfl | hlt
  · have hd : d ≠ 0 := fun hzero => h (Or.inl hzero)
    have hk' : (k : ℝ) ≠ 0 := by positivity
    simpa [div_self hk'] using (show (1 : ℝ) ≤ d by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
  · exact le_of_not_ge (fun hle => h (Or.inr ⟨hlt, hle⟩))

theorem progress_zero (hk : 0 < k) (x : ℝ) : Progress k x 0 := by
  unfold Progress
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  have := edge_nonempty hn
  refine qprob_true.symm.trans (qprob_congr fun w => iff_of_true trivial ?_)
  refine Or.inr ⟨by positivity, ?_⟩
  have h : Real.exp (Real.log 2 * n) = (2 : ℝ) ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  simpa only [zero_div, sub_zero, one_mul, h, Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr (dimAt_le w)

end QubitThreshold
