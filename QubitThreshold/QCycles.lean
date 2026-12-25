/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCyclesDefs
public import QubitThreshold.QProbTendsto
public import QubitThreshold.Hypergeom
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Few roots in small dense families

For fixed uniformity and a fixed size cutoff, only a bounded expected
number of clauses lie in a family with at most `k - 1` sites per clause.
Counting all such families also accounts for disconnected ones.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {n m k K : ℕ}

section Restriction

variable {V I J : Type} [DecidableEq V] {e : J → Finset V}

/-- Restricting the clause list preserves the finite test at each surviving root. -/
theorem TreeLike.comp (u : I ↪ J) {i : I} (ht : TreeLike e k K (u i)) :
    TreeLike (e ∘ u) k K i := by
  intro B hi hB
  have h := ht (B.map u) (mem_map_of_mem u hi) (by simpa using hB)
  have he : (B.map u).biUnion e = B.biUnion (e ∘ u) := by
    ext v
    simp
  simpa only [card_map, he] using h

/-- A bad root in a subsequence remains bad in the full sequence. -/
theorem map_badRoots_subset [Fintype I] [Fintype J] (u : I ↪ J) :
    (badRoots (e ∘ u) k K).map u ⊆ badRoots e k K := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
  exact mem_badRoots.mpr fun ht => (mem_badRoots.mp hi) (ht.comp u)

/-- A bound on exceptional roots holds simultaneously for all subsequences. -/
theorem card_badRoots_comp_le [Fintype I] [Fintype J] (u : I ↪ J) :
    (badRoots (e ∘ u) k K).card ≤ (badRoots e k K).card := by
  rw [← card_map u]
  exact card_le_card (map_badRoots_subset u)

/-- A new bad root increases the count strictly. -/
theorem card_badRoots_comp_lt [Fintype I] [Fintype J] (u : I ↪ J) {j : J}
    (hj : j ∈ badRoots e k K) (hf : ∀ i, u i ≠ j) :
    (badRoots (e ∘ u) k K).card < (badRoots e k K).card := by
  rw [← card_map u]
  refine card_lt_card ⟨map_badRoots_subset u, fun h => ?_⟩
  obtain ⟨i, _, hi⟩ := mem_map.mp (h hj)
  exact hf i hi

end Restriction

/-- All sites of the given clauses fit in some set of exactly `d` sites. -/
theorem qprob_small_union_le (hk : k ≤ n) (hn : 0 < n)
    (B : Finset (Fin m)) {d : ℕ} (hd : d ≤ n) :
    qprob (fun w : Fin m → Edge n k => (B.biUnion (supports w)).card ≤ d) ≤
      (n : ℝ)^d * ((d : ℝ) / n)^(k * B.card) := by
  let _ := edge_nonempty hk
  let T := (univ : Finset (Fin n)).powersetCard d
  let P (S : Finset (Fin n)) (w : Fin m → Edge n k) := ∀ i ∈ B, (w i).1 ⊆ S
  have hT : (T.card : ℝ) ≤ (n : ℝ)^d := by
    simp only [T, card_powersetCard, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.choose_le_pow n d
  calc
    _ ≤ qprob (fun w => ∃ S ∈ T, P S w) := by
      apply qprob_mono
      intro w hw
      obtain ⟨S, hS, hU, hcard⟩ := exists_subsuperset_card_eq
        (subset_univ (B.biUnion (supports w))) hw (by simpa using hd)
      exact ⟨S, mem_powersetCard.mpr ⟨hU, hcard⟩,
        fun i hi => (subset_biUnion_of_mem (supports w) hi).trans hS⟩
    _ ≤ ∑ S ∈ T, qprob (P S) := qprob_exists_mem_le T P
    _ ≤ ∑ _S ∈ T, ((d : ℝ) / n)^(k * B.card) := by
      refine sum_le_sum fun S hS => ?_
      have hcard := (mem_powersetCard.mp hS).2
      dsimp only [P]
      rw [qprob_forall_mem B (fun e : Edge n k => e.1 ⊆ S), pow_mul, ← hcard]
      exact pow_le_pow_left₀ (qprob_nonneg _) (qprob_edge_subset_le hk hn S) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hT (by positivity)

private theorem qprob_bad_root_le (hkn : k ≤ n) (hn : 0 < n)
    (hK : (k - 1) * K ≤ n) (i : Fin m) :
    qprob (fun w : Fin m → Edge n k => i ∈ badRoots (supports w) k K) ≤
      ∑ t ∈ range K, (m : ℝ)^t * ((n : ℝ)^((k - 1) * (t + 1)) *
        ((((k - 1) * (t + 1) : ℕ) : ℝ) / n)^(k * (t + 1))) := by
  let F (t : ℕ) := ((univ : Finset (Fin m)).powersetCard (t + 1)).filter ({i} ⊆ ·)
  let P (t : ℕ) (B : Finset (Fin m)) (w : Fin m → Edge n k) :=
    (B.biUnion (supports w)).card ≤ (k - 1) * (t + 1)
  have hF (t : ℕ) : ((F t).card : ℝ) ≤ (m : ℝ)^t := by
    dsimp only [F]
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp)]
    simp only [card_univ, Fintype.card_fin, card_singleton, Nat.add_sub_cancel]
    exact_mod_cast (Nat.choose_le_pow (m - 1) t).trans
      (Nat.pow_le_pow_left (Nat.sub_le m 1) t)
  calc
    _ ≤ qprob (fun w => ∃ t ∈ range K, ∃ B ∈ F t, P t B w) := by
      apply qprob_mono
      intro w hw
      rw [mem_badRoots, TreeLike] at hw
      push Not at hw
      obtain ⟨B, hi, hB, hsmall⟩ := hw
      have hb := card_pos.mpr (show B.Nonempty from ⟨i, hi⟩)
      refine ⟨B.card - 1, mem_range.mpr (by omega), B, ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ B, by omega⟩,
          singleton_subset_iff.mpr hi⟩
      · simpa only [P, Nat.sub_add_cancel hb] using hsmall
    _ ≤ ∑ t ∈ range K, qprob (fun w => ∃ B ∈ F t, P t B w) :=
      qprob_exists_mem_le (range K) _
    _ ≤ _ := by
      refine sum_le_sum fun t ht => ?_
      have hd := (Nat.mul_le_mul_left (k - 1) (mem_range.mp ht)).trans hK
      refine (qprob_exists_mem_le (F t) (P t)).trans ?_
      calc
        _ ≤ ∑ _B ∈ F t, (n : ℝ)^((k - 1) * (t + 1)) *
            ((((k - 1) * (t + 1) : ℕ) : ℝ) / n)^(k * (t + 1)) := by
          refine sum_le_sum fun B hB => ?_
          have hb := (mem_powersetCard.mp (mem_filter.mp hB).1).2
          simpa only [P, hb] using qprob_small_union_le hkn hn B hd
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hF t) (by positivity)

private theorem cancel_sizes {C : ℝ} (hk : 1 ≤ k) (hn : 0 < n)
    (hm : (m : ℝ) ≤ C * n) (t : ℕ) :
    (m : ℝ) * ((m : ℝ)^t * ((n : ℝ)^((k - 1) * (t + 1)) *
        ((((k - 1) * (t + 1) : ℕ) : ℝ) / n)^(k * (t + 1)))) ≤
      C^(t + 1) * (((k - 1) * (t + 1) : ℕ) : ℝ)^(k * (t + 1)) := by
  let d := (k - 1) * (t + 1)
  have hd : t + 1 + d = k * (t + 1) := by
    dsimp only [d]
    rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, ← pow_succ']
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm (t + 1))
    (by positivity)).trans_eq ?_
  rw [mul_pow, ← mul_assoc, mul_assoc (C ^ _), ← pow_add, hd, div_pow]
  field_simp

/-- A bound independent of the number of sites, valid for linearly many clauses. -/
theorem mean_badRoots_le {C : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hK : (k - 1) * K ≤ n) (hm : (m : ℝ) ≤ C * n) :
    (∑ w : Fin m → Edge n k, ((badRoots (supports w) k K).card : ℝ)) /
        Fintype.card (Fin m → Edge n k) ≤
      ∑ t ∈ range K, C^(t + 1) * (((k - 1) * (t + 1) : ℕ) : ℝ)^(k * (t + 1)) := by
  have hn : 0 < n := hk.trans hkn
  calc
    _ = ∑ i : Fin m, qprob (fun w : Fin m → Edge n k =>
          i ∈ badRoots (supports w) k K) := by
      simp_rw [qprob_eq_sum]
      rw [← Finset.sum_div, sum_comm (s := (univ : Finset (Fin m)))]
      simp only [sum_boole, filter_mem_eq_inter, univ_inter]
    _ ≤ _ := by
      refine (sum_le_sum fun i _ => qprob_bad_root_le hkn hn hK i).trans ?_
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_sum]
      exact sum_le_sum fun t _ => cancel_sizes hk hn hm t

/-- For any fixed size test, the number of bad roots divided by the number
of sites tends to zero in probability. -/
theorem qprob_few_badRoots (hk : 1 ≤ k) (K : ℕ)
    {C ε : ℝ} (_hC : 0 ≤ C) (hε : 0 < ε)
    {m : ℕ → ℕ} (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ C * n) :
    Tendsto (fun n => qprob (fun w : Fin (m n) → Edge n k =>
      ((badRoots (supports w) k K).card : ℝ) < ε * n)) atTop (𝓝 1) := by
  let A := ∑ t ∈ range K, C^(t + 1) * (((k - 1) * (t + 1) : ℕ) : ℝ)^(k * (t + 1))
  have ht : Tendsto (fun n : ℕ => A / (ε * n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hε)
  have hΩ : ∀ᶠ n : ℕ in atTop, Nonempty (Fin (m n) → Edge n k) := by
    filter_upwards [eventually_ge_atTop k] with n hkn
    exact ⟨fun _ => Classical.choice (edge_nonempty hkn)⟩
  have hf : Tendsto (fun n => qprob (fun w : Fin (m n) → Edge n k =>
      ε * n ≤ ((badRoots (supports w) k K).card : ℝ))) atTop (𝓝 0) := by
    refine qprob_tendsto_zero ?_ ht
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop ((k-1) * K), hm]
      with n hkn hK hm'
    have hn : 0 < n := hk.trans hkn
    have hεn : 0 < ε * n := by positivity
    refine (qprob_markov (fun w : Fin (m n) → Edge n k =>
      ((badRoots (supports w) k K).card : ℝ)) (fun _ => by positivity) hεn).trans ?_
    exact div_le_div_of_nonneg_right (mean_badRoots_le hk hkn hK hm') hεn.le
  simpa only [not_le] using qprob_tendsto_not hΩ hf

/-- The rounded number of clauses in the threshold model satisfies the
linear growth requirement for each fixed choice of parameters. -/
theorem qprob_few_badRoots_count (hk : 1 ≤ k) (K : ℕ)
    (L x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => qprob (fun w : Fin (count n k L x) → Edge n k =>
      ((badRoots (supports w) k K).card : ℝ) < ε * n)) atTop (𝓝 1) := by
  let a := |x * L / (k : ℝ)^2|
  have ha : 0 ≤ a := abs_nonneg _
  refine qprob_few_badRoots hk K (C := a + 1) (by positivity) hε ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (⌈a * (n : ℝ)⌉₊ : ℝ) := by
      apply Nat.cast_le.mpr
      apply Nat.ceil_mono
      rw [← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    _ ≤ a * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add_right hn' _

end RandomQSAT
