/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Interval Covering and Markov Graph Periodic-Orbit Realization

This module develops the topological interval-covering machinery ("Markov graph" or
"Straffin digraph" method) underlying Sharkovsky's theorem for continuous real maps:

* `surjOn_Icc_of_mem_Icc` / `surjOn_Icc_of_endpoints`: IVT covering criteria for `Set.SurjOn f (Icc a b) (Icc c d)` (reusing Mathlib's `Set.SurjOn` and `exists_mem_Icc_isFixedPt_of_surjOn`).
* `exists_subinterval_image_eq`: exact pullback subinterval lemma — if `f` is continuous on
  `[a, b]` and `[c, d] ⊆ f '' [a, b]`, then there is a compact subinterval `[a', b'] ⊆ [a, b]`
  with `f '' [a', b'] = [c, d]`.
* `exists_subinterval_iterate_image_eq`: path pullback lemma for chains of covered compact
  intervals.
* `exists_periodicPt_of_closed_walk`: closed-walk periodic-point realization lemma (Straffin 1978,
  Burns–Hasselblatt 2011) — any closed walk `I₀ → I₁ → ⋯ → I_{n-1} → I₀` of compact intervals
  yields `x ∈ I₀` with `Function.IsPeriodicPt f n x` and `f^[k] x ∈ I_k` for all `k < n`.
* `exists_minimalPeriod_two_of_two_cycle`: period-2 realization from a 2-cycle whose intersection
  contains no fixed point.
* `aperiodic_repeat_tail`: aperiodicity of circular words `(k₀, …, k₀, v₁, …, v_s)` with `v_i ≠ k₀`.

## References

* P. D. Straffin Jr., *Periodic points of continuous functions*, Math. Mag. 51 (1978), 99–105.
* L. Block, J. Guckenheimer, M. Misiurewicz, and L. S. Young, *Periodic points and topological
  entropy of one dimensional maps*, Lecture Notes in Math. 819 (1980), 18–34.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press (1995), §15.3.
* K. Burns and B. Hasselblatt, *The Sharkovsky theorem: a natural direct proof*,
  Amer. Math. Monthly 118 (2011), 229–244.
-/

@[expose] public section

set_option autoImplicit false

open Set Function

namespace TruthMines.Core.Dynamics.Sharkovsky

/-- IVT interval covering criterion: if `u, v ∈ [a, b]` satisfy `f u ≤ c` and `d ≤ f v`,
then `Set.SurjOn f (Icc a b) (Icc c d)` holds for any continuous map `f` on `[a, b]`. -/
theorem surjOn_Icc_of_mem_Icc {f : ℝ → ℝ} {a b c d u v : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (hfu : f u ≤ c) (hfv : d ≤ f v) :
    SurjOn f (Icc a b) (Icc c d) := by
  intro y hy
  have hy' : y ∈ Icc (f u) (f v) := ⟨hfu.trans hy.1, hy.2.trans hfv⟩
  rcases le_total u v with huv | hvu
  · have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hmem := intermediate_value_Icc huv (hf.mono hsub) hy'
    exact image_mono hsub hmem
  · have hsub : Icc v u ⊆ Icc a b := Icc_subset_Icc hv.1 hu.2
    have hmem := intermediate_value_Icc' hvu (hf.mono hsub) hy'
    exact image_mono hsub hmem

/-- Endpoint IVT covering criterion: if `c, d` lie between `f a` and `f b`, then
`Set.SurjOn f (Icc a b) (Icc c d)`. -/
theorem surjOn_Icc_of_endpoints {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (hc : min (f a) (f b) ≤ c) (hd : d ≤ max (f a) (f b)) :
    SurjOn f (Icc a b) (Icc c d) := by
  rcases le_total (f a) (f b) with h | h
  · rw [min_eq_left h] at hc
    rw [max_eq_right h] at hd
    exact surjOn_Icc_of_mem_Icc hf (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hc hd
  · rw [min_eq_right h] at hc
    rw [max_eq_left h] at hd
    exact surjOn_Icc_of_mem_Icc hf (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab) hc hd

/-- Helper for `exists_subinterval_image_eq` when `u < v` and `f u = c < d = f v`. -/
private theorem exists_subinterval_image_eq_of_lt {f : ℝ → ℝ} {a b c d u v : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v)
    (hcd : c < d) (hfu : f u = c) (hfv : f v = d) :
    ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ f '' Icc a' b' = Icc c d := by
  have huv_sub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hf_uv : ContinuousOn f (Icc u v) := hf.mono huv_sub
  -- `S = {x ∈ [u, v] | f x = c}` is compact and nonempty, so it has a maximum `a'`.
  have hS_closed : IsClosed (Icc u v ∩ f ⁻¹' {c}) :=
    hf_uv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_compact : IsCompact (Icc u v ∩ f ⁻¹' {c}) :=
    isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  have hS_ne : (Icc u v ∩ f ⁻¹' {c}).Nonempty := ⟨u, ⟨le_rfl, huv.le⟩, hfu⟩
  obtain ⟨a', ha'S, ha'_max⟩ := hS_compact.exists_isMaxOn hS_ne continuousOn_id
  have ha'_mem : a' ∈ Icc u v := ha'S.1
  have hfa' : f a' = c := ha'S.2
  -- For every `x ∈ (a', v]`, we have `c < f x`.
  have hgt_c : ∀ x ∈ Ioc a' v, c < f x := by
    intro x hx
    by_contra hle
    push Not at hle
    have hne : f x ≠ c := by
      intro hfx
      have hxS : x ∈ Icc u v ∩ f ⁻¹' {c} :=
        ⟨⟨ha'_mem.1.trans hx.1.le, hx.2⟩, hfx⟩
      have hle_a' : x ≤ a' := ha'_max hxS
      linarith [hx.1]
    have hlt : f x < c := lt_of_le_of_ne hle hne
    have hxv_sub : Icc x v ⊆ Icc u v := Icc_subset_Icc (ha'_mem.1.trans hx.1.le) le_rfl
    have hc_mem : c ∈ Icc (f x) (f v) := ⟨hlt.le, hfv ▸ hcd.le⟩
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hx.2 (hf_uv.mono hxv_sub) hc_mem
    have hwS : w ∈ Icc u v ∩ f ⁻¹' {c} := ⟨hxv_sub hw, hfw⟩
    have : w ≤ a' := ha'_max hwS
    linarith [hx.1, hw.1]
  -- `T = {x ∈ [a', v] | f x = d}` is compact and nonempty, so it has a minimum `b'`.
  have ha'v_sub : Icc a' v ⊆ Icc u v := Icc_subset_Icc ha'_mem.1 le_rfl
  have hf_a'v : ContinuousOn f (Icc a' v) := hf_uv.mono ha'v_sub
  have hT_closed : IsClosed (Icc a' v ∩ f ⁻¹' {d}) :=
    hf_a'v.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hT_compact : IsCompact (Icc a' v ∩ f ⁻¹' {d}) :=
    isCompact_Icc.of_isClosed_subset hT_closed inter_subset_left
  have hT_ne : (Icc a' v ∩ f ⁻¹' {d}).Nonempty := ⟨v, ⟨ha'_mem.2, le_rfl⟩, hfv⟩
  obtain ⟨b', hb'T, hb'_min⟩ := hT_compact.exists_isMinOn hT_ne continuousOn_id
  have hb'_mem : b' ∈ Icc a' v := hb'T.1
  have hfb' : f b' = d := hb'T.2
  -- For every `x ∈ [a', b')`, we have `f x < d`.
  have hlt_d : ∀ x ∈ Ico a' b', f x < d := by
    intro x hx
    by_contra hge
    push Not at hge
    have hne : f x ≠ d := by
      intro hfx
      have hxT : x ∈ Icc a' v ∩ f ⁻¹' {d} :=
        ⟨⟨hx.1, hx.2.le.trans hb'_mem.2⟩, hfx⟩
      have hge_b' : b' ≤ x := hb'_min hxT
      linarith [hx.2]
    have hgt : d < f x := lt_of_le_of_ne hge hne.symm
    have ha'x_sub : Icc a' x ⊆ Icc a' v := Icc_subset_Icc le_rfl (hx.2.le.trans hb'_mem.2)
    have hd_mem : d ∈ Icc (f a') (f x) := ⟨hfa' ▸ hcd.le, hgt.le⟩
    obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hx.1 (hf_a'v.mono ha'x_sub) hd_mem
    have hwT : w ∈ Icc a' v ∩ f ⁻¹' {d} := ⟨ha'x_sub hw, hfw⟩
    have : b' ≤ w := hb'_min hwT
    linarith [hx.2, hw.2]
  refine ⟨a', b', hu.1.trans ha'_mem.1, hb'_mem.1, hb'_mem.2.trans hv.2, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hx.1 with rfl | hlt
      · exact hfa'.ge
      · exact (hgt_c x ⟨hlt, hx.2.trans hb'_mem.2⟩).le
    · rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact hfb'.le
      · exact (hlt_d x ⟨hx.1, hlt⟩).le
  · have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc (hu.1.trans ha'_mem.1) (hb'_mem.2.trans hv.2)
    rw [← hfa', ← hfb']
    exact intermediate_value_Icc hb'_mem.1 (hf.mono hsub)

/-- Exact pullback subinterval lemma: if `f` is continuous on `[a, b]` and `[c, d] ⊆ f '' [a, b]`,
then there exists a compact subinterval `[a', b'] ⊆ [a, b]` whose image under `f` is
precisely `[c, d]`. -/
theorem exists_subinterval_image_eq {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hcd : c ≤ d)
    (hcov : SurjOn f (Icc a b) (Icc c d)) :
    ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ f '' Icc a' b' = Icc c d := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · obtain ⟨u, hu, hfu⟩ := hcov (left_mem_Icc.mpr le_rfl)
    refine ⟨u, u, hu.1, le_rfl, hu.2, ?_⟩
    simp [hfu]
  · obtain ⟨u, hu, hfu⟩ := hcov (left_mem_Icc.mpr hcd)
    obtain ⟨v, hv, hfv⟩ := hcov (right_mem_Icc.mpr hcd)
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact exists_subinterval_image_eq_of_lt hf hu hv huv hlt hfu hfv
    · linarith
    · -- Apply the `u < v` lemma to `-f` on `[a, b]` with `v < u` and `-d < -c`.
      have hneg := exists_subinterval_image_eq_of_lt hf.neg hv hu hvu
        (neg_lt_neg hlt) (by dsimp; rw [hfv]) (by dsimp; rw [hfu])
      obtain ⟨a', b', ha, hab', hb, himg⟩ := hneg
      refine ⟨a', b', ha, hab', hb, ?_⟩
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem : -f x ∈ Icc (-d) (-c) := himg ▸ ⟨x, hx, rfl⟩
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      · intro hy
        have hmem : -y ∈ (-f) '' Icc a' b' := by
          rw [himg]
          exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
        obtain ⟨x, hx, hfx⟩ := hmem
        exact ⟨x, hx, neg_inj.mp hfx⟩

/-- Path pullback lemma: for a chain of compact intervals `I₀ → I₁ → ⋯ → I_n` covered under
a continuous map `f : ℝ → ℝ`, there is a compact subinterval `[a', b'] ⊆ I₀` such that
`f^[n] '' [a', b'] = I_n` and `f^[k] x ∈ I_k` for all `k ≤ n` and `x ∈ [a', b']`. -/
theorem exists_subinterval_iterate_image_eq {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ (n : ℕ) (a b : ℕ → ℝ),
      (∀ k ≤ n, a k ≤ b k) →
      (∀ k < n, SurjOn f (Icc (a k) (b k)) (Icc (a (k + 1)) (b (k + 1)))) →
      ∃ a' b', a 0 ≤ a' ∧ a' ≤ b' ∧ b' ≤ b 0 ∧
        f^[n] '' Icc a' b' = Icc (a n) (b n) ∧
        ∀ k ≤ n, ∀ x ∈ Icc a' b', f^[k] x ∈ Icc (a k) (b k)
  | 0, a, b, hab, _ => by
      refine ⟨a 0, b 0, le_rfl, hab 0 le_rfl, le_rfl, by simp, ?_⟩
      intro k hk x hx
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simpa using hx
  | n + 1, a, b, hab, hcov => by
      -- Apply the induction hypothesis to the shifted tail `I₁ → I₂ → ⋯ → I_{n+1}`.
      obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, himg₁, htrack₁⟩ :=
        exists_subinterval_iterate_image_eq hf n (fun k => a (k + 1)) (fun k => b (k + 1))
          (fun k hk => hab (k + 1) (Nat.succ_le_succ hk))
          (fun k hk => hcov (k + 1) (Nat.succ_lt_succ hk))
      -- Pull back `[a₁, b₁] ⊆ I₁ ⊆ f '' I₀` to a compact subinterval `[a₀, b₀] ⊆ I₀`.
      have hcov0 : SurjOn f (Icc (a 0) (b 0)) (Icc a₁ b₁) :=
        (hcov 0 (Nat.zero_lt_succ n)).mono Subset.rfl (Icc_subset_Icc ha₁ hb₁)
      obtain ⟨a₀, b₀, ha₀, hab₀, hb₀, himg₀⟩ :=
        exists_subinterval_image_eq hf.continuousOn hab₁ hcov0
      refine ⟨a₀, b₀, ha₀, hab₀, hb₀, ?_, ?_⟩
      · rw [iterate_succ, Set.image_comp, himg₀, himg₁]
      · intro k hk x hx
        cases k with
        | zero => exact Icc_subset_Icc ha₀ hb₀ hx
        | succ j =>
            rw [iterate_succ_apply]
            have hfx : f x ∈ Icc a₁ b₁ := himg₀ ▸ mem_image_of_mem f hx
            exact htrack₁ j (Nat.le_of_succ_le_succ hk) (f x) hfx

/-- Closed-walk periodic-point realization lemma (Straffin 1978, Burns–Hasselblatt 2011):
if `I₀, …, I_{n-1}` (`n ≥ 1`) are compact intervals forming a closed walk
`I₀ → I₁ → ⋯ → I_{n-1} → I₀` under a continuous map `f : ℝ → ℝ`, then there exists
`x ∈ I₀` with `Function.IsPeriodicPt f n x` and `f^[k] x ∈ I_k` for every `k < n`. -/
theorem exists_periodicPt_of_closed_walk {f : ℝ → ℝ} (hf : Continuous f)
    {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (hab : ∀ i : Fin n, a i ≤ b i)
    (hcov : ∀ i : Fin n,
      SurjOn f (Icc (a i) (b i)) (Icc (a ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩)
        (b ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩))) :
    ∃ x, IsPeriodicPt f n x ∧ ∀ k (hk : k < n), f^[k] x ∈ Icc (a ⟨k, hk⟩) (b ⟨k, hk⟩) := by
  let a' : ℕ → ℝ := fun k => a ⟨k % n, Nat.mod_lt _ hn⟩
  let b' : ℕ → ℝ := fun k => b ⟨k % n, Nat.mod_lt _ hn⟩
  have hab' : ∀ k ≤ n, a' k ≤ b' k := fun k _ => hab ⟨k % n, Nat.mod_lt _ hn⟩
  have hcov' : ∀ k < n, SurjOn f (Icc (a' k) (b' k)) (Icc (a' (k + 1)) (b' (k + 1))) := by
    intro k hk
    have hk_mod : k % n = k := Nat.mod_eq_of_lt hk
    have hstep := hcov ⟨k, hk⟩
    simpa [a', b', hk_mod] using hstep
  obtain ⟨u, v, hu, huv, hv, himg, htrack⟩ :=
    exists_subinterval_iterate_image_eq hf n a' b' hab' hcov'
  have h0n_a : a' n = a' 0 := by simp [a']
  have h0n_b : b' n = b' 0 := by simp [b']
  have hself : SurjOn (f^[n]) (Icc u v) (Icc u v) := by
    intro y hy
    rw [himg, h0n_a, h0n_b]
    exact Icc_subset_Icc hu hv hy
  obtain ⟨x, hx, hfix⟩ := exists_mem_Icc_isFixedPt_of_surjOn (hf.iterate n).continuousOn huv hself
  refine ⟨x, hfix, fun k hk => ?_⟩
  have hmem := htrack k hk.le x hx
  have hk_mod : k % n = k := Nat.mod_eq_of_lt hk
  simpa [a', b', hk_mod] using hmem

/-- Period-2 criterion: if `I₀` and `I₁` form a 2-cycle `I₀ → I₁ → I₀` under a continuous map `f`
and `I₀ ∩ I₁` contains no fixed point of `f`, then `f` has a point of minimal period `2`. -/
theorem exists_minimalPeriod_two_of_two_cycle {f : ℝ → ℝ} (hf : Continuous f)
    {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (hcov₀₁ : SurjOn f (Icc a₀ b₀) (Icc a₁ b₁))
    (hcov₁₀ : SurjOn f (Icc a₁ b₁) (Icc a₀ b₀))
    (hnofix : ∀ x ∈ Icc a₀ b₀ ∩ Icc a₁ b₁, f x ≠ x) :
    ∃ x, minimalPeriod f x = 2 := by
  let a : Fin 2 → ℝ := ![a₀, a₁]
  let b : Fin 2 → ℝ := ![b₀, b₁]
  have hab : ∀ i : Fin 2, a i ≤ b i := by intro i; fin_cases i <;> assumption
  have hcov : ∀ i : Fin 2,
      SurjOn f (Icc (a i) (b i)) (Icc (a ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩)
        (b ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩)) := by
    intro i
    fin_cases i
    · simpa [a, b] using hcov₀₁
    · simpa [a, b] using hcov₁₀
  obtain ⟨x, hper, htrack⟩ := exists_periodicPt_of_closed_walk hf (by omega : 0 < 2) a b hab hcov
  have hx0 : x ∈ Icc a₀ b₀ := by simpa [a, b] using htrack 0 (by omega)
  have hx1 : f x ∈ Icc a₁ b₁ := by simpa [a, b] using htrack 1 (by omega)
  have hnotfix : ¬ IsFixedPt f x := by
    intro hfx
    exact hnofix x ⟨hx0, hfx ▸ hx1⟩ hfx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨x, minimalPeriod_eq_prime hper hnotfix⟩

/-- Any circular word of length `n` consisting of `a` copies of `k₀` followed by `n - a`
entries all distinct from `k₀` (with `1 ≤ a < n`) is aperiodic: no proper divisor `d` of `n`
is a period of the word. -/
theorem aperiodic_repeat_tail {α : Type*} {n a : ℕ} (ha_pos : 0 < a) (han : a < n)
    (w : Fin n → α) (k₀ : α)
    (hhead : ∀ i : Fin n, i.1 < a → w i = k₀)
    (htail : ∀ i : Fin n, a ≤ i.1 → w i ≠ k₀)
    {d : ℕ} (hd_pos : 0 < d) (hd_lt : d < n) (hd_dvd : d ∣ n) :
    ∃ j : Fin n, w j ≠ w ⟨(j.1 + d) % n, Nat.mod_lt _ (by omega)⟩ := by
  by_contra hper
  push Not at hper
  -- By induction, `w` is invariant under adding any multiple of `d` modulo `n`.
  have hshift : ∀ t : ℕ, ∀ j : Fin n,
      w j = w ⟨(j.1 + t * d) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro t
    induction t with
    | zero =>
        intro j
        have : j.1 % n = j.1 := Nat.mod_eq_of_lt j.2
        simp [this]
    | succ t ih =>
        intro j
        rw [ih j, hper ⟨(j.1 + t * d) % n, Nat.mod_lt _ (by omega)⟩]
        congr 1
        ext
        simp only [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.mod_add_mod]
  obtain ⟨c, rfl⟩ := hd_dvd
  have hc2 : 2 ≤ c := by
    rcases c with _ | _ | c
    · simp at hd_lt
    · simp at hd_lt
    · omega
  -- `0 < a` gives `w 0 = k₀`, so `w ((c - 1) * d) = k₀`, forcing `(c - 1) * d < a`.
  have h0 : w ⟨0, by omega⟩ = k₀ := hhead ⟨0, by omega⟩ ha_pos
  have hlast_mul : (c - 1) * d < d * c := by
    have : c - 1 < c := by omega
    nlinarith
  have hcd_eq : w ⟨(c - 1) * d, hlast_mul⟩ = k₀ := by
    have hs := hshift (c - 1) ⟨0, by omega⟩
    have hmod : (0 + (c - 1) * d) % (d * c) = (c - 1) * d := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt hlast_mul
    rw [h0] at hs
    have : (⟨(0 + (c - 1) * d) % (d * c), Nat.mod_lt _ (by omega)⟩ : Fin (d * c)) =
        ⟨(c - 1) * d, hlast_mul⟩ := Fin.ext hmod
    rw [this] at hs
    exact hs.symm
  have hlt_a : (c - 1) * d < a := by
    by_contra hge
    push Not at hge
    exact htail ⟨(c - 1) * d, hlast_mul⟩ hge hcd_eq
  -- Meanwhile `d - 1 < d ≤ (c - 1) * d < a`, so `w (d - 1) = k₀`, hence `w (d * c - 1) = k₀`,
  -- contradicting `a ≤ d * c - 1`.
  have hd_le_mul : d ≤ (c - 1) * d := Nat.le_mul_of_pos_left d (by omega)
  have hd1_lt_a : d - 1 < a := by omega
  have hd1_eq : w ⟨d - 1, by omega⟩ = k₀ := hhead ⟨d - 1, by omega⟩ hd1_lt_a
  have htop_eq : w ⟨d * c - 1, by omega⟩ = k₀ := by
    have hs := hshift (c - 1) ⟨d - 1, by omega⟩
    have hsum : d - 1 + (c - 1) * d = d * c - 1 := by
      have : (c - 1) * d + d = d * c := by
        calc (c - 1) * d + d = (c - 1 + 1) * d := by ring
        _ = c * d := by rw [Nat.sub_add_cancel (by omega)]
        _ = d * c := mul_comm c d
      omega
    have hmod : (d - 1 + (c - 1) * d) % (d * c) = d * c - 1 := by
      rw [hsum]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hd1_eq] at hs
    have : (⟨(d - 1 + (c - 1) * d) % (d * c), Nat.mod_lt _ (by omega)⟩ : Fin (d * c)) =
        ⟨d * c - 1, by omega⟩ := Fin.ext hmod
    rw [this] at hs
    exact hs.symm
  exact htail ⟨d * c - 1, by omega⟩ (show a ≤ d * c - 1 by omega) htop_eq

end TruthMines.Core.Dynamics.Sharkovsky
