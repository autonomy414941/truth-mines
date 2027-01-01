/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverVacuum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! # Lemma 3: exact spectral clustering of N large modes

The normalized eigenvalues are summable nonnegative weights in [0,1].
No finite-rank approximation is made: the set of large modes is finite
because of summability, and the complementary trace is a true series.
The two moment bounds and the top normalization are explicit inputs.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

open scoped BigOperators Topology Classical
open Filter

/-- Lower root of τ(1−τ)=μ. -/
def clusterRadius (μ : ℝ) : ℝ :=
  (1-Real.sqrt (1-4*μ))/2

theorem clusterRadius_bounds {μ : ℝ} (hμ : 0 ≤ μ) (hμ' : μ < 1/4) :
    0 ≤ clusterRadius μ ∧ clusterRadius μ < 1/2 ∧
      clusterRadius μ*(1-clusterRadius μ)=μ := by
  have hs : 0 < 1-4*μ := by linarith
  have hr := Real.sq_sqrt hs.le
  have hr0 := Real.sqrt_pos.2 hs
  have h1 : Real.sqrt (1-4*μ) ≤ 1 := Real.sqrt_le_left (by norm_num) |>.mpr (by nlinarith)
  unfold clusterRadius
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith

theorem clusterRadius_dichotomy {μ x : ℝ} (hμ : 0 ≤ μ) (hμ' : μ < 1/4)
    (hx : x*(1-x) ≤ μ) :
    x ≤ clusterRadius μ ∨ 1-clusterRadius μ ≤ x := by
  obtain ⟨_,_,hroot⟩ := clusterRadius_bounds hμ hμ'
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn.1) (sub_pos.mpr hn.2)
  nlinarith

variable {I : Type*}

/-- True near-unit spectral cluster and its complementary summable trace. -/
structure LargeModeCluster (t : I → ℝ) (N : ℕ) (μ : ℝ) where
  large : Finset I
  mem_large : ∀ i, i ∈ large ↔ 1-clusterRadius μ ≤ t i
  card_large : large.card = N
  small_le : ∀ i, i ∉ large → t i ≤ clusterRadius μ
  tail_le : (∑' i : {i // i ∉ large}, t i) ≤ clusterRadius μ/2
  deficit_le : (N:ℝ)-(∑' i, t i) ≤ clusterRadius μ/2

theorem power_summable {t : I → ℝ} (ht : Summable t)
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1) {k : ℕ} (hk : 0 < k) :
    Summable (fun i => t i^k) := by
  apply Summable.of_nonneg_of_le (fun i => pow_nonneg (h0 i) _)
    (fun i => ?_) ht
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ]
  exact mul_le_of_le_one_left (h0 i) (pow_le_one₀ (h0 i) (h1 i))

/-- Exact near-N trace pigeonhole, including an infinite tail. -/
theorem largeModeCluster (t : I → ℝ) (N : ℕ) {μ : ℝ}
    (ht : Summable t) (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i ≤ 1)
    (hμ : 0 ≤ μ) (hμ' : μ < 1/4)
    (hmass : (∑' i, t i) ≤ N) (hp : (N:ℝ)-μ ≤ ∑' i, t i^2) :
    Nonempty (LargeModeCluster t N μ) := by
  let τ := clusterRadius μ
  obtain ⟨hτ0,hτ1,hτ⟩ := clusterRadius_bounds hμ hμ'
  change 0 ≤ τ at hτ0
  change τ < 1/2 at hτ1
  change τ*(1-τ)=μ at hτ
  have hτp : 0 < 1-τ := by linarith
  have hfin : {i | 1-τ ≤ t i}.Finite := by
    have h := ht.tendsto_cofinite_zero.eventually_lt_const hτp
    change {i | t i < 1-τ} ∈ cofinite at h
    rw [Filter.mem_cofinite] at h
    simpa only [Set.compl_ofPred,not_lt] using h
  let S := hfin.toFinset
  have hS (i : I) : i ∈ S ↔ 1-τ ≤ t i := hfin.mem_toFinset
  let R : ℝ := ∑' i : {i // i ∉ S}, t i
  let D : ℝ := (N:ℝ)-(∑' i, t i)
  let U : ℝ := ∑ i ∈ S, (1-t i)
  have hD0 : 0 ≤ D := sub_nonneg.mpr hmass
  have h2 := power_summable ht h0 h1 (k:=2) (by decide)
  have hgap : Summable (fun i => t i*(1-t i)) := by
    convert ht.sub h2 using 1; funext i; ring
  have hgap0 (i : I) : 0 ≤ t i*(1-t i) := mul_nonneg (h0 i) (sub_nonneg.mpr (h1 i))
  have hG : (∑' i, t i*(1-t i)) ≤ μ-D := by
    have he : (∑' i, t i*(1-t i)) = (∑' i, t i) - ∑' i, t i^2 := by
      rw [← ht.tsum_sub h2]
      exact tsum_congr (fun i => by ring)
    rw [he]
    dsimp [D]
    linarith
  have hdich (i : I) : t i ≤ τ ∨ 1-τ ≤ t i := by
    apply clusterRadius_dichotomy hμ hμ'
    exact (le_hasSum hgap.hasSum i (fun j _ => hgap0 j)).trans (hG.trans (by linarith))
  have hsmall (i : I) (hi : i ∉ S) : t i ≤ τ :=
    (hdich i).resolve_right (fun h => hi ((hS i).mpr h))
  have hR0 : 0 ≤ R := tsum_nonneg (fun i => h0 i)
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h1 i)
  have hsplit : (∑ i ∈ S, t i)+R = ∑' i, t i :=
    ht.sum_add_tsum_subtype_compl S
  have hU : U = (S.card : ℝ)-(N:ℝ)+D+R := by
    unfold U D
    rw [Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul,mul_one]
    linarith
  have hlargegap : (1-τ)*U ≤ ∑ i ∈ S, t i*(1-t i) := by
    unfold U
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right ((hS i).mp hi) (sub_nonneg.mpr (h1 i))
  let : (SummationFilter.unconditional {i : I // i ∉ S}).NeBot := inferInstance
  have hsmallgap : (1-τ)*R ≤ ∑' i : {i // i ∉ S}, t i*(1-t i) := by
    exact hasSum_le (L:=SummationFilter.unconditional {i : I // i ∉ S}) (fun i : {i // i ∉ S} =>
      (mul_le_mul_of_nonneg_right (show 1-τ ≤ 1-t i from by linarith [hsmall i i.2]) (h0 i)).trans_eq
        (mul_comm _ _)) ((ht.subtype {i | i ∉ S}).hasSum.mul_left _)
        (hgap.subtype {i | i ∉ S}).hasSum
  have hgSplit := hgap.sum_add_tsum_subtype_compl S
  have hUG : (1-τ)*(U+R) ≤ μ-D := by
    linarith [hgSplit,hG,hlargegap,hsmallgap]
  have hR : R ≤ τ := by
    apply (mul_le_mul_iff_right₀ hτp).mp
    nlinarith [mul_nonneg hτp.le hU0,hUG,hD0,hτ]
  have hnUpper : S.card ≤ N := by
    by_contra! h
    have hn : (N:ℝ)+1 ≤ S.card := by exact_mod_cast h
    have hm : (1-τ) ≤ (1-τ)*(U+R) := by
      conv_lhs => rw [← mul_one (1-τ)]
      apply mul_le_mul_of_nonneg_left _ hτp.le
      linarith [hU,hD0,hR0]
    nlinarith [hUG,hτ,hτ1]
  have hsmall2 : (∑' i : {i // i ∉ S}, t i^2) ≤ τ*R := by
    exact hasSum_le (L:=SummationFilter.unconditional {i : I // i ∉ S}) (fun i : {i // i ∉ S} => show t i^2 ≤ τ*t i by rw [sq]; exact mul_le_mul_of_nonneg_right (hsmall i i.2) (h0 i))
      (h2.subtype {i | i ∉ S}).hasSum ((ht.subtype {i | i ∉ S}).hasSum.mul_left _)
  have hlarge2 : (∑ i ∈ S, t i^2) ≤ S.card := by
    calc
      _ ≤ ∑ _ ∈ S, (1:ℝ) := Finset.sum_le_sum fun i _ => pow_le_one₀ (h0 i) (h1 i)
      _ = _ := by simp
  have hsplit2 := h2.sum_add_tsum_subtype_compl S
  have hnLower : N ≤ S.card := by
    by_contra! h
    have hn : (S.card:ℝ)+1 ≤ N := by exact_mod_cast h
    have hR2 : τ*R ≤ τ^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hR hτ0
    nlinarith [hp,hsplit2,hsmall2,hlarge2,hR2,hτ1,hτ0]
  have hn : S.card = N := le_antisymm hnUpper hnLower
  have hh : (2-τ)*D+2*(1-τ)*R ≤ μ := by
    rw [hU,hn] at hUG
    nlinarith
  have hR' : R ≤ τ/2 := by
    apply (mul_le_mul_iff_right₀ hτp).mp
    nlinarith [hh,mul_nonneg (show 0 ≤ 2-τ by linarith) hD0,hτ]
  have hD : D ≤ τ/2 := by
    by_contra! h
    have hprod := mul_pos (show 0 < 2-τ by linarith) (sub_pos.mpr h)
    nlinarith [hh,hτ,mul_nonneg hτp.le hR0,sq_nonneg τ]
  exact ⟨⟨S,hS,hn,hsmall,hR',hD⟩⟩

end TruthMines.Results.YangMills4DMassGap.DressedFlux
