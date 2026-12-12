import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TruthMines.ThirteenBlockTripleCoverings.Defs

set_option autoImplicit false

/-!
# Linear-Algebraic Support Compression to at Most Thirteen Positive Types

The compression works throughout the range of total masses and capacities
used in the density bounds. The kernel step preserves every label load
before the final rescaling.
-/

namespace TruthMines.ThirteenBlockTripleCoverings

open Finset

/-- Positive weighting in the range needed for the degree and pair counts. -/
structure WeightingAt (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ)
    (M k : ℝ) : Prop where
  threeWise : IsThreeWiseIntersecting S
  pos : ∀ s ∈ S, 0 < w s
  sum_eq : ∑ s ∈ S, w s = M
  load_le : ∀ i : Fin 13, labelLoad S w i ≤ k
  lower : 12 ≤ k
  upper : k ≤ 27 / 2
  mass : 2 * k - 1 ≤ M

/-- The original normalization at density `52 / 27`. -/
abbrev NormalizedWeighting (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) :=
  WeightingAt S w 26 (27 / 2)

lemma subset_threeWise {S T : Finset (Finset (Fin 13))}
    (hsub : T ⊆ S) (hS : IsThreeWiseIntersecting S) :
    IsThreeWiseIntersecting T :=
  fun a ha b hb c hc => hS a (hsub ha) b (hsub hb) c (hsub hc)

variable {M k : ℝ}

/-- Scale to mass `M` with loads bounded by `k` and discard zero weights. -/
lemma rescale_weighting (hlo : 12 ≤ k) (hhi : k ≤ 27 / 2) (hm : 2 * k - 1 ≤ M)
    {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {K : ℝ}
    (h3 : IsThreeWiseIntersecting S) (hfeas : IsFeasibleWeighting S w K)
    (hK : 0 < K) (hsum : M * K ≤ k * ∑ s ∈ S, w s) :
    ∃ (S₀ : Finset (Finset (Fin 13))) (w₀ : Finset (Fin 13) → ℝ),
      S₀ ⊆ S ∧ WeightingAt S₀ w₀ M k := by
  let V : ℝ := ∑ s ∈ S, w s
  have hM : 0 < M := by linarith
  have hV_pos : 0 < V := pos_of_mul_pos_right ((mul_pos hM hK).trans_le hsum) (by linarith : 0 ≤ k)
  let c : ℝ := M / V
  have hc_pos : 0 < c := div_pos hM hV_pos
  let w₀ : Finset (Fin 13) → ℝ := fun s => c * w s
  let S₀ : Finset (Finset (Fin 13)) := S.filter fun s => 0 < w₀ s
  have hw₀_zero_outside : ∀ s ∈ S, s ∉ S₀ → w₀ s = 0 := by
    intro s hs hnot
    have hle : w₀ s ≤ 0 := by
      simp only [S₀, mem_filter, not_and, not_lt] at hnot
      exact hnot hs
    have hge : 0 ≤ w₀ s := mul_nonneg (le_of_lt hc_pos) (hfeas.1 s hs)
    linarith
  refine ⟨S₀, w₀, filter_subset _ _, ?_⟩
  refine ⟨subset_threeWise (filter_subset _ _) h3, ?_, ?_, ?_, hlo, hhi, hm⟩
  · intro s hs
    exact (mem_filter.mp hs).2
  · have hEq : ∑ s ∈ S₀, w₀ s = ∑ s ∈ S, w₀ s := by
      apply sum_subset (filter_subset _ _)
      intro s hs hnot
      exact hw₀_zero_outside s hs hnot
    rw [hEq]
    dsimp [w₀]
    rw [← mul_sum]
    dsimp [c, V]
    exact div_mul_cancel₀ M (ne_of_gt hV_pos)
  · intro i
    have hEq : labelLoad S₀ w₀ i = labelLoad S w₀ i := by
      dsimp [labelLoad]
      apply sum_subset
      · intro s hs
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hs).1).1, (mem_filter.mp hs).2⟩
      · intro s hs hnot
        have hsS : s ∈ S := (mem_filter.mp hs).1
        have hiS : i ∈ s := (mem_filter.mp hs).2
        have hnot₀ : s ∉ S₀ := fun h0 => hnot (mem_filter.mpr ⟨h0, hiS⟩)
        exact hw₀_zero_outside s hsS hnot₀
    rw [hEq]
    have hload : labelLoad S w₀ i = c * labelLoad S w i := by
      dsimp [labelLoad, w₀]
      rw [← mul_sum]
    rw [hload]
    have h1 : c * labelLoad S w i ≤ c * K :=
      mul_le_mul_of_nonneg_left (hfeas.2 i) (le_of_lt hc_pos)
    have h2 : c * K ≤ k := by
      dsimp [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ hV_pos]
      exact hsum
    exact h1.trans h2

/-- When `14 ≤ S.card`, the 13-label incidence linear map `(S → ℝ) →ₗ[ℝ] (Fin 13 → ℝ)` has a
nontrivial kernel vector, yielding a strictly smaller positive support family. -/
lemma shrink_normalized_step {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ}
    (hnorm : WeightingAt S w M k) (hcard : 14 ≤ S.card) :
    ∃ (S₁ : Finset (Finset (Fin 13))) (w₁ : Finset (Fin 13) → ℝ),
      S₁.card < S.card ∧ WeightingAt S₁ w₁ M k := by
  have hM : 0 < M := by linarith [hnorm.mass, hnorm.lower]
  let L : (S → ℝ) →ₗ[ℝ] (Fin 13 → ℝ) :=
    { toFun := fun d i => ∑ s : S, if i ∈ s.1 then d s else 0
      map_add' := fun d₁ d₂ => by
        ext i
        simp only [Pi.add_apply]
        rw [← sum_add_distrib]
        congr 1; ext s; split_ifs <;> ring
      map_smul' := fun r d => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        congr 1; ext s; split_ifs <;> ring }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi ℝ, Module.finrank_pi ℝ, Fintype.card_coe, Fintype.card_fin] at hfr
    omega
  have hex_ker : ∃ d₀ : S → ℝ, d₀ ≠ 0 ∧ L d₀ = 0 := by
    by_contra hall
    apply hnot_inj
    intro x y hLxy
    by_contra hxy
    apply hall
    refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
    rw [map_sub, hLxy, sub_self]
  rcases hex_ker with ⟨d₀, hd₀_ne, hd₀_ker⟩
  have hex_d : ∃ d : S → ℝ, d ≠ 0 ∧ L d = 0 ∧ 0 ≤ ∑ s : S, d s := by
    by_cases h : 0 ≤ ∑ s : S, d₀ s
    · exact ⟨d₀, hd₀_ne, hd₀_ker, h⟩
    · refine ⟨-d₀, neg_ne_zero.mpr hd₀_ne, ?_, ?_⟩
      · rw [map_neg, hd₀_ker, neg_zero]
      · simp only [Pi.neg_apply, sum_neg_distrib]
        linarith
  rcases hex_d with ⟨d, hd_ne, hd_ker, hd_sum_nonneg⟩
  let δ : Finset (Fin 13) → ℝ := fun s => if hs : s ∈ S then d ⟨s, hs⟩ else 0
  have hδ_sum : ∑ s ∈ S, δ s = ∑ s : S, d s := by
    rw [← sum_coe_sort S]
    congr 1; ext s
    simp [δ, s.2]
  have hδ_load : ∀ i : Fin 13, labelLoad S δ i = 0 := by
    intro i
    have hLi : L d i = 0 := by rw [hd_ker]; rfl
    rw [← hLi]
    dsimp [labelLoad, L]
    rw [sum_filter, ← sum_coe_sort S]
    congr 1; ext s
    simp [δ, s.2]
  let N : Finset (Finset (Fin 13)) := S.filter fun s => δ s < 0
  have hN_nonempty : N.Nonempty := by
    by_contra hN_emp
    rw [not_nonempty_iff_eq_empty] at hN_emp
    have hδ_nonneg : ∀ s ∈ S, 0 ≤ δ s := by
      intro s hs
      by_contra hlt
      have hmem : s ∈ N := mem_filter.mpr ⟨hs, lt_of_not_ge hlt⟩
      rw [hN_emp] at hmem
      exact notMem_empty s hmem
    have hex_nz : ∃ s : S, d s ≠ 0 := by
      by_contra hall
      apply hd_ne
      ext s
      by_contra hne
      exact hall ⟨s, hne⟩
    rcases hex_nz with ⟨⟨s₀, hs₀⟩, hds₀⟩
    have hδs₀_ne : δ s₀ ≠ 0 := by simpa [δ, hs₀] using hds₀
    have hδs₀_pos : 0 < δ s₀ := lt_of_le_of_ne (hδ_nonneg s₀ hs₀) (Ne.symm hδs₀_ne)
    rcases mem_nonempty_of_threeWise hnorm.threeWise hs₀ with ⟨i₀, hi₀⟩
    have hle : δ s₀ ≤ labelLoad S δ i₀ := by
      dsimp [labelLoad]
      apply single_le_sum (fun s hs => hδ_nonneg s (mem_filter.mp hs).1)
      exact mem_filter.mpr ⟨hs₀, hi₀⟩
    rw [hδ_load i₀] at hle
    linarith
  rcases exists_min_image N (fun s => w s / (-δ s)) hN_nonempty with ⟨s_min, hs_minN, hmin⟩
  have hs_minS : s_min ∈ S := (mem_filter.mp hs_minN).1
  have hδ_min_neg : δ s_min < 0 := (mem_filter.mp hs_minN).2
  let t : ℝ := w s_min / (-δ s_min)
  have ht_pos : 0 < t := div_pos (hnorm.pos s_min hs_minS) (neg_pos.mpr hδ_min_neg)
  let w' : Finset (Fin 13) → ℝ := fun s => w s + t * δ s
  have hw'_nonneg : ∀ s ∈ S, 0 ≤ w' s := by
    intro s hs
    dsimp [w']
    by_cases hneg : δ s < 0
    · have hsN : s ∈ N := mem_filter.mpr ⟨hs, hneg⟩
      have hle := hmin s hsN
      have hpos : 0 < -δ s := neg_pos.mpr hneg
      have hmul : t * (-δ s) ≤ w s := (le_div_iff₀ hpos).mp hle
      linarith
    · have hge : 0 ≤ δ s := le_of_not_gt hneg
      have h1 : 0 ≤ w s := le_of_lt (hnorm.pos s hs)
      have h2 : 0 ≤ t * δ s := mul_nonneg (le_of_lt ht_pos) hge
      linarith
  have hw'_min_zero : w' s_min = 0 := by
    dsimp [w', t]
    have hne : -δ s_min ≠ 0 := ne_of_gt (neg_pos.mpr hδ_min_neg)
    have hcancel : w s_min / (-δ s_min) * (-δ s_min) = w s_min := div_mul_cancel₀ (w s_min) hne
    linarith
  have hw'_sum : M ≤ ∑ s ∈ S, w' s := by
    have hsplit : ∑ s ∈ S, w' s = (∑ s ∈ S, w s) + t * (∑ s ∈ S, δ s) := by
      dsimp [w']
      rw [sum_add_distrib, ← mul_sum]
    rw [hsplit, hnorm.sum_eq, hδ_sum]
    have hprod : 0 ≤ t * (∑ s : S, d s) := mul_nonneg (le_of_lt ht_pos) hd_sum_nonneg
    linarith
  have hw'_load : ∀ i : Fin 13, labelLoad S w' i ≤ k := by
    intro i
    have hsplit : labelLoad S w' i = labelLoad S w i + t * labelLoad S δ i := by
      dsimp [labelLoad, w']
      rw [sum_add_distrib, ← mul_sum]
    rw [hsplit, hδ_load i, mul_zero, add_zero]
    exact hnorm.load_le i
  let V₁ : ℝ := ∑ s ∈ S, w' s
  have hV₁_pos : 0 < V₁ := by linarith
  let c₁ : ℝ := M / V₁
  have hc₁_pos : 0 < c₁ := div_pos hM hV₁_pos
  let w₂ : Finset (Fin 13) → ℝ := fun s => c₁ * w' s
  let S₂ : Finset (Finset (Fin 13)) := S.filter fun s => 0 < w₂ s
  have hs_min_notMem : s_min ∉ S₂ := by
    simp [S₂, w₂, hw'_min_zero]
  have hssub : S₂ ⊂ S :=
    ssubset_iff_of_subset (filter_subset _ _) |>.mpr ⟨s_min, hs_minS, hs_min_notMem⟩
  have hw₂_zero_outside : ∀ s ∈ S, s ∉ S₂ → w₂ s = 0 := by
    intro s hs hnot
    have hle : w₂ s ≤ 0 := by
      simp only [S₂, mem_filter, not_and, not_lt] at hnot
      exact hnot hs
    have hge : 0 ≤ w₂ s := mul_nonneg (le_of_lt hc₁_pos) (hw'_nonneg s hs)
    linarith
  refine ⟨S₂, w₂, card_lt_card hssub, subset_threeWise (filter_subset _ _) hnorm.threeWise, ?_, ?_, ?_,
    hnorm.lower, hnorm.upper, hnorm.mass⟩
  · intro s hs
    exact (mem_filter.mp hs).2
  · have hEq : ∑ s ∈ S₂, w₂ s = ∑ s ∈ S, w₂ s :=
      sum_subset (filter_subset _ _) hw₂_zero_outside
    rw [hEq]
    dsimp [w₂]
    rw [← mul_sum]
    exact div_mul_cancel₀ M (ne_of_gt hV₁_pos)
  · intro i
    have hEq : labelLoad S₂ w₂ i = labelLoad S w₂ i := by
      dsimp [labelLoad]
      apply sum_subset
      · intro s hs
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hs).1).1, (mem_filter.mp hs).2⟩
      · intro s hs hnot
        have hsS : s ∈ S := (mem_filter.mp hs).1
        have hiS : i ∈ s := (mem_filter.mp hs).2
        exact hw₂_zero_outside s hsS (fun h0 => hnot (mem_filter.mpr ⟨h0, hiS⟩))
    rw [hEq]
    have hload : labelLoad S w₂ i = c₁ * labelLoad S w' i := by
      dsimp [labelLoad, w₂]
      rw [← mul_sum]
    rw [hload]
    have h1 : c₁ * labelLoad S w' i ≤ c₁ * k :=
      mul_le_mul_of_nonneg_left (hw'_load i) (le_of_lt hc₁_pos)
    have h2 : c₁ * k ≤ k := by
      have hc₁_le : c₁ ≤ 1 := by
        dsimp [c₁]
        rw [div_le_one hV₁_pos]
        exact hw'_sum
      exact mul_le_of_le_one_left (by linarith [hnorm.lower]) hc₁_le
    exact h1.trans h2

/-- Strong induction on `S.card` compresses any normalized weighting to at most `13` positive
supports. -/
lemma compress_normalized_le_thirteen :
    ∀ (n : ℕ) {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ},
      S.card ≤ n → WeightingAt S w M k →
      ∃ (S_opt : Finset (Finset (Fin 13))) (w_opt : Finset (Fin 13) → ℝ),
        S_opt.card ≤ 13 ∧ WeightingAt S_opt w_opt M k
  | 0, S, w, hle, hnorm => ⟨S, w, by omega, hnorm⟩
  | n + 1, S, w, hle, hnorm => by
      by_cases h13 : S.card ≤ 13
      · exact ⟨S, w, h13, hnorm⟩
      · have h14 : 14 ≤ S.card := by omega
        rcases shrink_normalized_step hnorm h14 with ⟨S₁, w₁, hlt, hnorm₁⟩
        exact compress_normalized_le_thirteen n (by omega) hnorm₁

/-- Original rescaling at mass `26` and capacity `27 / 2`. -/
lemma rescale_to_normalized {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {K : ℝ}
    (h3 : IsThreeWiseIntersecting S) (hfeas : IsFeasibleWeighting S w K)
    (hK : 0 < K) (hsum : (52 : ℝ) / 27 * K ≤ ∑ s ∈ S, w s) :
    ∃ (S₀ : Finset (Finset (Fin 13))) (w₀ : Finset (Fin 13) → ℝ),
      S₀ ⊆ S ∧ NormalizedWeighting S₀ w₀ :=
  rescale_weighting (by norm_num) (by norm_num) (by norm_num) h3 hfeas hK (by linarith)

/-- **Support Compression Theorem**: Every feasible weighting on a three-wise intersecting support
family over `Fin 13` with total weight at least `(52 / 27) * K` (`0 < K`) yields a normalized
strictly positive weighting of total `26` and label capacity `27 / 2` on at most `13` supports. -/
theorem compress_to_thirteen_positive_supports
    {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {K : ℝ}
    (h3 : IsThreeWiseIntersecting S) (hfeas : IsFeasibleWeighting S w K)
    (hK : 0 < K) (hsum : (52 : ℝ) / 27 * K ≤ ∑ s ∈ S, w s) :
    ∃ (S_opt : Finset (Finset (Fin 13))) (w_opt : Finset (Fin 13) → ℝ),
      S_opt.card ≤ 13 ∧ NormalizedWeighting S_opt w_opt := by
  rcases rescale_to_normalized h3 hfeas hK hsum with ⟨S₀, w₀, -, hnorm₀⟩
  exact compress_normalized_le_thirteen S₀.card le_rfl hnorm₀

end TruthMines.ThirteenBlockTripleCoverings
