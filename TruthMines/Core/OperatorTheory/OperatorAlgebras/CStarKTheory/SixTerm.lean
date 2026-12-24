module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.Bott

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact

/-!
# The six-term exact sequence in C*-algebra K-theory

For any short exact sequence `0 → I →[φ] A →[ψ] B → 0` of complex (possibly non-unital)
C*-algebras:

* `Suspension.map_surjective` and `Suspension.exact_map` show that the suspension functor
  `S(·) = C₀((0, 1), ·)` is exact (using the Banach open mapping theorem and a piecewise-linear
  hat-function partition of unity on `[0, 1]`).
* `K0.expMap` defines the exponential connecting map `δ₀ : K₀(B) →+ K₁(I)` as the composite
  `K₀(B) →[β_B] K₁(SB) →[δ₁] K₀(SI) →[θ_I⁻¹] K₁(I)`.
* `K0.expMap_naturality` establishes naturality of `δ₀`.
* `sixTermExact` proves exactness at all six terms of the periodic six-term exact sequence
  (Rørdam–Larsen–Laustsen Theorem 12.1.2):
  `K₀(I) → K₀(A) → K₀(B) →[δ₀] K₁(I) → K₁(A) → K₁(B) →[δ₁] K₀(I)`.

## References

* M. Rørdam, F. Larsen, N. J. Laustsen, *An Introduction to K-Theory for C*-Algebras*,
  Cambridge University Press, 2000, Ch. 12 (Section 12.1, incl. Theorem 12.1.2).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  Ch. IV (§9, Theorem 9.3.1).
* N. E. Wegge-Olsen, *K-Theory and C*-Algebras*, Oxford University Press, 1993, Ch. 9.
-/

@[expose] public section

open scoped CStarAlgebra
open Filter Topology ZeroAtInfty

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

namespace Suspension

section Exactness

variable {I A B : Type*}
  [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Extend `g : Suspension B` by `0` at the endpoints `0` and `1` to `C([0, 1], B)`. -/
private noncomputable def extendToIcc (g : Suspension B) : C(Set.Icc (0 : ℝ) 1, B) where
  toFun t := if h : 0 < t.1 ∧ t.1 < 1 then g ⟨t.1, h⟩ else 0
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases h : 0 < t.1 ∧ t.1 < 1
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hca : ContinuousAt (fun s : Set.Ioo (0 : ℝ) 1 => g s) ⟨t.1, h⟩ :=
        g.continuous.continuousAt
      rw [ContinuousAt, Metric.tendsto_nhds] at hca
      obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hca ε hε)
      refine Metric.nhds_basis_ball.eventually_iff.mpr
        ⟨min δ (min t.1 (1 - t.1)), lt_min hδ (lt_min h.1 (sub_pos.mpr h.2)), fun s hs => ?_⟩
      have hdist : |s.1 - t.1| < min δ (min t.1 (1 - t.1)) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hs
      have hsIoo : 0 < s.1 ∧ s.1 < 1 := by
        have h1 : |s.1 - t.1| < t.1 := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : |s.1 - t.1| < 1 - t.1 := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
        rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
      have hsδ : dist (⟨s.1, hsIoo⟩ : Set.Ioo (0 : ℝ) 1) ⟨t.1, h⟩ < δ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using lt_of_lt_of_le hdist (min_le_left _ _)
      simpa [h, hsIoo] using hball hsδ
    · have h0 : (if h' : 0 < t.1 ∧ t.1 < 1 then g ⟨t.1, h'⟩ else 0) = 0 := dite_eq_right h
      rw [ContinuousAt, h0, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hbd⟩ := tendsto_endpoints g ε hε
      refine Metric.nhds_basis_ball.eventually_iff.mpr ⟨δ, hδ, fun s hs => ?_⟩
      have hdist : |s.1 - t.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hs
      by_cases hsIoo : 0 < s.1 ∧ s.1 < 1
      · have hend : s.1 < δ ∨ 1 - δ < s.1 := by
          have htbd : t.1 = 0 ∨ t.1 = 1 := by
            rcases t.2 with ⟨ht0, ht1⟩
            by_cases hgt : 0 < t.1
            · exact Or.inr (le_antisymm ht1 (not_lt.mp fun hlt => h ⟨hgt, hlt⟩))
            · exact Or.inl (le_antisymm (not_lt.mp hgt) ht0)
          rw [abs_lt] at hdist
          rcases htbd with ht0 | ht1
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        simpa [hsIoo, dist_zero_right] using hbd ⟨s.1, hsIoo⟩ hend
      · rw [dite_eq_right hsIoo, dist_zero_right, norm_zero]
        exact hε

/-- Piecewise-linear hat basis function centered at `k / N`. -/
private noncomputable def hatFun (N k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - (N : ℝ) * |t - (k : ℝ) / (N : ℝ)|)

private lemma hatFun_nonneg (N k : ℕ) (t : ℝ) : 0 ≤ hatFun N k t :=
  le_max_left _ _

private lemma hatFun_eq_zero_of_ge {N k : ℕ} (hN : 0 < N) {t : ℝ}
    (h : 1 / (N : ℝ) ≤ |t - (k : ℝ) / (N : ℝ)|) : hatFun N k t = 0 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine max_eq_left ?_
  have : 1 ≤ (N : ℝ) * |t - (k : ℝ) / (N : ℝ)| := by
    calc (1 : ℝ) = (N : ℝ) * (1 / (N : ℝ)) := by field_simp
      _ ≤ (N : ℝ) * |t - (k : ℝ) / (N : ℝ)| := mul_le_mul_of_nonneg_left h hNp.le
  linarith

private lemma hatFun_sum_two {N j : ℕ} (hN : 0 < N) {t : ℝ}
    (hlo : (j : ℝ) / (N : ℝ) ≤ t) (hhi : t ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ)) :
    hatFun N j t + hatFun N (j + 1) t = 1 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 0 ≤ t - (j : ℝ) / (N : ℝ) := sub_nonneg.mpr hlo
  have h2 : t - ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 0 := sub_nonpos.mpr hhi
  have hle1 : (N : ℝ) * (t - (j : ℝ) / (N : ℝ)) ≤ 1 := by
    have : t - (j : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
      have : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; field_simp; ring
      linarith
    calc (N : ℝ) * (t - (j : ℝ) / (N : ℝ)) ≤ (N : ℝ) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left this hNp.le
      _ = 1 := by field_simp
  have hle2 : (N : ℝ) * (((j + 1 : ℕ) : ℝ) / (N : ℝ) - t) ≤ 1 := by
    have : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - t ≤ 1 / (N : ℝ) := by
      have : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; field_simp; ring
      linarith
    calc (N : ℝ) * (((j + 1 : ℕ) : ℝ) / (N : ℝ) - t) ≤ (N : ℝ) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left this hNp.le
      _ = 1 := by field_simp
  have hf1 : hatFun N j t = 1 - (N : ℝ) * (t - (j : ℝ) / (N : ℝ)) := by
    unfold hatFun; rw [abs_of_nonneg h1]; exact max_eq_right (by linarith)
  have hf2 : hatFun N (j + 1) t = 1 - (N : ℝ) * (((j + 1 : ℕ) : ℝ) / (N : ℝ) - t) := by
    unfold hatFun; rw [abs_of_nonpos h2, neg_sub]; exact max_eq_right (by linarith)
  rw [hf1, hf2]
  push_cast; field_simp; ring

/-- Approximate lifting step for `Suspension.map ψ` using a hat-function partition on `[0, 1]`. -/
private lemma exists_approx_lift {ψ : A →⋆ₙₐ[ℂ] B} {C : ℝ} (hCpos : 0 < C)
    (hlift : ∀ b : B, ∃ a : A, ψ a = b ∧ ‖a‖ ≤ C * ‖b‖)
    (g : Suspension B) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Suspension A, ‖h‖ ≤ C * ‖g‖ ∧ ‖map ψ h - g‖ ≤ ε := by
  let fExt := extendToIcc g
  have huc : UniformContinuous fExt := CompactSpace.uniformContinuous_of_continuous fExt.continuous
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max 2 N0
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNpos : 0 < N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hinv_lt : 1 / (N : ℝ) < δ := by
    have hgt : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 2 N0)
    rw [div_lt_iff₀ hNp]
    have : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδpos).mp hgt
    linarith
  let gridPt : Fin (N + 1) → Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨(k.val : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) hNp.le,
      (div_le_one hNp).mpr (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt)⟩
  have hpt_lift : ∀ k : Fin (N + 1),
      ∃ x : A, ψ x = fExt (gridPt k) ∧ ‖x‖ ≤ C * ‖g‖ := fun k => by
    by_cases hk : 0 < (gridPt k).1 ∧ (gridPt k).1 < 1
    · obtain ⟨x, hx1, hx2⟩ := hlift (fExt (gridPt k))
      have hf_eq : fExt (gridPt k) = g ⟨(gridPt k).1, hk⟩ := dite_eq_left hk
      have hgn : ‖fExt (gridPt k)‖ ≤ ‖g‖ := by
        rw [hf_eq, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm g.toBCF ⟨(gridPt k).1, hk⟩
      exact ⟨x, hx1, hx2.trans (mul_le_mul_of_nonneg_left hgn hCpos.le)⟩
    · exact ⟨0, by
        change ψ 0 = if h' : 0 < (gridPt k).1 ∧ (gridPt k).1 < 1 then g ⟨(gridPt k).1, h'⟩ else 0
        rw [dite_eq_right hk, _root_.map_zero],
        by rw [norm_zero]; exact mul_nonneg hCpos.le (norm_nonneg g)⟩
  choose x hxψ hxnorm using hpt_lift
  -- Explicitly set endpoints to 0 while keeping the lift property
  let y : Fin (N + 1) → A := fun k =>
    if k.val = 0 ∨ k.val = N then 0 else x k
  have hyψ : ∀ k : Fin (N + 1), ψ (y k) = fExt (gridPt k) := fun k => by
    dsimp only [y]
    split_ifs with hk
    · rcases hk with hk0 | hkN
      · have h0 : ¬(0 < (gridPt k).1 ∧ (gridPt k).1 < 1) := by
          simp [gridPt, hk0]
        change ψ 0 = if h' : 0 < (gridPt k).1 ∧ (gridPt k).1 < 1 then g ⟨(gridPt k).1, h'⟩ else 0
        rw [dite_eq_right h0, _root_.map_zero]
      · have h1 : ¬(0 < (gridPt k).1 ∧ (gridPt k).1 < 1) := by
          simp [gridPt, hkN, hNp.ne']
        change ψ 0 = if h' : 0 < (gridPt k).1 ∧ (gridPt k).1 < 1 then g ⟨(gridPt k).1, h'⟩ else 0
        rw [dite_eq_right h1, _root_.map_zero]
    · exact hxψ k
  have hynorm : ∀ k : Fin (N + 1), ‖y k‖ ≤ C * ‖g‖ := fun k => by
    dsimp only [y]
    split_ifs
    · rw [norm_zero]; exact mul_nonneg hCpos.le (norm_nonneg g)
    · exact hxnorm k
  -- For any t ∈ (0, 1), locate j with j/N ≤ t ≤ (j+1)/N and j < N
  have hsum_reduce : ∀ t : Set.Ioo (0 : ℝ) 1, ∃ j : ℕ, ∃ hj : j < N,
      (j : ℝ) / (N : ℝ) ≤ t.1 ∧ t.1 ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∧
      hatFun N j t.1 + hatFun N (j + 1) t.1 = 1 ∧
      ∀ k : Fin (N + 1), k.val ≠ j → k.val ≠ j + 1 → hatFun N k.val t.1 = 0 := fun t => by
    let j : ℕ := min (N - 1) ⌊(N : ℝ) * t.1⌋₊
    have hj : j < N := lt_of_le_of_lt (min_le_left _ _) (by omega)
    have hfl_le : (⌊(N : ℝ) * t.1⌋₊ : ℝ) ≤ (N : ℝ) * t.1 :=
      Nat.floor_le (mul_nonneg hNp.le t.2.1.le)
    have hfl_lt : (N : ℝ) * t.1 < (⌊(N : ℝ) * t.1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl_ltN : ⌊(N : ℝ) * t.1⌋₊ < N := by
      rw [Nat.floor_lt (mul_nonneg hNp.le t.2.1.le)]
      exact mul_lt_of_lt_one_right hNp t.2.2
    have hj_eq : j = ⌊(N : ℝ) * t.1⌋₊ := min_eq_right (by omega)
    have hlo : (j : ℝ) / (N : ℝ) ≤ t.1 := by
      rw [hj_eq, div_le_iff₀ hNp]; linarith
    have hhi : t.1 ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
      rw [hj_eq, le_div_iff₀ hNp]; push_cast; linarith
    refine ⟨j, hj, hlo, hhi, hatFun_sum_two hNpos hlo hhi, fun k hkj hkj1 => ?_⟩
    refine hatFun_eq_zero_of_ge hNpos ?_
    by_cases hlt : k.val < j
    · have hk_le : (k.val : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      have hsub : 1 / (N : ℝ) ≤ t.1 - (k.val : ℝ) / (N : ℝ) := by
        have : ((j : ℝ) - (k.val : ℝ)) / (N : ℝ) ≤ t.1 - (k.val : ℝ) / (N : ℝ) := by
          rw [sub_div]; linarith
        have : 1 / (N : ℝ) ≤ ((j : ℝ) - (k.val : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hNp.le
        linarith
      exact hsub.trans (le_abs_self _)
    · have hgt : j + 1 < k.val := by omega
      have hk_ge : ((j + 1 : ℕ) : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      have hsub : 1 / (N : ℝ) ≤ (k.val : ℝ) / (N : ℝ) - t.1 := by
        have : ((k.val : ℝ) - ((j + 1 : ℕ) : ℝ)) / (N : ℝ) ≤ (k.val : ℝ) / (N : ℝ) - t.1 := by
          rw [sub_div]; linarith
        have : 1 / (N : ℝ) ≤ ((k.val : ℝ) - ((j + 1 : ℕ) : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hNp.le
        linarith
      exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  let hfun : Set.Ioo (0 : ℝ) 1 → A := fun t => ∑ k : Fin (N + 1), hatFun N k.val t.1 • y k
  have hh_cont : Continuous hfun :=
    continuous_finsetSum _ fun k _ =>
      (continuous_const.max (continuous_const.sub
        (continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs)))).smul
        continuous_const
  have hh_zero : Tendsto hfun (cocompact (Set.Ioo (0 : ℝ) 1)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let M : ℝ := (N : ℝ) * (C * ‖g‖ + 1)
    have hMpos : 0 < M := mul_pos hNp (by linarith [mul_nonneg hCpos.le (norm_nonneg g)])
    let ρ : ℝ := min (1 / (2 * (N : ℝ))) (η / M)
    have hρpos : 0 < ρ := lt_min (by positivity) (div_pos hη hMpos)
    have hρ_half : ρ < 1 / 2 := by
      calc ρ ≤ 1 / (2 * (N : ℝ)) := min_le_left _ _
        _ < 1 / 2 := by
            apply one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
            have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
            linarith
    let K : Set (Set.Ioo (0 : ℝ) 1) := {t | ρ ≤ t.1 ∧ t.1 ≤ 1 - ρ}
    have hK_comp : IsCompact K := by
      refine Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
      rw [show Subtype.val '' K = Set.Icc ρ (1 - ρ) by
        ext r; constructor
        · rintro ⟨t, ht, rfl⟩; exact ht
        · intro hr; exact ⟨⟨r, by linarith [hr.1], by linarith [hr.2]⟩, hr, rfl⟩]
      exact isCompact_Icc
    refine mem_cocompact.mpr ⟨K, hK_comp, fun t ht => ?_⟩
    have hend : t.1 < ρ ∨ 1 - ρ < t.1 := by
      by_contra hnot; push Not at hnot; exact ht ⟨hnot.1, hnot.2⟩
    obtain ⟨j, hj, hlo, hhi, -, hzero⟩ := hsum_reduce t
    let j0 : Fin (N + 1) := ⟨j, by omega⟩
    let j1 : Fin (N + 1) := ⟨j + 1, by omega⟩
    have hne : j0 ≠ j1 := fun he => by have := congrArg Fin.val he; dsimp [j0, j1] at this; omega
    have hval : hfun t = hatFun N j t.1 • y j0 + hatFun N (j + 1) t.1 • y j1 := by
      dsimp only [hfun]
      rw [← Finset.sum_subset (show ({j0, j1} : Finset (Fin (N + 1))) ⊆ Finset.univ from Finset.subset_univ _)
        (fun k _ hk => by
          have hk' := Finset.mem_insert.not.mp hk
          push Not at hk'
          have hk0 : k.val ≠ j := fun he => hk'.1 (Fin.ext he)
          have hk1 : k.val ≠ j + 1 := fun he => hk'.2 (by simpa [Finset.mem_singleton] using Fin.ext he)
          rw [hzero k hk0 hk1, zero_smul])]
      rw [Finset.sum_pair hne]
    change dist (hfun t) 0 < η
    rw [dist_zero_right, hval]
    rcases hend with ht0 | ht1
    · have htN : t.1 < 1 / (N : ℝ) := by
        calc t.1 < ρ := ht0
          _ ≤ 1 / (2 * (N : ℝ)) := min_le_left _ _
          _ < 1 / (N : ℝ) := by
              apply one_div_lt_one_div_of_lt hNp; linarith
      have hj0 : j = 0 := by
        by_contra hne0
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne0)
        have : 1 / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right this hNp.le
        linarith
      have hy0 : y j0 = 0 := by simp [y, j0, hj0]
      rw [hy0, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (hatFun_nonneg _ _ _)]
      have hhat1 : hatFun N (j + 1) t.1 = (N : ℝ) * t.1 := by
        rw [hj0]; simp only [zero_add, hatFun, Nat.cast_one]
        have : t.1 - 1 / (N : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos this, neg_sub]
        have hval_eq : 1 - (N : ℝ) * (1 / (N : ℝ) - t.1) = (N : ℝ) * t.1 := by field_simp; ring
        rw [hval_eq]
        exact max_eq_right (mul_nonneg hNp.le t.2.1.le)
      rw [hhat1]
      have ht_lt : t.1 < η / M := lt_of_lt_of_le ht0 (min_le_right _ _)
      calc (N : ℝ) * t.1 * ‖y j1‖
          ≤ (N : ℝ) * t.1 * (C * ‖g‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hynorm j1]) (mul_nonneg hNp.le t.2.1.le)
        _ = t.1 * M := by dsimp [M]; ring
        _ < (η / M) * M := mul_lt_mul_of_pos_right ht_lt hMpos
        _ = η := div_mul_cancel₀ η hMpos.ne'
    · have htN : ((N - 1 : ℕ) : ℝ) / (N : ℝ) < t.1 := by
        have h1 : 1 - 1 / (N : ℝ) < 1 - ρ := by
          have : ρ < 1 / (N : ℝ) := lt_of_le_of_lt (min_le_left _ _)
            (one_div_lt_one_div_of_lt hNp (by linarith))
          linarith
        have h2 : ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 - 1 / (N : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; field_simp
        linarith
      have hjN : j = N - 1 := by
        by_contra hneN
        have hjle : j + 1 ≤ N - 1 := by omega
        have : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hjle) hNp.le
        linarith
      have hy1 : y j1 = 0 := by simp [y, j1, show j + 1 = N by omega]
      rw [hy1, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (hatFun_nonneg _ _ _)]
      have hhat0 : hatFun N j t.1 = (N : ℝ) * (1 - t.1) := by
        rw [hjN]; unfold hatFun
        have h1 : ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 - 1 / (N : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; field_simp
        rw [h1, abs_of_nonneg (by linarith : 0 ≤ t.1 - (1 - 1 / (N : ℝ)))]
        have hval_eq : 1 - (N : ℝ) * (t.1 - (1 - 1 / (N : ℝ))) = (N : ℝ) * (1 - t.1) := by
          field_simp; ring
        rw [hval_eq]
        exact max_eq_right (mul_nonneg hNp.le (by linarith [t.2.2]))
      rw [hhat0]
      have h1t_lt : 1 - t.1 < η / M := by linarith [min_le_right (1 / (2 * (N : ℝ))) (η / M)]
      calc (N : ℝ) * (1 - t.1) * ‖y j0‖
          ≤ (N : ℝ) * (1 - t.1) * (C * ‖g‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hynorm j0]) (mul_nonneg hNp.le (by linarith [t.2.2]))
        _ = (1 - t.1) * M := by dsimp [M]; ring
        _ < (η / M) * M := mul_lt_mul_of_pos_right h1t_lt hMpos
        _ = η := div_mul_cancel₀ η hMpos.ne'
  let h : Suspension A := ⟨⟨hfun, hh_cont⟩, hh_zero⟩
  refine ⟨h, ?_, ?_⟩
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hCpos.le (norm_nonneg g))).mpr fun t => ?_
    obtain ⟨j, hj, -, -, hsum, hzero⟩ := hsum_reduce t
    let j0 : Fin (N + 1) := ⟨j, by omega⟩
    let j1 : Fin (N + 1) := ⟨j + 1, by omega⟩
    have hne : j0 ≠ j1 := fun he => by have := congrArg Fin.val he; dsimp [j0, j1] at this; omega
    have hval : h t = hatFun N j t.1 • y j0 + hatFun N (j + 1) t.1 • y j1 := by
      change ∑ k : Fin (N + 1), hatFun N k.val t.1 • y k = _
      rw [← Finset.sum_subset (show ({j0, j1} : Finset (Fin (N + 1))) ⊆ Finset.univ from Finset.subset_univ _)
        (fun k _ hk => by
          have hk' := Finset.mem_insert.not.mp hk
          push Not at hk'
          rw [hzero k (fun he => hk'.1 (Fin.ext he))
            (fun he => hk'.2 (by simpa [Finset.mem_singleton] using Fin.ext he)), zero_smul])]
      rw [Finset.sum_pair hne]
    change ‖h t‖ ≤ C * ‖g‖
    rw [hval]
    calc ‖hatFun N j t.1 • y j0 + hatFun N (j + 1) t.1 • y j1‖
        ≤ ‖hatFun N j t.1 • y j0‖ + ‖hatFun N (j + 1) t.1 • y j1‖ := norm_add_le _ _
      _ = hatFun N j t.1 * ‖y j0‖ + hatFun N (j + 1) t.1 * ‖y j1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hatFun_nonneg _ _ _),
            Real.norm_of_nonneg (hatFun_nonneg _ _ _)]
      _ ≤ hatFun N j t.1 * (C * ‖g‖) + hatFun N (j + 1) t.1 * (C * ‖g‖) :=
          add_le_add (mul_le_mul_of_nonneg_left (hynorm j0) (hatFun_nonneg _ _ _))
            (mul_le_mul_of_nonneg_left (hynorm j1) (hatFun_nonneg _ _ _))
      _ = (hatFun N j t.1 + hatFun N (j + 1) t.1) * (C * ‖g‖) := by ring
      _ = C * ‖g‖ := by rw [hsum, one_mul]
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le hε.le).mpr fun t => ?_
    obtain ⟨j, hj, hlo, hhi, hsum, hzero⟩ := hsum_reduce t
    let j0 : Fin (N + 1) := ⟨j, by omega⟩
    let j1 : Fin (N + 1) := ⟨j + 1, by omega⟩
    have hne : j0 ≠ j1 := fun he => by have := congrArg Fin.val he; dsimp [j0, j1] at this; omega
    have hval : map ψ h t = hatFun N j t.1 • fExt (gridPt j0) + hatFun N (j + 1) t.1 • fExt (gridPt j1) := by
      rw [map_apply]
      change ψ (∑ k : Fin (N + 1), hatFun N k.val t.1 • y k) = _
      rw [← Finset.sum_subset (show ({j0, j1} : Finset (Fin (N + 1))) ⊆ Finset.univ from Finset.subset_univ _)
        (fun k _ hk => by
          have hk' := Finset.mem_insert.not.mp hk
          push Not at hk'
          rw [hzero k (fun he => hk'.1 (Fin.ext he))
            (fun he => hk'.2 (by simpa [Finset.mem_singleton] using Fin.ext he)), zero_smul])]
      rw [Finset.sum_pair hne, map_add,
        show ψ (hatFun N j t.1 • y j0) = hatFun N j t.1 • ψ (y j0) from by
          rw [← algebraMap_smul ℂ (hatFun N j t.1) (y j0),
              ← algebraMap_smul ℂ (hatFun N j t.1) (ψ (y j0)), map_smul],
        show ψ (hatFun N (j + 1) t.1 • y j1) = hatFun N (j + 1) t.1 • ψ (y j1) from by
          rw [← algebraMap_smul ℂ (hatFun N (j + 1) t.1) (y j1),
              ← algebraMap_smul ℂ (hatFun N (j + 1) t.1) (ψ (y j1)), map_smul],
        hyψ j0, hyψ j1]
    have hgt_eq : g t = (hatFun N j t.1 + hatFun N (j + 1) t.1) • fExt ⟨t.1, t.2.1.le, t.2.2.le⟩ := by
      rw [hsum, one_smul]
      change g t = if h' : t.1 ∈ Set.Ioo (0 : ℝ) 1 then g ⟨t.1, h'⟩ else 0
      rw [dite_eq_left t.2]
    have hd0 : dist (gridPt j0) ⟨t.1, t.2.1.le, t.2.2.le⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; field_simp; ring
      have habs : |(j : ℝ) / (N : ℝ) - t.1| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]; linarith
      exact lt_of_le_of_lt habs hinv_lt
    have hd1 : dist (gridPt j1) ⟨t.1, t.2.1.le, t.2.2.le⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have : ((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; field_simp; ring
      have habs : |((j + 1 : ℕ) : ℝ) / (N : ℝ) - t.1| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hhi)]; linarith
      exact lt_of_le_of_lt habs hinv_lt
    have he0 : ‖fExt (gridPt j0) - fExt ⟨t.1, t.2.1.le, t.2.2.le⟩‖ ≤ ε := by
      rw [← dist_eq_norm]; exact (hδ hd0).le
    have he1 : ‖fExt (gridPt j1) - fExt ⟨t.1, t.2.1.le, t.2.2.le⟩‖ ≤ ε := by
      rw [← dist_eq_norm]; exact (hδ hd1).le
    change ‖map ψ h t - g t‖ ≤ ε
    rw [hval, hgt_eq, add_smul,
      show (hatFun N j t.1 • fExt (gridPt j0) + hatFun N (j + 1) t.1 • fExt (gridPt j1)) -
        (hatFun N j t.1 • fExt ⟨t.1, t.2.1.le, t.2.2.le⟩ + hatFun N (j + 1) t.1 • fExt ⟨t.1, t.2.1.le, t.2.2.le⟩) =
        hatFun N j t.1 • (fExt (gridPt j0) - fExt ⟨t.1, t.2.1.le, t.2.2.le⟩) +
        hatFun N (j + 1) t.1 • (fExt (gridPt j1) - fExt ⟨t.1, t.2.1.le, t.2.2.le⟩) by
        rw [smul_sub, smul_sub]; abel]
    calc ‖hatFun N j t.1 • (fExt (gridPt j0) - fExt ⟨t.1, t.2.1.le, t.2.2.le⟩) +
            hatFun N (j + 1) t.1 • (fExt (gridPt j1) - fExt ⟨t.1, t.2.1.le, t.2.2.le⟩)‖
        ≤ hatFun N j t.1 * ‖fExt (gridPt j0) - fExt ⟨t.1, t.2.1.le, t.2.2.le⟩‖ +
          hatFun N (j + 1) t.1 * ‖fExt (gridPt j1) - fExt ⟨t.1, t.2.1.le, t.2.2.le⟩‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hatFun_nonneg _ _ _),
            Real.norm_of_nonneg (hatFun_nonneg _ _ _)]
      _ ≤ hatFun N j t.1 * ε + hatFun N (j + 1) t.1 * ε :=
          add_le_add (mul_le_mul_of_nonneg_left he0 (hatFun_nonneg _ _ _))
            (mul_le_mul_of_nonneg_left he1 (hatFun_nonneg _ _ _))
      _ = (hatFun N j t.1 + hatFun N (j + 1) t.1) * ε := by ring
      _ = ε := by rw [hsum, one_mul]

/-- The suspension functor preserves surjectivity of `⋆`-homomorphisms between C*-algebras. -/
theorem map_surjective {ψ : A →⋆ₙₐ[ℂ] B} (hψ : Function.Surjective ψ) :
    Function.Surjective (map ψ) := by
  let ψL : A →L[ℂ] B :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun c a => map_smul ψ c a
      cont := map_continuous ψ }
  obtain ⟨C, hCpos, hlift⟩ := ContinuousLinearMap.exists_preimage_norm_le ψL hψ
  have hstep : ∀ g : Suspension B,
      ∃ h : Suspension A, ‖h‖ ≤ C * ‖g‖ ∧ ‖map ψ h - g‖ ≤ (1 / 2) * ‖g‖ := fun g => by
    by_cases hg : g = 0
    · exact ⟨0, by simp [hg], by simp [hg]⟩
    · exact exists_approx_lift hCpos hlift g (by positivity [norm_pos_iff.mpr hg])
  choose approx happrox using hstep
  intro g
  let r : ℕ → Suspension B := Nat.rec g fun _ rn => rn - map ψ (approx rn)
  let h : ℕ → Suspension A := fun n => approx (r n)
  have hr_norm : ∀ n : ℕ, ‖r n‖ ≤ (1 / 2 : ℝ) ^ n * ‖g‖ := fun n => by
    induction n with
    | zero => simp [r]
    | succ n ih =>
        have h1 : ‖r (n + 1)‖ ≤ (1 / 2) * ‖r n‖ := by
          change ‖r n - map ψ (approx (r n))‖ ≤ (1 / 2) * ‖r n‖
          rw [norm_sub_rev]
          exact (happrox (r n)).2
        calc ‖r (n + 1)‖ ≤ (1 / 2) * ‖r n‖ := h1
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * ‖g‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (n + 1) * ‖g‖ := by ring
  have hh_norm : ∀ n : ℕ, ‖h n‖ ≤ (C * ‖g‖) * (1 / 2 : ℝ) ^ n := fun n => by
    calc ‖h n‖ ≤ C * ‖r n‖ := (happrox (r n)).1
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖g‖) := mul_le_mul_of_nonneg_left (hr_norm n) hCpos.le
      _ = (C * ‖g‖) * (1 / 2 : ℝ) ^ n := by ring
  have hsum_h : Summable h :=
    Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) |>.mul_left (C * ‖g‖))
      hh_norm
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, map ψ (h k) = g - r n := fun n => by
    induction n with
    | zero => simp [r]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        change g - r n + map ψ (approx (r n)) = g - (r n - map ψ (approx (r n)))
        abel
  have hr_tendsto : Tendsto r atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) hr_norm <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const ‖g‖
  refine ⟨∑' n, h n, ?_⟩
  have ht1 : Tendsto (fun n => ∑ k ∈ Finset.range n, map ψ (h k)) atTop (𝓝 g) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub hr_tendsto
  have ht2 : Tendsto (fun n => ∑ k ∈ Finset.range n, map ψ (h k)) atTop (𝓝 (map ψ (∑' n, h n))) :=
    (hsum_h.hasSum.map (map ψ).toAddMonoidHom (map_continuous (map ψ))).tendsto_sum_nat
  exact tendsto_nhds_unique ht2 ht1

/-- The suspension functor preserves exactness of short exact sequences of C*-algebras. -/
theorem exact_map {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hex : Function.Exact φ ψ) :
    Function.Exact (map φ) (map ψ) := by
  have hclosed : IsClosed (Set.range φ) := by
    have heq : Set.range φ = ψ ⁻¹' {0} := by ext a; exact (hex a).symm
    rw [heq]; exact isClosed_singleton.preimage (map_continuous ψ)
  let φLin : I →ₗ[ℂ] A :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun c x => map_smul φ c x }
  let K : Submodule ℂ A := LinearMap.range φLin
  have hK_comp : CompleteSpace K := hclosed.completeSpace_coe
  let φL : I →L[ℂ] K :=
    { toLinearMap := φLin.rangeRestrict
      cont := (map_continuous φ).subtype_mk _ }
  have hφL_surj : Function.Surjective φL := fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩
  obtain ⟨C, hCpos, hbound⟩ := ContinuousLinearMap.exists_preimage_norm_le φL hφL_surj
  have hinv_le : ∀ x y : I, ‖x - y‖ ≤ C * ‖φ x - φ y‖ := fun x y => by
    obtain ⟨z, hz1, hz2⟩ := hbound ⟨φ (x - y), ⟨x - y, rfl⟩⟩
    have hzx : z = x - y := hφ (congrArg Subtype.val hz1)
    rw [← hzx]
    simpa [map_sub] using hz2
  intro f
  constructor
  · intro hf
    have hmem : ∀ t : Set.Ioo (0 : ℝ) 1, ∃ x : I, φ x = f t := fun t =>
      (hex (f t)).mp (congrFun (congrArg DFunLike.coe hf) t)
    choose g hg using hmem
    have hg_cont : Continuous g := Metric.continuous_iff.mpr fun t ε hε => by
      obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.mp f.continuous t (ε / C) (div_pos hε hCpos)
      refine ⟨δ, hδ, fun s hs => ?_⟩
      rw [dist_eq_norm]
      have h1 : ‖g s - g t‖ ≤ C * ‖f s - f t‖ := by
        have := hinv_le (g s) (g t); rwa [hg s, hg t] at this
      calc ‖g s - g t‖ ≤ C * ‖f s - f t‖ := h1
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hb s hs) hCpos
        _ = ε := mul_div_cancel₀ ε hCpos.ne'
    have hg_zero : Tendsto g (cocompact (Set.Ioo (0 : ℝ) 1)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty f) (ε / C) (div_pos hε hCpos)] with t ht
      rw [dist_zero_right]
      have h1 : ‖g t‖ ≤ C * ‖f t‖ := by
        have := hinv_le (g t) 0; rwa [sub_zero, map_zero, sub_zero, hg t] at this
      calc ‖g t‖ ≤ C * ‖f t‖ := h1
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [dist_zero_right] using ht) hCpos
        _ = ε := mul_div_cancel₀ ε hCpos.ne'
    exact ⟨⟨⟨g, hg_cont⟩, hg_zero⟩, ZeroAtInftyContinuousMap.ext hg⟩
  · rintro ⟨g, rfl⟩
    exact ZeroAtInftyContinuousMap.ext fun t => (hex (φ (g t))).mpr ⟨g t, rfl⟩

end Exactness

end Suspension

namespace K0

section ExponentialMap

variable {I A B : Type*}
  [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **The exponential map** `δ₀ : K₀(B) →+ K₁(I)` associated to a short exact sequence
`0 → I →[φ] A →[ψ] B → 0` of C*-algebras (Rørdam Section 12.1), defined via Bott periodicity
and the suspension isomorphism as `θ_I⁻¹ ∘ δ₁(Sφ, Sψ) ∘ β_B`. -/
noncomputable def expMap {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ) (hex : Function.Exact φ ψ) :
    K0 B →+ K1 I :=
  (Suspension.k1EquivK0 I).symm.toAddMonoidHom.comp
    ((K1.indexMap (Suspension.map_injective hφ) (Suspension.map_surjective hψ)
      (Suspension.exact_map hφ hex)).comp
      (K0.bottEquiv B).toAddMonoidHom)

/-- Naturality of the exponential map `δ₀ : K₀(B) →+ K₁(I)`. -/
theorem expMap_naturality
    {I₁ A₁ B₁ I₂ A₂ B₂ : Type*}
    [NonUnitalCStarAlgebra I₁] [NonUnitalCStarAlgebra A₁] [NonUnitalCStarAlgebra B₁]
    [NonUnitalCStarAlgebra I₂] [NonUnitalCStarAlgebra A₂] [NonUnitalCStarAlgebra B₂]
    {φ₁ : I₁ →⋆ₙₐ[ℂ] A₁} {ψ₁ : A₁ →⋆ₙₐ[ℂ] B₁}
    {φ₂ : I₂ →⋆ₙₐ[ℂ] A₂} {ψ₂ : A₂ →⋆ₙₐ[ℂ] B₂}
    (hφ₁ : Function.Injective φ₁) (hψ₁ : Function.Surjective ψ₁) (hex₁ : Function.Exact φ₁ ψ₁)
    (hφ₂ : Function.Injective φ₂) (hψ₂ : Function.Surjective ψ₂) (hex₂ : Function.Exact φ₂ ψ₂)
    (α : I₁ →⋆ₙₐ[ℂ] I₂) (β : A₁ →⋆ₙₐ[ℂ] A₂) (γ : B₁ →⋆ₙₐ[ℂ] B₂)
    (hL : β.comp φ₁ = φ₂.comp α) (hR : γ.comp ψ₁ = ψ₂.comp β) :
    (K1.map α).comp (expMap hφ₁ hψ₁ hex₁) =
      (expMap hφ₂ hψ₂ hex₂).comp (K0.map γ) := by
  ext x
  apply (Suspension.k1EquivK0 I₂).injective
  have hθ : Suspension.k1EquivK0 I₂ (K1.map α (expMap hφ₁ hψ₁ hex₁ x)) =
      K0.map (Suspension.map α) (Suspension.k1EquivK0 I₁ (expMap hφ₁ hψ₁ hex₁ x)) :=
    (congrFun (congrArg DFunLike.coe (Suspension.k1EquivK0_naturality α))
      (expMap hφ₁ hψ₁ hex₁ x)).symm
  have hβ : K1.map (Suspension.map γ) (K0.bottEquiv B₁ x) = K0.bottEquiv B₂ (K0.map γ x) :=
    congrFun (congrArg DFunLike.coe (K0.bottEquiv_naturality γ)) x
  have hδ := congrFun (congrArg DFunLike.coe
    (K1.indexMap_naturality
      (Suspension.map_injective hφ₁) (Suspension.map_surjective hψ₁) (Suspension.exact_map hφ₁ hex₁)
      (Suspension.map_injective hφ₂) (Suspension.map_surjective hψ₂) (Suspension.exact_map hφ₂ hex₂)
      (Suspension.map α) (Suspension.map β) (Suspension.map γ)
      (by rw [← Suspension.map_comp, ← Suspension.map_comp, hL])
      (by rw [← Suspension.map_comp, ← Suspension.map_comp, hR])))
    (K0.bottEquiv B₁ x)
  change Suspension.k1EquivK0 I₂ (K1.map α (expMap hφ₁ hψ₁ hex₁ x)) =
    Suspension.k1EquivK0 I₂ (expMap hφ₂ hψ₂ hex₂ (K0.map γ x))
  rw [hθ]
  dsimp only [expMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [(Suspension.k1EquivK0 I₁).apply_symm_apply, (Suspension.k1EquivK0 I₂).apply_symm_apply]
  change (K0.map (Suspension.map α)).comp
      (K1.indexMap (Suspension.map_injective hφ₁) (Suspension.map_surjective hψ₁)
        (Suspension.exact_map hφ₁ hex₁)) (K0.bottEquiv B₁ x) =
    K1.indexMap (Suspension.map_injective hφ₂) (Suspension.map_surjective hψ₂)
      (Suspension.exact_map hφ₂ hex₂) (K0.bottEquiv B₂ (K0.map γ x))
  rw [hδ]
  change K1.indexMap _ _ _ (K1.map (Suspension.map γ) (K0.bottEquiv B₁ x)) = _
  rw [hβ]

/-- Exactness at `K₀(B)`: `im(K₀(ψ)) = ker(δ₀)`. -/
theorem exact_map_expMap {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ) (hex : Function.Exact φ ψ) :
    Function.Exact (K0.map ψ) (expMap hφ hψ hex) := by
  intro x
  have hβ : K1.map (Suspension.map ψ) ∘ K0.bottEquiv A = K0.bottEquiv B ∘ K0.map ψ :=
    funext fun y => congrFun (congrArg DFunLike.coe (K0.bottEquiv_naturality ψ)) y
  have hker : expMap hφ hψ hex x = 0 ↔
      K1.indexMap (Suspension.map_injective hφ) (Suspension.map_surjective hψ)
        (Suspension.exact_map hφ hex) (K0.bottEquiv B x) = 0 := by
    dsimp only [expMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun h => (Suspension.k1EquivK0 I).symm.injective (by simpa using h),
      fun h => by rw [h, _root_.map_zero]⟩
  rw [hker, K1.exact_map_indexMap]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(K0.bottEquiv A).symm z, ?_⟩
    apply (K0.bottEquiv B).injective
    have := congrFun hβ ((K0.bottEquiv A).symm z)
    dsimp only [Function.comp_apply] at this
    rw [← this, (K0.bottEquiv A).apply_symm_apply, hz]
  · rintro ⟨y, rfl⟩
    refine ⟨K0.bottEquiv A y, ?_⟩
    exact congrFun hβ y

/-- Exactness at `K₁(I)`: `im(δ₀) = ker(K₁(φ))`. -/
theorem exact_expMap_map {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ) (hex : Function.Exact φ ψ) :
    Function.Exact (expMap hφ hψ hex) (K1.map φ) := by
  intro x
  have hθ : K0.map (Suspension.map φ) (Suspension.k1EquivK0 I x) =
      Suspension.k1EquivK0 A (K1.map φ x) :=
    congrFun (congrArg DFunLike.coe (Suspension.k1EquivK0_naturality φ)) x
  have hker : K1.map φ x = 0 ↔ K0.map (Suspension.map φ) (Suspension.k1EquivK0 I x) = 0 := by
    rw [hθ]
    exact ⟨fun h => by rw [h, _root_.map_zero],
      fun h => (Suspension.k1EquivK0 A).injective (by simpa using h)⟩
  rw [hker, K1.exact_indexMap_map (Suspension.map_injective hφ) (Suspension.map_surjective hψ)
    (Suspension.exact_map hφ hex)]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(K0.bottEquiv B).symm z, ?_⟩
    dsimp only [expMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [(K0.bottEquiv B).apply_symm_apply, hz, (Suspension.k1EquivK0 I).symm_apply_apply]
  · rintro ⟨y, rfl⟩
    refine ⟨K0.bottEquiv B y, ?_⟩
    dsimp only [expMap, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [(Suspension.k1EquivK0 I).apply_symm_apply]

end ExponentialMap

end K0

/-- **The six-term exact sequence in C*-algebra K-theory** (Rørdam–Larsen–Laustsen Theorem 12.1.2):
for any short exact sequence `0 → I →[φ] A →[ψ] B → 0` of complex (possibly non-unital)
C*-algebras, the cyclic six-term sequence
`K₀(I) → K₀(A) → K₀(B) →[δ₀] K₁(I) → K₁(A) → K₁(B) →[δ₁] K₀(I)`
is exact at every term. -/
theorem sixTermExact {I A B : Type*}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {φ : I →⋆ₙₐ[ℂ] A} {ψ : A →⋆ₙₐ[ℂ] B}
    (hφ : Function.Injective φ) (hψ : Function.Surjective ψ) (hex : Function.Exact φ ψ) :
    Function.Exact (K0.map φ) (K0.map ψ) ∧
    Function.Exact (K0.map ψ) (K0.expMap hφ hψ hex) ∧
    Function.Exact (K0.expMap hφ hψ hex) (K1.map φ) ∧
    Function.Exact (K1.map φ) (K1.map ψ) ∧
    Function.Exact (K1.map ψ) (K1.indexMap hφ hψ hex) ∧
    Function.Exact (K1.indexMap hφ hψ hex) (K0.map φ) :=
  ⟨K0.halfExact hφ hψ hex,
   K0.exact_map_expMap hφ hψ hex,
   K0.exact_expMap_map hφ hψ hex,
   K1.halfExact hφ hψ hex,
   K1.exact_map_indexMap hφ hψ hex,
   K1.exact_indexMap_map hφ hψ hex⟩

end TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory
