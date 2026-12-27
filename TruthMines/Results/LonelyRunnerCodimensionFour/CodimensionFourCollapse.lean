module

public import TruthMines.Results.LonelyRunnerCodimensionFour.F5KernelAndG2
public import TruthMines.Results.LonelyRunnerCodimensionFour.FourRunners
public import TruthMines.Results.LonelyRunnerCodimensionFour.F5ShiftScale

set_option autoImplicit false

/-!
# Sharp Codimension-Four No-Free-Coordinate Collapse and Dimension-Stabilization of `S_{n-4}(𝕋^n)`

Main results on Giri & Kravitz's Subtorus / Codimension Conjecture
(*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Problem 1.6 & Conjecture 1.5;
restated as Conjecture 1.1 in Trakulthongchai, `arXiv:2611.38398v1`, 2026) at codimension `d = 4`:

1. **`no_free_coord_codim_four_loneliness_ge_fifth`**: for every `n ≥ 7`, every proper
   `(n - 4)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` without a free coordinate satisfies
   `1 / 5 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 3 / 10` (closing the gap
   `2 / 11 ≤ ML(U) < 1 / 5`, i.e., `3 / 10 < D(U) ≤ 7 / 22`, at `n = 7` and establishing the
   sharp bound unconditionally across **all** `n ≥ 7` beyond Supplement A Theorem A4.1 of
   Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`).
2. **`exists_no_free_coord_codim_four_eq_fifth`** (paired with
   `no_free_coord_six_subtorus_eq_one_sixth` in `F5KernelAndG2.lean`): two-sided sharpness
   certificates: for every `n ≥ 7`, `T_{(1, 2, 3, 4)} × H_{(1, …, 1)}` is proper with no free
   coordinate and achieves `ML(U) = 1 / 5` (`D(U) = 3 / 10`), while at `n = 6` the `2`-dimensional
   `G_2` root subtorus `g2Subtorus` is proper with no free coordinate and satisfies
   `ML(U_C) = 1 / 6 < 1 / 5` (`D(U_C) = 1 / 3 > 3 / 10`).
3. **`codim_four_hasFreeCoordinate_of_centerDist_gt_three_tenths` &
   `codim_four_spectrum_stabilizes_above_three_tenths`**: unconditional dimension-stabilization of
   the codimension-`4` Lonely Runner spectrum for `n ≥ 6` across `(3 / 10, 1 / 2]`:
   `∀ n ≥ 6, S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_2(𝕋^6) ∩ (3 / 10, 1 / 2]`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree
open Module

/-! ### Section 1: `Fin 4` Lattice-Basis Alignment and Mod-`5` Zero-Column Reduction -/

/-- Every `t ∈ [1 / 4, 3 / 4]` has distance at least `1 / 5` to the nearest integer. -/
lemma fifth_le_distInt_of_mem_Icc {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    1 / 5 ≤ distInt t :=
  le_trans (by norm_num) (quarter_le_distInt_of_mem_Icc ht1 ht2)

/-- Every nonzero vector `w ∈ ℤ^4` generates a rank-`1` saturated lattice `(ℚ w) ∩ ℤ^4 = ℤ (bM 0)`
for some `ℤ`-basis `bM` of `ℤ^4`. -/
lemma exists_basis_along_vector_four (w : Fin 4 → ℤ) (hw : w ≠ 0) :
    ∃ (bM : Basis (Fin 4) ℤ (Fin 4 → ℤ)) (g : ℤ),
      g ≠ 0 ∧ w = g • bM 0 ∧
      ∀ y : Fin 4 → ℤ, (∃ q : ℚ, ∀ s : Fin 4, (y s : ℚ) = q * (w s : ℚ)) →
        ∃ a : ℤ, y = a • bM 0 := by
  let Nw : Submodule ℤ (Fin 4 → ℤ) :=
    { carrier := {y | ∃ q : ℚ, ∀ s : Fin 4, (y s : ℚ) = q * (w s : ℚ)}
      add_mem' := by
        rintro a b ⟨qa, hqa⟩ ⟨qb, hqb⟩
        refine ⟨qa + qb, fun s ↦ ?_⟩
        change ((a s + b s : ℤ) : ℚ) = (qa + qb) * (w s : ℚ)
        push_cast; rw [hqa s, hqb s]; ring
      zero_mem' := ⟨0, fun _ ↦ by simp⟩
      smul_mem' := by
        rintro c a ⟨qa, hqa⟩
        refine ⟨(c : ℚ) * qa, fun s ↦ ?_⟩
        change ((c * a s : ℤ) : ℚ) = ((c : ℚ) * qa) * (w s : ℚ)
        push_cast; rw [hqa s]; ring }
  have hsat : IsSaturatedIntSubmodule Nw := by
    intro m y hm ⟨q, hq⟩
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    refine ⟨q / (m : ℚ), fun s ↦ ?_⟩
    have hms : (m : ℚ) * (y s : ℚ) = q * (w s : ℚ) := by simpa using hq s
    calc
      (y s : ℚ) = ((m : ℚ) * (y s : ℚ)) / (m : ℚ) := (mul_div_cancel_left₀ _ hmQ).symm
      _ = (q / (m : ℚ)) * (w s : ℚ) := by rw [hms, div_mul_eq_mul_div]
  rcases exists_basis_of_saturated Nw hsat with ⟨k₀, hk₀4, bM, hNw_eq⟩
  have hw_mem : w ∈ Nw := ⟨1, fun _ ↦ by ring⟩
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    have h0 : k₀ = 0 := by omega
    subst h0
    rw [hNw_eq] at hw_mem
    have hempty : Set.range (fun r : Fin 0 ↦ bM (Fin.castLE hk₀4 r)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨r, _⟩ ↦ Fin.elim0 r
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hw_mem
    exact hw hw_mem
  have hk₀_le1 : k₀ ≤ 1 := by
    let vQ : Fin k₀ → (Fin 4 → ℚ) := fun r s ↦ (bM (Fin.castLE hk₀4 r) s : ℚ)
    have hvQ_li : LinearIndependent ℚ vQ := by
      have hbQ := (fieldBasisOfIntBasis ℚ bM).linearIndependent.comp _ (Fin.castLE_injective hk₀4)
      have heq : ((fieldBasisOfIntBasis ℚ bM : Fin 4 → Fin 4 → ℚ) ∘ Fin.castLE hk₀4) = vQ := by
        ext r s; simp [vQ]
      rwa [heq] at hbQ
    let wQ : Fin 4 → ℚ := fun s ↦ (w s : ℚ)
    have hspan : Submodule.span ℚ (Set.range vQ) ≤ Submodule.span ℚ ({wQ} : Set _) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hmem : bM (Fin.castLE hk₀4 r) ∈ Nw := by
        rw [hNw_eq]; exact Submodule.subset_span ⟨r, rfl⟩
      rcases hmem with ⟨q, hq⟩
      have h_eq : vQ r = q • wQ := by ext s; simpa [vQ, wQ] using hq s
      rw [h_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hdim1 : Module.finrank ℚ (Submodule.span ℚ (Set.range vQ)) = k₀ := by
      simpa using finrank_span_eq_card hvQ_li
    have hdim2 : Module.finrank ℚ (Submodule.span ℚ (Set.range vQ)) ≤ 1 :=
      le_trans (Submodule.finrank_mono hspan)
        (le_trans (finrank_span_le_card ({wQ} : Set _)) (by simp))
    omega
  have hk1 : k₀ = 1 := by omega
  subst hk1
  have hrange : Set.range (fun r : Fin 1 ↦ bM (Fin.castLE hk₀4 r)) = {bM 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : Fin.castLE hk₀4 r = 0 := by ext; fin_cases r; rfl
      rw [hr0]
    · rintro rfl
      exact ⟨0, congrArg bM (by ext; rfl)⟩
  rw [hrange] at hNw_eq
  have hw_span : w ∈ Submodule.span ℤ ({bM 0} : Set (Fin 4 → ℤ)) := by
    rw [← hNw_eq]; exact hw_mem
  rcases Submodule.mem_span_singleton.mp hw_span with ⟨g, hg_eq⟩
  have hg_nz : g ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hg_eq; exact hw hg_eq.symm
  refine ⟨bM, g, hg_nz, hg_eq.symm, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ Submodule.span ℤ ({bM 0} : Set (Fin 4 → ℤ)) := by
    rw [← hNw_eq]; exact hy
  rcases Submodule.mem_span_singleton.mp hy_mem with ⟨a, ha_eq⟩
  exact ⟨a, ha_eq.symm⟩

/-- **Core Codimension-4 to Codimension-3 Projection Dichotomy**:
given `C : Fin 4 → Fin n → ℤ`, a `ℤ`-basis `bM` of `ℤ^4`, and `m > 0` selected columns
`ι : Fin m → Fin n`, let `C' r j = bM.repr (C · j) r`. Then EITHER:
* **(Left)**: there exists `x' : Fin m → ℝ` with `∀ i, 1 / 5 ≤ distInt (x' i)` whose image under
  rows `1`, `2`, and `3` of `C'` on `ι` is integral; OR
* **(Right)**: there exist `i_* : Fin m` and a linear functional `lam : Fin 4 → ℚ` vanishing on
  `bM 0` such that `∑ t, lam t * C t (ι i) = δ_{i, i_*}` for all `i : Fin m`. -/
lemma dichotomy_along_basis_four {n m : ℕ} (hm : 0 < m)
    (C : Fin 4 → Fin n → ℤ) (bM : Basis (Fin 4) ℤ (Fin 4 → ℤ)) (ι : Fin m → Fin n) :
    (∃ x' : Fin m → ℝ,
      (∀ i : Fin m, 1 / 5 ≤ distInt (x' i)) ∧
      (∀ s : Fin 3, ∃ z : ℤ,
        (∑ i : Fin m, ((bM.repr (fun t ↦ C t (ι i)) s.succ : ℤ) : ℝ) * x' i) = (z : ℝ))) ∨
    (∃ (i_star : Fin m) (lam : Fin 4 → ℚ),
      (∑ t : Fin 4, lam t * (bM 0 t : ℚ)) = 0 ∧
      (∀ i : Fin m, (∑ t : Fin 4, lam t * (C t (ι i) : ℚ)) = if i = i_star then 1 else 0)) := by
  let C' : Fin 4 → Fin n → ℤ := fun r j ↦ bM.repr (fun t ↦ C t j) r
  let Cbar : Fin 3 → Fin m → ℤ := fun s i ↦ C' s.succ (ι i)
  rcases kernel_subtorus_of_intMatrix Cbar with
    ⟨k', u', hm_le, _, _, hdim_u', hsub_u', horth_u'⟩
  by_cases hprop : IsProperSubtorus (subtorusFromGenerators u')
  · left
    have hml := (codim_le_three_loneliness_ge_fifth hm hm_le hdim_u' hprop).1
    rcases (le_subtorusMaxLoneliness_iff_exists hm hdim_u').mp hml with ⟨x', hx'_mem, hx'_dist⟩
    exact ⟨x', hx'_dist, hsub_u' hx'_mem⟩
  · right
    have hnot_all : ¬ ∀ i : Fin m, ∃ r : Fin k', u' r i ≠ 0 :=
      fun h ↦ hprop ((isProperSubtorus_subtorusFromGenerators_iff u').mpr h)
    have hex_zero : ∃ i_star : Fin m, ∀ r : Fin k', u' r i_star = 0 := by
      by_contra hnone
      apply hnot_all
      intro i
      by_contra hi
      apply hnone
      exact ⟨i, fun r ↦ by by_contra hr; exact hi ⟨r, hr⟩⟩
    rcases hex_zero with ⟨i_star, hi_star⟩
    have hw0 : ∀ r : Fin k',
        (∑ i : Fin m, u' r i * (Pi.single i_star (1 : ℤ) : Fin m → ℤ) i) = 0 := by
      intro r
      simp [Pi.single_apply, hi_star r]
    rcases horth_u' (Pi.single i_star 1) hw0 with ⟨μ, hμ⟩
    let B : Fin 4 → Fin 4 → ℤ := fun t r ↦ bM.repr (Pi.single t 1) r
    let lam : Fin 4 → ℚ := fun t ↦
      μ 0 * (B t 1 : ℚ) + μ 1 * (B t 2 : ℚ) + μ 2 * (B t 3 : ℚ)
    have hlam_eval : ∀ v : Fin 4 → ℤ,
        (∑ t : Fin 4, lam t * (v t : ℚ)) =
          μ 0 * (bM.repr v 1 : ℚ) + μ 1 * (bM.repr v 2 : ℚ) + μ 2 * (bM.repr v 3 : ℚ) := by
      intro v
      have hv : v = ∑ t : Fin 4, v t • (Pi.single t 1 : Fin 4 → ℤ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      have hrepr : ∀ r : Fin 4, bM.repr v r = ∑ t : Fin 4, v t * B t r := by
        intro r
        have h := congrArg (fun w ↦ bM.repr w r) hv
        rw [map_sum, Finsupp.finsetSum_apply] at h
        rw [h]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hrepr 1, hrepr 2, hrepr 3]
      push_cast
      dsimp [lam]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    refine ⟨i_star, lam, ?_, ?_⟩
    · rw [hlam_eval (bM 0)]
      simp [bM.repr_self]
    · intro i
      rw [hlam_eval (fun t ↦ C t (ι i))]
      have hμi := hμ i
      simp only [Fin.sum_univ_three, Cbar, C', Pi.single_apply] at hμi
      have hs0 : (Fin.succ (0 : Fin 3)) = (1 : Fin 4) := rfl
      have hs1 : (Fin.succ (1 : Fin 3)) = (2 : Fin 4) := rfl
      have hs2 : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl
      rw [hs0, hs1, hs2] at hμi
      by_cases hi : i = i_star
      · subst hi; simp at hμi ⊢; exact hμi.symm
      · simp [hi] at hμi ⊢; exact hμi.symm

/-- **Imprimitive / Mod-`5` Zero-Column Reduction (`d = 4`)**:
if `C : Fin 4 → Fin (m + 1) → ℤ` (`m ≥ 1`) has no zero column and no `ℚ`-coloop, and some column
`j₀` vanishes modulo `5` (`∀ s, (C s j₀ : ZMod 5) = 0`), then `charSubtorus C` contains a point `x`
with `∀ j, 1 / 5 ≤ distInt (x j)`. -/
lemma exists_fifth_point_of_mod5_zero_col {m : ℕ} (hm : 0 < m)
    (C : Fin 4 → Fin (m + 1) → ℤ)
    (hnz_col : ∀ j : Fin (m + 1), (fun s : Fin 4 ↦ C s j) ≠ 0)
    (hnot_unit : ∀ j : Fin (m + 1),
      ¬ ∃ lam : Fin 4 → ℚ, ∀ l : Fin (m + 1),
        (∑ s : Fin 4, lam s * (C s l : ℚ)) = if l = j then 1 else 0)
    (j₀ : Fin (m + 1)) (hj₀_mod5 : ∀ s : Fin 4, (C s j₀ : ZMod 5) = 0) :
    ∃ x ∈ charSubtorus C, ∀ j : Fin (m + 1), 1 / 5 ≤ distInt (x j) := by
  let w₀ : Fin 4 → ℤ := fun s ↦ C s j₀
  rcases exists_basis_along_vector_four w₀ (hnz_col j₀) with ⟨bM, g, hg_nz, hw₀_eq, _⟩
  have h5_dvd_g : (5 : ℤ) ∣ g := by
    have hrepr0 : bM.repr w₀ 0 = g := by
      rw [hw₀_eq, LinearEquiv.map_smul, bM.repr_self]; simp
    have hw_sum : w₀ = ∑ s : Fin 4, w₀ s • (Pi.single s 1 : Fin 4 → ℤ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    have hg_sum : g = ∑ s : Fin 4, w₀ s * bM.repr (Pi.single s 1) 0 := by
      rw [← hrepr0]
      have h := congrArg (fun v ↦ bM.repr v 0) hw_sum
      rw [map_sum, Finsupp.finsetSum_apply] at h
      rw [h]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hg_sum]
    refine Finset.dvd_sum fun s _ ↦ dvd_mul_of_dvd_left ?_ _
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (w₀ s) 5).mp (hj₀_mod5 s)
  have hg_ge2 : 2 ≤ |g| := by
    rcases h5_dvd_g with ⟨q, rfl⟩
    have hq_nz : q ≠ 0 := fun h0 ↦ hg_nz (by simp [h0])
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq_nz
    rw [abs_mul]
    have h5 : |(5 : ℤ)| = 5 := rfl
    rw [h5]; omega
  let ι : Fin m → Fin (m + 1) := j₀.succAbove
  rcases dichotomy_along_basis_four hm C bM ι with
    ⟨x', hx'_dist, hx'_int⟩ | ⟨i_star, lam, hlam_b0, hlam_rest⟩
  · let C' : Fin 4 → Fin (m + 1) → ℤ := fun r j ↦ bM.repr (fun s ↦ C s j) r
    have hC'_j₀ : C' 0 j₀ = g ∧ C' 1 j₀ = 0 ∧ C' 2 j₀ = 0 ∧ C' 3 j₀ = 0 := by
      have h : ∀ r : Fin 4, C' r j₀ = if (0 : Fin 4) = r then g else 0 := by
        intro r
        change bM.repr w₀ r = _
        rw [hw₀_eq, LinearEquiv.map_smul, bM.repr_self]
        simp [Finsupp.single_apply]
      exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2, by simpa using h 3⟩
    let θ : ℝ := ∑ i : Fin m, (C' 0 (ι i) : ℝ) * x' i
    rcases exists_single_int_hit g hg_ge2 θ with ⟨t, m₀, ht1, ht2, hit⟩
    let x : Fin (m + 1) → ℝ := j₀.insertNth t x'
    have hxj₀ : x j₀ = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₀ t x'
    have hx_ι : ∀ i : Fin m, x (ι i) = x' i := fun i ↦
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j₀ t x' i
    refine ⟨x, ?_, ?_⟩
    · rw [← charSubtorus_basisRepr_eq bM C]
      intro r
      change ∃ z_int : ℤ, (∑ j : Fin (m + 1), (C' r j : ℝ) * x j) = (z_int : ℝ)
      rw [Fin.sum_univ_succAbove _ j₀]
      dsimp [ι] at hx_ι
      simp_rw [hxj₀, hx_ι]
      fin_cases r
      · dsimp only
        refine ⟨m₀, ?_⟩
        change (C' 0 j₀ : ℝ) * t + ∑ i : Fin m, (C' 0 (ι i) : ℝ) * x' i = (m₀ : ℝ)
        rw [hC'_j₀.1]; exact hit
      · rcases hx'_int 0 with ⟨z₁, hz₁⟩
        refine ⟨z₁, ?_⟩
        change (C' 1 j₀ : ℝ) * t + ∑ i : Fin m, (C' 1 (ι i) : ℝ) * x' i = (z₁ : ℝ)
        rw [hC'_j₀.2.1]; push_cast; rw [zero_mul, zero_add]; exact hz₁
      · rcases hx'_int 1 with ⟨z₂, hz₂⟩
        refine ⟨z₂, ?_⟩
        change (C' 2 j₀ : ℝ) * t + ∑ i : Fin m, (C' 2 (ι i) : ℝ) * x' i = (z₂ : ℝ)
        rw [hC'_j₀.2.2.1]; push_cast; rw [zero_mul, zero_add]; exact hz₂
      · rcases hx'_int 2 with ⟨z₃, hz₃⟩
        refine ⟨z₃, ?_⟩
        change (C' 3 j₀ : ℝ) * t + ∑ i : Fin m, (C' 3 (ι i) : ℝ) * x' i = (z₃ : ℝ)
        rw [hC'_j₀.2.2.2]; push_cast; rw [zero_mul, zero_add]; exact hz₃
    · intro j
      by_cases hj : j = j₀
      · rw [hj, hxj₀]; exact fifth_le_distInt_of_mem_Icc ht1 ht2
      · rcases Fin.exists_succAbove_eq hj with ⟨i, rfl⟩
        change 1 / 5 ≤ distInt (x (ι i))
        rw [hx_ι i]; exact hx'_dist i
  · exfalso
    apply hnot_unit (ι i_star)
    refine ⟨lam, fun l ↦ ?_⟩
    by_cases hl : l = j₀
    · have hne : l ≠ ι i_star := by
        rw [hl]; exact (Fin.succAbove_ne j₀ i_star).symm
      simp only [hne, ↓reduceIte]
      rw [hl]
      change (∑ s : Fin 4, lam s * (w₀ s : ℚ)) = 0
      have hw : ∀ s : Fin 4, (w₀ s : ℚ) = (g : ℚ) * (bM 0 s : ℚ) := fun s ↦ by
        have hs := congrArg (fun f ↦ f s) hw₀_eq
        dsimp at hs; rw [hs]; push_cast; ring
      simp_rw [hw]
      calc
        ∑ s : Fin 4, lam s * ((g : ℚ) * (bM 0 s : ℚ))
          = (g : ℚ) * ∑ s : Fin 4, lam s * (bM 0 s : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
        _ = 0 := by rw [hlam_b0, mul_zero]
    · rcases Fin.exists_succAbove_eq hl with ⟨i, rfl⟩
      change (∑ s : Fin 4, lam s * (C s (ι i) : ℚ)) = if ι i = ι i_star then 1 else 0
      rw [hlam_rest i]
      by_cases hi : i = i_star
      · subst hi; simp only [↓reduceIte]
      · have hne : ι i ≠ ι i_star := fun h ↦ hi (Fin.succAbove_right_injective h)
        simp only [hi, hne, ↓reduceIte]

/-! ### Section 2: Saturated Kernel Mod-`5` Basis Decomposition and `s ∈ {0, 1, 2, 3}` Synthesis -/

/-- Clear denominators of a finite rational matrix `B : Fin s → Fin r → ℚ` by a single positive
natural `D > 0` so `(M d b : ℚ) = (D : ℚ) * B d b` for all `d, b`. -/
private lemma clear_rat_matrix_denoms {s r : ℕ} (B : Fin s → Fin r → ℚ) :
    ∃ (D : ℕ) (M : Fin s → Fin r → ℤ),
      0 < D ∧ ∀ (d : Fin s) (b : Fin r), (M d b : ℚ) = (D : ℚ) * B d b := by
  let D : ℕ := ∏ p : Fin s × Fin r, (B p.1 p.2).den
  have hD_pos : 0 < D := Finset.prod_pos fun p _ ↦ (B p.1 p.2).pos
  let M : Fin s → Fin r → ℤ := fun d b ↦
    (B d b).num * ((D / (B d b).den : ℕ) : ℤ)
  refine ⟨D, M, hD_pos, fun d b ↦ ?_⟩
  have hdvd : (B d b).den ∣ D :=
    Finset.dvd_prod_of_mem (fun p : Fin s × Fin r ↦ (B p.1 p.2).den) (Finset.mem_univ (d, b))
  have hden_nz : ((B d b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (B d b).den_nz
  have hmul_den : ((B d b).den : ℚ) * B d b = ((B d b).num : ℚ) := by
    conv_lhs => arg 2; rw [← (B d b).num_div_den]
    exact mul_div_cancel₀ _ hden_nz
  have hD_nat : D = (D / (B d b).den) * (B d b).den := (Nat.div_mul_cancel hdvd).symm
  have hD_eq : (D : ℚ) = ((D / (B d b).den : ℕ) : ℚ) * ((B d b).den : ℚ) := by
    exact_mod_cast hD_nat
  have hM_cast : (M d b : ℚ) = ((B d b).num : ℚ) * ((D / (B d b).den : ℕ) : ℚ) := by
    dsimp [M]; push_cast; rfl
  rw [hM_cast, hD_eq, mul_assoc, hmul_den, mul_comm]

/-- If `k × k` integer matrix `P a r` has `(ZMod 5)`-linearly independent rows
`bF a : Fin k → ZMod 5 := fun r ↦ (P a r : ZMod 5)`, then the `ℚ`-linear map
`α ↦ (fun r ↦ ∑ a, α a * (P a r : ℚ))` is injective (and hence bijective). -/
private lemma bijective_rat_transpose_of_zmod5_li {k : ℕ} (P : Fin k → Fin k → ℤ)
    (hli5 : LinearIndependent (ZMod 5) (fun a : Fin k ↦ fun r : Fin k ↦ (P a r : ZMod 5))) :
    Function.Bijective
      (fun α : Fin k → ℚ ↦ fun r : Fin k ↦ ∑ a : Fin k, α a * (P a r : ℚ)) := by
  let LT : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun α r ↦ ∑ a : Fin k, α a * (P a r : ℚ)
      map_add' := fun x y ↦ by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext r; simp [Finset.mul_sum, mul_assoc] }
  have hint_zero : ∀ S : ℕ, ∀ z : Fin k → ℤ,
      (∑ a : Fin k, (z a).natAbs) = S →
      (∀ r : Fin k, (∑ a : Fin k, z a * P a r) = 0) →
      ∀ a : Fin k, z a = 0 := by
    intro S
    induction S using Nat.strong_induction_on with
    | h S ih =>
      intro z hS hz_ker
      by_cases hS0 : S = 0
      · subst hS0
        intro a
        have hle : (z a).natAbs ≤ ∑ b : Fin k, (z b).natAbs :=
          Finset.single_le_sum (f := fun b : Fin k ↦ (z b).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
        rw [hS] at hle
        exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      · exfalso
        have hall_div5 : ∀ a : Fin k, (5 : ℤ) ∣ z a := by
          have h5_zero : ∑ a : Fin k, (z a : ZMod 5) • (fun r : Fin k ↦ (P a r : ZMod 5)) = 0 := by
            ext r
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            have hr := congrArg (fun x : ℤ ↦ (x : ZMod 5)) (hz_ker r)
            push_cast at hr
            exact hr
          intro a
          have ha5 : (z a : ZMod 5) = 0 := Fintype.linearIndependent_iff.mp hli5 _ h5_zero a
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z a) 5).mp ha5
        choose z' hz' using hall_div5
        have hS'_lt : (∑ a : Fin k, (z' a).natAbs) < S := by
          have hmul : 5 * (∑ a : Fin k, (z' a).natAbs) = S := by
            rw [← hS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hz' a, Int.natAbs_mul]
            rfl
          omega
        have hz'_ker : ∀ r : Fin k, (∑ a : Fin k, z' a * P a r) = 0 := by
          intro r
          have hr := hz_ker r
          have h5mul : (5 : ℤ) * (∑ a : Fin k, z' a * P a r) = 0 := by
            rw [← hr, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by rw [hz' a]; ring
          exact (mul_eq_zero.mp h5mul).resolve_left (by omega)
        have hall0 := ih _ hS'_lt z' rfl hz'_ker
        have hS_zero : S = 0 := by
          rw [← hS]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [hz' a, hall0 a, mul_zero]; rfl
        exact hS0 hS_zero
  have hLT_inj : Function.Injective LT := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    rcases clear_rat_matrix_denoms (fun (_ : Fin 1) (a : Fin k) ↦ α a) with ⟨D, M, hD_pos, hM⟩
    let z : Fin k → ℤ := M 0
    have hDQ_nz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
    have hz_ker : ∀ r : Fin k, (∑ a : Fin k, z a * P a r) = 0 := by
      intro r
      have hr : LT α r = 0 := congrArg (fun f ↦ f r) hα
      dsimp [LT] at hr
      have hQ : ((∑ a : Fin k, z a * P a r : ℤ) : ℚ) = 0 := by
        push_cast
        calc
          ∑ a : Fin k, (z a : ℚ) * (P a r : ℚ)
            = (D : ℚ) * ∑ a : Fin k, α a * (P a r : ℚ) := by
              dsimp [z]; simp_rw [hM 0]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
          _ = 0 := by rw [hr, mul_zero]
      exact_mod_cast hQ
    have hz0 := hint_zero _ z rfl hz_ker
    ext a
    have hMa : (0 : ℚ) = (D : ℚ) * α a := by
      have := hM 0 a; dsimp [z] at hz0; rw [hz0 a] at this; simpa using this
    exact (mul_eq_zero.mp hMa.symm).resolve_left hDQ_nz
  exact ⟨hLT_inj, LinearMap.injective_iff_surjective.mp hLT_inj⟩

/-- Given a surjective `4 × n` (`n ≥ 7`) integer character matrix `C` with no `ℚ`-coloop, extract a
saturated integer kernel basis `u' : Fin (n - 4) → Fin n → ℤ` whose rows lie in `ker_ℤ(C)`, whose
columns are all nonzero, and whose mod-`5` columns span `(Fin (n - 4) → ZMod 5)`. -/
private lemma saturated_kernel_basis_four {n : ℕ} (hn7 : 7 ≤ n)
    (C : Fin 4 → Fin n → ℤ)
    (hsurj : Function.Surjective (intMatVec C))
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 4 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 4, lam s * (C s l : ℚ)) = if l = j then 1 else 0) :
    ∃ u' : Fin (n - 4) → Fin n → ℤ,
      (∀ r : Fin (n - 4), intMatVec C (u' r) = 0) ∧
      (∀ j : Fin n, ∃ r : Fin (n - 4), u' r j ≠ 0) ∧
      Submodule.span (ZMod 5)
        (Set.range (fun j : Fin n ↦ fun r : Fin (n - 4) ↦ (u' r j : ZMod 5))) = ⊤ := by
  let N : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {z | intMatVec C z = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change intMatVec C (a + b) = 0
        ext s
        have ha_s := congrArg (fun f ↦ f s) ha
        have hb_s := congrArg (fun f ↦ f s) hb
        dsimp [intMatVec] at ha_s hb_s ⊢
        simp [mul_add, Finset.sum_add_distrib, ha_s, hb_s]
      zero_mem' := by change intMatVec C 0 = 0; ext s; simp [intMatVec]
      smul_mem' := fun c {a} ha ↦ by
        change intMatVec C (c • a) = 0
        ext s
        have ha_s := congrArg (fun f ↦ f s) ha
        dsimp [intMatVec] at ha_s ⊢
        calc
          ∑ j : Fin n, C s j * (c * a j) = c * ∑ j : Fin n, C s j * a j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [ha_s, mul_zero] }
  have hN_sat : IsSaturatedIntSubmodule N := by
    intro c z hc hcz
    change intMatVec C z = 0
    ext s
    have hcs := congrArg (fun f ↦ f s) hcz
    dsimp [intMatVec] at hcs ⊢
    have hmul : c * (∑ j : Fin n, C s j * z j) = 0 := by
      calc
        c * (∑ j : Fin n, C s j * z j) = ∑ j : Fin n, C s j * (c * z j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := hcs
    exact (mul_eq_zero.mp hmul).resolve_left hc
  rcases exists_basis_of_saturated N hN_sat with ⟨k', hk'n, bN, hN_eq⟩
  let u0 : Fin k' → Fin n → ℤ := fun r ↦ bN (Fin.castLE hk'n r)
  have hu0_ker : ∀ r : Fin k', intMatVec C (u0 r) = 0 := by
    intro r
    have hmem : u0 r ∈ N := by rw [hN_eq]; exact Submodule.subset_span ⟨r, rfl⟩
    exact hmem
  have hu0_liQ : LinearIndependent ℚ (fun r : Fin k' ↦ fun j : Fin n ↦ (u0 r j : ℚ)) := by
    have hbQ := (fieldBasisOfIntBasis ℚ bN).linearIndependent.comp _ (Fin.castLE_injective hk'n)
    have heq : ((fieldBasisOfIntBasis ℚ bN : Fin n → Fin n → ℚ) ∘ Fin.castLE hk'n) =
        (fun r : Fin k' ↦ fun j : Fin n ↦ (u0 r j : ℚ)) := by
      ext r j; simp [u0]
    rwa [heq] at hbQ
  let LC : (Fin n → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := fun v s ↦ ∑ j : Fin n, (C s j : ℚ) * v j
      map_add' := fun x y ↦ by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext s; simp [Finset.mul_sum, mul_left_comm] }
  have hLC_top : LinearMap.range LC = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    choose z hz using fun s : Fin 4 ↦ hsurj (Pi.single s 1)
    refine ⟨fun j ↦ ∑ s : Fin 4, y s * (z s j : ℚ), ?_⟩
    ext s'
    dsimp [LC]
    calc
      ∑ j : Fin n, (C s' j : ℚ) * (∑ s : Fin 4, y s * (z s j : ℚ))
        = ∑ s : Fin 4, y s * (∑ j : Fin n, (C s' j : ℚ) * (z s j : ℚ)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = y s' := by
          have hid : ∀ s : Fin 4,
              (∑ j : Fin n, (C s' j : ℚ) * (z s j : ℚ)) = if s = s' then 1 else 0 := by
            intro s
            have hZ : intMatVec C (z s) s' = (Pi.single s (1 : ℤ) : Fin 4 → ℤ) s' :=
              congrArg (fun f ↦ f s') (hz s)
            dsimp [intMatVec] at hZ
            by_cases hss : s = s'
            · subst hss; simp at hZ ⊢; exact_mod_cast hZ
            · have hne : s' ≠ s := Ne.symm hss
              rw [Pi.single_eq_of_ne hne] at hZ
              simp only [hss, ↓reduceIte]
              exact_mod_cast hZ
          simp [hid]
  let u0Q : Fin k' → (Fin n → ℚ) := fun r j ↦ (u0 r j : ℚ)
  have hker_eq : LinearMap.ker LC = Submodule.span ℚ (Set.range u0Q) := by
    apply le_antisymm
    · intro v hv
      rcases clear_rat_matrix_denoms (fun (_ : Fin 1) (j : Fin n) ↦ v j) with ⟨D, M, hD_pos, hM⟩
      let z : Fin n → ℤ := M 0
      have hDQ_nz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
      have hz_N : z ∈ N := by
        change intMatVec C z = 0
        ext s
        have hvs : LC v s = 0 := congrArg (fun f ↦ f s) hv
        have hQ : ((intMatVec C z s : ℤ) : ℚ) = 0 := by
          dsimp [intMatVec, LC] at hvs ⊢
          push_cast
          calc
            ∑ j : Fin n, (C s j : ℚ) * (z j : ℚ)
              = (D : ℚ) * ∑ j : Fin n, (C s j : ℚ) * v j := by
                dsimp [z]; simp_rw [hM 0]
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = 0 := by rw [hvs, mul_zero]
        exact_mod_cast hQ
      rw [hN_eq, Submodule.mem_span_range_iff_exists_fun] at hz_N
      rcases hz_N with ⟨c, hc⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun r ↦ (c r : ℚ) / (D : ℚ), ?_⟩
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u0Q]
      have hzj := congrArg (fun f ↦ f j) hc.symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hzj
      have hzjQ : (D : ℚ) * v j = ∑ r : Fin k', (c r : ℚ) * (u0 r j : ℚ) := by
        rw [← hM 0 j]; exact_mod_cast hzj
      calc
        ∑ r : Fin k', ((c r : ℚ) / (D : ℚ)) * (u0 r j : ℚ)
          = (∑ r : Fin k', (c r : ℚ) * (u0 r j : ℚ)) / (D : ℚ) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = v j := by rw [← hzjQ, mul_div_cancel_left₀ _ hDQ_nz]
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      ext s
      dsimp [LC, u0Q]
      have hZ : intMatVec C (u0 r) s = 0 := congrArg (fun f ↦ f s) (hu0_ker r)
      dsimp [intMatVec] at hZ
      exact_mod_cast hZ
  have hk'_eq : k' = n - 4 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker LC
    have hdom : Module.finrank ℚ (Fin n → ℚ) = n := by simp
    have hcod : Module.finrank ℚ (LinearMap.range LC) = 4 := by rw [hLC_top]; simp
    have hker : Module.finrank ℚ (LinearMap.ker LC) = k' := by
      rw [hker_eq]; simpa using finrank_span_eq_card hu0_liQ
    omega
  subst hk'_eq
  refine ⟨u0, hu0_ker, ?_, ?_⟩
  · -- Every column of `u0` is nonzero (otherwise `kernel_subtorus_of_intMatrix` yields a `ℚ`-coloop):
    rcases kernel_subtorus_of_intMatrix C with ⟨k₂, u₂, _, _, hu₂_ker, _, _, horth₂⟩
    intro j₀
    by_contra hall0
    have hall0' : ∀ r : Fin (n - 4), u0 r j₀ = 0 := fun r ↦
      Classical.not_not.mp fun h ↦ hall0 ⟨r, h⟩
    have hu₂_j₀ : ∀ r₂ : Fin k₂, u₂ r₂ j₀ = 0 := by
      intro r₂
      have hmem : (fun j : Fin n ↦ (u₂ r₂ j : ℚ)) ∈ LinearMap.ker LC := by
        ext s
        dsimp [LC]
        have hZ : intMatVec C (u₂ r₂) s = 0 := congrArg (fun f ↦ f s) (hu₂_ker r₂)
        dsimp [intMatVec] at hZ
        exact_mod_cast hZ
      rw [hker_eq, Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      have hj := congrArg (fun f ↦ f j₀) hc.symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u0Q, hall0',
        Int.cast_zero, mul_zero, Finset.sum_const_zero] at hj
      exact_mod_cast hj
    have hw0 : ∀ r₂ : Fin k₂,
        (∑ j : Fin n, u₂ r₂ j * (Pi.single j₀ (1 : ℤ) : Fin n → ℤ) j) = 0 := by
      intro r₂; simp [Pi.single_apply, hu₂_j₀ r₂]
    rcases horth₂ (Pi.single j₀ 1) hw0 with ⟨μ, hμ⟩
    apply hnot_unit j₀
    refine ⟨μ, fun l ↦ ?_⟩
    have hl := (hμ l).symm
    by_cases hlj : l = j₀
    · subst hlj; simpa using hl
    · simpa [Pi.single_eq_of_ne hlj, hlj] using hl
  · -- Columns of `u0 mod 5` span `(Fin (n - 4) → ZMod 5)` via `int_basis_dual_identities bN`:
    rcases int_basis_dual_identities bN with ⟨hAB, _⟩
    rw [eq_top_iff]
    intro v _
    let w : Fin n → ZMod 5 := fun j ↦
      ∑ r' : Fin (n - 4), v r' * (bN.repr (Pi.single j 1) (Fin.castLE hk'n r') : ZMod 5)
    have hv_eq : v = ∑ j : Fin n, w j • (fun r : Fin (n - 4) ↦ (u0 r j : ZMod 5)) := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [w, u0]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ r' : Fin (n - 4),
          (∑ j : Fin n, v r' *
            (bN.repr (Pi.single j 1) (Fin.castLE hk'n r') : ZMod 5) *
            (bN (Fin.castLE hk'n r) j : ZMod 5)) =
          v r' * (if r = r' then 1 else 0) := by
        intro r'
        calc
          ∑ j : Fin n, v r' *
              (bN.repr (Pi.single j 1) (Fin.castLE hk'n r') : ZMod 5) *
              (bN (Fin.castLE hk'n r) j : ZMod 5)
            = v r' * ∑ j : Fin n,
                (bN.repr (Pi.single j 1) (Fin.castLE hk'n r') : ZMod 5) *
                (bN (Fin.castLE hk'n r) j : ZMod 5) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = v r' * (if r = r' then 1 else 0) := by
              congr 1
              have hZ := congrArg (fun x : ℤ ↦ (x : ZMod 5))
                (hAB (Fin.castLE hk'n r) (Fin.castLE hk'n r'))
              push_cast at hZ
              rw [hZ]
              by_cases hrr : r = r'
              · subst hrr; simp
              · have hne : Fin.castLE hk'n r ≠ Fin.castLE hk'n r' :=
                  fun h ↦ hrr (Fin.castLE_injective hk'n h)
                simp only [hrr, hne, ↓reduceIte]
      simp_rw [hterm]
      simp
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma fifth_le_distInt_mul_fifth {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * (1 / 5 : ℝ)) := by
  have h01 : ∀ {x : ℝ}, 0 ≤ x → x < 1 → distInt x = min x (1 - x) := by
    intro x h0 h1
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    unfold distInt; rw [Int.fract, hfl]; simp
  interval_cases m <;>
    (push_cast; rw [h01 (by norm_num) (by norm_num)]; norm_num)

private lemma distInt_mul_int_eq_natAbs (t : ℝ) (v : ℤ) :
    distInt (t * (v : ℝ)) = distInt (t * ((v.natAbs : ℕ) : ℝ)) := by
  rcases Int.natAbs_eq v with hv | hv
  · have hvR : (v : ℝ) = ((v.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_natCast]; exact congrArg Int.cast hv
    rw [hvR]
  · have hvR : (v : ℝ) = -((v.natAbs : ℕ) : ℝ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg Int.cast hv
    rw [hvR]
    have : t * -((v.natAbs : ℕ) : ℝ) = -(t * ((v.natAbs : ℕ) : ℝ)) := by ring
    rw [this, distInt_neg]

/-- For `s = 2` nonzero rational rows `A : Fin 2 → Fin k → ℚ` (`k ≥ 3`), find two distinct basis
indices `σ₀ ≠ σ₁ : Fin k` and a real vector `ψ : Fin k → ℝ` supported on `{σ₀, σ₁}` such that
`1 / 5 ≤ distInt (5 * ∑ a, (A d a : ℝ) * ψ a)` for `d = 0, 1`. -/
private lemma exists_psi_for_s2 {k : ℕ} (hk3 : 3 ≤ k)
    (A : Fin 2 → Fin k → ℚ) (hA_nz : ∀ d : Fin 2, ∃ a : Fin k, A d a ≠ 0) :
    ∃ (σ₀ σ₁ : Fin k) (ψ : Fin k → ℝ),
      σ₀ ≠ σ₁ ∧
      (∀ a : Fin k, a ≠ σ₀ → a ≠ σ₁ → ψ a = 0) ∧
      (∀ d : Fin 2, (1 : ℝ) / 5 ≤ distInt (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a)) := by
  rcases hA_nz 0 with ⟨a₀, ha₀⟩
  rcases hA_nz 1 with ⟨a₁, ha₁⟩
  have hex_σ₁ : ∃ σ₁ : Fin k, a₀ ≠ σ₁ ∧ (A 1 a₀ ≠ 0 ∨ A 1 σ₁ ≠ 0) := by
    by_cases h10 : a₁ = a₀
    · subst h10
      have hpos : 0 < ((Finset.univ : Finset (Fin k)).erase a₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ, Fintype.card_fin]
        omega
      rcases Finset.card_pos.mp hpos with ⟨σ₁, hσ₁⟩
      exact ⟨σ₁, (Finset.mem_erase.mp hσ₁).1.symm, Or.inl ha₁⟩
    · exact ⟨a₁, Ne.symm h10, Or.inr ha₁⟩
  rcases hex_σ₁ with ⟨σ₁, h01, h1_ok⟩
  let σ : Fin 2 → Fin k := ![a₀, σ₁]
  let B : Fin 2 → Fin 2 → ℚ := fun d b ↦ A d (σ b)
  rcases clear_rat_matrix_denoms B with ⟨D, M, hD_pos, hM⟩
  have hD_nz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hMT_col : ∀ d : Fin 2, ∃ b : Fin 2, M d b ≠ 0 := by
    intro d
    have hcell : ∀ b : Fin 2, A d (σ b) ≠ 0 → M d b ≠ 0 := by
      intro b hb h0
      have := hM d b; rw [h0] at this; dsimp [B] at this
      exact hb ((mul_eq_zero.mp this.symm).resolve_left hD_nz)
    fin_cases d
    · exact ⟨0, hcell 0 ha₀⟩
    · rcases h1_ok with h | h
      · exact ⟨0, hcell 0 h⟩
      · exact ⟨1, hcell 1 h⟩
  rcases exists_linear_comb_all_nonzero (fun b d ↦ M d b) hMT_col with ⟨c, hc_nz⟩
  let V : Fin 2 → ℤ := fun d ↦ ∑ b : Fin 2, c b * M d b
  have hV0 : 0 < (V 0).natAbs := Int.natAbs_pos.mpr (hc_nz 0)
  have hV1 : 0 < (V 1).natAbs := Int.natAbs_pos.mpr (hc_nz 1)
  rcases lonely_runner_two_nat hV0 hV1 with ⟨t₀, ht₀0, ht₀1⟩
  let ψ : Fin k → ℝ := fun a ↦
    if a = a₀ then (D : ℝ) * t₀ * (c 0 : ℝ) / 5
    else if a = σ₁ then (D : ℝ) * t₀ * (c 1 : ℝ) / 5
    else 0
  refine ⟨a₀, σ₁, ψ, h01, ?_, ?_⟩
  · intro a ha0 ha1; dsimp [ψ]; simp only [ha0, ha1, ↓reduceIte]
  · intro d
    have hsum : 5 * (∑ a : Fin k, (A d a : ℝ) * ψ a) = t₀ * (V d : ℝ) := by
      have hm0 : a₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ a₀
      have hm1 : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase a₀ :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
      rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1]
      have hψ0 : ψ a₀ = (D : ℝ) * t₀ * (c 0 : ℝ) / 5 := by dsimp [ψ]; simp
      have hψ1 : ψ σ₁ = (D : ℝ) * t₀ * (c 1 : ℝ) / 5 := by dsimp [ψ]; simp [h01.symm]
      have hrest : (∑ a ∈ (Finset.univ.erase a₀).erase σ₁, (A d a : ℝ) * ψ a) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have ha1 : a ≠ σ₁ := (Finset.mem_erase.mp ha).1
        have ha0 : a ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        dsimp [ψ]; simp [ha0, ha1]
      rw [hψ0, hψ1, hrest, add_zero]
      have hM0R : ((M d 0 : ℤ) : ℝ) = (D : ℝ) * (A d a₀ : ℝ) := by
        have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM d 0); push_cast at this; simpa [B, σ] using this
      have hM1R : ((M d 1 : ℤ) : ℝ) = (D : ℝ) * (A d σ₁ : ℝ) := by
        have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM d 1); push_cast at this; simpa [B, σ] using this
      dsimp [V]
      rw [Fin.sum_univ_two]
      push_cast
      rw [hM0R, hM1R]
      ring
    rw [hsum, distInt_mul_int_eq_natAbs]
    fin_cases d
    · exact le_trans (by norm_num) ht₀0
    · exact le_trans (by norm_num) ht₀1

/-- For `s = 3` nonzero rational rows `A : Fin 3 → Fin k → ℚ` (`k ≥ 3`), find three distinct basis
indices `σ₀, σ₁, σ₂ : Fin k` (`σ₀ ≠ σ₁`) and a real vector `ψ : Fin k → ℝ` supported on
`{σ₀, σ₁, σ₂}` such that `1 / 5 ≤ distInt (5 * ∑ a, (A d a : ℝ) * ψ a)` for `d = 0, 1, 2`. -/
private lemma exists_psi_for_s3 {k : ℕ} (hk3 : 3 ≤ k)
    (A : Fin 3 → Fin k → ℚ) (hA_nz : ∀ d : Fin 3, ∃ a : Fin k, A d a ≠ 0) :
    ∃ (σ₀ σ₁ σ₂ : Fin k) (ψ : Fin k → ℝ),
      σ₀ ≠ σ₁ ∧
      (∀ a : Fin k, a ≠ σ₀ → a ≠ σ₁ → a ≠ σ₂ → ψ a = 0) ∧
      (∀ d : Fin 3, (1 : ℝ) / 5 ≤ distInt (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a)) := by
  rcases hA_nz 0 with ⟨σ₀, hA0⟩
  rcases hA_nz 1 with ⟨a₁, hA1⟩
  rcases hA_nz 2 with ⟨a₂, hA2⟩
  have hex_σ₁ : ∃ σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀,
      A 1 σ₀ ≠ 0 ∨ A 1 σ₁ ≠ 0 := by
    by_cases h10 : a₁ = σ₀
    · subst h10
      have hpos : 0 < ((Finset.univ : Finset (Fin k)).erase a₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ, Fintype.card_fin]
        omega
      rcases Finset.card_pos.mp hpos with ⟨σ₁, hσ₁⟩
      exact ⟨σ₁, hσ₁, Or.inl hA1⟩
    · exact ⟨a₁, Finset.mem_erase.mpr ⟨h10, Finset.mem_univ a₁⟩, Or.inr hA1⟩
  rcases hex_σ₁ with ⟨σ₁, hσ₁_mem, h1_ok⟩
  have h01 : σ₀ ≠ σ₁ := (Finset.mem_erase.mp hσ₁_mem).1.symm
  have hex_σ₂ : ∃ σ₂ ∈ ((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁,
      A 2 σ₀ ≠ 0 ∨ A 2 σ₁ ≠ 0 ∨ A 2 σ₂ ≠ 0 := by
    by_cases h2_in : a₂ = σ₀ ∨ a₂ = σ₁
    · have hpos : 0 < (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).card := by
        rw [Finset.card_erase_of_mem hσ₁_mem, Finset.card_erase_of_mem (Finset.mem_univ σ₀),
          Finset.card_univ, Fintype.card_fin]
        omega
      rcases Finset.card_pos.mp hpos with ⟨σ₂, hσ₂⟩
      rcases h2_in with rfl | rfl
      · exact ⟨σ₂, hσ₂, Or.inl hA2⟩
      · exact ⟨σ₂, hσ₂, Or.inr (Or.inl hA2)⟩
    · have ha₂0 : a₂ ≠ σ₀ := fun h ↦ h2_in (Or.inl h)
      have ha₂1 : a₂ ≠ σ₁ := fun h ↦ h2_in (Or.inr h)
      exact ⟨a₂, Finset.mem_erase.mpr ⟨ha₂1, Finset.mem_erase.mpr ⟨ha₂0, Finset.mem_univ a₂⟩⟩,
        Or.inr (Or.inr hA2)⟩
  rcases hex_σ₂ with ⟨σ₂, hσ₂_mem, h2_ok⟩
  have h21 : σ₂ ≠ σ₁ := (Finset.mem_erase.mp hσ₂_mem).1
  have h20 : σ₂ ≠ σ₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ₂_mem).2).1
  let σ : Fin 3 → Fin k := ![σ₀, σ₁, σ₂]
  let B : Fin 3 → Fin 3 → ℚ := fun d b ↦ A d (σ b)
  rcases clear_rat_matrix_denoms B with ⟨D, M, hD_pos, hM⟩
  have hD_nz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hMT_col : ∀ d : Fin 3, ∃ b : Fin 3, M d b ≠ 0 := by
    intro d
    have hcell : ∀ b : Fin 3, A d (σ b) ≠ 0 → M d b ≠ 0 := by
      intro b hb h0
      have := hM d b; rw [h0] at this; dsimp [B] at this
      exact hb ((mul_eq_zero.mp this.symm).resolve_left hD_nz)
    fin_cases d
    · exact ⟨0, hcell 0 hA0⟩
    · rcases h1_ok with h | h
      · exact ⟨0, hcell 0 h⟩
      · exact ⟨1, hcell 1 h⟩
    · rcases h2_ok with h | h | h
      · exact ⟨0, hcell 0 h⟩
      · exact ⟨1, hcell 1 h⟩
      · exact ⟨2, hcell 2 h⟩
  rcases exists_linear_comb_all_nonzero (fun b d ↦ M d b) hMT_col with ⟨c, hc_nz⟩
  let V : Fin 3 → ℤ := fun d ↦ ∑ b : Fin 3, c b * M d b
  have hV0 : 0 < (V 0).natAbs := Int.natAbs_pos.mpr (hc_nz 0)
  have hV1 : 0 < (V 1).natAbs := Int.natAbs_pos.mpr (hc_nz 1)
  have hV2 : 0 < (V 2).natAbs := Int.natAbs_pos.mpr (hc_nz 2)
  rcases lonely_runner_three_nat hV0 hV1 hV2 with ⟨t₀, ht₀0, ht₀1, ht₀2⟩
  let ψ : Fin k → ℝ := fun a ↦
    if a = σ₀ then (D : ℝ) * t₀ * (c 0 : ℝ) / 5
    else if a = σ₁ then (D : ℝ) * t₀ * (c 1 : ℝ) / 5
    else if a = σ₂ then (D : ℝ) * t₀ * (c 2 : ℝ) / 5
    else 0
  refine ⟨σ₀, σ₁, σ₂, ψ, h01, ?_, ?_⟩
  · intro a ha0 ha1 ha2; dsimp [ψ]; simp only [ha0, ha1, ha2, ↓reduceIte]
  · intro d
    have hsum : 5 * (∑ a : Fin k, (A d a : ℝ) * ψ a) = t₀ * (V d : ℝ) := by
      have hm0 : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
      rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hσ₁_mem,
        ← Finset.add_sum_erase _ _ hσ₂_mem]
      have hψ0 : ψ σ₀ = (D : ℝ) * t₀ * (c 0 : ℝ) / 5 := by dsimp [ψ]; simp
      have hψ1 : ψ σ₁ = (D : ℝ) * t₀ * (c 1 : ℝ) / 5 := by dsimp [ψ]; simp [h01.symm]
      have hψ2 : ψ σ₂ = (D : ℝ) * t₀ * (c 2 : ℝ) / 5 := by dsimp [ψ]; simp [h20, h21]
      have hrest : (∑ a ∈ ((Finset.univ.erase σ₀).erase σ₁).erase σ₂, (A d a : ℝ) * ψ a) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have ha2 : a ≠ σ₂ := (Finset.mem_erase.mp ha).1
        have ha1 : a ≠ σ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        have ha0 : a ≠ σ₀ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
        dsimp [ψ]; simp [ha0, ha1, ha2]
      rw [hψ0, hψ1, hψ2, hrest, add_zero]
      have hM0R : ((M d 0 : ℤ) : ℝ) = (D : ℝ) * (A d σ₀ : ℝ) := by
        have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM d 0); push_cast at this; simpa [B, σ] using this
      have hM1R : ((M d 1 : ℤ) : ℝ) = (D : ℝ) * (A d σ₁ : ℝ) := by
        have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM d 1); push_cast at this; simpa [B, σ] using this
      have hM2R : ((M d 2 : ℤ) : ℝ) = (D : ℝ) * (A d σ₂ : ℝ) := by
        have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM d 2); push_cast at this; simpa [B, σ] using this
      dsimp [V]
      rw [Fin.sum_univ_three]
      push_cast
      rw [hM0R, hM1R, hM2R]
      ring
    rw [hsum, distInt_mul_int_eq_natAbs]
    fin_cases d
    · exact le_trans (by norm_num) ht₀0
    · exact le_trans (by norm_num) ht₀1
    · exact le_trans (by norm_num) ht₀2

/-- **Character-Matrix Form of the Codimension-Four `1 / 5` Loneliness Theorem (`∀ n ≥ 7`)**:
every surjective `4 × n` (`n ≥ 7`) integer character matrix `C` with no zero column and no
`ℚ`-coloop admits a point `x ∈ charSubtorus C` with `1 / 5 ≤ distInt (x j)` for all `j : Fin n`. -/
lemma exists_fifth_point_of_charMatrix_four {n : ℕ} (hn7 : 7 ≤ n)
    (C : Fin 4 → Fin n → ℤ)
    (hsurj : Function.Surjective (intMatVec C))
    (hnz_col : ∀ j : Fin n, (fun s : Fin 4 ↦ C s j) ≠ 0)
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 4 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 4, lam s * (C s l : ℚ)) = if l = j then 1 else 0) :
    ∃ x ∈ charSubtorus C, ∀ j : Fin n, 1 / 5 ≤ distInt (x j) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  -- Step 1: If any column vanishes modulo `5`, apply `exists_fifth_point_of_mod5_zero_col`:
  by_cases hex0_mod5 : ∃ j₀ : Fin n, ∀ s : Fin 4, (C s j₀ : ZMod 5) = 0
  · rcases hex0_mod5 with ⟨j₀, hj₀_mod5⟩
    have hn_eq : (n - 1) + 1 = n := by omega
    let eC : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq
    let C1 : Fin 4 → Fin ((n - 1) + 1) → ℤ := fun s j ↦ C s (eC j)
    have hnz1 : ∀ j : Fin ((n - 1) + 1), (fun s : Fin 4 ↦ C1 s j) ≠ 0 :=
      fun j ↦ hnz_col (eC j)
    have hnot1 : ∀ j : Fin ((n - 1) + 1),
        ¬ ∃ lam : Fin 4 → ℚ, ∀ l : Fin ((n - 1) + 1),
          (∑ s : Fin 4, lam s * (C1 s l : ℚ)) = if l = j then 1 else 0 := by
      intro j ⟨lam, hlam⟩
      apply hnot_unit (eC j)
      refine ⟨lam, fun l0 ↦ ?_⟩
      have hl := hlam (eC.symm l0)
      dsimp [C1] at hl
      rw [eC.apply_symm_apply] at hl
      by_cases h : l0 = eC j
      · subst h; simpa using hl
      · have hne : eC.symm l0 ≠ j := fun h' ↦ h (by rw [← h', eC.apply_symm_apply])
        simpa [h, hne] using hl
    rcases exists_fifth_point_of_mod5_zero_col (by omega : 0 < n - 1) C1 hnz1 hnot1
        (eC.symm j₀) (fun s ↦ by dsimp [C1]; rw [eC.apply_symm_apply]; exact hj₀_mod5 s) with
      ⟨x1, hx1_mem, hx1_dist⟩
    refine ⟨fun j0 ↦ x1 (eC.symm j0), ?_, fun j0 ↦ hx1_dist (eC.symm j0)⟩
    intro s
    rcases hx1_mem s with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hsum : (∑ j0 : Fin n, (C s j0 : ℝ) * x1 (eC.symm j0)) =
        ∑ j : Fin ((n - 1) + 1), (C1 s j : ℝ) * x1 j := by
      symm
      refine Fintype.sum_equiv eC _ _ fun j ↦ ?_
      dsimp [C1]; rw [eC.symm_apply_apply]
    rw [hsum, hz]
  -- Step 2: Every column of `C` is nonzero mod `5`; build saturated integer kernel basis `u'`:
  have hnz_mod5 : ∀ j : Fin n, ∃ s : Fin 4, (C s j : ZMod 5) ≠ 0 := by
    intro j
    by_contra hall0
    exact hex0_mod5 ⟨j, fun s ↦ Classical.not_not.mp fun hs ↦ hall0 ⟨s, hs⟩⟩
  rcases saturated_kernel_basis_four hn7 C hsurj hnot_unit with
    ⟨u', hu'_ker, hu'_col_nz, hspan5_top⟩
  let k : ℕ := n - 4
  have hk3 : 3 ≤ k := by omega
  let col5 : Fin n → (Fin k → ZMod 5) := fun j r ↦ (u' r j : ZMod 5)
  let Sdiv5 : Finset (Fin n) := Finset.univ.filter (fun j ↦ col5 j = 0)
  let Snz : Finset (Fin n) := Finset.univ.filter (fun j ↦ col5 j ≠ 0)
  -- Step 3: If `Sdiv5 = ∅` (`s = 0`), `C` has no `𝔽_5`-coloop:
  by_cases hdiv5_empty : Sdiv5 = ∅
  · apply loneliness_ge_fifth_of_no_f5_coloop hn7 C hsurj hnz_mod5
    intro j₀ ⟨y, hy⟩
    have hcol0 : col5 j₀ = 0 := by
      ext r
      have h1 : col5 j₀ r = ∑ j : Fin n, (if j = j₀ then (1 : ZMod 5) else 0) * col5 j r := by
        simp
      rw [h1]
      simp_rw [← hy]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have horth : (∑ j : Fin n, (C s j : ZMod 5) * col5 j r) = 0 := by
        have hZ := congrArg (fun x : ℤ ↦ (x : ZMod 5))
          (congrArg (fun f ↦ f s) (hu'_ker r))
        dsimp [intMatVec] at hZ
        push_cast at hZ
        simpa [col5] using hZ
      calc
        ∑ j : Fin n, y s * (C s j : ZMod 5) * col5 j r
          = y s * ∑ j : Fin n, (C s j : ZMod 5) * col5 j r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [horth, mul_zero]
    have hmem : j₀ ∈ Sdiv5 := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hcol0⟩
    rw [hdiv5_empty] at hmem
    exact Finset.notMem_empty j₀ hmem
  -- Step 4: `s = Sdiv5.card ≥ 1`; extract `𝔽_5`-basis `bF` from `col5 '' Snz`:
  have hs_pos : 0 < Sdiv5.card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hdiv5_empty)
  have hspan_snz : Submodule.span (ZMod 5) (col5 '' (Snz : Set (Fin n))) = ⊤ := by
    rw [eq_top_iff, ← hspan5_top, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj0 : col5 j = 0
    · change col5 j ∈ _; rw [hj0]; exact Submodule.zero_mem _
    · apply Submodule.subset_span
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩), rfl⟩
  rcases exists_linearIndependent (ZMod 5) (col5 '' (Snz : Set (Fin n))) with
    ⟨b, hb_sub, hb_span, hb_lin⟩
  rw [hspan_snz] at hb_span
  have : Finite b := Set.toFinite b
  cases nonempty_fintype b
  let bBasis0 : Basis b (ZMod 5) (Fin k → ZMod 5) :=
    Basis.mk hb_lin (by rw [Subtype.range_coe, hb_span])
  have hcard_b : Fintype.card b = k := by
    have hfr := Module.finrank_eq_card_basis bBasis0
    rw [Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let eb : b ≃ Fin k := Fintype.equivFinOfCardEq hcard_b
  let bF : Basis (Fin k) (ZMod 5) (Fin k → ZMod 5) := bBasis0.reindex eb
  have hbF_mem : ∀ a : Fin k, ∃ j ∈ Snz, col5 j = bF a := by
    intro a
    have hmem : ((eb.symm a) : Fin k → ZMod 5) ∈ col5 '' (Snz : Set (Fin n)) :=
      hb_sub (eb.symm a).2
    rcases hmem with ⟨j, hjSnz, hj_eq⟩
    exact ⟨j, Finset.mem_coe.mp hjSnz, by simpa [bF, bBasis0] using hj_eq⟩
  choose ιB hιB_snz hιB_eq using hbF_mem
  have hιB_inj : Function.Injective ιB := by
    intro a1 a2 heq
    have hbeq : bF a1 = bF a2 := by rw [← hιB_eq a1, ← hιB_eq a2, heq]
    have hr := congrArg (fun v ↦ bF.repr v a1) hbeq
    rw [bF.repr_self] at hr
    by_contra hne
    rw [bF.repr_self] at hr
    simp [hne] at hr
  let SB : Finset (Fin n) := Finset.univ.image ιB
  have hSB_sub_Snz : SB ⊆ Snz := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
    exact hιB_snz a
  have hSB_card : SB.card = k := by
    dsimp [SB]; rw [Finset.card_image_of_injective _ hιB_inj, Finset.card_fin]
  let Srem : Finset (Fin n) := Snz \ SB
  have hpart_snz : Sdiv5 ∪ Snz = Finset.univ ∧ Disjoint Sdiv5 Snz := by
    constructor
    · ext j; simp only [Sdiv5, Snz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em (col5 j = 0)
    · rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hSnz_card : Sdiv5.card + Snz.card = n := by
    have := Finset.card_union_of_disjoint hpart_snz.2
    rw [hpart_snz.1, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hSrem_card_eq : Srem.card + Sdiv5.card = 4 := by
    have h1 : Srem.card + SB.card = Snz.card := Finset.card_sdiff_add_card_eq_card hSB_sub_Snz
    rw [hSB_card] at h1
    omega
  let s_cnt : ℕ := Sdiv5.card
  let m_rem : ℕ := Srem.card
  let eD : Fin s_cnt ≃ Sdiv5 := (Fintype.equivFinOfCardEq (Fintype.card_coe Sdiv5)).symm
  let ιD : Fin s_cnt → Fin n := fun d ↦ (eD d).1
  let eR : Fin m_rem ≃ Srem := (Fintype.equivFinOfCardEq (Fintype.card_coe Srem)).symm
  let ιR : Fin m_rem → Fin n := fun i ↦ (eR i).1
  let R : Fin m_rem → Fin k → ZMod 5 := fun i a ↦ bF.repr (col5 (ιR i)) a
  have hR_row : ∀ i : Fin m_rem, ∃ a : Fin k, R i a ≠ 0 := by
    intro i
    by_contra hall0
    have hall0' : ∀ a : Fin k, R i a = 0 := fun a ↦
      Classical.not_not.mp fun h ↦ hall0 ⟨a, h⟩
    have hrepr0 : bF.repr (col5 (ιR i)) = 0 := by ext a; exact hall0' a
    have hcol0 : col5 (ιR i) = 0 := bF.repr.injective (by simpa using hrepr0)
    have hsnz : ιR i ∈ Snz := (Finset.mem_sdiff.mp (eR i).2).1
    exact (Finset.mem_filter.mp hsnz).2 hcol0
  have hR_col : ∀ a₀ : Fin k, ∃ i : Fin m_rem, R i a₀ ≠ 0 := by
    intro a₀
    by_contra hall0
    have hall0' : ∀ i : Fin m_rem, R i a₀ = 0 := fun i ↦
      Classical.not_not.mp fun h ↦ hall0 ⟨i, h⟩
    let fa₀ : (Fin k → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
      (Finsupp.lapply a₀).comp bF.repr.toLinearMap
    let c : Fin k → ZMod 5 := fun r ↦ fa₀ (Pi.single r 1)
    have hfa₀_eq : ∀ v : Fin k → ZMod 5, (∑ r : Fin k, c r * v r) = bF.repr v a₀ := by
      intro v
      have hv : v = ∑ r : Fin k, v r • Pi.single r (1 : ZMod 5) := by
        ext r; simp [Pi.single_apply]
      conv_rhs => rw [← show fa₀ v = bF.repr v a₀ from rfl, hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul]; dsimp [c]; ring
    have hunit5 : ∀ j : Fin n,
        (∑ r : Fin k, c r * col5 j r) = if j = ιB a₀ then 1 else 0 := by
      intro j
      rw [hfa₀_eq (col5 j)]
      by_cases hjdiv : col5 j = 0
      · have hne : j ≠ ιB a₀ := fun h ↦
          (Finset.mem_filter.mp (hιB_snz a₀)).2 (by rwa [← h])
        rw [hjdiv, map_zero]; simp [hne]
      · have hjsnz : j ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdiv⟩
        by_cases hjSB : j ∈ SB
        · rcases Finset.mem_image.mp hjSB with ⟨a, _, rfl⟩
          rw [hιB_eq a, bF.repr_self]
          by_cases ha : a = a₀
          · subst ha; simp
          · have hne : ιB a ≠ ιB a₀ := fun h ↦ ha (hιB_inj h)
            simp [ha, hne]
        · have hjrem : j ∈ Srem := Finset.mem_sdiff.mpr ⟨hjsnz, hjSB⟩
          let i : Fin m_rem := eR.symm ⟨j, hjrem⟩
          have hi_eq : ιR i = j := by dsimp [ιR, i]; simp
          have hne : j ≠ ιB a₀ := fun h ↦
            hjSB (h ▸ Finset.mem_image_of_mem ιB (Finset.mem_univ a₀))
          simp only [hne, ↓reduceIte]
          rw [← hi_eq]
          exact hall0' i
    rcases hnz_mod5 (ιB a₀) with ⟨s₀, hs₀_nz⟩
    apply hs₀_nz
    have hsum0 : (C s₀ (ιB a₀) : ZMod 5) =
        ∑ j : Fin n, (C s₀ j : ZMod 5) * (if j = ιB a₀ then 1 else 0) := by
      simp
    rw [hsum0]
    simp_rw [← hunit5, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have horth : (∑ j : Fin n, (C s₀ j : ZMod 5) * col5 j r) = 0 := by
      have hZ := congrArg (fun x : ℤ ↦ (x : ZMod 5))
        (congrArg (fun f ↦ f s₀) (hu'_ker r))
      dsimp [intMatVec] at hZ; push_cast at hZ; simpa [col5] using hZ
    calc
      ∑ j : Fin n, (C s₀ j : ZMod 5) * (c r * col5 j r)
        = c r * ∑ j : Fin n, (C s₀ j : ZMod 5) * col5 j r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [horth, mul_zero]
  have hm_rem_pos : 0 < m_rem := by
    rcases hR_col ⟨0, by omega⟩ with ⟨i, _⟩
    exact Fin.pos i
  have hs_le3 : s_cnt ≤ 3 := by omega
  -- Step 5: `5`-divisible columns `v'`, basis submatrix `P`, rational representations `A`, and `LP_ℝ`:
  have hdiv5_entry : ∀ (r : Fin k) (d : Fin s_cnt), (5 : ℤ) ∣ u' r (ιD d) := by
    intro r d
    have h0 : col5 (ιD d) = 0 := (Finset.mem_filter.mp (eD d).2).2
    have hr0 : (u' r (ιD d) : ZMod 5) = 0 := congrArg (fun f ↦ f r) h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hr0
  choose v' hv' using fun r d ↦ hdiv5_entry r d
  have hv'_col_nz : ∀ d : Fin s_cnt, ∃ r : Fin k, v' r d ≠ 0 := by
    intro d
    rcases hu'_col_nz (ιD d) with ⟨r, hr⟩
    refine ⟨r, fun h0 ↦ hr ?_⟩
    rw [hv' r d, h0, mul_zero]
  let P : Fin k → Fin k → ℤ := fun a r ↦ u' r (ιB a)
  have hP_bF : (fun a : Fin k ↦ fun r : Fin k ↦ (P a r : ZMod 5)) = bF := by
    ext a r
    have h := congrArg (fun f ↦ f r) (hιB_eq a)
    simpa [P, col5] using h
  have hP_bij : Function.Bijective
      (fun α : Fin k → ℚ ↦ fun r : Fin k ↦ ∑ a : Fin k, α a * (P a r : ℚ)) := by
    apply bijective_rat_transpose_of_zmod5_li P
    rw [hP_bF]; exact bF.linearIndependent
  choose A hA_eq using fun d : Fin s_cnt ↦ hP_bij.2 (fun r ↦ (v' r d : ℚ))
  have hA_nz : ∀ d : Fin s_cnt, ∃ a : Fin k, A d a ≠ 0 := by
    intro d
    by_contra hall0
    have hall0' : ∀ a : Fin k, A d a = 0 := fun a ↦
      Classical.not_not.mp fun h ↦ hall0 ⟨a, h⟩
    rcases hv'_col_nz d with ⟨r, hr⟩
    have h1 := congrArg (fun f ↦ f r) (hA_eq d)
    dsimp at h1
    simp [hall0'] at h1
    exact hr (by exact_mod_cast h1.symm)
  choose Q hQ_eq using fun r₀ : Fin k ↦ hP_bij.2 (Pi.single r₀ (1 : ℚ))
  let LPR : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun θ a ↦ ∑ r : Fin k, (P a r : ℝ) * θ r
      map_add' := fun x y ↦ by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext a; simp [Finset.mul_sum, mul_left_comm] }
  have hLPR_surj : Function.Surjective LPR := by
    apply LinearMap.injective_iff_surjective.mp
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro θ hθ
    ext r₀
    have hid : ∀ r : Fin k,
        (∑ a : Fin k, (Q r₀ a : ℝ) * (P a r : ℝ)) = if r = r₀ then 1 else 0 := by
      intro r
      have hQ := congrArg (fun f ↦ (f r : ℝ)) (hQ_eq r₀)
      dsimp at hQ; push_cast at hQ
      by_cases hrr : r = r₀
      · subst hrr; simpa using hQ
      · rw [Pi.single_eq_of_ne hrr] at hQ
        simpa [hrr] using hQ
    calc
      θ r₀ = ∑ r : Fin k, (if r = r₀ then (1 : ℝ) else 0) * θ r := by simp
      _ = ∑ r : Fin k, (∑ a : Fin k, (Q r₀ a : ℝ) * (P a r : ℝ)) * θ r := by simp_rw [hid]
      _ = ∑ a : Fin k, (Q r₀ a : ℝ) * (LPR θ a) := by
          dsimp [LPR]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun r _ ↦ by ring
      _ = 0 := by rw [hθ]; simp
  -- Step 6: Unified realization lemma from `(m, ψ, y)`:
  have hrealize : ∀ (m : ℕ) (ψ : Fin k → ℝ) (θ₀ : Fin k → ℝ) (y : Fin k → ZMod 5),
      LPR θ₀ = ψ →
      (∀ d : Fin s_cnt, (1 : ℝ) / 5 ≤
        distInt ((m : ℝ) * (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a))) →
      (∀ a : Fin k, (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * ψ a + ((y a).val : ℝ) / 5)) →
      (∀ i : Fin m_rem, (1 : ℝ) / 5 ≤
        distInt ((m : ℝ) * (∑ r : Fin k, θ₀ r * (u' r (ιR i) : ℝ)) +
          ((∑ a : Fin k, R i a * y a).val : ℝ) / 5)) →
      ∃ x ∈ charSubtorus C, ∀ j : Fin n, 1 / 5 ≤ distInt (x j) := by
    intro m ψ θ₀ y hθ₀ hdiv_ok hB_ok hrem_ok
    -- Right-invert `P mod 5` on `y`:
    let w5 : Fin k → ZMod 5 := fun r ↦
      ∑ a' : Fin k, y a' * bF.repr (Pi.single r 1) a'
    have hw5_P : ∀ a : Fin k, (∑ r : Fin k, (P a r : ZMod 5) * w5 r) = y a := by
      intro a
      have hbFa : bF a = ∑ r : Fin k, bF a r • Pi.single r (1 : ZMod 5) := by
        ext r; simp [Pi.single_apply]
      have hPa : ∀ r : Fin k, (P a r : ZMod 5) = bF a r := fun r ↦
        congrArg (fun f ↦ f r) (hιB_eq a)
      dsimp [w5]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ a' : Fin k,
          (∑ r : Fin k, (P a r : ZMod 5) * (y a' * bF.repr (Pi.single r 1) a')) =
          y a' * (if a = a' then 1 else 0) := by
        intro a'
        let fa' : (Fin k → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
          (Finsupp.lapply a').comp bF.repr.toLinearMap
        have hval : fa' (bF a) = if a = a' then 1 else 0 := by
          change bF.repr (bF a) a' = _
          rw [bF.repr_self]
          by_cases haa : a = a'
          · subst haa; simp
          · simp [haa]
        rw [← hval, hbFa, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, hPa r]
        change (bF a r) * (y a' * bF.repr (Pi.single r 1) a') =
          y a' * (bF a r * bF.repr (Pi.single r 1) a')
        ring
      rw [Finset.sum_congr rfl fun a' _ ↦ hterm a']
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_univ a)).elim
    let wZ : Fin k → ℤ := fun r ↦ ((w5 r).val : ℤ)
    let θ : Fin k → ℝ := fun r ↦ (m : ℝ) * θ₀ r + (wZ r : ℝ) / 5
    let x : Fin n → ℝ := fun j ↦ ∑ r : Fin k, θ r * (u' r j : ℝ)
    refine ⟨x, ?_, ?_⟩
    · intro s₀
      refine ⟨0, ?_⟩
      push_cast
      dsimp [x]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have horth : (∑ j : Fin n, (C s₀ j : ℝ) * (u' r j : ℝ)) = 0 := by
        have hZ : intMatVec C (u' r) s₀ = 0 := congrArg (fun f ↦ f s₀) (hu'_ker r)
        dsimp [intMatVec] at hZ
        exact_mod_cast hZ
      calc
        ∑ j : Fin n, (C s₀ j : ℝ) * (θ r * (u' r j : ℝ))
          = θ r * ∑ j : Fin n, (C s₀ j : ℝ) * (u' r j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [horth, mul_zero]
    · intro j
      by_cases hjdiv : col5 j = 0
      · have hjmem : j ∈ Sdiv5 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdiv⟩
        let d : Fin s_cnt := eD.symm ⟨j, hjmem⟩
        have hd_eq : ιD d = j := by dsimp [ιD, d]; simp
        rw [← hd_eq]
        have hx_div : x (ιD d) =
            (m : ℝ) * (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a) +
            ((∑ r : Fin k, wZ r * v' r d : ℤ) : ℝ) := by
          have hvR : ∀ r : Fin k, (u' r (ιD d) : ℝ) = 5 * (v' r d : ℝ) := fun r ↦ by
            rw [hv' r d]; push_cast; ring
          have hAv : (∑ r : Fin k, θ₀ r * (v' r d : ℝ)) =
              ∑ a : Fin k, (A d a : ℝ) * ψ a := by
            have hAd : ∀ r : Fin k, (v' r d : ℝ) = ∑ a : Fin k, (A d a : ℝ) * (P a r : ℝ) := by
              intro r
              have h := congrArg (fun f ↦ (f r : ℝ)) (hA_eq d)
              dsimp at h; push_cast at h; exact h.symm
            simp_rw [hAd, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hψa : LPR θ₀ a = ψ a := congrArg (fun f ↦ f a) hθ₀
            dsimp [LPR] at hψa
            rw [← hψa, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          dsimp [x, θ]
          push_cast
          calc
            ∑ r : Fin k, ((m : ℝ) * θ₀ r + (wZ r : ℝ) / 5) * (u' r (ιD d) : ℝ)
              = (m : ℝ) * (5 * ∑ r : Fin k, θ₀ r * (v' r d : ℝ)) +
                ∑ r : Fin k, (wZ r : ℝ) * (v' r d : ℝ) := by
                simp_rw [hvR, Finset.mul_sum]
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ ↦ by ring
            _ = (m : ℝ) * (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a) +
                ∑ r : Fin k, (wZ r : ℝ) * (v' r d : ℝ) := by rw [hAv]
        rw [hx_div, distInt_add_int]
        exact hdiv_ok d
      · have hjsnz : j ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdiv⟩
        by_cases hjSB : j ∈ SB
        · rcases Finset.mem_image.mp hjSB with ⟨a, _, rfl⟩
          let S_int : ℤ := ∑ r : Fin k, P a r * wZ r
          have hdvd : (5 : ℤ) ∣ (S_int - ((y a).val : ℤ)) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
            dsimp [S_int, wZ]
            push_cast
            simp only [ZMod.natCast_zmod_val]
            rw [hw5_P a, sub_self]
          rcases hdvd with ⟨q_int, hq_int⟩
          have hx_B : x (ιB a) =
              ((m : ℝ) * ψ a + ((y a).val : ℝ) / 5) + (q_int : ℝ) := by
            have hψa : LPR θ₀ a = ψ a := congrArg (fun f ↦ f a) hθ₀
            have hSR : (S_int : ℝ) - ((y a).val : ℝ) = 5 * (q_int : ℝ) := by
              exact_mod_cast hq_int
            have hsum_split : x (ιB a) = (m : ℝ) * (LPR θ₀ a) + (S_int : ℝ) / 5 := by
              dsimp [x, θ, LPR, S_int, P]
              push_cast
              rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hsum_split, hψa]
            linarith
          rw [hx_B, distInt_add_int]
          exact hB_ok a
        · have hjrem : j ∈ Srem := Finset.mem_sdiff.mpr ⟨hjsnz, hjSB⟩
          let i : Fin m_rem := eR.symm ⟨j, hjrem⟩
          have hi_eq : ιR i = j := by dsimp [ιR, i]; simp
          rw [← hi_eq]
          let S_int : ℤ := ∑ r : Fin k, u' r (ιR i) * wZ r
          let z_rem : ZMod 5 := ∑ a : Fin k, R i a * y a
          have hdvd : (5 : ℤ) ∣ (S_int - (z_rem.val : ℤ)) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
            have hcol_repr : col5 (ιR i) = ∑ a : Fin k, R i a • bF a := by
              simp [R]
            have hS_mod5 : (S_int : ZMod 5) = z_rem := by
              dsimp [S_int, wZ, z_rem]
              push_cast
              simp only [ZMod.natCast_zmod_val]
              have hu_eq : ∀ r : Fin k,
                  (u' r (ιR i) : ZMod 5) = ∑ a : Fin k, R i a * (P a r : ZMod 5) := by
                intro r
                have hr := congrArg (fun f ↦ f r) hcol_repr
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
                change col5 (ιR i) r = _
                rw [hr]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                have hPa : (P a r : ZMod 5) = bF a r :=
                  congrArg (fun f ↦ f r) (hιB_eq a)
                rw [hPa]
              simp_rw [hu_eq, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← hw5_P a, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            push_cast
            rw [hS_mod5, ZMod.natCast_zmod_val, sub_self]
          rcases hdvd with ⟨q_int, hq_int⟩
          have hx_rem : x (ιR i) =
              ((m : ℝ) * (∑ r : Fin k, θ₀ r * (u' r (ιR i) : ℝ)) +
                (z_rem.val : ℝ) / 5) + (q_int : ℝ) := by
            have hSR : (S_int : ℝ) - (z_rem.val : ℝ) = 5 * (q_int : ℝ) := by
              exact_mod_cast hq_int
            have hsum_split : x (ιR i) =
                (m : ℝ) * (∑ r : Fin k, θ₀ r * (u' r (ιR i) : ℝ)) + (S_int : ℝ) / 5 := by
              dsimp [x, θ, S_int]
              push_cast
              rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hsum_split]
            linarith
          rw [hx_rem, distInt_add_int]
          exact hrem_ok i
  -- Step 7: Dispatch `s_cnt ∈ {1, 2, 3}` (`m_rem = 4 - s_cnt ∈ {3, 2, 1}`):
  have hs_cases : s_cnt = 1 ∨ s_cnt = 2 ∨ s_cnt = 3 := by omega
  rcases hs_cases with hs1 | hs2 | hs3
  · -- `s = 1`, `m_rem = 3`:
    have hm3 : m_rem = 3 := by omega
    let d0 : Fin s_cnt := ⟨0, by omega⟩
    rcases hA_nz d0 with ⟨σ₀, hA0_nz⟩
    have hA0R_nz : (A d0 σ₀ : ℝ) ≠ 0 := by exact_mod_cast hA0_nz
    let γ₀ : ℝ := 1 / (25 * (A d0 σ₀ : ℝ))
    let ψ : Fin k → ℝ := fun a ↦ if a = σ₀ then γ₀ else 0
    rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
    let e3 : Fin 3 ≃ Fin m_rem := finCongr hm3.symm
    let R3 : Fin 3 → Fin k → ZMod 5 := fun i a ↦ R (e3 i) a
    let β3 : Fin 3 → ℝ := fun i ↦ ∑ r : Fin k, θ₀ r * (u' r (ιR (e3 i)) : ℝ)
    have hR3_row : ∀ i : Fin 3, ∃ a : Fin k, R3 i a ≠ 0 := fun i ↦ hR_row (e3 i)
    have hR3_col : ∀ a : Fin k, ∃ i : Fin 3, R3 i a ≠ 0 := by
      intro a; rcases hR_col a with ⟨i, hi⟩
      exact ⟨e3.symm i, by simpa [R3] using hi⟩
    rcases exists_f5_shift_scale_s1 hk3 σ₀ γ₀ β3 R3 hR3_row hR3_col with
      ⟨m, y, hm1, hm4, hdγ, hy_nz, hrows3⟩
    apply hrealize m ψ θ₀ y hθ₀
    · intro d
      have hd_eq : d = d0 := by ext; dsimp [d0]; omega
      rw [hd_eq]
      have hsum : 5 * (∑ a : Fin k, (A d0 a : ℝ) * ψ a) = 1 / 5 := by
        rw [Finset.sum_eq_single σ₀]
        · dsimp [ψ, γ₀]; simp only [↓reduceIte]; field_simp [hA0R_nz]; ring
        · intro a _ hne; dsimp [ψ]; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ σ₀)).elim
      rw [hsum]
      exact fifth_le_distInt_mul_fifth hm1 hm4
    · intro a
      by_cases ha : a = σ₀
      · subst ha; dsimp [ψ]; simp only [↓reduceIte]; exact hdγ
      · dsimp [ψ]; simp only [ha, ↓reduceIte, mul_zero, zero_add]
        have hynz := hy_nz a ha
        have hlt5 : (y a).val < 5 := ZMod.val_lt (y a)
        have hne0 : (y a).val ≠ 0 := fun h0 ↦ hynz ((ZMod.val_eq_zero (y a)).mp h0)
        have h1 : (1 : ℝ) ≤ ((y a).val : ℝ) := by exact_mod_cast (by omega : 1 ≤ (y a).val)
        have h4 : ((y a).val : ℝ) ≤ 4 := by exact_mod_cast (by omega : (y a).val ≤ 4)
        set u : ℝ := ((y a).val : ℝ) / 5
        have hfl : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
        unfold distInt; rw [Int.fract, hfl]; simp
        constructor <;> (dsimp [u]; linarith)
    · intro i
      have hi := hrows3 (e3.symm i)
      dsimp [β3, R3] at hi
      rw [e3.apply_symm_apply] at hi
      exact hi
  · -- `s = 2`, `m_rem = 2`:
    have hm2 : m_rem = 2 := by omega
    let eS2 : Fin 2 ≃ Fin s_cnt := finCongr hs2.symm
    let A2 : Fin 2 → Fin k → ℚ := fun d a ↦ A (eS2 d) a
    rcases exists_psi_for_s2 hk3 A2 (fun d ↦ hA_nz (eS2 d)) with
      ⟨σ₀, σ₁, ψ, h01, hψ_zero, hA2_ok⟩
    rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
    let eR2 : Fin 2 ≃ Fin m_rem := finCongr hm2.symm
    let R2 : Fin 2 → Fin k → ZMod 5 := fun i a ↦ R (eR2 i) a
    let β2 : Fin 2 → ℝ := fun i ↦ ∑ r : Fin k, θ₀ r * (u' r (ιR (eR2 i)) : ℝ)
    have hR2_row : ∀ i : Fin 2, ∃ a : Fin k, R2 i a ≠ 0 := fun i ↦ hR_row (eR2 i)
    have hR2_col : ∀ a : Fin k, ∃ i : Fin 2, R2 i a ≠ 0 := by
      intro a; rcases hR_col a with ⟨i, hi⟩
      exact ⟨eR2.symm i, by simpa [R2] using hi⟩
    rcases exists_f5_shift_s2 hk3 σ₀ σ₁ h01 ψ hψ_zero β2 R2 hR2_row hR2_col with
      ⟨y, hyB, hyR⟩
    apply hrealize 1 ψ θ₀ y hθ₀
    · intro d
      have h1mul : ((1 : ℕ) : ℝ) * (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a) =
          5 * ∑ a : Fin k, (A2 (eS2.symm d) a : ℝ) * ψ a := by
        dsimp [A2]; rw [eS2.apply_symm_apply]; push_cast; ring
      rw [h1mul]; exact hA2_ok (eS2.symm d)
    · intro a
      have h1mul : ((1 : ℕ) : ℝ) * ψ a = ψ a := by push_cast; ring
      rw [h1mul]; exact hyB a
    · intro i
      have hi := hyR (eR2.symm i)
      dsimp [β2, R2] at hi
      rw [eR2.apply_symm_apply] at hi
      have h1mul : ((1 : ℕ) : ℝ) * (∑ r : Fin k, θ₀ r * (u' r (ιR i) : ℝ)) =
          ∑ r : Fin k, θ₀ r * (u' r (ιR i) : ℝ) := by push_cast; ring
      rw [h1mul]; exact hi
  · -- `s = 3`, `m_rem = 1`:
    have hm1 : m_rem = 1 := by omega
    let eS3 : Fin 3 ≃ Fin s_cnt := finCongr hs3.symm
    let A3 : Fin 3 → Fin k → ℚ := fun d a ↦ A (eS3 d) a
    rcases exists_psi_for_s3 hk3 A3 (fun d ↦ hA_nz (eS3 d)) with
      ⟨σ₀, σ₁, σ₂, ψ, h01, hψ_zero, hA3_ok⟩
    rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
    let i0 : Fin m_rem := ⟨0, by omega⟩
    have hR0_nz : ∀ a : Fin k, R i0 a ≠ 0 := by
      intro a
      rcases hR_col a with ⟨i, hi⟩
      have hi_eq : i = i0 := by ext; dsimp [i0]; omega
      rwa [← hi_eq]
    let β0 : ℝ := ∑ r : Fin k, θ₀ r * (u' r (ιR i0) : ℝ)
    rcases exists_f5_shift_s3 σ₀ σ₁ σ₂ h01 ψ hψ_zero β0 (R i0) hR0_nz with
      ⟨y, hyB, hyR0⟩
    apply hrealize 1 ψ θ₀ y hθ₀
    · intro d
      have h1mul : ((1 : ℕ) : ℝ) * (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a) =
          5 * ∑ a : Fin k, (A3 (eS3.symm d) a : ℝ) * ψ a := by
        dsimp [A3]; rw [eS3.apply_symm_apply]; push_cast; ring
      rw [h1mul]; exact hA3_ok (eS3.symm d)
    · intro a
      have h1mul : ((1 : ℕ) : ℝ) * ψ a = ψ a := by push_cast; ring
      rw [h1mul]; exact hyB a
    · intro i
      have hi_eq : i = i0 := by ext; dsimp [i0]; omega
      rw [hi_eq]
      have h1mul : ((1 : ℕ) : ℝ) * (∑ r : Fin k, θ₀ r * (u' r (ιR i0) : ℝ)) = β0 := by
        dsimp [β0]; push_cast; ring
      rw [h1mul]; exact hyR0

/-! ### Section 3: Main Codimension-Four No-Free-Coordinate Loneliness Theorem (`∀ n ≥ 7`) -/

/-- **Theorem 1 (Sharp Codimension-Four No-Free-Coordinate Loneliness Threshold)**:
for every `n ≥ 7` and every proper `(n - 4)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` without a free
coordinate, `1 / 5 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 3 / 10`. -/
theorem no_free_coord_codim_four_loneliness_ge_fifth {n : ℕ} (hn7 : 7 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : IsSubtorusOfDim (n - 4) n U)
    (hprop : IsProperSubtorus U) (hnofree : ¬ HasFreeCoordinate U) :
    1 / 5 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 3 / 10 := by
  have hn_pos : 0 < n := by omega
  rcases exists_surjective_charMatrix_of_isSubtorusOfDim hU with
    ⟨_, C0, hC0_surj, hU_eq, hzero_free, hproper_not_unit⟩
  have hd4 : n - (n - 4) = 4 := by omega
  let eR : Fin 4 ≃ Fin (n - (n - 4)) := finCongr hd4.symm
  let C : Fin 4 → Fin n → ℤ := fun s j ↦ C0 (eR s) j
  have hsurj : Function.Surjective (intMatVec C) := by
    intro b
    rcases hC0_surj (fun s0 ↦ b (eR.symm s0)) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    ext s
    have hs := congrArg (fun f ↦ f (eR s)) hz
    dsimp [intMatVec, C] at hs ⊢
    rw [eR.symm_apply_apply] at hs
    exact hs
  have hnz_col : ∀ j : Fin n, (fun s : Fin 4 ↦ C s j) ≠ 0 := by
    intro j h0
    apply hnofree
    apply hzero_free
    refine ⟨j, fun s0 ↦ ?_⟩
    have hs : s0 = eR (eR.symm s0) := (eR.apply_symm_apply s0).symm
    rw [hs]
    exact congrArg (fun f ↦ f (eR.symm s0)) h0
  have hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 4 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 4, lam s * (C s l : ℚ)) = if l = j then 1 else 0 := by
    intro j ⟨lam, hlam⟩
    apply hproper_not_unit hprop j
    refine ⟨fun s0 ↦ lam (eR.symm s0), fun l ↦ ?_⟩
    have hsum : (∑ s0 : Fin (n - (n - 4)), lam (eR.symm s0) * (C0 s0 l : ℚ)) =
        ∑ s : Fin 4, lam s * (C s l : ℚ) := by
      symm
      refine Fintype.sum_equiv eR _ _ fun s ↦ ?_
      dsimp [C]; rw [eR.symm_apply_apply]
    rw [hsum, hlam l]
  rcases exists_fifth_point_of_charMatrix_four hn7 C hsurj hnz_col hnot_unit with
    ⟨x, hx_mem, hx_dist⟩
  have hxU : x ∈ U := by
    rw [hU_eq]
    intro s0
    rcases hx_mem (eR.symm s0) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    dsimp [C] at hz
    rwa [eR.apply_symm_apply] at hz
  have hml : 1 / 5 ≤ subtorusMaxLoneliness U :=
    (le_subtorusMaxLoneliness_iff_exists hn_pos hU).mpr ⟨x, hxU, hx_dist⟩
  have hd : subtorusCenterDist U ≤ 3 / 10 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU]; linarith
  exact ⟨hml, hd⟩

/-! ### Section 4: Sharpness (`ML = 1 / 5` for All `n ≥ 7`; Paired with `ML = 1 / 6` at `n = 6`) -/

/-- The classical `4`-runner upper bound on the circle `T_{(1, 2, 3, 4)}`: for every `t : ℝ`,
`min(‖t‖, ‖2t‖, ‖3t‖, ‖4t‖) ≤ 1 / 5`. -/
private lemma min_one_to_four_le_fifth (t : ℝ) :
    ¬ (1 / 5 < distInt t ∧ 1 / 5 < distInt (2 * t) ∧
       1 / 5 < distInt (3 * t) ∧ 1 / 5 < distInt (4 * t)) := by
  rintro ⟨h1, h2, h3, h4⟩
  let f : ℝ := Int.fract t
  have hd1 : distInt t = min f (1 - f) := rfl
  rw [hd1, lt_min_iff] at h1
  have hfl1 : 1 / 5 < f := h1.1
  have hfl2 : f < 4 / 5 := by linarith [h1.2]
  have htf : t = f + (⌊t⌋ : ℝ) := by dsimp [f]; linarith [Int.floor_add_fract t]
  have h2f : 1 / 5 < distInt (2 * f) := by
    have : 2 * t = 2 * f + ((2 * ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith [htf]
    rwa [this, distInt_add_int] at h2
  have h3f : 1 / 5 < distInt (3 * f) := by
    have : 3 * t = 3 * f + ((3 * ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith [htf]
    rwa [this, distInt_add_int] at h3
  have h4f : 1 / 5 < distInt (4 * f) := by
    have : 4 * t = 4 * f + ((4 * ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith [htf]
    rwa [this, distInt_add_int] at h4
  have habs2 : 1 / 5 < |2 * f - ((1 : ℤ) : ℝ)| :=
    lt_of_lt_of_le h2f (distInt_le_abs_sub_int (2 * f) 1)
  have habs3_1 : 1 / 5 < |3 * f - ((1 : ℤ) : ℝ)| :=
    lt_of_lt_of_le h3f (distInt_le_abs_sub_int (3 * f) 1)
  have habs3_2 : 1 / 5 < |3 * f - ((2 : ℤ) : ℝ)| :=
    lt_of_lt_of_le h3f (distInt_le_abs_sub_int (3 * f) 2)
  have habs4_1 : 1 / 5 < |4 * f - ((1 : ℤ) : ℝ)| :=
    lt_of_lt_of_le h4f (distInt_le_abs_sub_int (4 * f) 1)
  have habs4_3 : 1 / 5 < |4 * f - ((3 : ℤ) : ℝ)| :=
    lt_of_lt_of_le h4f (distInt_le_abs_sub_int (4 * f) 3)
  push_cast at habs2 habs3_1 habs3_2 habs4_1 habs4_3
  rcases lt_or_ge (2 * f - 1) 0 with h2neg | h2nn
  · rw [abs_of_neg h2neg] at habs2
    have hf_lt25 : f < 2 / 5 := by linarith
    have hf_gt310 : 3 / 10 < f := by
      rcases lt_or_ge (4 * f - 1) 0 with h4neg | h4nn
      · rw [abs_of_neg h4neg] at habs4_1; linarith
      · rw [abs_of_nonneg h4nn] at habs4_1; linarith
    have h3_near1 : |3 * f - 1| < 1 / 5 := by
      rw [abs_lt]; constructor <;> linarith
    linarith
  · rw [abs_of_nonneg h2nn] at habs2
    have hf_gt35 : 3 / 5 < f := by linarith
    have hf_lt710 : f < 7 / 10 := by
      rcases lt_or_ge (4 * f - 3) 0 with h4neg | h4nn
      · rw [abs_of_neg h4neg] at habs4_3; linarith
      · rw [abs_of_nonneg h4nn] at habs4_3; linarith
    have h3_near2 : |3 * f - 2| < 1 / 5 := by
      rw [abs_lt]; constructor <;> linarith
    linarith

private lemma not_exists_int_eq_of_Ioo_four {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ¬ ∃ m : ℤ, y = (m : ℝ) := by
  rintro ⟨m, rfl⟩
  have h0 : (0 : ℤ) < m := by exact_mod_cast hy0
  have h1 : m < (1 : ℤ) := by exact_mod_cast hy1
  omega

/-- **Theorem 2 (Sharpness of the `1 / 5` Threshold for Every `n ≥ 7`)**:
for every `n ≥ 7`, the explicit `(n - 4)`-dimensional subtorus
`U_n = T_{(1, 2, 3, 4)} × H_{(1, …, 1)} ⊆ (ℝ/ℤ)^n` is proper, has no free coordinate, and achieves
`subtorusMaxLoneliness U_n = 1 / 5` and `subtorusCenterDist U_n = 3 / 10`. -/
theorem exists_no_free_coord_codim_four_eq_fifth (n : ℕ) (hn7 : 7 ≤ n) :
    ∃ U : Set (Fin n → ℝ),
      IsSubtorusOfDim (n - 4) n U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 1 / 5 ∧
      subtorusCenterDist U = 3 / 10 := by
  let u : Fin (n - 4) → Fin n → ℤ := fun r j ↦
    if r.1 = 0 then
      if j.1 = 0 then 1 else if j.1 = 1 then 2 else if j.1 = 2 then 3 else if j.1 = 3 then 4 else 0
    else
      if j.1 = 4 then 1 else if j.1 = 4 + r.1 then -1 else 0
  let U : Set (Fin n → ℝ) := subtorusFromGenerators u
  have hli : LinearIndependent ℝ (fun r : Fin (n - 4) ↦ fun j : Fin n ↦ (u r j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα r
    have hr_bound : r.1 < n - 4 := r.2
    by_cases hr0 : r.1 = 0
    · have hj0 := congrArg (fun f ↦ f ⟨0, by omega⟩) hα
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj0
      have hsingle : (∑ s : Fin (n - 4), α s * (u s ⟨0, by omega⟩ : ℝ)) = α r := by
        rw [Finset.sum_eq_single r]
        · simp [u, hr0]
        · intro s _ hne
          have hs0 : s.1 ≠ 0 := fun h ↦ hne (Fin.ext (h.trans hr0.symm))
          have h0_ne : (0 : ℕ) ≠ 4 + s.1 := by omega
          simp [u, hs0, h0_ne]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      linarith
    · have hjr := congrArg (fun f ↦ f ⟨4 + r.1, by omega⟩) hα
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hjr
      have hsingle : (∑ s : Fin (n - 4), α s * (u s ⟨4 + r.1, by omega⟩ : ℝ)) = -α r := by
        rw [Finset.sum_eq_single r]
        · simp [u, hr0]
        · intro s _ hne
          by_cases hs0 : s.1 = 0
          · have h1 : 4 + r.1 ≠ 1 := by omega
            have h2 : 4 + r.1 ≠ 2 := by omega
            have h3 : 4 + r.1 ≠ 3 := by omega
            simp [u, hs0, h1, h2, h3]
          · have hrs : r.1 ≠ s.1 := fun h ↦ hne (Fin.ext h).symm
            simp [u, hs0, hr0, hrs]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      linarith
  have hU_dim : IsSubtorusOfDim (n - 4) n U := ⟨u, hli, rfl⟩
  have hU_prop : IsProperSubtorus U := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro j
    have hj_bound : j.1 < n := j.2
    by_cases hj0 : j.1 = 0
    · exact ⟨⟨0, by omega⟩, by simp [u, hj0]⟩
    · by_cases hj1 : j.1 = 1
      · exact ⟨⟨0, by omega⟩, by simp [u, hj1]⟩
      · by_cases hj2 : j.1 = 2
        · exact ⟨⟨0, by omega⟩, by simp [u, hj2]⟩
        · by_cases hj3 : j.1 = 3
          · exact ⟨⟨0, by omega⟩, by simp [u, hj3]⟩
          · by_cases hj4 : j.1 = 4
            · exact ⟨⟨1, by omega⟩, by simp [u, hj4]⟩
            · refine ⟨⟨j.1 - 4, by omega⟩, ?_⟩
              have hr_ne0 : j.1 - 4 ≠ 0 := by omega
              have hadd : 4 + (j.1 - 4) = j.1 := by omega
              simp [u, hr_ne0, hj4, hadd]
  have hrow0_col : ∀ (α : Fin (n - 4) → ℝ) (c : ℕ) (hc : c < 4),
      (∑ r : Fin (n - 4), α r * (u r ⟨c, by omega⟩ : ℝ)) = ((c + 1 : ℕ) : ℝ) * α ⟨0, by omega⟩ := by
    intro α c hc
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · interval_cases c <;> (simp [u]; try ring)
    · intro r _ hne
      have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hc4 : c ≠ 4 := by omega
      have hcr : c ≠ 4 + r.1 := by omega
      simp [u, hr, hc4, hcr]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hU_nofree : ¬ HasFreeCoordinate U := by
    rintro ⟨j₀, hj₀⟩
    have h0U : (0 : Fin n → ℝ) ∈ U := zero_mem_subtorusFromGenerators u
    have hpt : Function.update (0 : Fin n → ℝ) j₀ (1 / 7 : ℝ) ∈ U := hj₀ 0 h0U (1 / 7)
    rcases hpt with ⟨α, z, hxz⟩
    let r0 : Fin (n - 4) := ⟨0, by omega⟩
    have hx0 : Function.update (0 : Fin n → ℝ) j₀ (1 / 7 : ℝ) ⟨0, by omega⟩ =
        α r0 + (z ⟨0, by omega⟩ : ℝ) := by
      rw [hxz ⟨0, by omega⟩, hrow0_col α 0 (by omega)]; push_cast; ring
    have hx1 : Function.update (0 : Fin n → ℝ) j₀ (1 / 7 : ℝ) ⟨1, by omega⟩ =
        2 * α r0 + (z ⟨1, by omega⟩ : ℝ) := by
      rw [hxz ⟨1, by omega⟩, hrow0_col α 1 (by omega)]; push_cast; ring
    have hx2 : Function.update (0 : Fin n → ℝ) j₀ (1 / 7 : ℝ) ⟨2, by omega⟩ =
        3 * α r0 + (z ⟨2, by omega⟩ : ℝ) := by
      rw [hxz ⟨2, by omega⟩, hrow0_col α 2 (by omega)]; push_cast; ring
    have hx3 : Function.update (0 : Fin n → ℝ) j₀ (1 / 7 : ℝ) ⟨3, by omega⟩ =
        4 * α r0 + (z ⟨3, by omega⟩ : ℝ) := by
      rw [hxz ⟨3, by omega⟩, hrow0_col α 3 (by omega)]; push_cast; ring
    by_cases hj0_0 : j₀ = ⟨0, by omega⟩
    · subst hj0_0
      have hne1 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; norm_num at this
      simp only [Function.update_self] at hx0
      simp only [Function.update_of_ne hne1, Pi.zero_apply] at hx1
      apply not_exists_int_eq_of_Ioo_four (y := 2 / 7) (by norm_num) (by norm_num)
      refine ⟨2 * z ⟨0, by omega⟩ - z ⟨1, by omega⟩, ?_⟩
      push_cast; linarith
    · by_cases hj0_1 : j₀ = ⟨1, by omega⟩
      · subst hj0_1
        have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; norm_num at this
        simp only [Function.update_of_ne hne0, Pi.zero_apply] at hx0
        simp only [Function.update_self] at hx1
        apply not_exists_int_eq_of_Ioo_four (y := 1 / 7) (by norm_num) (by norm_num)
        refine ⟨z ⟨1, by omega⟩ - 2 * z ⟨0, by omega⟩, ?_⟩
        push_cast; linarith
      · by_cases hj0_2 : j₀ = ⟨2, by omega⟩
        · subst hj0_2
          have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; norm_num at this
          simp only [Function.update_of_ne hne0, Pi.zero_apply] at hx0
          simp only [Function.update_self] at hx2
          apply not_exists_int_eq_of_Ioo_four (y := 1 / 7) (by norm_num) (by norm_num)
          refine ⟨z ⟨2, by omega⟩ - 3 * z ⟨0, by omega⟩, ?_⟩
          push_cast; linarith
        · by_cases hj0_3 : j₀ = ⟨3, by omega⟩
          · subst hj0_3
            have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; norm_num at this
            simp only [Function.update_of_ne hne0, Pi.zero_apply] at hx0
            simp only [Function.update_self] at hx3
            apply not_exists_int_eq_of_Ioo_four (y := 1 / 7) (by norm_num) (by norm_num)
            refine ⟨z ⟨3, by omega⟩ - 4 * z ⟨0, by omega⟩, ?_⟩
            push_cast; linarith
          · have hj4 : 4 ≤ j₀.1 := by
              by_contra hlt
              have hcases : j₀.1 = 0 ∨ j₀.1 = 1 ∨ j₀.1 = 2 ∨ j₀.1 = 3 := by omega
              rcases hcases with h0 | h1 | h2 | h3
              · exact hj0_0 (Fin.ext h0)
              · exact hj0_1 (Fin.ext h1)
              · exact hj0_2 (Fin.ext h2)
              · exact hj0_3 (Fin.ext h3)
            let tailSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 4 ≤ j.1)
            have hj₀_tail : j₀ ∈ tailSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj4⟩
            have hsum_lhs : (∑ j ∈ tailSet, Function.update (0 : Fin n → ℝ) j₀ (1 / 7 : ℝ) j) =
                1 / 7 := by
              rw [Finset.sum_eq_single j₀]
              · simp
              · intro j _ hne; simp [Function.update_of_ne hne]
              · intro hnot; exact (hnot hj₀_tail).elim
            have hrow_tail : ∀ r : Fin (n - 4), (∑ j ∈ tailSet, (u r j : ℝ)) = 0 := by
              intro r
              by_cases hr0 : r.1 = 0
              · refine Finset.sum_eq_zero fun j hj ↦ ?_
                have h4 : 4 ≤ j.1 := (Finset.mem_filter.mp hj).2
                have h0 : j.1 ≠ 0 := by omega
                have h1 : j.1 ≠ 1 := by omega
                have h2 : j.1 ≠ 2 := by omega
                have h3 : j.1 ≠ 3 := by omega
                simp [u, hr0, h0, h1, h2, h3]
              · have hr_bound : r.1 < n - 4 := r.2
                let jA : Fin n := ⟨4, by omega⟩
                let jB : Fin n := ⟨4 + r.1, by omega⟩
                have hjAB : jA ≠ jB := fun h ↦ by
                  have := congrArg Fin.val h; dsimp [jA, jB] at this; omega
                have hjA_mem : jA ∈ tailSet :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ jA, by dsimp [jA]; omega⟩
                have hjB_mem : jB ∈ tailSet :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ jB, by dsimp [jB]; omega⟩
                have hsub : ({jA, jB} : Finset (Fin n)) ⊆ tailSet := by
                  intro j hj
                  rcases Finset.mem_insert.mp hj with rfl | hj'
                  · exact hjA_mem
                  · rw [Finset.mem_singleton.mp hj']; exact hjB_mem
                rw [← Finset.sum_sdiff hsub]
                have hrest0 : ∑ j ∈ tailSet \ {jA, jB}, (u r j : ℝ) = 0 := by
                  refine Finset.sum_eq_zero fun j hj ↦ ?_
                  have hnot := (Finset.mem_sdiff.mp hj).2
                  have hne4 : j.1 ≠ 4 := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
                  have hner : j.1 ≠ 4 + r.1 := fun h ↦
                    hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
                  simp [u, hr0, hne4, hner]
                rw [hrest0, zero_add, Finset.sum_pair hjAB]
                simp [u, hr0, jA, jB]
            have hsum_rhs : (∑ j ∈ tailSet, Function.update (0 : Fin n → ℝ) j₀ (1 / 7 : ℝ) j) =
                ((∑ j ∈ tailSet, z j : ℤ) : ℝ) := by
              simp_rw [hxz, Finset.sum_add_distrib]
              have h0_sum : (∑ j ∈ tailSet, ∑ r : Fin (n - 4), α r * (u r j : ℝ)) = 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_eq_zero fun r _ ↦ ?_
                rw [← Finset.mul_sum, hrow_tail r, mul_zero]
              rw [h0_sum, zero_add]
              push_cast; rfl
            apply not_exists_int_eq_of_Ioo_four (y := 1 / 7) (by norm_num) (by norm_num)
            exact ⟨∑ j ∈ tailSet, z j, hsum_lhs.symm.trans hsum_rhs⟩
  have hge := (no_free_coord_codim_four_loneliness_ge_fifth hn7 hU_dim hU_prop hU_nofree).1
  have hle : subtorusMaxLoneliness U ≤ 1 / 5 := by
    rcases exists_mem_attains_loneliness_and_centerDist u with ⟨x₀, hx₀, hml_eq, _, _, _⟩
    rw [← hml_eq]
    by_contra hgt
    have hlt : 1 / 5 < pointLoneliness x₀ := lt_of_not_ge hgt
    rcases hx₀ with ⟨α, z, hxz⟩
    let r0 : Fin (n - 4) := ⟨0, by omega⟩
    have hd_col : ∀ (c : ℕ) (hc : c < 4), 1 / 5 < distInt (((c + 1 : ℕ) : ℝ) * α r0) := by
      intro c hc
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ ⟨c, by omega⟩)
      have hxc : x₀ ⟨c, by omega⟩ = ((c + 1 : ℕ) : ℝ) * α r0 + (z ⟨c, by omega⟩ : ℝ) := by
        rw [hxz ⟨c, by omega⟩, hrow0_col α c hc]
      rwa [hxc, distInt_add_int] at h
    have hd0 : 1 / 5 < distInt (α r0) := by simpa using hd_col 0 (by omega)
    have hd1 : 1 / 5 < distInt (2 * α r0) := by simpa using hd_col 1 (by omega)
    have hd2 : 1 / 5 < distInt (3 * α r0) := by simpa using hd_col 2 (by omega)
    have hd3 : 1 / 5 < distInt (4 * α r0) := by simpa using hd_col 3 (by omega)
    exact min_one_to_four_le_fifth (α r0) ⟨hd0, hd1, hd2, hd3⟩
  have hml : subtorusMaxLoneliness U = 1 / 5 := le_antisymm hle hge
  have hd : subtorusCenterDist U = 3 / 10 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU_dim, hml]; norm_num
  exact ⟨U, hU_dim, hU_prop, hU_nofree, hml, hd⟩

/-! ### Section 5: Free-Coordinate Splitting and Stabilization of `S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2]` -/

/-- **Free-Coordinate Splitting Dichotomy Above `3 / 10` (`n ≥ 7`)**:
every proper `(n - 4)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 7`) with `D(U) > 3 / 10`
(equivalently `ML(U) < 1 / 5`) necessarily has a free coordinate. -/
theorem codim_four_hasFreeCoordinate_of_centerDist_gt_three_tenths {n : ℕ} (hn7 : 7 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : IsSubtorusOfDim (n - 4) n U)
    (hprop : IsProperSubtorus U) (hgt : 3 / 10 < subtorusCenterDist U) :
    HasFreeCoordinate U := by
  by_contra hnofree
  have hle := (no_free_coord_codim_four_loneliness_ge_fifth hn7 hU hprop hnofree).2
  linarith

/-- **Theorem 3 (Unconditional Dimension-Stabilization of Codimension-Four Lonely Runner Spectra
Above `3 / 10`, Giri & Kravitz Problem 1.6 / Conjecture 1.5; Trakulthongchai Conjecture 1.1)**:
for all `n ≥ 6`, the codimension-`4` Lonely Runner spectrum `S_{n - 4}(𝕋^n)` stabilizes
completely on `(3 / 10, 1 / 2]`:
`S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_2(𝕋^6) ∩ (3 / 10, 1 / 2]`. -/
theorem codim_four_spectrum_stabilizes_above_three_tenths (n : ℕ) (hn6 : 6 ≤ n) :
    lonelyRunnerSpectrum (n - 4) n ∩ Set.Ioc (3 / 10) (1 / 2) =
      lonelyRunnerSpectrum 2 6 ∩ Set.Ioc (3 / 10) (1 / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn6
  induction m with
  | zero => simp
  | succ m ih =>
    have hm6 : 6 ≤ 6 + m := by omega
    rw [← ih hm6]
    apply Set.Subset.antisymm
    · rintro d ⟨⟨U, hU, hprop, rfl⟩, hd_lo, hd_hi⟩
      have hn7 : 7 ≤ 6 + (m + 1) := by omega
      have hU' : IsSubtorusOfDim ((6 + (m + 1)) - 4) (6 + (m + 1)) U := hU
      have hfree : HasFreeCoordinate U :=
        codim_four_hasFreeCoordinate_of_centerDist_gt_three_tenths hn7 hU' hprop hd_lo
      have hdim_succ : IsSubtorusOfDim (((6 + m) - 4) + 1) ((6 + m) + 1) U := by
        have hk : (6 + (m + 1)) - 4 = ((6 + m) - 4) + 1 := by omega
        change IsSubtorusOfDim ((6 + (m + 1)) - 4) (6 + (m + 1)) U at hU'
        rw [← hk]
        exact hU'
      rcases drop_free_coordinate_of_hasFreeCoordinate (by omega : 0 < 6 + m)
          hdim_succ hprop hfree with ⟨W, hW_dim, hW_prop, _, hW_d⟩
      exact ⟨⟨W, hW_dim, hW_prop, hW_d.symm⟩, ⟨hd_lo, hd_hi⟩⟩
    · rintro d ⟨hd_spec, hd_Ioc⟩
      have hmono := lonelyRunnerSpectrum_mono_succ ((6 + m) - 4) (by omega : 0 < 6 + m) hd_spec
      have hk : ((6 + m) - 4) + 1 = (6 + (m + 1)) - 4 := by omega
      have hn : (6 + m) + 1 = 6 + (m + 1) := by omega
      rw [hk, hn] at hmono
      exact ⟨hmono, hd_Ioc⟩

end TruthMines.LonelyRunnerCodimensionFour
