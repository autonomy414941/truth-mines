module

public import TruthMines.Core.Geometry.UnitCircleDistance

public import TruthMines.Results.LonelyRunnerCodimensionThree.SubtorusSpectra
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Fin

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# Sharp Codimension-Three No-Free-Coordinate Collapse and Dimension-Stabilization of `S_{n-3}(𝕋^n)`

Main results on Giri & Kravitz's Subtorus / Codimension Conjecture
(*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Problem 1.6 & Conjecture 1.5;
restated as Conjecture 1.1 in Trakulthongchai, `arXiv:2611.38398v1`, 2026):

1. **`no_free_coord_codim_three_loneliness_ge_quarter`**: for every `n ≥ 6`, every proper
   `(n - 3)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` without a free coordinate satisfies
   `1 / 4 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 1 / 4` (closing the infinite
   accumulation gap `3 / 13 ≤ ML(U) < 1 / 4`, i.e., `1 / 4 < D(U) ≤ 7 / 26`, beyond Supplement B
   Theorem B1.1(2) of Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`).
2. **`exists_no_free_coord_codim_three_eq_quarter` & `no_free_coord_five_subtorus_eq_two_ninths`**:
   two-sided sharpness certificates: for every `n ≥ 6`, `T_{(1, 2, 3)} × H_{(1, …, 1)}` is proper
   with no free coordinate and achieves `ML(U) = 1 / 4` (`D(U) = 1 / 4`), while at `n = 5` the
   known `2`-dimensional subtorus `U₅ = {(X, Y, X + Y, X + 2Y, 4Y)} ⊆ (ℝ/ℤ)^5` (a signed
   coordinate permutation of `P` in Yi–Gill–Kim–Bu `arXiv:2610.40694v3`, Supplement B Theorem
   B1.1(2)) is proper with no free coordinate and satisfies `ML(U₅) = 2 / 9 < 1 / 4`
   (`D(U₅) = 5 / 18 > 1 / 4`).
3. **`codim_three_spectrum_stabilizes_above_quarter`**: unconditional dimension-stabilization of
   the codimension-`3` Lonely Runner spectrum for `n ≥ 5` across `(1 / 4, 1 / 2]`:
   `∀ n ≥ 5, S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2] = S_2(𝕋^5) ∩ (1 / 4, 1 / 2]`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionThree

open scoped BigOperators
open Module

/-! ### Section 1: Interval Integer-Hit Helpers and Basis-Aligned Projection Dichotomy -/

/-- Every `t ∈ [1 / 4, 3 / 4]` has distance at least `1 / 4` to the nearest integer. -/
lemma quarter_le_distInt_of_mem_Icc {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    1 / 4 ≤ distInt t := by
  by_cases h0 : t = 0
  · linarith
  · have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfr : Int.fract t = t := by
      rw [Int.fract, hfl]; simp
    simp only [distInt_eq_fract]
    rw [hfr]
    exact le_min ht1 (by linarith)

/-- If `|g| ≥ 2` (`g : ℤ`), then for every shift `θ : ℝ` there exists `t ∈ [1 / 4, 3 / 4]` such
that `(g : ℝ) * t + θ` is an integer. -/
lemma exists_single_int_hit (g : ℤ) (hg : 2 ≤ |g|) (θ : ℝ) :
    ∃ (t : ℝ) (m : ℤ), 1 / 4 ≤ t ∧ t ≤ 3 / 4 ∧ (g : ℝ) * t + θ = (m : ℝ) := by
  let t₀ : ℝ := if 0 ≤ g then 1 / 4 else 3 / 4
  let y₀ : ℝ := (g : ℝ) * t₀ + θ
  let W : ℝ := ((|g| : ℤ) : ℝ) / 2
  have hW : 1 ≤ W := by
    have h2 : (2 : ℝ) ≤ ((|g| : ℤ) : ℝ) := by exact_mod_cast hg
    dsimp [W]; linarith
  have hW_pos : 0 < W := by linarith
  let m : ℤ := ⌈y₀⌉
  have hm_lo : y₀ ≤ (m : ℝ) := Int.le_ceil y₀
  have hm_hi : (m : ℝ) ≤ y₀ + W := by
    have hlt : (m : ℝ) < y₀ + 1 := Int.ceil_lt_add_one y₀
    linarith
  let u : ℝ := ((m : ℝ) - y₀) / W
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hW_pos)
  have hu1 : u ≤ 1 := (div_le_one hW_pos).mpr (by linarith)
  let t : ℝ := if 0 ≤ g then 1 / 4 + u / 2 else 3 / 4 - u / 2
  refine ⟨t, m, ?_, ?_, ?_⟩
  · dsimp [t]; split_ifs <;> linarith
  · dsimp [t]; split_ifs <;> linarith
  · have hlin : (g : ℝ) * t + θ = y₀ + W * u := by
      dsimp [t, y₀, t₀, W]
      split_ifs with hgnn
      · have habs : ((|g| : ℤ) : ℝ) = (g : ℝ) := by
          exact_mod_cast abs_of_nonneg hgnn
        rw [habs]; ring
      · have hgneg : g ≤ 0 := le_of_lt (lt_of_not_ge hgnn)
        have habs : ((|g| : ℤ) : ℝ) = -(g : ℝ) := by
          exact_mod_cast abs_of_nonpos hgneg
        rw [habs]; ring
    rw [hlin]
    dsimp [u]
    rw [mul_div_cancel₀ _ (ne_of_gt hW_pos)]
    ring

/-- If `a ≠ 0` and `b ≠ 0` (`a, b : ℤ`), then for every shift `θ : ℝ` there exist
`t₁, t₂ ∈ [1 / 4, 3 / 4]` such that `(a : ℝ) * t₁ + (b : ℝ) * t₂ + θ` is an integer. -/
lemma exists_pair_int_hit (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (θ : ℝ) :
    ∃ (t₁ t₂ : ℝ) (m : ℤ),
      1 / 4 ≤ t₁ ∧ t₁ ≤ 3 / 4 ∧ 1 / 4 ≤ t₂ ∧ t₂ ≤ 3 / 4 ∧
      (a : ℝ) * t₁ + (b : ℝ) * t₂ + θ = (m : ℝ) := by
  have hab : 2 ≤ |a| + |b| := by
    have h1 := Int.one_le_abs ha
    have h2 := Int.one_le_abs hb
    omega
  let t₁0 : ℝ := if 0 ≤ a then 1 / 4 else 3 / 4
  let t₂0 : ℝ := if 0 ≤ b then 1 / 4 else 3 / 4
  let y₀ : ℝ := (a : ℝ) * t₁0 + (b : ℝ) * t₂0 + θ
  let W : ℝ := (((|a| + |b| : ℤ)) : ℝ) / 2
  have hW : 1 ≤ W := by
    have h2 : (2 : ℝ) ≤ (((|a| + |b| : ℤ)) : ℝ) := by exact_mod_cast hab
    dsimp [W]; linarith
  have hW_pos : 0 < W := by linarith
  let m : ℤ := ⌈y₀⌉
  have hm_lo : y₀ ≤ (m : ℝ) := Int.le_ceil y₀
  have hm_hi : (m : ℝ) ≤ y₀ + W := by
    have hlt : (m : ℝ) < y₀ + 1 := Int.ceil_lt_add_one y₀
    linarith
  let u : ℝ := ((m : ℝ) - y₀) / W
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hW_pos)
  have hu1 : u ≤ 1 := (div_le_one hW_pos).mpr (by linarith)
  let t₁ : ℝ := if 0 ≤ a then 1 / 4 + u / 2 else 3 / 4 - u / 2
  let t₂ : ℝ := if 0 ≤ b then 1 / 4 + u / 2 else 3 / 4 - u / 2
  refine ⟨t₁, t₂, m, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [t₁]; split_ifs <;> linarith
  · dsimp [t₁]; split_ifs <;> linarith
  · dsimp [t₂]; split_ifs <;> linarith
  · dsimp [t₂]; split_ifs <;> linarith
  · have hlin₁ : (a : ℝ) * t₁ = (a : ℝ) * t₁0 + ((|a| : ℤ) : ℝ) * (u / 2) := by
      dsimp [t₁, t₁0]
      split_ifs with hann
      · have habs : ((|a| : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast abs_of_nonneg hann
        rw [habs]; ring
      · have hanp : a ≤ 0 := le_of_lt (lt_of_not_ge hann)
        have habs : ((|a| : ℤ) : ℝ) = -(a : ℝ) := by exact_mod_cast abs_of_nonpos hanp
        rw [habs]; ring
    have hlin₂ : (b : ℝ) * t₂ = (b : ℝ) * t₂0 + ((|b| : ℤ) : ℝ) * (u / 2) := by
      dsimp [t₂, t₂0]
      split_ifs with hbnn
      · have habs : ((|b| : ℤ) : ℝ) = (b : ℝ) := by exact_mod_cast abs_of_nonneg hbnn
        rw [habs]; ring
      · have hbnp : b ≤ 0 := le_of_lt (lt_of_not_ge hbnn)
        have habs : ((|b| : ℤ) : ℝ) = -(b : ℝ) := by exact_mod_cast abs_of_nonpos hbnp
        rw [habs]; ring
    have htot : (a : ℝ) * t₁ + (b : ℝ) * t₂ + θ = y₀ + W * u := by
      rw [hlin₁, hlin₂]
      dsimp [y₀, W]
      push_cast
      ring
    rw [htot]
    dsimp [u]
    rw [mul_div_cancel₀ _ (ne_of_gt hW_pos)]
    ring

/-- If `g ≠ 0` (`g : ℤ`), then for every shift `θ : ℝ` there exists `z ∈ [-1 / 2, 1 / 2]` such
that `(g : ℝ) * z + θ` is an integer. -/
lemma exists_diag_int_hit (g : ℤ) (hg : g ≠ 0) (θ : ℝ) :
    ∃ (z : ℝ) (m : ℤ), -1 / 2 ≤ z ∧ z ≤ 1 / 2 ∧ (g : ℝ) * z + θ = (m : ℝ) := by
  have hg1 : 1 ≤ |g| := Int.one_le_abs hg
  let z₀ : ℝ := if 0 ≤ g then -1 / 2 else 1 / 2
  let y₀ : ℝ := (g : ℝ) * z₀ + θ
  let W : ℝ := ((|g| : ℤ) : ℝ)
  have hW : 1 ≤ W := by dsimp [W]; exact_mod_cast hg1
  have hW_pos : 0 < W := by linarith
  let m : ℤ := ⌈y₀⌉
  have hm_lo : y₀ ≤ (m : ℝ) := Int.le_ceil y₀
  have hm_hi : (m : ℝ) ≤ y₀ + W := by
    have hlt : (m : ℝ) < y₀ + 1 := Int.ceil_lt_add_one y₀
    linarith
  let u : ℝ := ((m : ℝ) - y₀) / W
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hW_pos)
  have hu1 : u ≤ 1 := (div_le_one hW_pos).mpr (by linarith)
  let z : ℝ := if 0 ≤ g then -1 / 2 + u else 1 / 2 - u
  refine ⟨z, m, ?_, ?_, ?_⟩
  · dsimp [z]; split_ifs <;> linarith
  · dsimp [z]; split_ifs <;> linarith
  · have hlin : (g : ℝ) * z + θ = y₀ + W * u := by
      dsimp [z, y₀, z₀, W]
      split_ifs with hgnn
      · have habs : ((|g| : ℤ) : ℝ) = (g : ℝ) := by exact_mod_cast abs_of_nonneg hgnn
        rw [habs]; ring
      · have hgnp : g ≤ 0 := le_of_lt (lt_of_not_ge hgnn)
        have habs : ((|g| : ℤ) : ℝ) = -(g : ℝ) := by exact_mod_cast abs_of_nonpos hgnp
        rw [habs]; ring
    rw [hlin]
    dsimp [u]
    rw [mul_div_cancel₀ _ (ne_of_gt hW_pos)]
    ring

/-- Every nonzero vector `w ∈ ℤ^3` generates a rank-`1` saturated lattice `(ℚ w) ∩ ℤ^3 = ℤ (bM 0)`
for some `ℤ`-basis `bM` of `ℤ^3`. -/
lemma exists_basis_along_vector (w : Fin 3 → ℤ) (hw : w ≠ 0) :
    ∃ (bM : Basis (Fin 3) ℤ (Fin 3 → ℤ)) (g : ℤ),
      g ≠ 0 ∧ w = g • bM 0 ∧
      ∀ y : Fin 3 → ℤ, (∃ q : ℚ, ∀ s : Fin 3, (y s : ℚ) = q * (w s : ℚ)) →
        ∃ a : ℤ, y = a • bM 0 := by
  let Nw : Submodule ℤ (Fin 3 → ℤ) :=
    { carrier := {y | ∃ q : ℚ, ∀ s : Fin 3, (y s : ℚ) = q * (w s : ℚ)}
      add_mem' := by
        rintro a b ⟨qa, hqa⟩ ⟨qb, hqb⟩
        refine ⟨qa + qb, fun s ↦ ?_⟩
        change ((a s + b s : ℤ) : ℚ) = (qa + qb) * (w s : ℚ)
        push_cast; rw [hqa s, hqb s]; ring
      zero_mem' := ⟨0, fun s ↦ by simp⟩
      smul_mem' := by
        rintro c a ⟨qa, hqa⟩
        refine ⟨(c : ℚ) * qa, fun s ↦ ?_⟩
        change ((c * a s : ℤ) : ℚ) = ((c : ℚ) * qa) * (w s : ℚ)
        push_cast; rw [hqa s]; ring }
  have hsat : IsSaturatedIntSubmodule Nw := by
    intro m y hm ⟨q, hq⟩
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    refine ⟨q / (m : ℚ), fun s ↦ ?_⟩
    have hms : (m : ℚ) * (y s : ℚ) = q * (w s : ℚ) := by
      simpa using hq s
    calc
      (y s : ℚ) = ((m : ℚ) * (y s : ℚ)) / (m : ℚ) := (mul_div_cancel_left₀ _ hmQ).symm
      _ = (q / (m : ℚ)) * (w s : ℚ) := by rw [hms, div_mul_eq_mul_div]
  rcases exists_basis_of_saturated Nw hsat with ⟨k₀, hk₀3, bM, hNw_eq⟩
  have hw_mem : w ∈ Nw := ⟨1, fun s ↦ by ring⟩
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    have h0 : k₀ = 0 := by omega
    subst h0
    rw [hNw_eq] at hw_mem
    have hempty : Set.range (fun r : Fin 0 ↦ bM (Fin.castLE hk₀3 r)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨r, _⟩ ↦ Fin.elim0 r
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hw_mem
    exact hw hw_mem
  have hk₀_le1 : k₀ ≤ 1 := by
    let vQ : Fin k₀ → (Fin 3 → ℚ) := fun r s ↦ (bM (Fin.castLE hk₀3 r) s : ℚ)
    have hvQ_li : LinearIndependent ℚ vQ := by
      have hbQ := (fieldBasisOfIntBasis ℚ bM).linearIndependent.comp _ (Fin.castLE_injective hk₀3)
      have heq : ((fieldBasisOfIntBasis ℚ bM : Fin 3 → Fin 3 → ℚ) ∘ Fin.castLE hk₀3) = vQ := by
        ext r s; simp [vQ]
      rwa [heq] at hbQ
    let wQ : Fin 3 → ℚ := fun s ↦ (w s : ℚ)
    have hspan : Submodule.span ℚ (Set.range vQ) ≤ Submodule.span ℚ ({wQ} : Set _) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hmem : bM (Fin.castLE hk₀3 r) ∈ Nw := by
        rw [hNw_eq]; exact Submodule.subset_span ⟨r, rfl⟩
      rcases hmem with ⟨q, hq⟩
      have h_eq : vQ r = q • wQ := by
        ext s; simpa [vQ, wQ] using hq s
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
  have hrange : Set.range (fun r : Fin 1 ↦ bM (Fin.castLE hk₀3 r)) = {bM 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : Fin.castLE hk₀3 r = 0 := by ext; fin_cases r; rfl
      rw [hr0]
    · rintro rfl
      exact ⟨0, congrArg bM (by ext; rfl)⟩
  rw [hrange] at hNw_eq
  have hw_span : w ∈ Submodule.span ℤ ({bM 0} : Set (Fin 3 → ℤ)) := by
    rw [← hNw_eq]; exact hw_mem
  rcases Submodule.mem_span_singleton.mp hw_span with ⟨g, hg_eq⟩
  have hg_nz : g ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hg_eq; exact hw hg_eq.symm
  refine ⟨bM, g, hg_nz, hg_eq.symm, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ Submodule.span ℤ ({bM 0} : Set (Fin 3 → ℤ)) := by
    rw [← hNw_eq]; exact hy
  rcases Submodule.mem_span_singleton.mp hy_mem with ⟨a, ha_eq⟩
  exact ⟨a, ha_eq.symm⟩

/-- Changing character rows by `bM.repr` (`GL_d(ℤ)`) leaves `charSubtorus` unchanged. -/
lemma charSubtorus_basisRepr_eq {d n : ℕ} (bM : Basis (Fin d) ℤ (Fin d → ℤ))
    (C : Fin d → Fin n → ℤ) :
    charSubtorus (fun r j ↦ bM.repr (fun s ↦ C s j) r) = charSubtorus C := by
  let C' : Fin d → Fin n → ℤ := fun r j ↦ bM.repr (fun s ↦ C s j) r
  let B : Fin d → Fin d → ℤ := fun s r ↦ bM.repr (Pi.single s 1) r
  have hC'_eq : ∀ (r : Fin d) (j : Fin n), C' r j = ∑ s : Fin d, C s j * B s r := by
    intro r j
    have hv : (fun s : Fin d ↦ C s j) = ∑ s : Fin d, C s j • (Pi.single s 1 : Fin d → ℤ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    have h := congrArg (fun v ↦ bM.repr v r) hv
    rw [map_sum, Finsupp.finsetSum_apply] at h
    dsimp [C']
    rw [h]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hC_eq : ∀ (s : Fin d) (j : Fin n), C s j = ∑ r : Fin d, C' r j * bM r s := by
    intro s j
    have h := congrArg (fun v ↦ v s) (bM.sum_repr (fun s' ↦ C s' j)).symm
    simpa [Finset.sum_apply, C'] using h
  ext x
  constructor
  · intro hx' s
    choose m' hm' using hx'
    refine ⟨∑ r : Fin d, bM r s * m' r, ?_⟩
    push_cast
    calc
      ∑ j : Fin n, (C s j : ℝ) * x j
        = ∑ r : Fin d, (bM r s : ℝ) * (∑ j : Fin n, (C' r j : ℝ) * x j) := by
          simp_rw [hC_eq, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ r : Fin d, (bM r s : ℝ) * (m' r : ℝ) := by
          refine Finset.sum_congr rfl fun r _ ↦ by rw [hm' r]
  · intro hx r
    choose m hm using hx
    refine ⟨∑ s : Fin d, B s r * m s, ?_⟩
    push_cast
    calc
      ∑ j : Fin n, (C' r j : ℝ) * x j
        = ∑ s : Fin d, (B s r : ℝ) * (∑ j : Fin n, (C s j : ℝ) * x j) := by
          simp_rw [hC'_eq, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ s : Fin d, (B s r : ℝ) * (m s : ℝ) := by
          refine Finset.sum_congr rfl fun s _ ↦ by rw [hm s]

/-- **Core Codimension-3 to Codimension-2 Projection Dichotomy**:
given `C : Fin 3 → Fin n → ℤ`, a `ℤ`-basis `bM` of `ℤ^3`, and `m > 0` selected columns
`ι : Fin m → Fin n`, let `C' r j = bM.repr (C · j) r`. Then EITHER:
* **(Left)**: there exists `x' : Fin m → ℝ` with `∀ i, 1 / 4 ≤ distInt (x' i)` whose image under
  rows `1` and `2` of `C'` on `ι` is integral; OR
* **(Right)**: there exist `i_* : Fin m` and a linear functional `lam : Fin 3 → ℚ` vanishing on
  `bM 0` such that `∑ s, lam s * C s (ι i) = δ_{i, i_*}` for all `i : Fin m`. -/
lemma dichotomy_along_basis {n m : ℕ} (hm : 0 < m)
    (C : Fin 3 → Fin n → ℤ) (bM : Basis (Fin 3) ℤ (Fin 3 → ℤ)) (ι : Fin m → Fin n) :
    (∃ x' : Fin m → ℝ,
      (∀ i : Fin m, 1 / 4 ≤ distInt (x' i)) ∧
      (∀ s : Fin 2, ∃ z : ℤ,
        (∑ i : Fin m, ((bM.repr (fun t ↦ C t (ι i)) s.succ : ℤ) : ℝ) * x' i) = (z : ℝ))) ∨
    (∃ (i_star : Fin m) (lam : Fin 3 → ℚ),
      (∑ t : Fin 3, lam t * (bM 0 t : ℚ)) = 0 ∧
      (∀ i : Fin m, (∑ t : Fin 3, lam t * (C t (ι i) : ℚ)) = if i = i_star then 1 else 0)) := by
  let C' : Fin 3 → Fin n → ℤ := fun r j ↦ bM.repr (fun t ↦ C t j) r
  let Cbar : Fin 2 → Fin m → ℤ := fun s i ↦ C' s.succ (ι i)
  rcases kernel_subtorus_of_intMatrix Cbar with
    ⟨k', u', hm_le, _, _, hdim_u', hsub_u', horth_u'⟩
  by_cases hprop : IsProperSubtorus (subtorusFromGenerators u')
  · left
    have hml := (codim_le_two_loneliness_ge_quarter hm hm_le hdim_u' hprop).1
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
    have hw0 : ∀ r : Fin k', (∑ i : Fin m, u' r i * (Pi.single i_star (1 : ℤ) : Fin m → ℤ) i) = 0 := by
      intro r
      simp [Pi.single_apply, hi_star r]
    rcases horth_u' (Pi.single i_star 1) hw0 with ⟨μ, hμ⟩
    let B : Fin 3 → Fin 3 → ℤ := fun t r ↦ bM.repr (Pi.single t 1) r
    let lam : Fin 3 → ℚ := fun t ↦ μ 0 * (B t 1 : ℚ) + μ 1 * (B t 2 : ℚ)
    have hlam_eval : ∀ v : Fin 3 → ℤ,
        (∑ t : Fin 3, lam t * (v t : ℚ)) =
          μ 0 * (bM.repr v 1 : ℚ) + μ 1 * (bM.repr v 2 : ℚ) := by
      intro v
      have hv : v = ∑ t : Fin 3, v t • (Pi.single t 1 : Fin 3 → ℤ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      have hrepr : ∀ r : Fin 3, bM.repr v r = ∑ t : Fin 3, v t * B t r := by
        intro r
        have h := congrArg (fun w ↦ bM.repr w r) hv
        rw [map_sum, Finsupp.finsetSum_apply] at h
        rw [h]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hrepr 1, hrepr 2]
      push_cast
      dsimp [lam]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ by ring
    refine ⟨i_star, lam, ?_, ?_⟩
    · rw [hlam_eval (bM 0)]
      simp [bM.repr_self]
    · intro i
      rw [hlam_eval (fun t ↦ C t (ι i))]
      have hμi := hμ i
      simp only [Fin.sum_univ_two, Cbar, C', Pi.single_apply] at hμi
      have hs0 : (Fin.succ (0 : Fin 2)) = (1 : Fin 3) := rfl
      have hs1 : (Fin.succ (1 : Fin 2)) = (2 : Fin 3) := rfl
      rw [hs0, hs1] at hμi
      by_cases hi : i = i_star <;> simp [hi] at hμi ⊢ <;> exact hμi.symm

/-! ### Section 2: Finite `(ZMod 2)^3` / `(ZMod 4)^3` Witnesses for Case 2 (`n = 6, 7, ≥ 8`) -/

private lemma card_nonzero_f2_three :
    Fintype.card {v : Fin 3 → ZMod 2 // v ≠ 0} = 7 := by
  decide

private lemma sum_nonzero_f2_three (s : Fin 3) :
    (∑ v : {v : Fin 3 → ZMod 2 // v ≠ 0}, v.1 s) = 0 := by
  fin_cases s <;> decide

private def det3Triple (a b c : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
  a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1) +
  a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

private def vec3ToTriple (v : Fin 3 → ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (v 0, v 1, v 2)

private def tripleToVec3 (p : ZMod 2 × ZMod 2 × ZMod 2) : Fin 3 → ZMod 2 :=
  ![p.1, p.2.1, p.2.2]

private lemma exists_det_one_of_omitted_triple :
    ∀ w : ZMod 2 × ZMod 2 × ZMod 2,
      ∃ a b c : ZMod 2 × ZMod 2 × ZMod 2,
        a ≠ (0, 0, 0) ∧ b ≠ (0, 0, 0) ∧ c ≠ (0, 0, 0) ∧
        a ≠ w ∧ b ≠ w ∧ c ≠ w ∧
        det3Triple a b c = 1 := by
  decide

private lemma zmod4_sq_eq_one_of_cast_mod2_eq_one :
    ∀ d : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) d = 1 → d * d = 1 := by
  decide

private def v4Vec (k : Fin 4) : ZMod 2 × ZMod 2 × ZMod 2 :=
  match k with
  | 0 => (1, 1, 0)
  | 1 => (1, 0, 1)
  | 2 => (0, 1, 1)
  | 3 => (1, 1, 1)

private def tripleCoord (p : ZMod 2 × ZMod 2 × ZMod 2) (s : Fin 3) : ZMod 2 :=
  match s with
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2

private def pairSumCoord (c₀ c₁ c₂ : ZMod 2 × ZMod 2 × ZMod 2) (t₀ s : Fin 3) : ZMod 2 :=
  match t₀ with
  | 0 => tripleCoord c₁ s + tripleCoord c₂ s
  | 1 => tripleCoord c₀ s + tripleCoord c₂ s
  | 2 => tripleCoord c₀ s + tripleCoord c₁ s

private lemma mem_v4Vec_of_valid :
    ∀ p : ZMod 2 × ZMod 2 × ZMod 2,
      p ≠ (0, 0, 0) → p ≠ (1, 0, 0) → p ≠ (0, 1, 0) → p ≠ (0, 0, 1) →
      ∃ k : Fin 4, p = v4Vec k := by
  decide

private lemma exists_pivot_pair_v4 :
    ∀ k₀ k₁ k₂ : Fin 4,
      k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ →
      ∃ (t₀ t₂ s₀ : Fin 3),
        t₂ ≠ t₀ ∧
        tripleCoord (match t₂ with | 0 => v4Vec k₀ | 1 => v4Vec k₁ | 2 => v4Vec k₂) s₀ = 1 ∧
        (s₀ = 0 ∨ pairSumCoord (v4Vec k₀) (v4Vec k₁) (v4Vec k₂) t₀ 0 = 1) ∧
        (s₀ = 1 ∨ pairSumCoord (v4Vec k₀) (v4Vec k₁) (v4Vec k₂) t₀ 1 = 1) ∧
        (s₀ = 2 ∨ pairSumCoord (v4Vec k₀) (v4Vec k₁) (v4Vec k₂) t₀ 2 = 1) := by
  decide

private lemma card_f2_three : Fintype.card (Fin 3 → ZMod 2) = 8 := by
  decide

private lemma exists_det_one_mod2 (S : Finset (Fin 3 → ZMod 2))
    (h0 : (0 : Fin 3 → ZMod 2) ∉ S) (hcard : 6 ≤ S.card) :
    ∃ v₀ ∈ S, ∃ v₁ ∈ S, ∃ v₂ ∈ S,
      det3Triple (vec3ToTriple v₀) (vec3ToTriple v₁) (vec3ToTriple v₂) = 1 := by
  classical
  let T : Finset (Fin 3 → ZMod 2) := (Finset.univ \ S).erase 0
  have h0_sdiff : (0 : Fin 3 → ZMod 2) ∈ Finset.univ \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, h0⟩
  have hT_card : T.card ≤ 1 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem h0_sdiff, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, card_f2_three]
    omega
  have hex_w : ∃ w₀ : Fin 3 → ZMod 2, ∀ v : Fin 3 → ZMod 2, v ≠ 0 → v ≠ w₀ → v ∈ S := by
    by_cases hne : T.Nonempty
    · rcases hne with ⟨w₀, hw₀⟩
      refine ⟨w₀, fun v hv0 hvw ↦ ?_⟩
      by_contra hvS
      have hvT : v ∈ T :=
        Finset.mem_erase.mpr ⟨hv0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩
      exact hvw (Finset.card_le_one.mp hT_card v hvT w₀ hw₀)
    · refine ⟨0, fun v hv0 _ ↦ ?_⟩
      by_contra hvS
      have hvT : v ∈ T :=
        Finset.mem_erase.mpr ⟨hv0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩
      exact hne ⟨v, hvT⟩
  rcases hex_w with ⟨w₀, hw₀⟩
  rcases exists_det_one_of_omitted_triple (vec3ToTriple w₀) with
    ⟨a, b, c, ha0, hb0, hc0, haw, hbw, hcw, hdet⟩
  have hmem : ∀ p : ZMod 2 × ZMod 2 × ZMod 2,
      p ≠ (0, 0, 0) → p ≠ vec3ToTriple w₀ → tripleToVec3 p ∈ S := by
    intro p hp0 hpw
    apply hw₀ (tripleToVec3 p)
    · intro h
      apply hp0
      rcases p with ⟨p0, p1, p2⟩
      have h0' : p0 = 0 := congrArg (fun f ↦ f 0) h
      have h1' : p1 = 0 := congrArg (fun f ↦ f 1) h
      have h2' : p2 = 0 := congrArg (fun f ↦ f 2) h
      subst h0' h1' h2'; rfl
    · intro h
      apply hpw
      rcases p with ⟨p0, p1, p2⟩
      have h0' : p0 = w₀ 0 := congrArg (fun f ↦ f 0) h
      have h1' : p1 = w₀ 1 := congrArg (fun f ↦ f 1) h
      have h2' : p2 = w₀ 2 := congrArg (fun f ↦ f 2) h
      dsimp [vec3ToTriple]; rw [h0', h1', h2']
  have hrt : ∀ p : ZMod 2 × ZMod 2 × ZMod 2, vec3ToTriple (tripleToVec3 p) = p := by
    rintro ⟨p0, p1, p2⟩; rfl
  refine ⟨tripleToVec3 a, hmem a ha0 haw, tripleToVec3 b, hmem b hb0 hbw,
    tripleToVec3 c, hmem c hc0 hcw, ?_⟩
  rw [hrt a, hrt b, hrt c]
  exact hdet

/-- For any `3 × 6` integer matrix `C` whose `6` columns modulo `2` are pairwise distinct and
nonzero in `(ZMod 2)^3 \ {0}`, there exists `m : Fin 6 → ZMod 4` with `∀ j, m j ≠ 0` and
`∀ s, ∑ j, (C s j : ZMod 4) * m j = 0`. -/
private lemma exists_zmod4_kernel_of_six_distinct_mod2 (C : Fin 3 → Fin 6 → ℤ)
    (hnz : ∀ j : Fin 6, (fun s : Fin 3 ↦ (C s j : ZMod 2)) ≠ 0)
    (hinj : Function.Injective (fun j : Fin 6 ↦ fun s : Fin 3 ↦ (C s j : ZMod 2))) :
    ∃ m : Fin 6 → ZMod 4,
      (∀ j : Fin 6, m j ≠ 0) ∧
      (∀ s : Fin 3, (∑ j : Fin 6, (C s j : ZMod 4) * m j) = 0) := by
  let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have hπ_int : ∀ z : ℤ, π (z : ZMod 4) = (z : ZMod 2) := fun z ↦ map_intCast π z
  let col2 : Fin 6 → (Fin 3 → ZMod 2) := fun j s ↦ (C s j : ZMod 2)
  let S : Finset (Fin 3 → ZMod 2) := Finset.univ.image col2
  have h0_not_S : (0 : Fin 3 → ZMod 2) ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact hnz j hj
  have hS_card : 6 ≤ S.card := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  rcases exists_det_one_mod2 S h0_not_S hS_card with
    ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, hdet2_raw⟩
  rcases Finset.mem_image.mp hv₀ with ⟨i₀, _, rfl⟩
  rcases Finset.mem_image.mp hv₁ with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp hv₂ with ⟨i₂, _, rfl⟩
  let idxB : Fin 3 → Fin 6 := ![i₀, i₁, i₂]
  let MB2 : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun s r ↦ col2 (idxB r) s
  have hdet2 : MB2.det = 1 := by
    rw [Matrix.det_fin_three]
    dsimp [MB2, idxB, det3Triple, vec3ToTriple] at hdet2_raw ⊢
    linear_combination hdet2_raw
  have hidxB_inj : Function.Injective idxB := by
    intro r₁ r₂ heq
    by_contra hne
    have hcol_eq : ∀ s : Fin 3, MB2 s r₁ = MB2 s r₂ := fun s ↦ by
      dsimp [MB2]; rw [heq]
    have hdet0 : MB2.det = 0 := Matrix.det_zero_of_column_eq hne hcol_eq
    rw [hdet2] at hdet0
    exact one_ne_zero hdet0
  -- Complement of `{i₀, i₁, i₂}` in `Fin 6` has cardinality `3`:
  let compSet : Finset (Fin 6) := Finset.univ \ Finset.univ.image idxB
  have hcomp_card : compSet.card = 3 := by
    dsimp [compSet]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ hidxB_inj]
    simp
  obtain ⟨eComp⟩ : Nonempty (Fin 3 ≃ {j : Fin 6 // j ∈ compSet}) :=
    ⟨(Fintype.equivFinOfCardEq (by simpa using hcomp_card)).symm⟩
  let idxR : Fin 3 → Fin 6 := fun t ↦ (eComp t).1
  have hidxR_inj : Function.Injective idxR := fun t₁ t₂ h ↦
    eComp.injective (Subtype.ext h)
  have hdisj : ∀ (r t : Fin 3), idxB r ≠ idxR t := by
    intro r t heq
    have hmem : idxR t ∈ compSet := (eComp t).2
    rw [← heq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem idxB (Finset.mem_univ r))
  -- Invert `B` over `ZMod 4` via its adjugate:
  let B : Matrix (Fin 3) (Fin 3) (ZMod 4) := Matrix.of fun s r ↦ (C s (idxB r) : ZMod 4)
  have hπB_det : π B.det = 1 := by
    rw [RingHom.map_det]
    have hmat : π.mapMatrix B = MB2 := by
      ext s r
      change π (C s (idxB r) : ZMod 4) = col2 (idxB r) s
      exact hπ_int _
    rw [hmat, hdet2]
  have hdet_sq : B.det * B.det = 1 := zmod4_sq_eq_one_of_cast_mod2_eq_one B.det hπB_det
  let Binv : Matrix (Fin 3) (Fin 3) (ZMod 4) := B.det • B.adjugate
  have hBBinv : B * Binv = 1 := by
    dsimp [Binv]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet_sq, one_smul]
  let CR : Matrix (Fin 3) (Fin 3) (ZMod 4) := Matrix.of fun s t ↦ (C s (idxR t) : ZMod 4)
  obtain ⟨R, hBR⟩ : ∃ R : Matrix (Fin 3) (Fin 3) (ZMod 4), B * R = CR :=
    ⟨Binv * CR, by rw [← Matrix.mul_assoc, hBBinv, Matrix.one_mul]⟩
  let M2 : Fin 3 → Fin 3 → ZMod 2 := fun s t ↦ π (R s t)
  -- Check the 3 columns of `M2` are nonzero, pairwise distinct, and distinct from `e_r`:
  have hBM2 : ∀ (s t : Fin 3),
      (∑ r : Fin 3, col2 (idxB r) s * M2 r t) = col2 (idxR t) s := by
    intro s t
    have hentry : (B * R) s t = CR s t := congrArg (fun M ↦ M s t) hBR
    have hmap := congrArg π hentry
    simp only [Matrix.mul_apply, map_sum, map_mul] at hmap
    have hCR : π (CR s t) = col2 (idxR t) s := hπ_int _
    rw [← hCR, ← hmap]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change col2 (idxB r) s * π (R r t) = π (B s r) * π (R r t)
    congr 1
    exact (hπ_int _).symm
  have hM2_nz : ∀ t : Fin 3, ∃ s : Fin 3, M2 s t ≠ 0 := by
    intro t
    by_contra hall
    apply hnz (idxR t)
    ext s
    have h0r : ∀ r : Fin 3, M2 r t = 0 := fun r ↦ by
      by_contra hr; exact hall ⟨r, hr⟩
    change col2 (idxR t) s = 0
    rw [← hBM2 s t]
    simp [h0r]
  have hM2_dist : ∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → ∃ s : Fin 3, M2 s t₁ ≠ M2 s t₂ := by
    intro t₁ t₂ hne
    by_contra hall
    apply hne
    apply hidxR_inj
    apply hinj
    ext s
    have h12 : ∀ r : Fin 3, M2 r t₁ = M2 r t₂ := fun r ↦ by
      by_contra hr; exact hall ⟨r, hr⟩
    change col2 (idxR t₁) s = col2 (idxR t₂) s
    rw [← hBM2 s t₁, ← hBM2 s t₂]
    simp [h12]
  have hM2_not_e : ∀ t r : Fin 3, ∃ s : Fin 3, M2 s t ≠ (if s = r then 1 else 0) := by
    intro t r₀
    by_contra hall
    apply hdisj r₀ t
    apply hinj
    ext s
    have hr : ∀ r : Fin 3, M2 r t = (if r = r₀ then 1 else 0) := fun r ↦ by
      by_contra hne; exact hall ⟨r, hne⟩
    change col2 (idxB r₀) s = col2 (idxR t) s
    rw [← hBM2 s t]
    simp [hr]
  -- Generalize `M2` to an abstract variable `M2_fn` so `fin_cases` never unfolds `Binv * CR`:
  have hex_piv : ∀ M : Fin 3 → Fin 3 → ZMod 2,
      (∀ t : Fin 3, ∃ s : Fin 3, M s t ≠ 0) →
      (∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → ∃ s : Fin 3, M s t₁ ≠ M s t₂) →
      (∀ t r : Fin 3, ∃ s : Fin 3, M s t ≠ (if s = r then 1 else 0)) →
      ∃ (t₀ t₂ s₀ : Fin 3),
        t₂ ≠ t₀ ∧
        M s₀ t₂ = 1 ∧
        (∀ s : Fin 3, s ≠ s₀ →
          (∑ t : Fin 3, M s t * (if t = t₀ then (0 : ZMod 2) else 1)) = 1) := by
    intro M hMnz hMdist hMne
    let cM : Fin 3 → ZMod 2 × ZMod 2 × ZMod 2 := fun t ↦ (M 0 t, M 1 t, M 2 t)
    have hcM_nz : ∀ t : Fin 3, cM t ≠ (0, 0, 0) := by
      intro t h0
      rcases hMnz t with ⟨s, hs⟩
      apply hs
      fin_cases s
      · exact congrArg Prod.fst h0
      · exact congrArg (fun p ↦ p.2.1) h0
      · exact congrArg (fun p ↦ p.2.2) h0
    have hcM_dist : ∀ t₁ t₂ : Fin 3, t₁ ≠ t₂ → cM t₁ ≠ cM t₂ := by
      intro t₁ t₂ hne heq
      rcases hMdist t₁ t₂ hne with ⟨s, hs⟩
      apply hs
      fin_cases s
      · exact congrArg Prod.fst heq
      · exact congrArg (fun p ↦ p.2.1) heq
      · exact congrArg (fun p ↦ p.2.2) heq
    have hcM_not_e : ∀ t : Fin 3,
        cM t ≠ (1, 0, 0) ∧ cM t ≠ (0, 1, 0) ∧ cM t ≠ (0, 0, 1) := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · intro h; rcases hMne t 0 with ⟨s, hs⟩; apply hs; fin_cases s
        · exact congrArg Prod.fst h
        · exact congrArg (fun p ↦ p.2.1) h
        · exact congrArg (fun p ↦ p.2.2) h
      · intro h; rcases hMne t 1 with ⟨s, hs⟩; apply hs; fin_cases s
        · exact congrArg Prod.fst h
        · exact congrArg (fun p ↦ p.2.1) h
        · exact congrArg (fun p ↦ p.2.2) h
      · intro h; rcases hMne t 2 with ⟨s, hs⟩; apply hs; fin_cases s
        · exact congrArg Prod.fst h
        · exact congrArg (fun p ↦ p.2.1) h
        · exact congrArg (fun p ↦ p.2.2) h
    rcases mem_v4Vec_of_valid (cM 0) (hcM_nz 0)
      (hcM_not_e 0).1 (hcM_not_e 0).2.1 (hcM_not_e 0).2.2 with ⟨k₀, hk₀⟩
    rcases mem_v4Vec_of_valid (cM 1) (hcM_nz 1)
      (hcM_not_e 1).1 (hcM_not_e 1).2.1 (hcM_not_e 1).2.2 with ⟨k₁, hk₁⟩
    rcases mem_v4Vec_of_valid (cM 2) (hcM_nz 2)
      (hcM_not_e 2).1 (hcM_not_e 2).2.1 (hcM_not_e 2).2.2 with ⟨k₂, hk₂⟩
    have hk01 : k₀ ≠ k₁ := fun h ↦ hcM_dist 0 1 (by decide) (by rw [hk₀, hk₁, h])
    have hk02 : k₀ ≠ k₂ := fun h ↦ hcM_dist 0 2 (by decide) (by rw [hk₀, hk₂, h])
    have hk12 : k₁ ≠ k₂ := fun h ↦ hcM_dist 1 2 (by decide) (by rw [hk₁, hk₂, h])
    rcases exists_pivot_pair_v4 k₀ k₁ k₂ hk01 hk02 hk12 with
      ⟨t₀, t₂, s₀, ht₂_ne, h1_raw, hs0_raw, hs1_raw, hs2_raw⟩
    refine ⟨t₀, t₂, s₀, ht₂_ne, ?_, ?_⟩
    · rw [← hk₀, ← hk₁, ← hk₂] at h1_raw
      fin_cases t₂ <;> fin_cases s₀ <;> exact h1_raw
    · intro s hs
      rw [← hk₀, ← hk₁, ← hk₂] at hs0_raw hs1_raw hs2_raw
      rw [Fin.sum_univ_three]
      fin_cases s
      · have hp := hs0_raw.resolve_left (Ne.symm hs)
        fin_cases t₀ <;> simpa [pairSumCoord, tripleCoord, cM] using hp
      · have hp := hs1_raw.resolve_left (Ne.symm hs)
        fin_cases t₀ <;> simpa [pairSumCoord, tripleCoord, cM] using hp
      · have hp := hs2_raw.resolve_left (Ne.symm hs)
        fin_cases t₀ <;> simpa [pairSumCoord, tripleCoord, cM] using hp
  rcases hex_piv M2 hM2_nz hM2_dist hM2_not_e with
    ⟨t₀, t₂, s₀, ht₂_ne, hM2_one, hM2_sum⟩
  let ya : Fin 3 → ZMod 4 := fun t ↦ if t = t₀ then 2 else 1
  let yb : Fin 3 → ZMod 4 := Function.update ya t₂ 3
  have hya_nz : ∀ t : Fin 3, ya t ≠ 0 := by
    intro t; dsimp [ya]; split_ifs <;> decide
  have hyb_nz : ∀ t : Fin 3, yb t ≠ 0 := by
    intro t; dsimp [yb]
    by_cases h : t = t₂
    · subst h; rw [Function.update_self]; decide
    · rw [Function.update_of_ne h]; exact hya_nz t
  have hπ_ya : ∀ t : Fin 3, π (ya t) = if t = t₀ then 0 else 1 := by
    intro t; dsimp [ya]; split_ifs <;> rfl
  have hπ_yb : ∀ t : Fin 3, π (yb t) = if t = t₀ then 0 else 1 := by
    intro t; dsimp [yb]
    by_cases h : t = t₂
    · subst h; simp [ht₂_ne]; rfl
    · rw [Function.update_of_ne h]; exact hπ_ya t
  have hRya_ne_s₀ : ∀ s : Fin 3, s ≠ s₀ → (∑ t : Fin 3, R s t * ya t) ≠ 0 := by
    intro s hs h0
    have hmap := congrArg π h0
    simp only [map_sum, map_mul, map_zero, hπ_ya] at hmap
    change (∑ t : Fin 3, M2 s t * (if t = t₀ then (0 : ZMod 2) else 1)) = 0 at hmap
    rw [hM2_sum s hs] at hmap
    exact one_ne_zero hmap
  have hRyb_ne_s₀ : ∀ s : Fin 3, s ≠ s₀ → (∑ t : Fin 3, R s t * yb t) ≠ 0 := by
    intro s hs h0
    have hmap := congrArg π h0
    simp only [map_sum, map_mul, map_zero, hπ_yb] at hmap
    change (∑ t : Fin 3, M2 s t * (if t = t₀ then (0 : ZMod 2) else 1)) = 0 at hmap
    rw [hM2_sum s hs] at hmap
    exact one_ne_zero hmap
  have hdiff_s₀ :
      (∑ t : Fin 3, R s₀ t * yb t) - (∑ t : Fin 3, R s₀ t * ya t) ≠ 0 := by
    rw [← Finset.sum_sub_distrib]
    have hterm : R s₀ t₂ * yb t₂ - R s₀ t₂ * ya t₂ = R s₀ t₂ * 2 := by
      have hybt2 : yb t₂ = 3 := Function.update_self t₂ 3 ya
      have hyat2 : ya t₂ = 1 := by dsimp [ya]; simp [ht₂_ne]
      rw [hybt2, hyat2, ← mul_sub]
      rfl
    have hsum_eq : (∑ t : Fin 3, (R s₀ t * yb t - R s₀ t * ya t)) = R s₀ t₂ * 2 := by
      rw [← hterm]
      refine Finset.sum_eq_single t₂ (fun t _ hne ↦ ?_) (fun hnot ↦ (hnot (Finset.mem_univ t₂)).elim)
      dsimp [yb]; rw [Function.update_of_ne hne, sub_self]
    rw [hsum_eq]
    have hodd : π (R s₀ t₂) = 1 := hM2_one
    have hmul2_ne : ∀ d : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) d = 1 → d * 2 ≠ 0 := by
      decide
    exact hmul2_ne (R s₀ t₂) hodd
  have hex_y : ∃ y : Fin 3 → ZMod 4,
      (∀ t : Fin 3, y t ≠ 0) ∧ (∀ s : Fin 3, (∑ t : Fin 3, R s t * y t) ≠ 0) := by
    by_cases ha0 : (∑ t : Fin 3, R s₀ t * ya t) ≠ 0
    · refine ⟨ya, hya_nz, fun s ↦ ?_⟩
      by_cases hs : s = s₀
      · subst hs; exact ha0
      · exact hRya_ne_s₀ s hs
    · push Not at ha0
      have hb0 : (∑ t : Fin 3, R s₀ t * yb t) ≠ 0 := by
        intro h0; apply hdiff_s₀; rw [h0, ha0, sub_self]
      refine ⟨yb, hyb_nz, fun s ↦ ?_⟩
      by_cases hs : s = s₀
      · subst hs; exact hb0
      · exact hRyb_ne_s₀ s hs
  rcases hex_y with ⟨y, hy_nz, hRy_nz⟩
  let x : Fin 3 → ZMod 4 := fun r ↦ -(∑ t : Fin 3, R r t * y t)
  have hx_nz : ∀ r : Fin 3, x r ≠ 0 := fun r ↦ neg_ne_zero.mpr (hRy_nz r)
  -- Assemble `m : Fin 6 → ZMod 4` on `image idxB` (using `x`) and `compSet` (using `y`):
  classical
  obtain ⟨m, hm_idxB, hm_idxR⟩ : ∃ m : Fin 6 → ZMod 4,
      (∀ r : Fin 3, m (idxB r) = x r) ∧ (∀ t : Fin 3, m (idxR t) = y t) := by
    let m0 : Fin 6 → ZMod 4 := fun j ↦
      if hj : j ∈ Finset.univ.image idxB then
        x (Finset.mem_image.mp hj).choose
      else
        y (eComp.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    refine ⟨m0, ?_, ?_⟩
    · intro r
      have hj : idxB r ∈ Finset.univ.image idxB :=
        Finset.mem_image_of_mem idxB (Finset.mem_univ r)
      simp only [m0, hj, ↓reduceDIte]
      rw [hidxB_inj (Finset.mem_image.mp hj).choose_spec.2]
    · intro t
      have hj : idxR t ∉ Finset.univ.image idxB := (Finset.mem_sdiff.mp (eComp t).2).2
      simp only [m0, hj, ↓reduceDIte]
      have heq : (⟨idxR t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩ : {j // j ∈ compSet}) =
          eComp t := Subtype.ext rfl
      rw [heq, Equiv.symm_apply_apply]
  refine ⟨m, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Finset.univ.image idxB
    · rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
      rw [hm_idxB r]; exact hx_nz r
    · let t : Fin 3 := eComp.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have hjt : j = idxR t := by
        dsimp [idxR, t]; rw [Equiv.apply_symm_apply]
      rw [hjt, hm_idxR t]; exact hy_nz t
  · intro s
    have hcomp_eq : compSet = Finset.univ.image idxR := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hj
        refine ⟨eComp.symm ⟨j, hj⟩, ?_⟩
        dsimp [idxR]; rw [Equiv.apply_symm_apply]
      · rintro ⟨t, rfl⟩
        exact (eComp t).2
    have hsplit : (∑ j : Fin 6, (C s j : ZMod 4) * m j) =
        (∑ j ∈ compSet, (C s j : ZMod 4) * m j) +
        (∑ j ∈ Finset.univ.image idxB, (C s j : ZMod 4) * m j) :=
      (Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image idxB))).symm
    rw [hsplit, hcomp_eq, add_comm]
    have hB_sum : (∑ j ∈ Finset.univ.image idxB, (C s j : ZMod 4) * m j) =
        ∑ r : Fin 3, B s r * x r := by
      rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hidxB_inj h)]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hm_idxB r]; rfl
    have hR_sum : (∑ j ∈ Finset.univ.image idxR, (C s j : ZMod 4) * m j) =
        ∑ t : Fin 3, CR s t * y t := by
      rw [Finset.sum_image (fun t₁ _ t₂ _ h ↦ hidxR_inj h)]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [hm_idxR t]; rfl
    rw [hB_sum, hR_sum, ← hBR]
    have hcancel : ∀ (B0 R0 : Matrix (Fin 3) (Fin 3) (ZMod 4)) (y0 : Fin 3 → ZMod 4),
        (∑ r : Fin 3, B0 s r * (-(∑ t : Fin 3, R0 r t * y0 t))) +
          (∑ t : Fin 3, (B0 * R0) s t * y0 t) = 0 := by
      intro B0 R0 y0
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      ring
    exact hcancel B R y

/-! ### Section 3: Proof of the Sharp Codimension-Three No-Free-Coordinate Threshold (`n ≥ 6`) -/

/-- Core character-matrix theorem: for every `m ≥ 4` (`n = m + 2 ≥ 6`) and every `3 × (m + 2)`
integer matrix `C` with no zero column and no standard basis vector `e_j` in `row_span_ℚ(C)`,
there exists `x ∈ charSubtorus C` with `∀ j, 1 / 4 ≤ distInt (x j)`. -/
private lemma exists_quarter_point_of_charMatrix_three {m : ℕ} (hm4 : 4 ≤ m)
    (C : Fin 3 → Fin (m + 2) → ℤ)
    (hnz_col : ∀ j : Fin (m + 2), (fun s : Fin 3 ↦ C s j) ≠ 0)
    (hnot_unit : ∀ j : Fin (m + 2),
      ¬ ∃ lam : Fin 3 → ℚ, ∀ l : Fin (m + 2),
        (∑ s : Fin 3, lam s * (C s l : ℚ)) = if l = j then 1 else 0) :
    ∃ x ∈ charSubtorus C, ∀ j : Fin (m + 2), 1 / 4 ≤ distInt (x j) := by
  have hm_pos : 0 < m := by omega
  have hm1_pos : 0 < m + 1 := by omega
  -- Reduction 1: Some column `C · j₀` is imprimitive (`|g| ≥ 2` along its saturated line):
  by_cases hred1 : ∃ j₀ : Fin (m + 2),
      ∃ (bM : Basis (Fin 3) ℤ (Fin 3 → ℤ)) (g : ℤ),
        2 ≤ |g| ∧ (fun s : Fin 3 ↦ C s j₀) = g • bM 0
  · rcases hred1 with ⟨j₀, bM, g, hg2, hj₀_eq⟩
    rcases dichotomy_along_basis hm1_pos C bM j₀.succAbove with
      ⟨x', hx'_dist, hx'_int⟩ | ⟨i_star, lam, hlam_b0, hlam_rest⟩
    · let C' : Fin 3 → Fin (m + 2) → ℤ := fun r j ↦ bM.repr (fun s ↦ C s j) r
      have hC'j₀ : C' 0 j₀ = g ∧ C' 1 j₀ = 0 ∧ C' 2 j₀ = 0 := by
        dsimp [C']
        rw [hj₀_eq, LinearEquiv.map_smul, bM.repr_self]
        simp
      let θ : ℝ := ∑ i : Fin (m + 1), (C' 0 (j₀.succAbove i) : ℝ) * x' i
      rcases exists_single_int_hit g hg2 θ with ⟨t, m₀, ht1, ht2, hit⟩
      let x : Fin (m + 2) → ℝ := j₀.insertNth t x'
      have hxj₀ : x j₀ = t := by
        dsimp [x]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₀ t x'
      have hx_rest : ∀ i : Fin (m + 1), x (j₀.succAbove i) = x' i := fun i ↦ by
        dsimp [x]; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j₀ t x' i
      refine ⟨x, ?_, ?_⟩
      · rw [← charSubtorus_basisRepr_eq bM C]
        intro r
        change ∃ z : ℤ, (∑ j : Fin (m + 2), (C' r j : ℝ) * x j) = (z : ℝ)
        rw [Fin.sum_univ_succAbove _ j₀]
        simp_rw [hxj₀, hx_rest]
        fin_cases r
        · refine ⟨m₀, ?_⟩
          change (C' 0 j₀ : ℝ) * t + θ = (m₀ : ℝ)
          rw [hC'j₀.1]; exact hit
        · rcases hx'_int 0 with ⟨z₁, hz₁⟩
          refine ⟨z₁, ?_⟩
          change (C' 1 j₀ : ℝ) * t + _ = (z₁ : ℝ)
          rw [hC'j₀.2.1]; push_cast; rw [zero_mul, zero_add]; exact hz₁
        · rcases hx'_int 1 with ⟨z₂, hz₂⟩
          refine ⟨z₂, ?_⟩
          change (C' 2 j₀ : ℝ) * t + _ = (z₂ : ℝ)
          rw [hC'j₀.2.2]; push_cast; rw [zero_mul, zero_add]; exact hz₂
      · intro j
        by_cases hj : j = j₀
        · rw [hj, hxj₀]
          exact quarter_le_distInt_of_mem_Icc ht1 ht2
        · rcases Fin.exists_succAbove_eq hj with ⟨i, rfl⟩
          rw [hx_rest i]
          exact hx'_dist i
    · exfalso
      apply hnot_unit (j₀.succAbove i_star)
      refine ⟨lam, fun l ↦ ?_⟩
      by_cases hl : l = j₀
      · subst hl
        have hne : l ≠ l.succAbove i_star := (Fin.succAbove_ne l i_star).symm
        simp only [hne, ↓reduceIte]
        have hcol : ∀ s : Fin 3, C s l = g * bM 0 s := fun s ↦ congrArg (fun f ↦ f s) hj₀_eq
        calc
          ∑ s : Fin 3, lam s * (C s l : ℚ)
            = (g : ℚ) * ∑ s : Fin 3, lam s * (bM 0 s : ℚ) := by
              simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ by ring
          _ = 0 := by rw [hlam_b0, mul_zero]
      · rcases Fin.exists_succAbove_eq hl with ⟨i, rfl⟩
        rw [hlam_rest i]
        simp [(Fin.succAbove_right_injective (p := j₀)).eq_iff]
  -- Reduction 2: Two distinct columns `j₁ ≠ j₂` are `ℚ`-proportional:
  · by_cases hred2 : ∃ (j₁ j₂ : Fin (m + 2)) (q : ℚ),
        j₁ ≠ j₂ ∧ ∀ s : Fin 3, (C s j₂ : ℚ) = q * (C s j₁ : ℚ)
    · rcases hred2 with ⟨j₁, j₂, q, hj₁₂, hpropQ⟩
      rcases exists_basis_along_vector (fun s ↦ C s j₁) (hnz_col j₁) with
        ⟨bM, a, ha_nz, hcol₁_eq, hNw⟩
      rcases hNw (fun s ↦ C s j₂) ⟨q, hpropQ⟩ with ⟨b, hcol₂_eq⟩
      have hb_nz : b ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hcol₂_eq; exact hnz_col j₂ hcol₂_eq
      rcases Fin.exists_succAbove_eq hj₁₂.symm with ⟨j₂', hj₂'_eq⟩
      let ι : Fin m → Fin (m + 2) := fun i ↦ j₁.succAbove (j₂'.succAbove i)
      rcases dichotomy_along_basis hm_pos C bM ι with
        ⟨x', hx'_dist, hx'_int⟩ | ⟨i_star, lam, hlam_b0, hlam_rest⟩
      · let C' : Fin 3 → Fin (m + 2) → ℤ := fun r j ↦ bM.repr (fun s ↦ C s j) r
        have hC'₁ : C' 0 j₁ = a ∧ C' 1 j₁ = 0 ∧ C' 2 j₁ = 0 := by
          dsimp [C']; rw [hcol₁_eq, LinearEquiv.map_smul, bM.repr_self]; simp
        have hC'₂ : C' 0 j₂ = b ∧ C' 1 j₂ = 0 ∧ C' 2 j₂ = 0 := by
          dsimp [C']; rw [hcol₂_eq, LinearEquiv.map_smul, bM.repr_self]; simp
        let θ : ℝ := ∑ i : Fin m, (C' 0 (ι i) : ℝ) * x' i
        rcases exists_pair_int_hit a b ha_nz hb_nz θ with
          ⟨t₁, t₂, m₀, ht₁1, ht₁2, ht₂1, ht₂2, hit⟩
        let x : Fin (m + 2) → ℝ := j₁.insertNth t₁ (j₂'.insertNth t₂ x')
        have hxj₁ : x j₁ = t₁ := by
          dsimp [x]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₁ _ _
        have hxj₂ : x j₂ = t₂ := by
          rw [← hj₂'_eq]
          dsimp [x]
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
            Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
        have hx_ι : ∀ i : Fin m, x (ι i) = x' i := by
          intro i
          dsimp [x, ι]
          rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
            Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
        refine ⟨x, ?_, ?_⟩
        · rw [← charSubtorus_basisRepr_eq bM C]
          intro r
          change ∃ z : ℤ, (∑ j : Fin (m + 2), (C' r j : ℝ) * x j) = (z : ℝ)
          rw [Fin.sum_univ_succAbove _ j₁, Fin.sum_univ_succAbove _ j₂', hj₂'_eq]
          change ∃ z : ℤ, (C' r j₁ : ℝ) * x j₁ + ((C' r j₂ : ℝ) * x j₂ +
            ∑ i : Fin m, (C' r (ι i) : ℝ) * x (ι i)) = (z : ℝ)
          simp_rw [hxj₁, hxj₂, hx_ι]
          fin_cases r
          · refine ⟨m₀, ?_⟩
            change (C' 0 j₁ : ℝ) * t₁ + ((C' 0 j₂ : ℝ) * t₂ + θ) = (m₀ : ℝ)
            rw [hC'₁.1, hC'₂.1]; linarith
          · rcases hx'_int 0 with ⟨z₁, hz₁⟩
            refine ⟨z₁, ?_⟩
            change (C' 1 j₁ : ℝ) * t₁ + ((C' 1 j₂ : ℝ) * t₂ + _) = (z₁ : ℝ)
            rw [hC'₁.2.1, hC'₂.2.1]; push_cast; rw [zero_mul, zero_mul, zero_add, zero_add]
            exact hz₁
          · rcases hx'_int 1 with ⟨z₂, hz₂⟩
            refine ⟨z₂, ?_⟩
            change (C' 2 j₁ : ℝ) * t₁ + ((C' 2 j₂ : ℝ) * t₂ + _) = (z₂ : ℝ)
            rw [hC'₁.2.2, hC'₂.2.2]; push_cast; rw [zero_mul, zero_mul, zero_add, zero_add]
            exact hz₂
        · intro j
          by_cases hj1 : j = j₁
          · rw [hj1, hxj₁]; exact quarter_le_distInt_of_mem_Icc ht₁1 ht₁2
          · rcases Fin.exists_succAbove_eq hj1 with ⟨k, rfl⟩
            by_cases hk2 : k = j₂'
            · rw [hk2, hj₂'_eq, hxj₂]; exact quarter_le_distInt_of_mem_Icc ht₂1 ht₂2
            · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
              change 1 / 4 ≤ distInt (x (ι i))
              rw [hx_ι i]; exact hx'_dist i
      · exfalso
        apply hnot_unit (ι i_star)
        refine ⟨lam, fun l ↦ ?_⟩
        by_cases hl1 : l = j₁
        · subst hl1
          have hne : l ≠ ι i_star := (Fin.succAbove_ne l _).symm
          simp only [hne, ↓reduceIte]
          have hcol : ∀ s : Fin 3, C s l = a * bM 0 s := fun s ↦ congrArg (fun f ↦ f s) hcol₁_eq
          calc
            ∑ s : Fin 3, lam s * (C s l : ℚ)
              = (a : ℚ) * ∑ s : Fin 3, lam s * (bM 0 s : ℚ) := by
                simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ ↦ by ring
            _ = 0 := by rw [hlam_b0, mul_zero]
        · rcases Fin.exists_succAbove_eq hl1 with ⟨k, rfl⟩
          by_cases hk2 : k = j₂'
          · subst hk2
            have hne : j₁.succAbove k ≠ ι i_star := fun h ↦
              (Fin.succAbove_ne k i_star) ((Fin.succAbove_right_injective (p := j₁)) h).symm
            simp only [hne, ↓reduceIte]
            rw [hj₂'_eq]
            have hcol : ∀ s : Fin 3, C s j₂ = b * bM 0 s := fun s ↦ congrArg (fun f ↦ f s) hcol₂_eq
            calc
              ∑ s : Fin 3, lam s * (C s j₂ : ℚ)
                = (b : ℚ) * ∑ s : Fin 3, lam s * (bM 0 s : ℚ) := by
                  simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ ↦ by ring
              _ = 0 := by rw [hlam_b0, mul_zero]
          · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
            change (∑ s : Fin 3, lam s * (C s (ι i) : ℚ)) = if ι i = ι i_star then 1 else 0
            rw [hlam_rest i]
            have hinj_ι : Function.Injective ι :=
              (Fin.succAbove_right_injective (p := j₁)).comp
                (Fin.succAbove_right_injective (p := j₂'))
            simp [hinj_ι.eq_iff]
    -- Neither Reduction 1 nor Reduction 2 holds: all columns are nonzero mod `2` and pairwise
    -- `ℚ`-linearly independent!
    · have hcol2_nz : ∀ j : Fin (m + 2), (fun s : Fin 3 ↦ (C s j : ZMod 2)) ≠ 0 := by
        intro j h0
        apply hred1
        rcases exists_basis_along_vector (fun s ↦ C s j) (hnz_col j) with
          ⟨bM, g, hg_nz, hj_eq, hNw⟩
        have hdvd2 : ∀ s : Fin 3, (2 : ℤ) ∣ C s j := fun s ↦
          (ZMod.intCast_zmod_eq_zero_iff_dvd (C s j) 2).mp (congrArg (fun f ↦ f s) h0)
        let half : Fin 3 → ℤ := fun s ↦ C s j / 2
        have hhalf_mul : ∀ s : Fin 3, C s j = 2 * half s := fun s ↦
          (Int.mul_ediv_cancel' (hdvd2 s)).symm
        rcases hNw half ⟨1 / 2, fun s ↦ by
          have hs : (C s j : ℚ) = 2 * (half s : ℚ) := by exact_mod_cast hhalf_mul s
          linarith⟩ with ⟨k, hk_eq⟩
        have hg_2k : g = 2 * k := by
          have hvec : g • bM 0 = (2 * k) • bM 0 := by
            ext s
            have h1 : C s j = g * bM 0 s := congrArg (fun f ↦ f s) hj_eq
            have h2 : half s = k * bM 0 s := congrArg (fun f ↦ f s) hk_eq
            change g * bM 0 s = (2 * k) * bM 0 s
            linarith [hhalf_mul s]
          have hrepr := congrArg (fun v ↦ bM.repr v 0) hvec
          rw [LinearEquiv.map_smul, LinearEquiv.map_smul, bM.repr_self] at hrepr
          simpa using hrepr
        have hk_nz : k ≠ 0 := fun hk0 ↦ hg_nz (by omega)
        have habs : 2 ≤ |g| := by
          rw [hg_2k, abs_mul]; norm_num; exact Int.one_le_abs hk_nz
        exact ⟨j, bM, g, habs, hj_eq⟩
      -- Case 1 vs Case 2: check whether two distinct columns agree modulo `2`:
      by_cases hcase1 : ∃ j₁ j₂ : Fin (m + 2),
          j₁ ≠ j₂ ∧ (fun s : Fin 3 ↦ (C s j₁ : ZMod 2)) = (fun s : Fin 3 ↦ (C s j₂ : ZMod 2))
      · -- Case 1: Two distinct columns `j₁ ≠ j₂` agree modulo `2` (`m ≥ 4`, i.e., `n ≥ 6`):
        rcases hcase1 with ⟨j₁, j₂, hj₁₂, hmod2⟩
        have hsum_even : ∀ s : Fin 3, (2 : ℤ) ∣ (C s j₁ + C s j₂) := by
          intro s
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd (C s j₁ + C s j₂) 2).mp ?_
          push_cast
          have hs : (C s j₁ : ZMod 2) = (C s j₂ : ZMod 2) := congrArg (fun f ↦ f s) hmod2
          rw [hs]
          have h2 : (C s j₂ : ZMod 2) + (C s j₂ : ZMod 2) = (2 : ZMod 2) * (C s j₂ : ZMod 2) := by ring
          have h20 : (2 : ZMod 2) = 0 := rfl
          rw [h2, h20, zero_mul]
        have hdiff_even : ∀ s : Fin 3, (2 : ℤ) ∣ (C s j₁ - C s j₂) := by
          intro s
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd (C s j₁ - C s j₂) 2).mp ?_
          push_cast
          have hs : (C s j₁ : ZMod 2) = (C s j₂ : ZMod 2) := congrArg (fun f ↦ f s) hmod2
          rw [hs, sub_self]
        let uPlus : Fin 3 → ℤ := fun s ↦ (C s j₁ + C s j₂) / 2
        let uMinus : Fin 3 → ℤ := fun s ↦ (C s j₁ - C s j₂) / 2
        have huPlus_mul : ∀ s : Fin 3, 2 * uPlus s = C s j₁ + C s j₂ := fun s ↦
          Int.mul_ediv_cancel' (hsum_even s)
        have huMinus_mul : ∀ s : Fin 3, 2 * uMinus s = C s j₁ - C s j₂ := fun s ↦
          Int.mul_ediv_cancel' (hdiff_even s)
        have huPlus_nz : uPlus ≠ 0 := by
          intro h0
          apply hred2
          refine ⟨j₁, j₂, -1, hj₁₂, fun s ↦ ?_⟩
          have hs : uPlus s = 0 := congrArg (fun f ↦ f s) h0
          have h2 := huPlus_mul s
          rw [hs, mul_zero] at h2
          have hZ : C s j₂ = -C s j₁ := by omega
          have hQ : (C s j₂ : ℚ) = -(C s j₁ : ℚ) := by exact_mod_cast hZ
          linarith
        have huMinus_nz : uMinus ≠ 0 := by
          intro h0
          apply hred2
          refine ⟨j₁, j₂, 1, hj₁₂, fun s ↦ ?_⟩
          have hs : uMinus s = 0 := congrArg (fun f ↦ f s) h0
          have h2 := huMinus_mul s
          rw [hs, mul_zero] at h2
          have hZ : C s j₂ = C s j₁ := by omega
          have hQ : (C s j₂ : ℚ) = (C s j₁ : ℚ) := by exact_mod_cast hZ
          linarith
        rcases exists_basis_along_vector uPlus huPlus_nz with ⟨bM_p, gp, hgp_nz, hup_eq, _⟩
        rcases exists_basis_along_vector uMinus huMinus_nz with ⟨bM_m, gm, hgm_nz, hum_eq, _⟩
        rcases Fin.exists_succAbove_eq hj₁₂.symm with ⟨j₂', hj₂'_eq⟩
        let ι : Fin m → Fin (m + 2) := fun i ↦ j₁.succAbove (j₂'.succAbove i)
        have hinj_ι : Function.Injective ι :=
          (Fin.succAbove_right_injective (p := j₁)).comp
            (Fin.succAbove_right_injective (p := j₂'))
        -- Apply dichotomy along `bM_p` (plus-diagonal `t₁ = t₂ = 1 / 2 + z / 2`) AND `bM_m`
        -- (minus-diagonal `t₁ = 1 / 2 + z / 2`, `t₂ = 1 / 2 - z / 2`):
        rcases dichotomy_along_basis hm_pos C bM_p ι with
          ⟨x', hx'_dist, hx'_int⟩ | ⟨ip, lamp, hlamp_b0, hlamp_rest⟩
        · -- Plus-diagonal lift succeeds:
          let C' : Fin 3 → Fin (m + 2) → ℤ := fun r j ↦ bM_p.repr (fun s ↦ C s j) r
          have hup_repr : bM_p.repr uPlus 0 = gp ∧ bM_p.repr uPlus 1 = 0 ∧ bM_p.repr uPlus 2 = 0 := by
            rw [hup_eq, LinearEquiv.map_smul, bM_p.repr_self]; simp
          have hsum_C' : ∀ r : Fin 3, C' r j₁ + C' r j₂ = 2 * bM_p.repr uPlus r := by
            intro r
            have hvec : (fun s ↦ C s j₁) + (fun s ↦ C s j₂) = (2 : ℤ) • uPlus := by
              ext s; exact (huPlus_mul s).symm
            have h := congrArg (fun v ↦ bM_p.repr v r) hvec
            rw [map_add, LinearEquiv.map_smul] at h
            simpa [C'] using h
          let θ : ℝ := (gp : ℝ) + ∑ i : Fin m, (C' 0 (ι i) : ℝ) * x' i
          rcases exists_diag_int_hit gp hgp_nz θ with ⟨z, m₀, hz1, hz2, hit⟩
          let t : ℝ := 1 / 2 + z / 2
          have ht1 : 1 / 4 ≤ t := by dsimp [t]; linarith
          have ht2 : t ≤ 3 / 4 := by dsimp [t]; linarith
          let x : Fin (m + 2) → ℝ := j₁.insertNth t (j₂'.insertNth t x')
          have hxj₁ : x j₁ = t := by
            dsimp [x]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₁ _ _
          have hxj₂ : x j₂ = t := by
            rw [← hj₂'_eq]; dsimp [x]
            rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
              Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
          have hx_ι : ∀ i : Fin m, x (ι i) = x' i := fun i ↦ by
            dsimp [x, ι]
            rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
              Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
          refine ⟨x, ?_, ?_⟩
          · rw [← charSubtorus_basisRepr_eq bM_p C]
            intro r
            change ∃ z_int : ℤ, (∑ j : Fin (m + 2), (C' r j : ℝ) * x j) = (z_int : ℝ)
            rw [Fin.sum_univ_succAbove _ j₁, Fin.sum_univ_succAbove _ j₂', hj₂'_eq]
            change ∃ z_int : ℤ, (C' r j₁ : ℝ) * x j₁ + ((C' r j₂ : ℝ) * x j₂ +
              ∑ i : Fin m, (C' r (ι i) : ℝ) * x (ι i)) = (z_int : ℝ)
            simp_rw [hxj₁, hxj₂, hx_ι]
            have hpair : (C' r j₁ : ℝ) * t + (C' r j₂ : ℝ) * t =
                ((bM_p.repr uPlus r : ℤ) : ℝ) * (1 + z) := by
              have hR : (C' r j₁ : ℝ) + (C' r j₂ : ℝ) = 2 * ((bM_p.repr uPlus r : ℤ) : ℝ) := by
                exact_mod_cast hsum_C' r
              dsimp [t]
              calc
                (C' r j₁ : ℝ) * (1 / 2 + z / 2) + (C' r j₂ : ℝ) * (1 / 2 + z / 2)
                  = ((C' r j₁ : ℝ) + (C' r j₂ : ℝ)) * ((1 + z) / 2) := by ring
                _ = ((bM_p.repr uPlus r : ℤ) : ℝ) * (1 + z) := by rw [hR]; ring
            fin_cases r
            · refine ⟨m₀, ?_⟩
              change (C' 0 j₁ : ℝ) * t + (C' 0 j₂ : ℝ) * t =
                ((bM_p.repr uPlus 0 : ℤ) : ℝ) * (1 + z) at hpair
              change (C' 0 j₁ : ℝ) * t + ((C' 0 j₂ : ℝ) * t +
                ∑ i : Fin m, (C' 0 (ι i) : ℝ) * x' i) = (m₀ : ℝ)
              rw [hup_repr.1] at hpair
              dsimp [θ] at hit
              linarith
            · rcases hx'_int 0 with ⟨z₁, hz₁⟩
              refine ⟨z₁, ?_⟩
              change (C' 1 j₁ : ℝ) * t + (C' 1 j₂ : ℝ) * t =
                ((bM_p.repr uPlus 1 : ℤ) : ℝ) * (1 + z) at hpair
              change (C' 1 j₁ : ℝ) * t + ((C' 1 j₂ : ℝ) * t +
                ∑ i : Fin m, (C' 1 (ι i) : ℝ) * x' i) = (z₁ : ℝ)
              rw [hup_repr.2.1] at hpair
              push_cast at hpair
              have hz₁' : ∑ i : Fin m, (C' 1 (ι i) : ℝ) * x' i = (z₁ : ℝ) := hz₁
              linarith
            · rcases hx'_int 1 with ⟨z₂, hz₂⟩
              refine ⟨z₂, ?_⟩
              change (C' 2 j₁ : ℝ) * t + (C' 2 j₂ : ℝ) * t =
                ((bM_p.repr uPlus 2 : ℤ) : ℝ) * (1 + z) at hpair
              change (C' 2 j₁ : ℝ) * t + ((C' 2 j₂ : ℝ) * t +
                ∑ i : Fin m, (C' 2 (ι i) : ℝ) * x' i) = (z₂ : ℝ)
              rw [hup_repr.2.2] at hpair
              push_cast at hpair
              have hz₂' : ∑ i : Fin m, (C' 2 (ι i) : ℝ) * x' i = (z₂ : ℝ) := hz₂
              linarith
          · intro j
            by_cases hj1 : j = j₁
            · rw [hj1, hxj₁]; exact quarter_le_distInt_of_mem_Icc ht1 ht2
            · rcases Fin.exists_succAbove_eq hj1 with ⟨k, rfl⟩
              by_cases hk2 : k = j₂'
              · rw [hk2, hj₂'_eq, hxj₂]; exact quarter_le_distInt_of_mem_Icc ht1 ht2
              · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
                change 1 / 4 ≤ distInt (x (ι i))
                rw [hx_ι i]; exact hx'_dist i
        · rcases dichotomy_along_basis hm_pos C bM_m ι with
            ⟨x', hx'_dist, hx'_int⟩ | ⟨im, lamm, hlamm_b0, hlamm_rest⟩
          · -- Minus-diagonal lift (`t₁ = 1 / 2 + z / 2`, `t₂ = 1 / 2 - z / 2`) succeeds:
            let C' : Fin 3 → Fin (m + 2) → ℤ := fun r j ↦ bM_m.repr (fun s ↦ C s j) r
            have hum_repr :
                bM_m.repr uMinus 0 = gm ∧ bM_m.repr uMinus 1 = 0 ∧ bM_m.repr uMinus 2 = 0 := by
              rw [hum_eq, LinearEquiv.map_smul, bM_m.repr_self]; simp
            have hsum_C' : ∀ r : Fin 3, C' r j₁ + C' r j₂ = 2 * bM_m.repr uPlus r := by
              intro r
              have hvec : (fun s ↦ C s j₁) + (fun s ↦ C s j₂) = (2 : ℤ) • uPlus := by
                ext s; exact (huPlus_mul s).symm
              have h := congrArg (fun v ↦ bM_m.repr v r) hvec
              rw [map_add, LinearEquiv.map_smul] at h
              simpa [C'] using h
            have hdiff_C' : ∀ r : Fin 3, C' r j₁ - C' r j₂ = 2 * bM_m.repr uMinus r := by
              intro r
              have hvec : (fun s ↦ C s j₁) - (fun s ↦ C s j₂) = (2 : ℤ) • uMinus := by
                ext s; exact (huMinus_mul s).symm
              have h := congrArg (fun v ↦ bM_m.repr v r) hvec
              rw [map_sub, LinearEquiv.map_smul] at h
              simpa [C'] using h
            let θ : ℝ := ((bM_m.repr uPlus 0 : ℤ) : ℝ) +
              ∑ i : Fin m, (C' 0 (ι i) : ℝ) * x' i
            rcases exists_diag_int_hit gm hgm_nz θ with ⟨z, m₀, hz1, hz2, hit⟩
            let t₁ : ℝ := 1 / 2 + z / 2
            let t₂ : ℝ := 1 / 2 - z / 2
            have ht₁1 : 1 / 4 ≤ t₁ := by dsimp [t₁]; linarith
            have ht₁2 : t₁ ≤ 3 / 4 := by dsimp [t₁]; linarith
            have ht₂1 : 1 / 4 ≤ t₂ := by dsimp [t₂]; linarith
            have ht₂2 : t₂ ≤ 3 / 4 := by dsimp [t₂]; linarith
            let x : Fin (m + 2) → ℝ := j₁.insertNth t₁ (j₂'.insertNth t₂ x')
            have hxj₁ : x j₁ = t₁ := by
              dsimp [x]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₁ _ _
            have hxj₂ : x j₂ = t₂ := by
              rw [← hj₂'_eq]; dsimp [x]
              rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
                Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
            have hx_ι : ∀ i : Fin m, x (ι i) = x' i := fun i ↦ by
              dsimp [x, ι]
              rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ),
                Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
            refine ⟨x, ?_, ?_⟩
            · rw [← charSubtorus_basisRepr_eq bM_m C]
              intro r
              change ∃ z_int : ℤ, (∑ j : Fin (m + 2), (C' r j : ℝ) * x j) = (z_int : ℝ)
              rw [Fin.sum_univ_succAbove _ j₁, Fin.sum_univ_succAbove _ j₂', hj₂'_eq]
              change ∃ z_int : ℤ, (C' r j₁ : ℝ) * x j₁ + ((C' r j₂ : ℝ) * x j₂ +
                ∑ i : Fin m, (C' r (ι i) : ℝ) * x (ι i)) = (z_int : ℝ)
              simp_rw [hxj₁, hxj₂, hx_ι]
              have hpair : (C' r j₁ : ℝ) * t₁ + (C' r j₂ : ℝ) * t₂ =
                  ((bM_m.repr uPlus r : ℤ) : ℝ) + ((bM_m.repr uMinus r : ℤ) : ℝ) * z := by
                have hS : (C' r j₁ : ℝ) + (C' r j₂ : ℝ) = 2 * ((bM_m.repr uPlus r : ℤ) : ℝ) := by
                  exact_mod_cast hsum_C' r
                have hD : (C' r j₁ : ℝ) - (C' r j₂ : ℝ) = 2 * ((bM_m.repr uMinus r : ℤ) : ℝ) := by
                  exact_mod_cast hdiff_C' r
                dsimp [t₁, t₂]
                calc
                  (C' r j₁ : ℝ) * (1 / 2 + z / 2) + (C' r j₂ : ℝ) * (1 / 2 - z / 2)
                    = ((C' r j₁ : ℝ) + (C' r j₂ : ℝ)) / 2 +
                      (((C' r j₁ : ℝ) - (C' r j₂ : ℝ)) / 2) * z := by ring
                  _ = ((bM_m.repr uPlus r : ℤ) : ℝ) + ((bM_m.repr uMinus r : ℤ) : ℝ) * z := by
                      rw [hS, hD]; ring
              fin_cases r
              · refine ⟨m₀, ?_⟩
                change (C' 0 j₁ : ℝ) * t₁ + (C' 0 j₂ : ℝ) * t₂ =
                  ((bM_m.repr uPlus 0 : ℤ) : ℝ) + ((bM_m.repr uMinus 0 : ℤ) : ℝ) * z at hpair
                change (C' 0 j₁ : ℝ) * t₁ + ((C' 0 j₂ : ℝ) * t₂ +
                  ∑ i : Fin m, (C' 0 (ι i) : ℝ) * x' i) = (m₀ : ℝ)
                rw [hum_repr.1] at hpair
                dsimp [θ] at hit
                linarith
              · rcases hx'_int 0 with ⟨z₁, hz₁⟩
                refine ⟨bM_m.repr uPlus 1 + z₁, ?_⟩
                change (C' 1 j₁ : ℝ) * t₁ + (C' 1 j₂ : ℝ) * t₂ =
                  ((bM_m.repr uPlus 1 : ℤ) : ℝ) + ((bM_m.repr uMinus 1 : ℤ) : ℝ) * z at hpair
                change (C' 1 j₁ : ℝ) * t₁ + ((C' 1 j₂ : ℝ) * t₂ +
                  ∑ i : Fin m, (C' 1 (ι i) : ℝ) * x' i) =
                  (((bM_m.repr uPlus 1 + z₁ : ℤ)) : ℝ)
                rw [hum_repr.2.1] at hpair
                push_cast at hpair ⊢
                have hz₁' : ∑ i : Fin m, (C' 1 (ι i) : ℝ) * x' i = (z₁ : ℝ) := hz₁
                linarith
              · rcases hx'_int 1 with ⟨z₂, hz₂⟩
                refine ⟨bM_m.repr uPlus 2 + z₂, ?_⟩
                change (C' 2 j₁ : ℝ) * t₁ + (C' 2 j₂ : ℝ) * t₂ =
                  ((bM_m.repr uPlus 2 : ℤ) : ℝ) + ((bM_m.repr uMinus 2 : ℤ) : ℝ) * z at hpair
                change (C' 2 j₁ : ℝ) * t₁ + ((C' 2 j₂ : ℝ) * t₂ +
                  ∑ i : Fin m, (C' 2 (ι i) : ℝ) * x' i) =
                  (((bM_m.repr uPlus 2 + z₂ : ℤ)) : ℝ)
                rw [hum_repr.2.2] at hpair
                push_cast at hpair ⊢
                have hz₂' : ∑ i : Fin m, (C' 2 (ι i) : ℝ) * x' i = (z₂ : ℝ) := hz₂
                linarith
            · intro j
              by_cases hj1 : j = j₁
              · rw [hj1, hxj₁]; exact quarter_le_distInt_of_mem_Icc ht₁1 ht₁2
              · rcases Fin.exists_succAbove_eq hj1 with ⟨k, rfl⟩
                by_cases hk2 : k = j₂'
                · rw [hk2, hj₂'_eq, hxj₂]; exact quarter_le_distInt_of_mem_Icc ht₂1 ht₂2
                · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
                  change 1 / 4 ≤ distInt (x (ι i))
                  rw [hx_ι i]; exact hx'_dist i
          · -- Both projections hit Right branch: impossible for `m ≥ 4` (`n ≥ 6`)!
            exfalso
            let remSet : Finset (Fin m) := (Finset.univ.erase ip).erase im
            have hrem_card : 1 < remSet.card := by
              dsimp [remSet]
              have hc1 : (Finset.univ.erase ip).card = m - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ ip)]; simp
              by_cases him : im ∈ Finset.univ.erase ip
              · rw [Finset.card_erase_of_mem him, hc1]; omega
              · rw [Finset.erase_eq_of_notMem him, hc1]; omega
            rcases Finset.one_lt_card_iff.mp hrem_card with ⟨p, q, hp_mem, hq_mem, hpq⟩
            have hp_ne_im : p ≠ im := (Finset.mem_erase.mp hp_mem).1
            have hp_ne_ip : p ≠ ip := (Finset.mem_erase.mp (Finset.mem_erase.mp hp_mem).2).1
            have hq_ne_im : q ≠ im := (Finset.mem_erase.mp hq_mem).1
            have hq_ne_ip : q ≠ ip := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_mem).2).1
            let colQ : Fin (m + 2) → (Fin 3 → ℚ) := fun j s ↦ (C s j : ℚ)
            let v : Fin 3 → (Fin 3 → ℚ) := ![colQ (ι p), colQ (ι q), colQ (ι ip)]
            have hv_li : LinearIndependent ℚ v := by
              rw [Fintype.linearIndependent_iff]
              intro a ha
              have ha2 : a 2 = 0 := by
                have hdot : ∑ s : Fin 3, lamp s * (∑ r : Fin 3, a r * v r s) = 0 := by
                  have h0 : ∀ s : Fin 3, ∑ r : Fin 3, a r * v r s = 0 := fun s ↦ by
                    simpa using congrArg (fun f ↦ f s) ha
                  simp [h0]
                have hexp : ∑ s : Fin 3, lamp s * (∑ r : Fin 3, a r * v r s) =
                    ∑ r : Fin 3, a r * (∑ s : Fin 3, lamp s * v r s) := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ ↦
                    Finset.sum_congr rfl fun s _ ↦ by ring
                rw [hexp, Fin.sum_univ_three] at hdot
                have hv0 : ∑ s : Fin 3, lamp s * v 0 s = 0 := by
                  simpa [v, colQ, hp_ne_ip] using hlamp_rest p
                have hv1 : ∑ s : Fin 3, lamp s * v 1 s = 0 := by
                  simpa [v, colQ, hq_ne_ip] using hlamp_rest q
                have hv2 : ∑ s : Fin 3, lamp s * v 2 s = 1 := by
                  simpa [v, colQ] using hlamp_rest ip
                rw [hv0, hv1, hv2] at hdot
                linarith
              have ha1 : a 1 = 0 := by
                by_contra ha1_nz
                apply hred2
                refine ⟨ι p, ι q, -a 0 / a 1, hinj_ι.ne hpq, fun s ↦ ?_⟩
                have hs : a 0 * colQ (ι p) s + a 1 * colQ (ι q) s + a 2 * colQ (ι ip) s = 0 := by
                  simpa [Fin.sum_univ_three, v] using congrArg (fun f ↦ f s) ha
                rw [ha2, zero_mul, add_zero] at hs
                have hmul : a 1 * colQ (ι q) s = (-a 0) * colQ (ι p) s := by linarith
                calc
                  colQ (ι q) s = (a 1 * colQ (ι q) s) / a 1 :=
                    (mul_div_cancel_left₀ _ ha1_nz).symm
                  _ = (-a 0 / a 1) * colQ (ι p) s := by rw [hmul, div_mul_eq_mul_div]
              have ha0 : a 0 = 0 := by
                by_contra ha0_nz
                apply hnz_col (ι p)
                ext s
                have hs : a 0 * colQ (ι p) s + a 1 * colQ (ι q) s + a 2 * colQ (ι ip) s = 0 := by
                  simpa [Fin.sum_univ_three, v] using congrArg (fun f ↦ f s) ha
                simp only [ha1, ha2, zero_mul, add_zero] at hs
                have h0Q : (C s (ι p) : ℚ) = 0 := (mul_eq_zero.mp hs).resolve_left ha0_nz
                exact_mod_cast h0Q
              intro r; fin_cases r <;> assumption
            have hv_top : Submodule.span ℚ (Set.range v) = ⊤ := by
              apply Submodule.eq_top_of_finrank_eq
              have h1 : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = 3 := by
                simpa using finrank_span_eq_card hv_li
              have h2 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by simp
              omega
            -- Compare `lamm` and `c • lamp` (`c = ∑ s, lamm s * v 2 s`) on the basis `v`:
            let c : ℚ := ∑ s : Fin 3, lamm s * v 2 s
            have hlamm_eq : ∀ w : Fin 3 → ℚ,
                (∑ s : Fin 3, lamm s * w s) = c * (∑ s : Fin 3, lamp s * w s) := by
              intro w
              have hw_mem : w ∈ Submodule.span ℚ (Set.range v) := by rw [hv_top]; trivial
              rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
              rcases hw_mem with ⟨α, rfl⟩
              have hL : (∑ s : Fin 3, lamm s * (∑ r : Fin 3, α r • v r) s) =
                  ∑ r : Fin 3, α r * (∑ s : Fin 3, lamm s * v r s) := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦
                  Finset.sum_congr rfl fun s _ ↦ by ring
              have hR : (∑ s : Fin 3, lamp s * (∑ r : Fin 3, α r • v r) s) =
                  ∑ r : Fin 3, α r * (∑ s : Fin 3, lamp s * v r s) := by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦
                  Finset.sum_congr rfl fun s _ ↦ by ring
              have hm0 : ∑ s : Fin 3, lamm s * v 0 s = 0 := by
                simpa [v, colQ, hp_ne_im] using hlamm_rest p
              have hm1 : ∑ s : Fin 3, lamm s * v 1 s = 0 := by
                simpa [v, colQ, hq_ne_im] using hlamm_rest q
              have hp0 : ∑ s : Fin 3, lamp s * v 0 s = 0 := by
                simpa [v, colQ, hp_ne_ip] using hlamp_rest p
              have hp1 : ∑ s : Fin 3, lamp s * v 1 s = 0 := by
                simpa [v, colQ, hq_ne_ip] using hlamp_rest q
              have hp2 : ∑ s : Fin 3, lamp s * v 2 s = 1 := by
                simpa [v, colQ] using hlamp_rest ip
              rw [hL, hR,
                Fin.sum_univ_three (fun r : Fin 3 ↦ α r * ∑ s : Fin 3, lamm s * v r s),
                Fin.sum_univ_three (fun r : Fin 3 ↦ α r * ∑ s : Fin 3, lamp s * v r s),
                hm0, hm1, hp0, hp1, hp2]
              dsimp [c]; ring
            have hc_nz : c ≠ 0 := by
              intro hc0
              have h1 := hlamm_rest im
              simp only [↓reduceIte] at h1
              have h2 := hlamm_eq (colQ (ι im))
              rw [hc0, zero_mul] at h2
              dsimp [colQ] at h2
              linarith
            have hlamp_up : (∑ s : Fin 3, lamp s * (uPlus s : ℚ)) = 0 := by
              have hcol : ∀ s : Fin 3, uPlus s = gp * bM_p 0 s :=
                fun s ↦ congrArg (fun f ↦ f s) hup_eq
              calc
                ∑ s : Fin 3, lamp s * (uPlus s : ℚ)
                  = (gp : ℚ) * ∑ s : Fin 3, lamp s * (bM_p 0 s : ℚ) := by
                    simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun s _ ↦ by ring
                _ = 0 := by rw [hlamp_b0, mul_zero]
            have hlamm_um : (∑ s : Fin 3, lamm s * (uMinus s : ℚ)) = 0 := by
              have hcol : ∀ s : Fin 3, uMinus s = gm * bM_m 0 s :=
                fun s ↦ congrArg (fun f ↦ f s) hum_eq
              calc
                ∑ s : Fin 3, lamm s * (uMinus s : ℚ)
                  = (gm : ℚ) * ∑ s : Fin 3, lamm s * (bM_m 0 s : ℚ) := by
                    simp_rw [hcol]; push_cast; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun s _ ↦ by ring
                _ = 0 := by rw [hlamm_b0, mul_zero]
            have hlamp_um : (∑ s : Fin 3, lamp s * (uMinus s : ℚ)) = 0 := by
              have h := hlamm_eq (fun s ↦ (uMinus s : ℚ))
              rw [hlamm_um] at h
              exact (mul_eq_zero.mp h.symm).resolve_left hc_nz
            -- Therefore `lamp` vanishes on BOTH `col j₁ = uPlus + uMinus` and
            -- `col j₂ = uPlus - uMinus`!
            have hlamp_j1 : (∑ s : Fin 3, lamp s * (C s j₁ : ℚ)) = 0 := by
              have hc1 : ∀ s : Fin 3, (C s j₁ : ℚ) = (uPlus s : ℚ) + (uMinus s : ℚ) := by
                intro s
                have hZ : C s j₁ = uPlus s + uMinus s := by
                  have := huPlus_mul s; have := huMinus_mul s; omega
                exact_mod_cast hZ
              simp_rw [hc1, mul_add, Finset.sum_add_distrib, hlamp_up, hlamp_um, add_zero]
            have hlamp_j2 : (∑ s : Fin 3, lamp s * (C s j₂ : ℚ)) = 0 := by
              have hc2 : ∀ s : Fin 3, (C s j₂ : ℚ) = (uPlus s : ℚ) - (uMinus s : ℚ) := by
                intro s
                have hZ : C s j₂ = uPlus s - uMinus s := by
                  have := huPlus_mul s; have := huMinus_mul s; omega
                exact_mod_cast hZ
              simp_rw [hc2, mul_sub, Finset.sum_sub_distrib, hlamp_up, hlamp_um, sub_self]
            apply hnot_unit (ι ip)
            refine ⟨lamp, fun l ↦ ?_⟩
            by_cases hl1 : l = j₁
            · subst hl1
              have hne : l ≠ ι ip := (Fin.succAbove_ne l _).symm
              simp [hne, hlamp_j1]
            · rcases Fin.exists_succAbove_eq hl1 with ⟨k, rfl⟩
              by_cases hk2 : k = j₂'
              · subst hk2
                have hne : j₁.succAbove k ≠ ι ip := fun h ↦
                  (Fin.succAbove_ne k ip) ((Fin.succAbove_right_injective (p := j₁)) h).symm
                simp only [hne, ↓reduceIte]
                rw [hj₂'_eq, hlamp_j2]
              · rcases Fin.exists_succAbove_eq hk2 with ⟨i, rfl⟩
                change (∑ s : Fin 3, lamp s * (C s (ι i) : ℚ)) = if ι i = ι ip then 1 else 0
                rw [hlamp_rest i]
                simp [hinj_ι.eq_iff]
      · -- Case 2: All `m + 2` columns are pairwise distinct nonzero vectors in `(ZMod 2)^3 \ {0}`:
        let f2 : Fin (m + 2) → {v : Fin 3 → ZMod 2 // v ≠ 0} :=
          fun j ↦ ⟨fun s ↦ (C s j : ZMod 2), hcol2_nz j⟩
        have hf2_inj : Function.Injective f2 := by
          intro j₁ j₂ heq
          by_contra hne
          exact hcase1 ⟨j₁, j₂, hne, congrArg Subtype.val heq⟩
        have hm_le5 : m ≤ 5 := by
          have hcard := Fintype.card_le_of_injective f2 hf2_inj
          rw [Fintype.card_fin, card_nonzero_f2_three] at hcard
          omega
        have hm_cases : m = 4 ∨ m = 5 := by omega
        rcases hm_cases with rfl | rfl
        · -- `n = 6` (`m = 4`): 4-torsion witness via `exists_zmod4_kernel_of_six_distinct_mod2`:
          have hinj6 : Function.Injective (fun j : Fin 6 ↦ fun s : Fin 3 ↦ (C s j : ZMod 2)) :=
            fun j₁ j₂ h ↦ hf2_inj (Subtype.ext h)
          rcases exists_zmod4_kernel_of_six_distinct_mod2 C hcol2_nz hinj6 with
            ⟨w4, hw4_nz, hw4_ker⟩
          let x : Fin 6 → ℝ := fun j ↦ ((w4 j).val : ℝ) / 4
          refine ⟨x, ?_, ?_⟩
          · intro s
            have hdiv4 : (4 : ℤ) ∣ ∑ j : Fin 6, C s j * ((w4 j).val : ℤ) := by
              refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp ?_
              push_cast
              have hval : ∀ j : Fin 6, (((w4 j).val : ℕ) : ZMod 4) = w4 j :=
                fun j ↦ ZMod.natCast_zmod_val (w4 j)
              simp_rw [hval]
              exact hw4_ker s
            rcases hdiv4 with ⟨z, hz⟩
            refine ⟨z, ?_⟩
            dsimp [x]
            have hR : (∑ j : Fin 6, (C s j : ℝ) * ((w4 j).val : ℝ)) = 4 * (z : ℝ) := by
              exact_mod_cast hz
            calc
              ∑ j : Fin 6, (C s j : ℝ) * (((w4 j).val : ℝ) / 4)
                = (∑ j : Fin 6, (C s j : ℝ) * ((w4 j).val : ℝ)) / 4 := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun j _ ↦ by ring
              _ = (z : ℝ) := by rw [hR]; ring
          · intro j
            have hlt4 : (w4 j).val < 4 := (w4 j).val_lt
            have hpos4 : 1 ≤ (w4 j).val := by
              by_contra h0
              have hv0 : (w4 j).val = 0 := by omega
              have hw0 : w4 j = 0 := by
                rw [← ZMod.natCast_zmod_val (w4 j), hv0]; simp
              exact hw4_nz j hw0
            have hx1 : 1 / 4 ≤ x j := by
              dsimp [x]
              have : (1 : ℝ) ≤ ((w4 j).val : ℝ) := by exact_mod_cast hpos4
              linarith
            have hx2 : x j ≤ 3 / 4 := by
              dsimp [x]
              have hle3 : (w4 j).val ≤ 3 := by omega
              have : ((w4 j).val : ℝ) ≤ (3 : ℝ) := by exact_mod_cast hle3
              linarith
            exact quarter_le_distInt_of_mem_Icc hx1 hx2
        · -- `n = 7` (`m = 5`): bijection onto `(ZMod 2)^3 \ {0}`, so `x = (1/2, …, 1/2) ∈ U`:
          have hf2_bij : Function.Bijective f2 := by
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨hf2_inj, ?_⟩
            rw [Fintype.card_fin, card_nonzero_f2_three]
          let e7 : Fin 7 ≃ {v : Fin 3 → ZMod 2 // v ≠ 0} := Equiv.ofBijective f2 hf2_bij
          let x : Fin 7 → ℝ := fun _ ↦ 1 / 2
          refine ⟨x, ?_, ?_⟩
          · intro s
            have heven : (2 : ℤ) ∣ ∑ j : Fin 7, C s j := by
              refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
              push_cast
              have hsum_eq : (∑ j : Fin 7, (C s j : ZMod 2)) =
                  ∑ v : {v : Fin 3 → ZMod 2 // v ≠ 0}, v.1 s :=
                Fintype.sum_equiv e7 _ _ (fun _ ↦ rfl)
              rw [hsum_eq, sum_nonzero_f2_three s]
            rcases heven with ⟨z, hz⟩
            refine ⟨z, ?_⟩
            dsimp [x]
            have hR : (∑ j : Fin 7, (C s j : ℝ)) = 2 * (z : ℝ) := by exact_mod_cast hz
            calc
              ∑ j : Fin 7, (C s j : ℝ) * (1 / 2 : ℝ)
                = (∑ j : Fin 7, (C s j : ℝ)) * (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
              _ = (z : ℝ) := by rw [hR]; ring
          · intro _
            dsimp [x]
            exact quarter_le_distInt_of_mem_Icc (by norm_num) (by norm_num)

/-- **Theorem 1 (Sharp Codimension-Three No-Free-Coordinate Loneliness Threshold)**:
for every `n ≥ 6` and every proper `(n - 3)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` without a free
coordinate, `1 / 4 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 1 / 4`. -/
theorem no_free_coord_codim_three_loneliness_ge_quarter {n : ℕ} (hn6 : 6 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : IsSubtorusOfDim (n - 3) n U)
    (hprop : IsProperSubtorus U) (hnofree : ¬ HasFreeCoordinate U) :
    1 / 4 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 1 / 4 := by
  have hn_pos : 0 < n := by omega
  rcases exists_surjective_charMatrix_of_isSubtorusOfDim hU with
    ⟨_, C0, _, hU_eq, hzero_free, hproper_not_unit⟩
  have hd3 : n - (n - 3) = 3 := by omega
  have hm4 : 4 ≤ n - 2 := by omega
  have hn_eq : (n - 2) + 2 = n := by omega
  let eR : Fin 3 ≃ Fin (n - (n - 3)) := finCongr hd3.symm
  let eC : Fin ((n - 2) + 2) ≃ Fin n := finCongr hn_eq
  let C : Fin 3 → Fin ((n - 2) + 2) → ℤ := fun s j ↦ C0 (eR s) (eC j)
  have hnz_col : ∀ j : Fin ((n - 2) + 2), (fun s : Fin 3 ↦ C s j) ≠ 0 := by
    intro j h0
    apply hnofree
    apply hzero_free
    refine ⟨eC j, fun s0 ↦ ?_⟩
    have hs : s0 = eR (eR.symm s0) := (eR.apply_symm_apply s0).symm
    rw [hs]
    exact congrArg (fun f ↦ f (eR.symm s0)) h0
  have hnot_unit : ∀ j : Fin ((n - 2) + 2),
      ¬ ∃ lam : Fin 3 → ℚ, ∀ l : Fin ((n - 2) + 2),
        (∑ s : Fin 3, lam s * (C s l : ℚ)) = if l = j then 1 else 0 := by
    intro j ⟨lam, hlam⟩
    apply hproper_not_unit hprop (eC j)
    refine ⟨fun s0 ↦ lam (eR.symm s0), fun l0 ↦ ?_⟩
    have hl : l0 = eC (eC.symm l0) := (eC.apply_symm_apply l0).symm
    have hsum : (∑ s0 : Fin (n - (n - 3)), lam (eR.symm s0) * (C0 s0 l0 : ℚ)) =
        ∑ s : Fin 3, lam s * (C s (eC.symm l0) : ℚ) := by
      symm
      refine Fintype.sum_equiv eR _ _ fun s ↦ ?_
      dsimp [C]
      rw [eR.symm_apply_apply, ← hl]
    rw [hsum, hlam (eC.symm l0)]
    by_cases h : l0 = eC j
    · subst h; simp
    · have hne : eC.symm l0 ≠ j := fun h' ↦ h (by rw [← h', eC.apply_symm_apply])
      simp [h, hne]
  rcases exists_quarter_point_of_charMatrix_three hm4 C hnz_col hnot_unit with ⟨x0, hx0_mem, hx0_d⟩
  let x : Fin n → ℝ := fun j0 ↦ x0 (eC.symm j0)
  have hxU : x ∈ U := by
    rw [hU_eq]
    intro s0
    rcases hx0_mem (eR.symm s0) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hsum : (∑ j0 : Fin n, (C0 s0 j0 : ℝ) * x j0) =
        ∑ j : Fin ((n - 2) + 2), (C (eR.symm s0) j : ℝ) * x0 j := by
      symm
      refine Fintype.sum_equiv eC _ _ fun j ↦ ?_
      dsimp [C, x]
      rw [eR.apply_symm_apply, eC.symm_apply_apply]
    rw [hsum, hz]
  have hx_dist : ∀ j0 : Fin n, 1 / 4 ≤ distInt (x j0) := fun j0 ↦ hx0_d (eC.symm j0)
  have hml : 1 / 4 ≤ subtorusMaxLoneliness U :=
    (le_subtorusMaxLoneliness_iff_exists hn_pos hU).mpr ⟨x, hxU, hx_dist⟩
  have hd : subtorusCenterDist U ≤ 1 / 4 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU]; linarith
  exact ⟨hml, hd⟩

/-! ### Section 4: Two-Sided Sharpness (`ML = 1 / 4` for All `n ≥ 6`, and `ML = 2 / 9` at `n = 5`) -/

/-- The classical `3`-runner upper bound on the circle `T_{(1, 2, 3)}`: for every `t : ℝ`,
`min(‖t‖, ‖2t‖, ‖3t‖) ≤ 1 / 4`. -/
private lemma min_one_two_three_le_quarter (t : ℝ) :
    ¬ (1 / 4 < distInt t ∧ 1 / 4 < distInt (2 * t) ∧ 1 / 4 < distInt (3 * t)) := by
  rintro ⟨h1, h2, h3⟩
  let f : ℝ := Int.fract t
  have hf0 : 0 ≤ f := Int.fract_nonneg t
  have hf1 : f < 1 := Int.fract_lt_one t
  have hd1 : distInt t = min f (1 - f) := distInt_eq_fract t
  rw [hd1, lt_min_iff] at h1
  have hfl1 : 1 / 4 < f := h1.1
  have hfl2 : f < 3 / 4 := by linarith [h1.2]
  have hd2_eq : distInt (2 * t) = distInt (2 * f) := by
    have : 2 * t = 2 * f + ((2 * ⌊t⌋ : ℤ) : ℝ) := by
      push_cast; dsimp [f]; linarith [Int.floor_add_fract t]
    rw [this, distInt_add_int]
  have hd3_eq : distInt (3 * t) = distInt (3 * f) := by
    have : 3 * t = 3 * f + ((3 * ⌊t⌋ : ℤ) : ℝ) := by
      push_cast; dsimp [f]; linarith [Int.floor_add_fract t]
    rw [this, distInt_add_int]
  rw [hd2_eq] at h2
  rw [hd3_eq] at h3
  have habs2 : 1 / 4 < |2 * f - ((1 : ℤ) : ℝ)| :=
    lt_of_lt_of_le h2 (distInt_le_abs_sub_int (2 * f) 1)
  have habs3_1 : 1 / 4 < |3 * f - ((1 : ℤ) : ℝ)| :=
    lt_of_lt_of_le h3 (distInt_le_abs_sub_int (3 * f) 1)
  have habs3_2 : 1 / 4 < |3 * f - ((2 : ℤ) : ℝ)| :=
    lt_of_lt_of_le h3 (distInt_le_abs_sub_int (3 * f) 2)
  push_cast at habs2 habs3_1 habs3_2
  rcases lt_trichotomy (2 * f) 1 with h2lt | h2eq | h2gt
  · rw [abs_of_neg (sub_neg.mpr h2lt)] at habs2
    have hf_lt38 : f < 3 / 8 := by linarith
    have h3_near1 : |3 * f - 1| < 1 / 4 := by
      rw [abs_lt]; constructor <;> linarith
    linarith
  · rw [h2eq, sub_self, abs_zero] at habs2
    norm_num at habs2
  · rw [abs_of_pos (sub_pos.mpr h2gt)] at habs2
    have hf_gt58 : 5 / 8 < f := by linarith
    have h3_near2 : |3 * f - 2| < 1 / 4 := by
      rw [abs_lt]; constructor <;> linarith
    linarith

/-- Non-integrality helper: if `0 < q < 1`, `(q : ℝ)` is not an integer. -/
private lemma not_exists_int_eq_of_Ioo {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ¬ ∃ m : ℤ, y = (m : ℝ) := by
  rintro ⟨m, rfl⟩
  have h0 : (0 : ℤ) < m := by exact_mod_cast hy0
  have h1 : m < (1 : ℤ) := by exact_mod_cast hy1
  omega

/-- **Theorem 2a (Sharpness of the `1 / 4` Threshold for Every `n ≥ 6`)**:
for every `n ≥ 6`, the explicit `(n - 3)`-dimensional subtorus
`U_n = T_{(1, 2, 3)} × H_{(1, …, 1)} ⊆ (ℝ/ℤ)^n` is proper, has no free coordinate, and achieves
`subtorusMaxLoneliness U_n = 1 / 4` and `subtorusCenterDist U_n = 1 / 4`. -/
theorem exists_no_free_coord_codim_three_eq_quarter (n : ℕ) (hn6 : 6 ≤ n) :
    ∃ U : Set (Fin n → ℝ),
      IsSubtorusOfDim (n - 3) n U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 1 / 4 ∧
      subtorusCenterDist U = 1 / 4 := by
  let u : Fin (n - 3) → Fin n → ℤ := fun r j ↦
    if r.1 = 0 then
      if j.1 = 0 then 1 else if j.1 = 1 then 2 else if j.1 = 2 then 3 else 0
    else
      if j.1 = 3 then 1 else if j.1 = 3 + r.1 then -1 else 0
  let U : Set (Fin n → ℝ) := subtorusFromGenerators u
  have hli : LinearIndependent ℝ (fun r : Fin (n - 3) ↦ fun j : Fin n ↦ (u r j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα r
    have hr_bound : r.1 < n - 3 := r.2
    by_cases hr0 : r.1 = 0
    · have hj0 := congrArg (fun f ↦ f ⟨0, by omega⟩) hα
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj0
      have hsingle : (∑ s : Fin (n - 3), α s * (u s ⟨0, by omega⟩ : ℝ)) = α r := by
        rw [Finset.sum_eq_single r]
        · simp [u, hr0]
        · intro s _ hne
          have hs0 : s.1 ≠ 0 := fun h ↦ hne (Fin.ext (h.trans hr0.symm))
          have h0_ne : (0 : ℕ) ≠ 3 + s.1 := by omega
          simp [u, hs0, h0_ne]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      linarith
    · have hjr := congrArg (fun f ↦ f ⟨3 + r.1, by omega⟩) hα
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hjr
      have hsingle : (∑ s : Fin (n - 3), α s * (u s ⟨3 + r.1, by omega⟩ : ℝ)) = -α r := by
        rw [Finset.sum_eq_single r]
        · simp [u, hr0]
        · intro s _ hne
          by_cases hs0 : s.1 = 0
          · have h1 : 3 + r.1 ≠ 1 := by omega
            have h2 : 3 + r.1 ≠ 2 := by omega
            simp [u, hs0, h1, h2]
          · have hrs : r.1 ≠ s.1 := fun h ↦ hne (Fin.ext h).symm
            simp [u, hs0, hr0, hrs]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      linarith
  have hU_dim : IsSubtorusOfDim (n - 3) n U := ⟨u, hli, rfl⟩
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
          · refine ⟨⟨1, by omega⟩, ?_⟩
            simp [u, hj3]
          · refine ⟨⟨j.1 - 3, by omega⟩, ?_⟩
            have hr_ne0 : j.1 - 3 ≠ 0 := by omega
            have hadd : 3 + (j.1 - 3) = j.1 := by omega
            simp [u, hr_ne0, hj3, hadd]
  have hU_nofree : ¬ HasFreeCoordinate U := by
    rintro ⟨j₀, hj₀⟩
    have h0U : (0 : Fin n → ℝ) ∈ U := zero_mem_subtorusFromGenerators u
    have hpt : Function.update (0 : Fin n → ℝ) j₀ (1 / 5 : ℝ) ∈ U := hj₀ 0 h0U (1 / 5)
    rcases hpt with ⟨α, z, hxz⟩
    let r0 : Fin (n - 3) := ⟨0, by omega⟩
    have hcol0 : (∑ r : Fin (n - 3), α r * (u r ⟨0, by omega⟩ : ℝ)) = α r0 := by
      rw [Finset.sum_eq_single r0]
      · simp [u, r0]
      · intro r _ hne
        have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        have h0_ne : (0 : ℕ) ≠ 3 + r.1 := by omega
        simp [u, hr, h0_ne]
      · intro hnot; exact (hnot (Finset.mem_univ r0)).elim
    have hcol1 : (∑ r : Fin (n - 3), α r * (u r ⟨1, by omega⟩ : ℝ)) = 2 * α r0 := by
      rw [Finset.sum_eq_single r0]
      · simp [u, r0]; ring
      · intro r _ hne
        have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        have h1_ne : (1 : ℕ) ≠ 3 + r.1 := by omega
        simp [u, hr, h1_ne]
      · intro hnot; exact (hnot (Finset.mem_univ r0)).elim
    have hcol2 : (∑ r : Fin (n - 3), α r * (u r ⟨2, by omega⟩ : ℝ)) = 3 * α r0 := by
      rw [Finset.sum_eq_single r0]
      · simp [u, r0]; ring
      · intro r _ hne
        have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        have h2_ne : (2 : ℕ) ≠ 3 + r.1 := by omega
        simp [u, hr, h2_ne]
      · intro hnot; exact (hnot (Finset.mem_univ r0)).elim
    have hx0 : Function.update (0 : Fin n → ℝ) j₀ (1 / 5 : ℝ) ⟨0, by omega⟩ =
        α r0 + (z ⟨0, by omega⟩ : ℝ) := by rw [hxz ⟨0, by omega⟩, hcol0]
    have hx1 : Function.update (0 : Fin n → ℝ) j₀ (1 / 5 : ℝ) ⟨1, by omega⟩ =
        2 * α r0 + (z ⟨1, by omega⟩ : ℝ) := by rw [hxz ⟨1, by omega⟩, hcol1]
    have hx2 : Function.update (0 : Fin n → ℝ) j₀ (1 / 5 : ℝ) ⟨2, by omega⟩ =
        3 * α r0 + (z ⟨2, by omega⟩ : ℝ) := by rw [hxz ⟨2, by omega⟩, hcol2]
    by_cases hj0_0 : j₀ = ⟨0, by omega⟩
    · subst hj0_0
      have hne1 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; norm_num at this
      simp only [Function.update_self] at hx0
      simp only [Function.update_of_ne hne1, Pi.zero_apply] at hx1
      apply not_exists_int_eq_of_Ioo (y := 2 / 5) (by norm_num) (by norm_num)
      refine ⟨2 * z ⟨0, by omega⟩ - z ⟨1, by omega⟩, ?_⟩
      push_cast; linarith
    · by_cases hj0_1 : j₀ = ⟨1, by omega⟩
      · subst hj0_1
        have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; norm_num at this
        simp only [Function.update_of_ne hne0, Pi.zero_apply] at hx0
        simp only [Function.update_self] at hx1
        apply not_exists_int_eq_of_Ioo (y := 4 / 5) (by norm_num) (by norm_num)
        refine ⟨1 + 2 * z ⟨0, by omega⟩ - z ⟨1, by omega⟩, ?_⟩
        push_cast; linarith
      · by_cases hj0_2 : j₀ = ⟨2, by omega⟩
        · subst hj0_2
          have hne0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; norm_num at this
          simp only [Function.update_of_ne hne0, Pi.zero_apply] at hx0
          simp only [Function.update_self] at hx2
          apply not_exists_int_eq_of_Ioo (y := 4 / 5) (by norm_num) (by norm_num)
          refine ⟨1 + 3 * z ⟨0, by omega⟩ - z ⟨2, by omega⟩, ?_⟩
          push_cast; linarith
        · -- `j₀.1 ≥ 3`: sum of `Function.update 0 j₀ (1/5)` over `{j | 3 ≤ j.1}` equals `1/5 ∈ ℤ`!
          have hj3 : 3 ≤ j₀.1 := by
            by_contra hlt
            have hcases : j₀.1 = 0 ∨ j₀.1 = 1 ∨ j₀.1 = 2 := by omega
            rcases hcases with h0 | h1 | h2
            · exact hj0_0 (Fin.ext h0)
            · exact hj0_1 (Fin.ext h1)
            · exact hj0_2 (Fin.ext h2)
          let tailSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 3 ≤ j.1)
          have hj₀_tail : j₀ ∈ tailSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj3⟩
          have hsum_lhs : (∑ j ∈ tailSet, Function.update (0 : Fin n → ℝ) j₀ (1 / 5 : ℝ) j) =
              1 / 5 := by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hne; simp [Function.update_of_ne hne]
            · intro hnot; exact (hnot hj₀_tail).elim
          have hrow_tail : ∀ r : Fin (n - 3), (∑ j ∈ tailSet, (u r j : ℝ)) = 0 := by
            intro r
            by_cases hr0 : r.1 = 0
            · refine Finset.sum_eq_zero fun j hj ↦ ?_
              have h3 : 3 ≤ j.1 := (Finset.mem_filter.mp hj).2
              have h0 : j.1 ≠ 0 := by omega
              have h1 : j.1 ≠ 1 := by omega
              have h2 : j.1 ≠ 2 := by omega
              simp [u, hr0, h0, h1, h2]
            · have hr_bound : r.1 < n - 3 := r.2
              let jA : Fin n := ⟨3, by omega⟩
              let jB : Fin n := ⟨3 + r.1, by omega⟩
              have hjAB : jA ≠ jB := fun h ↦ by
                have := congrArg Fin.val h; dsimp [jA, jB] at this; omega
              have hjA_mem : jA ∈ tailSet := Finset.mem_filter.mpr ⟨Finset.mem_univ jA, by dsimp [jA]; omega⟩
              have hjB_mem : jB ∈ tailSet := Finset.mem_filter.mpr ⟨Finset.mem_univ jB, by dsimp [jB]; omega⟩
              have hsub : ({jA, jB} : Finset (Fin n)) ⊆ tailSet := by
                intro j hj
                rcases Finset.mem_insert.mp hj with rfl | hj'
                · exact hjA_mem
                · rw [Finset.mem_singleton.mp hj']; exact hjB_mem
              rw [← Finset.sum_sdiff hsub]
              have hrest0 : ∑ j ∈ tailSet \ {jA, jB}, (u r j : ℝ) = 0 := by
                refine Finset.sum_eq_zero fun j hj ↦ ?_
                have hnot := (Finset.mem_sdiff.mp hj).2
                have hne3 : j.1 ≠ 3 := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
                have hner : j.1 ≠ 3 + r.1 := fun h ↦
                  hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
                simp [u, hr0, hne3, hner]
              rw [hrest0, zero_add, Finset.sum_pair hjAB]
              simp [u, hr0, jA, jB]
          have hsum_rhs : (∑ j ∈ tailSet, Function.update (0 : Fin n → ℝ) j₀ (1 / 5 : ℝ) j) =
              ((∑ j ∈ tailSet, z j : ℤ) : ℝ) := by
            simp_rw [hxz, Finset.sum_add_distrib]
            have h0_sum : (∑ j ∈ tailSet, ∑ r : Fin (n - 3), α r * (u r j : ℝ)) = 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              rw [← Finset.mul_sum, hrow_tail r, mul_zero]
            rw [h0_sum, zero_add]
            push_cast; rfl
          apply not_exists_int_eq_of_Ioo (y := 1 / 5) (by norm_num) (by norm_num)
          exact ⟨∑ j ∈ tailSet, z j, hsum_lhs.symm.trans hsum_rhs⟩
  have hge := (no_free_coord_codim_three_loneliness_ge_quarter hn6 hU_dim hU_prop hU_nofree).1
  have hle : subtorusMaxLoneliness U ≤ 1 / 4 := by
    rcases exists_mem_attains_loneliness_and_centerDist u with ⟨x₀, hx₀, hml_eq, _, _, _⟩
    rw [← hml_eq]
    by_contra hgt
    have hlt : 1 / 4 < pointLoneliness x₀ := lt_of_not_ge hgt
    rcases hx₀ with ⟨α, z, hxz⟩
    let r0 : Fin (n - 3) := ⟨0, by omega⟩
    have hd0 : 1 / 4 < distInt (α r0) := by
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ ⟨0, by omega⟩)
      have hx0 : x₀ ⟨0, by omega⟩ = α r0 + (z ⟨0, by omega⟩ : ℝ) := by
        rw [hxz ⟨0, by omega⟩]
        have hs : (∑ r : Fin (n - 3), α r * (u r ⟨0, by omega⟩ : ℝ)) = α r0 := by
          rw [Finset.sum_eq_single r0]
          · simp [u, r0]
          · intro r _ hne
            have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            have h0_ne : (0 : ℕ) ≠ 3 + r.1 := by omega
            simp [u, hr, h0_ne]
          · intro hnot; exact (hnot (Finset.mem_univ r0)).elim
        rw [hs]
      rwa [hx0, distInt_add_int] at h
    have hd1 : 1 / 4 < distInt (2 * α r0) := by
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ ⟨1, by omega⟩)
      have hx1 : x₀ ⟨1, by omega⟩ = 2 * α r0 + (z ⟨1, by omega⟩ : ℝ) := by
        rw [hxz ⟨1, by omega⟩]
        have hs : (∑ r : Fin (n - 3), α r * (u r ⟨1, by omega⟩ : ℝ)) = 2 * α r0 := by
          rw [Finset.sum_eq_single r0]
          · simp [u, r0]; ring
          · intro r _ hne
            have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            have h1_ne : (1 : ℕ) ≠ 3 + r.1 := by omega
            simp [u, hr, h1_ne]
          · intro hnot; exact (hnot (Finset.mem_univ r0)).elim
        rw [hs]
      rwa [hx1, distInt_add_int] at h
    have hd2 : 1 / 4 < distInt (3 * α r0) := by
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ ⟨2, by omega⟩)
      have hx2 : x₀ ⟨2, by omega⟩ = 3 * α r0 + (z ⟨2, by omega⟩ : ℝ) := by
        rw [hxz ⟨2, by omega⟩]
        have hs : (∑ r : Fin (n - 3), α r * (u r ⟨2, by omega⟩ : ℝ)) = 3 * α r0 := by
          rw [Finset.sum_eq_single r0]
          · simp [u, r0]; ring
          · intro r _ hne
            have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
            have h2_ne : (2 : ℕ) ≠ 3 + r.1 := by omega
            simp [u, hr, h2_ne]
          · intro hnot; exact (hnot (Finset.mem_univ r0)).elim
        rw [hs]
      rwa [hx2, distInt_add_int] at h
    exact min_one_two_three_le_quarter (α r0) ⟨hd0, hd1, hd2⟩
  have hml_quarter : subtorusMaxLoneliness U = 1 / 4 := le_antisymm hle hge
  have hd_quarter : subtorusCenterDist U = 1 / 4 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU_dim, hml_quarter]; norm_num
  exact ⟨U, hU_dim, hU_prop, hU_nofree, hml_quarter, hd_quarter⟩

/-- Helper upper bound on `{(X, Y, X + Y, X + 2Y, 4Y)}` when `y ∈ (5 / 9, 25 / 36)` and
`x ∈ (2 / 9, 7 / 9)`. -/
private lemma five_subtorus_branch_contradiction {x y : ℝ}
    (hx1 : 2 / 9 < x) (hx2 : x < 7 / 9) (hy1 : 5 / 9 < y) (hy2 : y < 25 / 36)
    (hxy : 2 / 9 < distInt (x + y)) (hx2y : 2 / 9 < distInt (x + 2 * y)) : False := by
  have habs1 : 2 / 9 < |(x + y) - ((1 : ℤ) : ℝ)| :=
    lt_of_lt_of_le hxy (distInt_le_abs_sub_int (x + y) 1)
  have habs2 : 2 / 9 < |(x + 2 * y) - ((2 : ℤ) : ℝ)| :=
    lt_of_lt_of_le hx2y (distInt_le_abs_sub_int (x + 2 * y) 2)
  push_cast at habs1 habs2
  have hxy_gt : 11 / 9 < x + y := by
    rcases lt_or_ge (x + y - 1) 0 with hneg | hnn
    · rw [abs_of_neg hneg] at habs1; linarith
    · rw [abs_of_nonneg hnn] at habs1; linarith
  have hnear2 : |(x + 2 * y) - 2| < 2 / 9 := by
    rw [abs_lt]; constructor <;> linarith
  linarith

/-- **Theorem 2b (Sharpness of the Dimension Cutoff `n ≥ 6` at `n = 5`)**:
at `n = 5` (`n - 3 = 2`), the `2`-dimensional subtorus
`U₅ = {(X, Y, X + Y, X + 2Y, 4Y)} ⊆ (ℝ/ℤ)^5` (which coincides up to signed coordinate permutation
with the torus `P = {(y, 4y, x, x - y, x - 2y)}` of Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`,
Supplement B Theorem B1.1(2)) is proper, has no free coordinate, and satisfies
`subtorusMaxLoneliness U₅ = 2 / 9 < 1 / 4` and `subtorusCenterDist U₅ = 5 / 18 > 1 / 4`, certifying
that the dimension cutoff `n ≥ 6` in `no_free_coord_codim_three_loneliness_ge_quarter` is sharp. -/
theorem no_free_coord_five_subtorus_eq_two_ninths :
    ∃ U : Set (Fin 5 → ℝ),
      IsSubtorusOfDim 2 5 U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 2 / 9 ∧
      subtorusCenterDist U = 5 / 18 := by
  let u : Fin 2 → Fin 5 → ℤ := ![![1, 0, 1, 1, 0], ![0, 1, 1, 2, 4]]
  let U : Set (Fin 5 → ℝ) := subtorusFromGenerators u
  have hli : LinearIndependent ℝ (fun r : Fin 2 ↦ fun j : Fin 5 ↦ (u r j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα r
    fin_cases r
    · have h0 := congrArg (fun f ↦ f 0) hα
      simpa [Fin.sum_univ_two, u] using h0
    · have h1 := congrArg (fun f ↦ f 1) hα
      simpa [Fin.sum_univ_two, u] using h1
  have hU_dim : IsSubtorusOfDim 2 5 U := ⟨u, hli, rfl⟩
  have hU_prop : IsProperSubtorus U := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro j
    fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have hU_nofree : ¬ HasFreeCoordinate U := by
    rintro ⟨j₀, hj₀⟩
    have hpt : Function.update (0 : Fin 5 → ℝ) j₀ (1 / 9 : ℝ) ∈ U :=
      hj₀ 0 (zero_mem_subtorusFromGenerators u) (1 / 9)
    rcases hpt with ⟨α, z, hxz⟩
    fin_cases j₀
    · have h0 := hxz 0; have h1 := hxz 1; have h2 := hxz 2
      change Function.update (0 : Fin 5 → ℝ) 0 (1 / 9) 0 = _ at h0
      change Function.update (0 : Fin 5 → ℝ) 0 (1 / 9) 1 = _ at h1
      change Function.update (0 : Fin 5 → ℝ) 0 (1 / 9) 2 = _ at h2
      simp only [Fin.sum_univ_two, u, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 5) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 5) ≠ 0), Pi.zero_apply] at h0 h1 h2
      push_cast at h0 h1 h2
      apply not_exists_int_eq_of_Ioo (y := 1 / 9) (by norm_num) (by norm_num)
      refine ⟨z 0 + z 1 - z 2, ?_⟩; push_cast; linarith
    · have h1 := hxz 1; have h4 := hxz 4
      change Function.update (0 : Fin 5 → ℝ) 1 (1 / 9) 1 = _ at h1
      change Function.update (0 : Fin 5 → ℝ) 1 (1 / 9) 4 = _ at h4
      simp only [Fin.sum_univ_two, u, Function.update_self,
        Function.update_of_ne (by decide : (4 : Fin 5) ≠ 1), Pi.zero_apply] at h1 h4
      push_cast at h1 h4
      apply not_exists_int_eq_of_Ioo (y := 4 / 9) (by norm_num) (by norm_num)
      refine ⟨4 * z 1 - z 4, ?_⟩; push_cast; linarith
    · have h0 := hxz 0; have h1 := hxz 1; have h2 := hxz 2
      change Function.update (0 : Fin 5 → ℝ) 2 (1 / 9) 0 = _ at h0
      change Function.update (0 : Fin 5 → ℝ) 2 (1 / 9) 1 = _ at h1
      change Function.update (0 : Fin 5 → ℝ) 2 (1 / 9) 2 = _ at h2
      simp only [Fin.sum_univ_two, u, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 5) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 5) ≠ 2), Pi.zero_apply] at h0 h1 h2
      push_cast at h0 h1 h2
      apply not_exists_int_eq_of_Ioo (y := 8 / 9) (by norm_num) (by norm_num)
      refine ⟨1 + z 0 + z 1 - z 2, ?_⟩; push_cast; linarith
    · have h0 := hxz 0; have h1 := hxz 1; have h3 := hxz 3
      change Function.update (0 : Fin 5 → ℝ) 3 (1 / 9) 0 = _ at h0
      change Function.update (0 : Fin 5 → ℝ) 3 (1 / 9) 1 = _ at h1
      change Function.update (0 : Fin 5 → ℝ) 3 (1 / 9) 3 = _ at h3
      simp only [Fin.sum_univ_two, u, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 5) ≠ 3),
        Function.update_of_ne (by decide : (1 : Fin 5) ≠ 3), Pi.zero_apply] at h0 h1 h3
      push_cast at h0 h1 h3
      apply not_exists_int_eq_of_Ioo (y := 8 / 9) (by norm_num) (by norm_num)
      refine ⟨1 + z 0 + 2 * z 1 - z 3, ?_⟩; push_cast; linarith
    · have h1 := hxz 1; have h4 := hxz 4
      change Function.update (0 : Fin 5 → ℝ) 4 (1 / 9) 1 = _ at h1
      change Function.update (0 : Fin 5 → ℝ) 4 (1 / 9) 4 = _ at h4
      simp only [Fin.sum_univ_two, u, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 5) ≠ 4), Pi.zero_apply] at h1 h4
      push_cast at h1 h4
      apply not_exists_int_eq_of_Ioo (y := 8 / 9) (by norm_num) (by norm_num)
      refine ⟨1 + 4 * z 1 - z 4, ?_⟩; push_cast; linarith
  -- Lower bound `2 / 9 ≤ subtorusMaxLoneliness U` at `(X, Y) = (2 / 9, 5 / 9)`:
  have hge : 2 / 9 ≤ subtorusMaxLoneliness U := by
    rw [le_subtorusMaxLoneliness_iff_exists (by decide : 0 < 5) hU_dim]
    let xw : Fin 5 → ℝ := ![2 / 9, 5 / 9, 7 / 9, 12 / 9, 20 / 9]
    refine ⟨xw, ?_, ?_⟩
    · refine ⟨![2 / 9, 5 / 9], 0, fun j ↦ ?_⟩
      fin_cases j <;> norm_num [xw, u, Fin.sum_univ_two]
    · intro j
      have hdist_val : ∀ (a : ℝ) (m : ℤ), 2 / 9 ≤ a - (m : ℝ) → a - (m : ℝ) ≤ 7 / 9 →
          2 / 9 ≤ distInt a := by
        intro a m hlo hhi
        rw [← distInt_sub_int a m]
        set v := a - (m : ℝ)
        have hfl : ⌊v⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
        simp only [distInt_eq_fract]
        rw [Int.fract, hfl]; simp; constructor <;> linarith
      fin_cases j
      · exact hdist_val (2 / 9) 0 (by norm_num) (by norm_num)
      · exact hdist_val (5 / 9) 0 (by norm_num) (by norm_num)
      · exact hdist_val (7 / 9) 0 (by norm_num) (by norm_num)
      · exact hdist_val (12 / 9) 1 (by norm_num) (by norm_num)
      · exact hdist_val (20 / 9) 2 (by norm_num) (by norm_num)
  -- Upper bound `subtorusMaxLoneliness U ≤ 2 / 9`:
  have hle : subtorusMaxLoneliness U ≤ 2 / 9 := by
    rcases exists_mem_attains_loneliness_and_centerDist u with ⟨x₀, hx₀, hml_eq, _, _, _⟩
    rw [← hml_eq]
    by_contra hgt
    have hlt : 2 / 9 < pointLoneliness x₀ := lt_of_not_ge hgt
    rcases hx₀ with ⟨α, z, hxz⟩
    let X : ℝ := α 0
    let Y : ℝ := α 1
    have hdX : 2 / 9 < distInt X := by
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ 0)
      have hx : x₀ 0 = X + (z 0 : ℝ) := by simpa [Fin.sum_univ_two, u, X] using hxz 0
      rwa [hx, distInt_add_int] at h
    have hdY : 2 / 9 < distInt Y := by
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ 1)
      have hx : x₀ 1 = Y + (z 1 : ℝ) := by simpa [Fin.sum_univ_two, u, Y] using hxz 1
      rwa [hx, distInt_add_int] at h
    have hdXY : 2 / 9 < distInt (X + Y) := by
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ 2)
      have hx : x₀ 2 = (X + Y) + (z 2 : ℝ) := by
        have h2 := hxz 2; simp only [Fin.sum_univ_two, u] at h2; push_cast at h2; dsimp [X, Y]; linarith
      rwa [hx, distInt_add_int] at h
    have hdX2Y : 2 / 9 < distInt (X + 2 * Y) := by
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ 3)
      have hx : x₀ 3 = (X + 2 * Y) + (z 3 : ℝ) := by
        have h3 := hxz 3; simp only [Fin.sum_univ_two, u] at h3; push_cast at h3; dsimp [X, Y]; linarith
      rwa [hx, distInt_add_int] at h
    have hd4Y : 2 / 9 < distInt (4 * Y) := by
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ 4)
      have hx : x₀ 4 = 4 * Y + (z 4 : ℝ) := by
        have h4 := hxz 4; simp only [Fin.sum_univ_two, u] at h4; push_cast at h4; dsimp [X, Y]; linarith
      rwa [hx, distInt_add_int] at h
    let x : ℝ := Int.fract X
    let y : ℝ := Int.fract Y
    have hx_bounds : 2 / 9 < x ∧ x < 7 / 9 := by
      have h : 2 / 9 < min x (1 - x) := by simpa only [distInt_eq_fract] using hdX
      rw [lt_min_iff] at h; exact ⟨h.1, by linarith⟩
    have hy_bounds : 2 / 9 < y ∧ y < 7 / 9 := by
      have h : 2 / 9 < min y (1 - y) := by simpa only [distInt_eq_fract] using hdY
      rw [lt_min_iff] at h; exact ⟨h.1, by linarith⟩
    have hxy_f : 2 / 9 < distInt (x + y) := by
      have : X + Y = (x + y) + ((⌊X⌋ + ⌊Y⌋ : ℤ) : ℝ) := by
        push_cast; dsimp [x, y]; linarith [Int.floor_add_fract X, Int.floor_add_fract Y]
      rwa [this, distInt_add_int] at hdXY
    have hx2y_f : 2 / 9 < distInt (x + 2 * y) := by
      have : X + 2 * Y = (x + 2 * y) + ((⌊X⌋ + 2 * ⌊Y⌋ : ℤ) : ℝ) := by
        push_cast; dsimp [x, y]; linarith [Int.floor_add_fract X, Int.floor_add_fract Y]
      rwa [this, distInt_add_int] at hdX2Y
    have h4y_f : 2 / 9 < distInt (4 * y) := by
      have : 4 * Y = 4 * y + ((4 * ⌊Y⌋ : ℤ) : ℝ) := by
        push_cast; dsimp [y]; linarith [Int.floor_add_fract Y]
      rwa [this, distInt_add_int] at hd4Y
    have habs4_1 : 2 / 9 < |4 * y - ((1 : ℤ) : ℝ)| :=
      lt_of_lt_of_le h4y_f (distInt_le_abs_sub_int (4 * y) 1)
    have habs4_2 : 2 / 9 < |4 * y - ((2 : ℤ) : ℝ)| :=
      lt_of_lt_of_le h4y_f (distInt_le_abs_sub_int (4 * y) 2)
    have habs4_3 : 2 / 9 < |4 * y - ((3 : ℤ) : ℝ)| :=
      lt_of_lt_of_le h4y_f (distInt_le_abs_sub_int (4 * y) 3)
    push_cast at habs4_1 habs4_2 habs4_3
    -- `y ∈ (2 / 9, 7 / 9)` and `|4y - m| > 2 / 9` (`m = 1, 2, 3`) force `y ∈ (11/36, 4/9) ∪ (5/9, 25/36)`:
    have hy_not1 : 11 / 36 < y := by
      rcases lt_or_ge (4 * y - 1) 0 with hneg | hnn
      · rw [abs_of_neg hneg] at habs4_1; linarith
      · rw [abs_of_nonneg hnn] at habs4_1; linarith
    have hy_not3 : y < 25 / 36 := by
      rcases lt_or_ge (4 * y - 3) 0 with hneg | hnn
      · rw [abs_of_neg hneg] at habs4_3; linarith
      · rw [abs_of_nonneg hnn] at habs4_3; linarith
    rcases lt_or_ge (4 * y - 2) 0 with h2neg | h2nn
    · rw [abs_of_neg h2neg] at habs4_2
      have hy_lo : y < 4 / 9 := by linarith
      -- Reflect `(x, y) ↦ (1 - x, 1 - y)` into `(2 / 9, 7 / 9) × (5 / 9, 25 / 36)`:
      have hxy_sym : 2 / 9 < distInt ((1 - x) + (1 - y)) := by
        have : (1 - x) + (1 - y) = -(x + y) + ((2 : ℤ) : ℝ) := by push_cast; ring
        rw [this, distInt_add_int, distInt_neg]; exact hxy_f
      have hx2y_sym : 2 / 9 < distInt ((1 - x) + 2 * (1 - y)) := by
        have : (1 - x) + 2 * (1 - y) = -(x + 2 * y) + ((3 : ℤ) : ℝ) := by push_cast; ring
        rw [this, distInt_add_int, distInt_neg]; exact hx2y_f
      exact five_subtorus_branch_contradiction
        (by linarith) (by linarith) (by linarith) (by linarith) hxy_sym hx2y_sym
    · rw [abs_of_nonneg h2nn] at habs4_2
      have hy_hi : 5 / 9 < y := by linarith
      exact five_subtorus_branch_contradiction
        hx_bounds.1 hx_bounds.2 hy_hi hy_not3 hxy_f hx2y_f
  have hml : subtorusMaxLoneliness U = 2 / 9 := le_antisymm hle hge
  have hd : subtorusCenterDist U = 5 / 18 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU_dim, hml]; norm_num
  exact ⟨U, hU_dim, hU_prop, hU_nofree, hml, hd⟩

/-! ### Section 5: Free-Coordinate Splitting and Stabilization of `S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2]` -/

/-- Monotonicity of Lonely Runner spectra along codimension-preserving stabilization:
`S_k(𝕋^n) ⊆ S_{k + 1}(𝕋^{n + 1})` for all `k` and all `n ≥ 1` (Giri & Kravitz 2026, §1.4). -/
lemma lonelyRunnerSpectrum_mono_succ (k : ℕ) {n : ℕ} (hn : 0 < n) :
    lonelyRunnerSpectrum k n ⊆ lonelyRunnerSpectrum (k + 1) (n + 1) := by
  rintro d ⟨U, ⟨u, hli, rfl⟩, hprop, rfl⟩
  let uExt : Fin (k + 1) → Fin (n + 1) → ℤ := fun r j ↦
    if hr : r.1 < k then
      if hj : j.1 < n then u ⟨r.1, hr⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 = n then 1 else 0
  let UExt : Set (Fin (n + 1) → ℝ) := subtorusFromGenerators uExt
  have hliExt : LinearIndependent ℝ (fun r : Fin (k + 1) ↦ fun j : Fin (n + 1) ↦ (uExt r j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hα_last : α (Fin.last k) = 0 := by
      have hj := congrArg (fun f ↦ f (Fin.last n)) hα
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      have hs : (∑ r : Fin (k + 1), α r * (uExt r (Fin.last n) : ℝ)) = α (Fin.last k) := by
        rw [Finset.sum_eq_single (Fin.last k)]
        · simp [uExt, Fin.last]
        · intro r _ hne
          have hr_lt : r.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.2)
            (fun h ↦ hne (Fin.ext h))
          simp [uExt, hr_lt, Fin.last]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      linarith
    have hrest : ∑ r0 : Fin k, α (Fin.castSucc r0) • (fun j0 : Fin n ↦ (u r0 j0 : ℝ)) = 0 := by
      ext j0
      have hj := congrArg (fun f ↦ f (Fin.castSucc j0)) hα
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      rw [Fin.sum_univ_castSucc, hα_last, zero_mul, add_zero] at hj
      have hs : (∑ r0 : Fin k, α (Fin.castSucc r0) * (uExt (Fin.castSucc r0) (Fin.castSucc j0) : ℝ)) =
          ∑ r0 : Fin k, α (Fin.castSucc r0) * (u r0 j0 : ℝ) := by
        refine Finset.sum_congr rfl fun r0 _ ↦ ?_
        simp [uExt, r0.2, j0.2]
      linarith
    intro r
    have hr_lt_succ : r.1 < k + 1 := r.2
    by_cases hr : r.1 < k
    · have heq : r = Fin.castSucc ⟨r.1, hr⟩ := Fin.ext rfl
      rw [heq]
      exact Fintype.linearIndependent_iff.mp hli _ hrest ⟨r.1, hr⟩
    · have heq : r = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      rw [heq]; exact hα_last
  have hdimU : IsSubtorusOfDim k n (subtorusFromGenerators u) := ⟨u, hli, rfl⟩
  have hdimExt : IsSubtorusOfDim (k + 1) (n + 1) UExt := ⟨uExt, hliExt, rfl⟩
  have hpropExt : IsProperSubtorus UExt := by
    rw [isProperSubtorus_subtorusFromGenerators_iff] at hprop ⊢
    intro j
    have hj_lt_succ : j.1 < n + 1 := j.2
    by_cases hj : j.1 < n
    · rcases hprop ⟨j.1, hj⟩ with ⟨r0, hr0⟩
      refine ⟨Fin.castSucc r0, ?_⟩
      simpa [uExt, r0.2, hj] using hr0
    · have hjn : j.1 = n := by omega
      refine ⟨Fin.last k, ?_⟩
      simp [uExt, Fin.last, hjn]
  -- Show `subtorusMaxLoneliness UExt = subtorusMaxLoneliness (subtorusFromGenerators u)`:
  have hml_eq : subtorusMaxLoneliness UExt = subtorusMaxLoneliness (subtorusFromGenerators u) := by
    apply le_antisymm
    · rcases exists_mem_attains_loneliness_and_centerDist uExt with ⟨y, hy, hml_y, _, _, _⟩
      rw [← hml_y]
      let x : Fin n → ℝ := fun j0 ↦ y (Fin.castSucc j0)
      have hx_mem : x ∈ subtorusFromGenerators u := by
        rcases hy with ⟨α, z, hyz⟩
        refine ⟨fun r0 ↦ α (Fin.castSucc r0), fun j0 ↦ z (Fin.castSucc j0), fun j0 ↦ ?_⟩
        dsimp [x]
        rw [hyz (Fin.castSucc j0), Fin.sum_univ_castSucc]
        have hlast : (uExt (Fin.last k) (Fin.castSucc j0) : ℝ) = 0 := by
          have hne : j0.1 ≠ n := ne_of_lt j0.2
          simp [uExt, Fin.last, hne]
        rw [hlast, mul_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun r0 _ ↦ by simp [uExt, r0.2, j0.2]
      have hpt_le : pointLoneliness y ≤ pointLoneliness x := by
        rw [le_pointLoneliness_iff hn]
        intro j0; exact pointLoneliness_le y (Fin.castSucc j0)
      rcases exists_mem_attains_loneliness_and_centerDist u with ⟨x₀, _, hml_x₀, _, hbx, _⟩
      rw [← hml_x₀]
      exact le_trans hpt_le (hbx x hx_mem)
    · rcases exists_mem_attains_loneliness_and_centerDist u with ⟨x, hx, hml_x, _, _, _⟩
      rw [← hml_x]
      rw [le_subtorusMaxLoneliness_iff_exists (Nat.succ_pos n) hdimExt]
      rcases hx with ⟨α, z, hxz⟩
      let y : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x (1 / 2)
      let αExt : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) α (1 / 2)
      let zExt : Fin (n + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) z 0
      refine ⟨y, ?_, ?_⟩
      · refine ⟨αExt, zExt, fun j ↦ ?_⟩
        have hj_lt_succ : j.1 < n + 1 := j.2
        by_cases hj : j.1 < n
        · have hj_eq : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
          dsimp [y, zExt]
          rw [hj_eq, Fin.snoc_castSucc (α := fun _ ↦ ℝ),
            Fin.snoc_castSucc (α := fun _ ↦ ℤ), hxz ⟨j.1, hj⟩, Fin.sum_univ_castSucc]
          have hlast : (uExt (Fin.last k) (Fin.castSucc ⟨j.1, hj⟩) : ℝ) = 0 := by
            have hne : j.1 ≠ n := ne_of_lt hj
            simp [uExt, Fin.last, hne]
          rw [hlast, mul_zero, add_zero]
          congr 1
          refine Finset.sum_congr rfl fun r0 _ ↦ by
            dsimp [αExt]
            rw [Fin.snoc_castSucc (α := fun _ ↦ ℝ)]
            simp [uExt, r0.2, hj]
        · have hj_eq : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          dsimp [y, αExt, zExt]
          rw [hj_eq, Fin.snoc_last (α := fun _ ↦ ℝ),
            Fin.snoc_last (α := fun _ ↦ ℤ), Fin.sum_univ_castSucc,
            Fin.snoc_last (α := fun _ ↦ ℝ)]
          have hrest0 : ∑ r0 : Fin k, Fin.snoc (α := fun _ ↦ ℝ) α (1 / 2) (Fin.castSucc r0) *
              (uExt (Fin.castSucc r0) (Fin.last n) : ℝ) = 0 := by
            refine Finset.sum_eq_zero fun r0 _ ↦ ?_
            simp [uExt, r0.2, Fin.last]
          rw [hrest0, zero_add]
          simp [uExt, Fin.last]
      · intro j
        have hj_lt_succ : j.1 < n + 1 := j.2
        by_cases hj : j.1 < n
        · have hj_eq : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
          dsimp [y]; rw [hj_eq, Fin.snoc_castSucc (α := fun _ ↦ ℝ)]
          exact pointLoneliness_le x ⟨j.1, hj⟩
        · have hj_eq : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          dsimp [y]; rw [hj_eq, Fin.snoc_last (α := fun _ ↦ ℝ)]
          have hhalf : distInt (1 / 2 : ℝ) = 1 / 2 := by
            simp only [distInt_eq_fract]
            have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 :=
              Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
            rw [Int.fract, hfl]; norm_num
          rw [hhalf]
          exact le_trans (pointLoneliness_le x ⟨0, hn⟩) (distInt_le_half _)
  refine ⟨UExt, hdimExt, hpropExt, ?_⟩
  rw [subtorusCenterDist_eq_half_sub_maxLoneliness hdimU,
    subtorusCenterDist_eq_half_sub_maxLoneliness hdimExt, hml_eq]

/-- Free-coordinate projection lemma: every proper `(k + 1)`-dimensional subtorus
`U ⊆ (ℝ/ℤ)^{n + 1}` (`n ≥ 1`) with a free coordinate projects to a proper `k`-dimensional
subtorus `U' ⊆ (ℝ/ℤ)^n` with the exact same `ML` and `D`. -/
lemma drop_free_coordinate_of_hasFreeCoordinate {k n : ℕ} (hn : 0 < n)
    {U : Set (Fin (n + 1) → ℝ)} (hU : IsSubtorusOfDim (k + 1) (n + 1) U)
    (hprop : IsProperSubtorus U) (hfree : HasFreeCoordinate U) :
    ∃ U' : Set (Fin n → ℝ),
      IsSubtorusOfDim k n U' ∧
      IsProperSubtorus U' ∧
      subtorusMaxLoneliness U' = subtorusMaxLoneliness U ∧
      subtorusCenterDist U' = subtorusCenterDist U := by
  rcases exists_surjective_charMatrix_of_isSubtorusOfDim hU with
    ⟨hkn1, C0, hC0_surj, hU_eq, _, _⟩
  have hkn : k ≤ n := by omega
  have hsub_eq : (n + 1) - (k + 1) = n - k := Nat.succ_sub_succ n k
  let eD : Fin (n - k) ≃ Fin ((n + 1) - (k + 1)) := finCongr hsub_eq.symm
  let C : Fin (n - k) → Fin (n + 1) → ℤ := fun s j ↦ C0 (eD s) j
  have hC_surj : Function.Surjective (intMatVec C) := by
    intro y
    rcases hC0_surj (fun s0 ↦ y (eD.symm s0)) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    ext s
    have hs := congrArg (fun f ↦ f (eD s)) hz
    simpa [intMatVec, C, eD.symm_apply_apply] using hs
  have hU_char : U = charSubtorus C := by
    rw [hU_eq]
    ext x
    constructor
    · intro hx s; exact hx (eD s)
    · intro hx s0
      have hs0 : s0 = eD (eD.symm s0) := (eD.apply_symm_apply s0).symm
      rw [hs0]; exact hx (eD.symm s0)
  rcases hfree with ⟨j₀, hj₀⟩
  have h0U : (0 : Fin (n + 1) → ℝ) ∈ U := by
    rcases hU with ⟨u, _, rfl⟩; exact zero_mem_subtorusFromGenerators u
  -- Column `j₀` of `C` is identically zero:
  have hCj₀_zero : ∀ s : Fin (n - k), C s j₀ = 0 := by
    intro s
    by_contra hnz
    have hCR_nz : (C s j₀ : ℝ) ≠ 0 := by exact_mod_cast hnz
    have hmem : Function.update (0 : Fin (n + 1) → ℝ) j₀ (1 / (2 * (C s j₀ : ℝ))) ∈ charSubtorus C := by
      rw [← hU_char]; exact hj₀ 0 h0U _
    rcases hmem s with ⟨m, hm⟩
    have hsingle : (∑ j : Fin (n + 1), (C s j : ℝ) *
        Function.update (0 : Fin (n + 1) → ℝ) j₀ (1 / (2 * (C s j₀ : ℝ))) j) = 1 / 2 := by
      rw [Fin.sum_univ_succAbove _ j₀]
      simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne j₀ _),
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      field_simp [hCR_nz]
    rw [hsingle] at hm
    exact not_exists_int_eq_of_Ioo (y := 1 / 2) (by norm_num) (by norm_num) ⟨m, hm⟩
  -- Project `C` onto the `n` remaining coordinates `j₀.succAbove`:
  let C' : Fin (n - k) → Fin n → ℤ := fun s i ↦ C s (j₀.succAbove i)
  have hC'_surj : Function.Surjective (intMatVec C') := by
    intro y
    rcases hC_surj y with ⟨z, hz⟩
    refine ⟨fun i ↦ z (j₀.succAbove i), ?_⟩
    ext s
    have hs := congrArg (fun f ↦ f s) hz
    dsimp [intMatVec, C'] at hs ⊢
    rw [Fin.sum_univ_succAbove _ j₀, hCj₀_zero s, zero_mul, zero_add] at hs
    exact hs
  rcases kernel_subtorus_of_intMatrix C' with
    ⟨k', u', hn_le, _, hu'_ker, hdim_u', hsub_u', _⟩
  let LR : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - k) → ℝ) :=
    { toFun := fun v s ↦ ∑ i : Fin n, (C' s i : ℝ) * v i
      map_add' := fun x y ↦ by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext s; simp [Finset.mul_sum, mul_left_comm] }
  have hLR_top : LinearMap.range LR = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    choose z hz using fun s : Fin (n - k) ↦ hC'_surj (Pi.single s 1)
    refine ⟨fun i ↦ ∑ s : Fin (n - k), y s * (z s i : ℝ), ?_⟩
    ext s'
    dsimp [LR]
    calc
      ∑ i : Fin n, (C' s' i : ℝ) * (∑ s : Fin (n - k), y s * (z s i : ℝ))
        = ∑ s : Fin (n - k), y s * (∑ i : Fin n, (C' s' i : ℝ) * (z s i : ℝ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = y s' := by
          have hid : ∀ s : Fin (n - k),
              (∑ i : Fin n, (C' s' i : ℝ) * (z s i : ℝ)) = if s = s' then 1 else 0 := by
            intro s
            have hZ : intMatVec C' (z s) s' = (Pi.single s (1 : ℤ) : Fin (n - k) → ℤ) s' :=
              congrArg (fun f ↦ f s') (hz s)
            dsimp [intMatVec] at hZ
            by_cases hss : s = s'
            · subst hss; simp at hZ ⊢; exact_mod_cast hZ
            · have hne : s' ≠ s := Ne.symm hss
              simp [hss, hne] at hZ ⊢
              exact_mod_cast hZ
          simp [hid]
  have hker_dim : Module.finrank ℝ (LinearMap.ker LR) = k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker LR
    have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    have hcod : Module.finrank ℝ (LinearMap.range LR) = n - k := by
      rw [hLR_top]; simp
    omega
  rcases hdim_u' with ⟨u0, hli0, heq0⟩
  let u0R : Fin k' → (Fin n → ℝ) := fun r i ↦ (u0 r i : ℝ)
  have hu0_ker : ∀ r : Fin k', intMatVec C' (u0 r) = 0 := by
    intro r
    ext s
    by_contra hnz
    let M : ℝ := 1 + |((intMatVec C' (u0 r) s : ℤ) : ℝ)|
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hpt : (fun i : Fin n ↦ (1 / M) * (u0 r i : ℝ)) ∈ charSubtorus C' := by
      apply hsub_u'
      rw [heq0]
      refine ⟨Pi.single r (1 / M), 0, fun i ↦ ?_⟩
      simp [Pi.single_apply]
    rcases hpt s with ⟨m, hm⟩
    have hval : (∑ i : Fin n, (C' s i : ℝ) * ((1 / M) * (u0 r i : ℝ))) =
        ((intMatVec C' (u0 r) s : ℤ) : ℝ) / M := by
      dsimp [intMatVec]; push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hval] at hm
    have habs_lt : |((intMatVec C' (u0 r) s : ℤ) : ℝ) / M| < 1 := by
      rw [abs_div, abs_of_pos hM_pos, div_lt_one hM_pos]
      dsimp [M]; linarith
    rw [hm] at habs_lt
    have hm_abs : ((|m| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by simpa using habs_lt
    have hm1 : |m| < 1 := Int.cast_lt.mp hm_abs
    have hm0 : m = 0 := by
      cases le_total 0 m with
      | inl h => rw [abs_of_nonneg h] at hm1; omega
      | inr h => rw [abs_of_nonpos h] at hm1; omega
    rw [hm0] at hm
    have hdiv0 : ((intMatVec C' (u0 r) s : ℤ) : ℝ) = 0 := by
      have := congrArg (· * M) hm
      push_cast at this
      rw [div_mul_cancel₀ _ (ne_of_gt hM_pos), zero_mul] at this
      exact this
    exact hnz (by exact_mod_cast hdiv0)
  have hspan_le : Submodule.span ℝ (Set.range u0R) ≤ LinearMap.ker LR := by
    rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    ext s
    dsimp [LR, u0R]
    have hZ : intMatVec C' (u0 r) s = 0 := congrArg (fun f ↦ f s) (hu0_ker r)
    dsimp [intMatVec] at hZ
    exact_mod_cast hZ
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range u0R)) = k' := by
    simpa using finrank_span_eq_card hli0
  have hk'_le : k' ≤ k := by
    have := Submodule.finrank_mono hspan_le
    omega
  have hkk' : k = k' := by omega
  subst hkk'
  have hspan_eq : Submodule.span ℝ (Set.range u0R) = LinearMap.ker LR :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
  have hchar_eq : charSubtorus C' = subtorusFromGenerators u0 := by
    apply le_antisymm
    · intro x' hx'
      choose m hm using hx'
      rcases hC'_surj m with ⟨z₀, hz₀⟩
      let y' : Fin n → ℝ := fun i ↦ x' i - (z₀ i : ℝ)
      have hy'_ker : y' ∈ LinearMap.ker LR := by
        ext s
        dsimp [LR, y']
        have hCz : (∑ i : Fin n, (C' s i : ℝ) * (z₀ i : ℝ)) = (m s : ℝ) := by
          have hZ : intMatVec C' z₀ s = m s := congrArg (fun f ↦ f s) hz₀
          dsimp [intMatVec] at hZ
          exact_mod_cast hZ
        simp_rw [mul_sub, Finset.sum_sub_distrib, hm s, hCz, sub_self]
      rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hy'_ker
      rcases hy'_ker with ⟨α, hα⟩
      refine ⟨α, z₀, fun i ↦ ?_⟩
      have hi := congrArg (fun f ↦ f i) hα.symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u0R, y'] at hi
      linarith
    · rw [← heq0]; exact hsub_u'
  let U' : Set (Fin n → ℝ) := subtorusFromGenerators u0
  have hdimU' : IsSubtorusOfDim k n U' := ⟨u0, hli0, rfl⟩
  -- Equivalence `x ∈ U ↔ (x ∘ j₀.succAbove) ∈ U'`:
  have hmem_iff : ∀ x : Fin (n + 1) → ℝ, x ∈ U ↔ (fun i ↦ x (j₀.succAbove i)) ∈ U' := by
    intro x
    rw [hU_char]
    change x ∈ charSubtorus C ↔ (fun i ↦ x (j₀.succAbove i)) ∈ subtorusFromGenerators u0
    rw [← hchar_eq]
    constructor
    · intro hx s
      rcases hx s with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [Fin.sum_univ_succAbove _ j₀, hCj₀_zero s] at hm
      simpa [C'] using hm
    · intro hx' s
      rcases hx' s with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [Fin.sum_univ_succAbove _ j₀, hCj₀_zero s]
      simpa [C'] using hm
  have hpropU' : IsProperSubtorus U' := by
    rcases hprop with ⟨x, hxU, hpos⟩
    exact ⟨fun i ↦ x (j₀.succAbove i), (hmem_iff x).mp hxU, fun i ↦ hpos (j₀.succAbove i)⟩
  have hml_eq : subtorusMaxLoneliness U' = subtorusMaxLoneliness U := by
    apply le_antisymm
    · rcases exists_mem_attains_loneliness_and_centerDist u0 with ⟨x', hx', hml_x', _, _, _⟩
      rw [← hml_x', le_subtorusMaxLoneliness_iff_exists (Nat.succ_pos n) hU]
      let x : Fin (n + 1) → ℝ := j₀.insertNth (1 / 2) x'
      have hx_proj : (fun i ↦ x (j₀.succAbove i)) = x' := by
        ext i; dsimp [x]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j₀ (1 / 2) x' i
      refine ⟨x, (hmem_iff x).mpr (by rwa [hx_proj]), fun j ↦ ?_⟩
      by_cases hj : j = j₀
      · subst hj
        dsimp [x]; rw [Fin.insertNth_apply_same (α := fun _ ↦ ℝ)]
        have hhalf : distInt (1 / 2 : ℝ) = 1 / 2 := by
          simp only [distInt_eq_fract]
          have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
          rw [Int.fract, hfl]; norm_num
        rw [hhalf]
        exact le_trans (pointLoneliness_le x' ⟨0, hn⟩) (distInt_le_half _)
      · rcases Fin.exists_succAbove_eq hj with ⟨i, rfl⟩
        dsimp [x]; rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ)]
        exact pointLoneliness_le x' i
    · rcases hU with ⟨u, hli_u, rfl⟩
      rcases exists_mem_attains_loneliness_and_centerDist u with ⟨x, hx, hml_x, _, _, _⟩
      rw [← hml_x, le_subtorusMaxLoneliness_iff_exists hn hdimU']
      refine ⟨fun i ↦ x (j₀.succAbove i), (hmem_iff x).mp hx, fun i ↦ pointLoneliness_le x _⟩
  refine ⟨U', hdimU', hpropU', hml_eq, ?_⟩
  rw [subtorusCenterDist_eq_half_sub_maxLoneliness hdimU',
    subtorusCenterDist_eq_half_sub_maxLoneliness hU, hml_eq]

/-- **Free-Coordinate Splitting Dichotomy Above `1 / 4` (`n ≥ 6`)**:
every proper `(n - 3)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 6`) with `D(U) > 1 / 4`
(equivalently `ML(U) < 1 / 4`) necessarily has a free coordinate. -/
theorem codim_three_hasFreeCoordinate_of_centerDist_gt_quarter {n : ℕ} (hn6 : 6 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : IsSubtorusOfDim (n - 3) n U)
    (hprop : IsProperSubtorus U) (hgt : 1 / 4 < subtorusCenterDist U) :
    HasFreeCoordinate U := by
  by_contra hnofree
  have hle := (no_free_coord_codim_three_loneliness_ge_quarter hn6 hU hprop hnofree).2
  linarith

/-- **Theorem 3 (Unconditional Dimension-Stabilization of Codimension-3 Lonely Runner Spectra
Above `1 / 4`, Giri & Kravitz Problem 1.6 / Conjecture 1.5; Trakulthongchai Conjecture 1.1)**:
for all `n ≥ 5`, the codimension-`3` Lonely Runner spectrum `S_{n - 3}(𝕋^n)` stabilizes
completely on `(1 / 4, 1 / 2]`:
`S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2] = S_2(𝕋^5) ∩ (1 / 4, 1 / 2]`. -/
theorem codim_three_spectrum_stabilizes_above_quarter (n : ℕ) (hn5 : 5 ≤ n) :
    lonelyRunnerSpectrum (n - 3) n ∩ Set.Ioc (1 / 4) (1 / 2) =
      lonelyRunnerSpectrum 2 5 ∩ Set.Ioc (1 / 4) (1 / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn5
  induction m with
  | zero => simp
  | succ m ih =>
    have hm5 : 5 ≤ 5 + m := by omega
    rw [← ih hm5]
    apply Set.Subset.antisymm
    · rintro d ⟨⟨U, hU, hprop, rfl⟩, hd_lo, hd_hi⟩
      have hn6 : 6 ≤ 5 + (m + 1) := by omega
      have hU' : IsSubtorusOfDim ((5 + (m + 1)) - 3) (5 + (m + 1)) U := hU
      have hfree : HasFreeCoordinate U :=
        codim_three_hasFreeCoordinate_of_centerDist_gt_quarter hn6 hU' hprop hd_lo
      have hdim_succ : IsSubtorusOfDim (((5 + m) - 3) + 1) ((5 + m) + 1) U := by
        have hk : (5 + (m + 1)) - 3 = ((5 + m) - 3) + 1 := by omega
        change IsSubtorusOfDim ((5 + (m + 1)) - 3) (5 + (m + 1)) U at hU'
        rw [← hk]
        exact hU'
      rcases drop_free_coordinate_of_hasFreeCoordinate (by omega : 0 < 5 + m)
          hdim_succ hprop hfree with ⟨W, hW_dim, hW_prop, _, hW_d⟩
      exact ⟨⟨W, hW_dim, hW_prop, hW_d.symm⟩, ⟨hd_lo, hd_hi⟩⟩
    · rintro d ⟨hd_spec, hd_Ioc⟩
      have hmono := lonelyRunnerSpectrum_mono_succ ((5 + m) - 3) (by omega : 0 < 5 + m) hd_spec
      have hk : ((5 + m) - 3) + 1 = (5 + (m + 1)) - 3 := by omega
      have hn : (5 + m) + 1 = 5 + (m + 1) := by omega
      rw [hk, hn] at hmono
      exact ⟨hmono, hd_Ioc⟩

end TruthMines.LonelyRunnerCodimensionThree
