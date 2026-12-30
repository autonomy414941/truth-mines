module

public import TruthMines.Core.Geometry.UnitCircleDistance

public import TruthMines.Results.LonelyRunnerCodimensionFive.G2SixExtension
public import TruthMines.Results.LonelyRunnerCodimensionFive.F5CodimFiveS0
public import TruthMines.Results.LonelyRunnerCodimensionFive.F5CodimFiveSolvers

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# Sharp Codimension-Five No-Free-Coordinate Collapse and Dimension-Stabilization of `S_{n-5}(𝕋^n)`

Main results on Giri & Kravitz's Subtorus / Codimension Conjecture
(*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Problem 1.6 & Conjecture 1.5;
restated as Conjecture 1.1 in Trakulthongchai, `arXiv:2611.38398v1`, 2026) at codimension `d = 5`:

1. **`no_free_coord_codim_five_loneliness_ge_sixth`**: for every `n ≥ 8`, every proper
   `(n - 5)`-dimensional subtorus `U ⊆ (ℝ/ℤ)^n` without a free coordinate satisfies
   `1 / 6 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 1 / 3`.
2. **`exists_no_free_coord_codim_five_eq_sixth`** (paired with
   `subtorusMaxLoneliness_g2SixExtSubtorus` in `G2SixExtension.lean` and packaged in
   `no_free_coord_seven_subtorus_lt_sixth`): two-sided sharpness certificates across both the
   loneliness threshold `1 / 6` and the dimension cutoff `n ≥ 8`: for every `n ≥ 8`,
   `T_{(1, 2, 3, 4, 5)} × H_{(1, …, 1)} ⊆ (ℝ/ℤ)^n` is proper with no free coordinate and achieves
   `ML(U) = 1 / 6` (`D(U) = 1 / 3`), whereas at `n = 7` (`k = 2`) the `2`-dimensional
   `6x`-extended `G_2` subtorus `g2SixExtSubtorus ⊆ (ℝ/ℤ)^7` is proper with no free coordinate and
   satisfies `ML(U) = 3 / 19 < 1 / 6` (`D(U) = 13 / 38 > 1 / 3`).
3. **`codim_five_hasFreeCoordinate_of_centerDist_gt_third` &
   `codim_five_spectrum_stabilizes_above_third`**: unconditional dimension-stabilization of the
   codimension-`5` Lonely Runner spectrum for all `n ≥ 7` across `(1 / 3, 1 / 2]`:
   `∀ n ≥ 7, S_{n - 5}(𝕋^n) ∩ (1 / 3, 1 / 2] = S_2(𝕋^7) ∩ (1 / 3, 1 / 2]`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFive

open scoped BigOperators

open TruthMines.LonelyRunnerCodimensionThree
open TruthMines.LonelyRunnerCodimensionFour
open Module

/-! ### Section 1: `Fin 5` Lattice-Basis Reductions (Mod-`5` Zero & Mod-`5` Proportional Columns) -/

/-- Every `t ∈ [1 / 4, 3 / 4]` has distance at least `1 / 6` to the nearest integer. -/
lemma sixth_le_distInt_of_mem_Icc {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    1 / 6 ≤ distInt t :=
  le_trans (by norm_num) (quarter_le_distInt_of_mem_Icc ht1 ht2)

private lemma fin5_eq_cases (x : Fin 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

/-- Every nonzero vector `w ∈ ℤ^5` generates a rank-`1` saturated lattice `(ℚ w) ∩ ℤ^5 = ℤ (bM 0)`
for some `ℤ`-basis `bM` of `ℤ^5`. -/
lemma exists_basis_along_vector_five (w : Fin 5 → ℤ) (hw : w ≠ 0) :
    ∃ (bM : Basis (Fin 5) ℤ (Fin 5 → ℤ)) (g : ℤ),
      g ≠ 0 ∧ w = g • bM 0 := by
  let Nw : Submodule ℤ (Fin 5 → ℤ) :=
    { carrier := {y | ∃ q : ℚ, ∀ s : Fin 5, (y s : ℚ) = q * (w s : ℚ)}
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
    calc (y s : ℚ) = ((m : ℚ) * (y s : ℚ)) / (m : ℚ) := (mul_div_cancel_left₀ _ hmQ).symm
      _ = (q / (m : ℚ)) * (w s : ℚ) := by rw [hms, div_mul_eq_mul_div]
  rcases exists_basis_of_saturated Nw hsat with ⟨k₀, hk₀5, bM, hNw_eq⟩
  have hw_mem : w ∈ Nw := ⟨1, fun _ ↦ by ring⟩
  have hk₀_pos : 0 < k₀ := by
    by_contra hk0
    have h0 : k₀ = 0 := by omega
    subst h0
    rw [hNw_eq] at hw_mem
    have hempty : Set.range (fun r : Fin 0 ↦ bM (Fin.castLE hk₀5 r)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨r, _⟩ ↦ Fin.elim0 r
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hw_mem
    exact hw hw_mem
  have hk₀_le1 : k₀ ≤ 1 := by
    let vQ : Fin k₀ → (Fin 5 → ℚ) := fun r s ↦ (bM (Fin.castLE hk₀5 r) s : ℚ)
    have hvQ_li : LinearIndependent ℚ vQ := by
      have hbQ := (fieldBasisOfIntBasis ℚ bM).linearIndependent.comp _ (Fin.castLE_injective hk₀5)
      have heq : ((fieldBasisOfIntBasis ℚ bM : Fin 5 → Fin 5 → ℚ) ∘ Fin.castLE hk₀5) = vQ := by
        ext r s; simp [vQ]
      rwa [heq] at hbQ
    let wQ : Fin 5 → ℚ := fun s ↦ (w s : ℚ)
    have hspan : Submodule.span ℚ (Set.range vQ) ≤ Submodule.span ℚ ({wQ} : Set _) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hmem : bM (Fin.castLE hk₀5 r) ∈ Nw := by
        rw [hNw_eq]; exact Submodule.subset_span ⟨r, rfl⟩
      rcases hmem with ⟨q, hq⟩
      have h_eq : vQ r = q • wQ := by ext s; simpa [vQ, wQ] using hq s
      rw [h_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hdim1 : Module.finrank ℚ (Submodule.span ℚ (Set.range vQ)) = k₀ := by
      simpa using finrank_span_eq_card hvQ_li
    have hdim2 : Module.finrank ℚ (Submodule.span ℚ (Set.range vQ)) ≤ 1 :=
      le_trans (Submodule.finrank_mono hspan)
        (le_trans (finrank_span_le_card ({wQ} : Set _)) (by simp))
    omega
  have hk1 : k₀ = 1 := by omega
  subst hk1
  have hrange : Set.range (fun r : Fin 1 ↦ bM (Fin.castLE hk₀5 r)) = {bM 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : Fin.castLE hk₀5 r = 0 := by ext; fin_cases r; rfl
      rw [hr0]
    · rintro rfl
      exact ⟨0, congrArg bM (by ext; rfl)⟩
  rw [hrange] at hNw_eq
  have hw_span : w ∈ Submodule.span ℤ ({bM 0} : Set (Fin 5 → ℤ)) := by
    rw [← hNw_eq]; exact hw_mem
  rcases Submodule.mem_span_singleton.mp hw_span with ⟨g, hg_eq⟩
  have hg_nz : g ≠ 0 := fun h0 ↦ hw (by rw [← hg_eq, h0, zero_smul])
  exact ⟨bM, g, hg_nz, hg_eq.symm⟩

/-- **Unified Codimension-`5` to Codimension-`≤ 4` Projection Lemma (`1 ≤ r₀ ≤ 5`)**:
given `C : Fin 5 → Fin n → ℤ` with no `ℚ`-coloop, a `ℤ`-basis `bM` of `ℤ^5`, `r₀ ∈ {1, …, 5}`,
and an injective column map `ι : Fin m → Fin n` (`m > 0`) such that every dropped column
`l ∉ Set.range ι` lies in `span_{r < r₀} (bM r)` (i.e. `bM.repr (C · l) r = 0` for all `r ≥ r₀`),
there exists `x' : Fin m → ℝ` with `∀ i, 1 / 6 ≤ distInt (x' i)` whose image under the bottom
`5 - r₀` rows (`r ≥ r₀`) of `bM.repr (C · (ι i))` is integral. -/
private lemma exists_sixth_on_bottom_rows_five {n m r₀ : ℕ}
    (hm : 0 < m) (hr₀_pos : 1 ≤ r₀) (hr₀_le5 : r₀ ≤ 5)
    (C : Fin 5 → Fin n → ℤ)
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 5 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 5, lam s * (C s l : ℚ)) = if l = j then 1 else 0)
    (bM : Basis (Fin 5) ℤ (Fin 5 → ℤ))
    (ι : Fin m → Fin n) (hι_inj : Function.Injective ι)
    (hdropped : ∀ l : Fin n, (∀ i : Fin m, ι i ≠ l) →
      ∀ s : Fin (5 - r₀), bM.repr (fun t ↦ C t l) ⟨r₀ + s.1, by omega⟩ = 0) :
    ∃ x' : Fin m → ℝ,
      (∀ i : Fin m, 1 / 6 ≤ distInt (x' i)) ∧
      (∀ s : Fin (5 - r₀), ∃ z : ℤ,
        (∑ i : Fin m,
          ((bM.repr (fun t ↦ C t (ι i)) ⟨r₀ + s.1, by omega⟩ : ℤ) : ℝ) * x' i) = (z : ℝ)) := by
  let rIdx (s : Fin (5 - r₀)) : Fin 5 := ⟨r₀ + s.1, by omega⟩
  let Cbar : Fin (5 - r₀) → Fin m → ℤ := fun s i ↦ bM.repr (fun t ↦ C t (ι i)) (rIdx s)
  rcases kernel_subtorus_of_intMatrix Cbar with
    ⟨k', u', hm_le, _, _, hdim_u', hsub_u', horth_u'⟩
  by_cases hprop : IsProperSubtorus (subtorusFromGenerators u')
  · have hm_le4 : m ≤ k' + 4 := by omega
    have hml := (codim_le_four_loneliness_ge_sixth hm hm_le4 hdim_u' hprop).1
    rcases (le_subtorusMaxLoneliness_iff_exists hm hdim_u').mp hml with ⟨x', hx'_mem, hx'_dist⟩
    exact ⟨x', hx'_dist, hsub_u' hx'_mem⟩
  · exfalso
    have hnot_all : ¬ ∀ i : Fin m, ∃ r : Fin k', u' r i ≠ 0 :=
      fun h ↦ hprop ((isProperSubtorus_subtorusFromGenerators_iff u').mpr h)
    have hex_zero : ∃ i_star : Fin m, ∀ r : Fin k', u' r i_star = 0 := by
      by_contra hnone
      apply hnot_all; intro i; by_contra hi; apply hnone
      exact ⟨i, fun r ↦ Classical.not_not.mp fun hr ↦ hi ⟨r, hr⟩⟩
    rcases hex_zero with ⟨i_star, hi_star⟩
    have hw0 : ∀ r : Fin k',
        (∑ i : Fin m, u' r i * (Pi.single i_star (1 : ℤ) : Fin m → ℤ) i) = 0 := by
      intro r; simp [Pi.single_apply, hi_star r]
    rcases horth_u' (Pi.single i_star 1) hw0 with ⟨μ, hμ⟩
    let B : Fin 5 → Fin 5 → ℤ := fun t r ↦ bM.repr (Pi.single t 1) r
    let lam : Fin 5 → ℚ := fun t ↦ ∑ s : Fin (5 - r₀), μ s * (B t (rIdx s) : ℚ)
    have hlam_eval : ∀ v : Fin 5 → ℤ,
        (∑ t : Fin 5, lam t * (v t : ℚ)) =
          ∑ s : Fin (5 - r₀), μ s * (bM.repr v (rIdx s) : ℚ) := by
      intro v
      have hv : v = ∑ t : Fin 5, v t • (Pi.single t 1 : Fin 5 → ℤ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      have hrepr : ∀ r : Fin 5, bM.repr v r = ∑ t : Fin 5, v t * B t r := by
        intro r
        have h := congrArg (fun w ↦ bM.repr w r) hv
        rw [map_sum, Finsupp.finsetSum_apply] at h
        rw [h]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      dsimp [lam]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hrepr (rIdx s)]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    apply hnot_unit (ι i_star)
    refine ⟨lam, fun l ↦ ?_⟩
    rw [hlam_eval (fun t ↦ C t l)]
    by_cases hmem : ∃ i : Fin m, ι i = l
    · rcases hmem with ⟨i, rfl⟩
      have hμi := (hμ i).symm
      dsimp [Cbar] at hμi
      rw [hμi]
      by_cases hi : i = i_star
      · rw [hi]; simp
      · have hne : ι i ≠ ι i_star := fun h ↦ hi (hι_inj h)
        simp [Pi.single_eq_of_ne hi, hne]
    · have hall_ne : ∀ i : Fin m, ι i ≠ l := fun i h ↦ hmem ⟨i, h⟩
      have hne_star : l ≠ ι i_star := (hall_ne i_star).symm
      simp only [hne_star, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [hdropped l hall_ne s, Int.cast_zero, mul_zero]

/-- **Mod-`5` Zero-Column Reduction (`d = 5`)**:
if `C : Fin 5 → Fin n → ℤ` (`n ≥ 2`) has no zero column and no `ℚ`-coloop, and some column `j₀`
vanishes modulo `5` (`∀ s, (C s j₀ : ZMod 5) = 0`), then `charSubtorus C` contains a point `x`
with `∀ j, 1 / 6 ≤ distInt (x j)`. -/
lemma exists_sixth_point_of_mod5_zero_col {n : ℕ} (hn2 : 2 ≤ n)
    (C : Fin 5 → Fin n → ℤ)
    (hnz_col : ∀ j : Fin n, (fun s : Fin 5 ↦ C s j) ≠ 0)
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 5 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 5, lam s * (C s l : ℚ)) = if l = j then 1 else 0)
    (j₀ : Fin n) (hj₀_mod5 : ∀ s : Fin 5, (C s j₀ : ZMod 5) = 0) :
    ∃ x ∈ charSubtorus C, ∀ j : Fin n, 1 / 6 ≤ distInt (x j) := by
  have hn_eq : (n - 1) + 1 = n := by omega
  let eN : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq
  let j₀' : Fin ((n - 1) + 1) := eN.symm j₀
  let C1 : Fin 5 → Fin ((n - 1) + 1) → ℤ := fun s j ↦ C s (eN j)
  have hnot1 : ∀ j : Fin ((n - 1) + 1),
      ¬ ∃ lam : Fin 5 → ℚ, ∀ l : Fin ((n - 1) + 1),
        (∑ s : Fin 5, lam s * (C1 s l : ℚ)) = if l = j then 1 else 0 := by
    intro j ⟨lam, hlam⟩
    apply hnot_unit (eN j)
    refine ⟨lam, fun l0 ↦ ?_⟩
    have hl := hlam (eN.symm l0)
    dsimp [C1] at hl; rw [eN.apply_symm_apply] at hl
    by_cases h : l0 = eN j
    · rw [h] at hl ⊢; simpa using hl
    · have hne : eN.symm l0 ≠ j := fun h' ↦ h (by rw [← h', eN.apply_symm_apply])
      simpa [h, hne] using hl
  let w₀ : Fin 5 → ℤ := fun s ↦ C1 s j₀'
  have hw₀_nz : w₀ ≠ 0 := by
    dsimp [w₀, C1, j₀']; rw [eN.apply_symm_apply]; exact hnz_col j₀
  rcases exists_basis_along_vector_five w₀ hw₀_nz with ⟨bM, g, hg_nz, hw₀_eq⟩
  have h5_dvd_g : (5 : ℤ) ∣ g := by
    have hrepr0 : bM.repr w₀ 0 = g := by
      rw [hw₀_eq, LinearEquiv.map_smul, bM.repr_self]; simp
    have hw_sum : w₀ = ∑ s : Fin 5, w₀ s • (Pi.single s 1 : Fin 5 → ℤ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    have hg_sum : g = ∑ s : Fin 5, w₀ s * bM.repr (Pi.single s 1) 0 := by
      rw [← hrepr0]
      have h := congrArg (fun v ↦ bM.repr v 0) hw_sum
      rw [map_sum, Finsupp.finsetSum_apply] at h; rw [h]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hg_sum]
    refine Finset.dvd_sum fun s _ ↦ dvd_mul_of_dvd_left ?_ _
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (w₀ s) 5).mp
    dsimp [w₀, C1, j₀']; rw [eN.apply_symm_apply]; exact hj₀_mod5 s
  have hg_ge2 : 2 ≤ |g| := by
    rcases h5_dvd_g with ⟨q, rfl⟩
    have hq_nz : q ≠ 0 := fun h0 ↦ hg_nz (by simp [h0])
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq_nz
    rw [abs_mul]; have h5 : |(5 : ℤ)| = 5 := rfl; rw [h5]; omega
  let C' : Fin 5 → Fin ((n - 1) + 1) → ℤ := fun r j ↦ bM.repr (fun s ↦ C1 s j) r
  have hC'_j₀ : ∀ r : Fin 5, C' r j₀' = if r = 0 then g else 0 := by
    intro r
    change bM.repr w₀ r = _
    rw [hw₀_eq, LinearEquiv.map_smul, bM.repr_self]
    simp [Finsupp.single_apply, eq_comm]
  let ι : Fin (n - 1) → Fin ((n - 1) + 1) := j₀'.succAbove
  rcases exists_sixth_on_bottom_rows_five (r₀ := 1) (by omega : 0 < n - 1) (by omega) (by omega)
      C1 hnot1 bM ι (Fin.succAbove_right_injective)
      (fun l hl s ↦ by
        have hlj : l = j₀' := by
          by_contra hne
          rcases Fin.exists_succAbove_eq hne with ⟨i, rfl⟩
          exact hl i rfl
        rw [hlj]
        change C' ⟨1 + s.1, by omega⟩ j₀' = 0
        rw [hC'_j₀]
        have hne0 : (⟨1 + s.1, by omega⟩ : Fin 5) ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hne0]) with
    ⟨x', hx'_dist, hx'_int⟩
  let θ : ℝ := ∑ i : Fin (n - 1), (C' 0 (ι i) : ℝ) * x' i
  rcases exists_single_int_hit g hg_ge2 θ with ⟨t, m₀, ht1, ht2, hit⟩
  let x1 : Fin ((n - 1) + 1) → ℝ := j₀'.insertNth t x'
  have hxj₀ : x1 j₀' = t := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j₀' t x'
  have hx_ι : ∀ i : Fin (n - 1), x1 (ι i) = x' i := fun i ↦
    Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j₀' t x' i
  have hx1_mem : x1 ∈ charSubtorus C1 := by
    rw [← charSubtorus_basisRepr_eq bM C1]
    intro r
    change ∃ z_int : ℤ, (∑ j : Fin ((n - 1) + 1), (C' r j : ℝ) * x1 j) = (z_int : ℝ)
    rw [Fin.sum_univ_succAbove _ j₀']
    dsimp [ι] at hx_ι; simp_rw [hxj₀, hx_ι]
    by_cases hr0 : r = 0
    · rw [hr0]
      refine ⟨m₀, ?_⟩
      change (C' 0 j₀' : ℝ) * t + θ = (m₀ : ℝ)
      rw [hC'_j₀ 0]; simp [hit]
    · have hr_pos : 1 ≤ r.1 := by
        by_contra hlt
        exact hr0 (Fin.ext (by omega))
      let s4 : Fin (5 - 1) := ⟨r.1 - 1, by omega⟩
      have hs4 : (⟨1 + s4.1, by omega⟩ : Fin 5) = r := by
        ext; dsimp [s4]; omega
      rcases hx'_int s4 with ⟨zs, hzs⟩
      rw [hs4] at hzs
      have hz0 : C' r j₀' = 0 := by rw [hC'_j₀ r]; simp [hr0]
      refine ⟨zs, ?_⟩
      rw [hz0]; push_cast; rw [zero_mul, zero_add]; exact hzs
  refine ⟨fun j0 ↦ x1 (eN.symm j0), ?_, ?_⟩
  · intro s
    rcases hx1_mem s with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hsum : (∑ j0 : Fin n, (C s j0 : ℝ) * x1 (eN.symm j0)) =
        ∑ j : Fin ((n - 1) + 1), (C1 s j : ℝ) * x1 j := by
      symm; refine Fintype.sum_equiv eN _ _ fun j ↦ ?_
      dsimp [C1]; rw [eN.symm_apply_apply]
    rw [hsum, hz]
  · intro j0
    dsimp
    by_cases hj : eN.symm j0 = j₀'
    · rw [hj, hxj₀]; exact sixth_le_distInt_of_mem_Icc ht1 ht2
    · rcases Fin.exists_succAbove_eq hj with ⟨i, hi⟩
      rw [← hi]; change 1 / 6 ≤ distInt (x1 (ι i)); rw [hx_ι i]; exact hx'_dist i

/-- **Mod-`5` Proportional-Columns Reduction (`d = 5`)**:
if `C : Fin 5 → Fin n → ℤ` (`n ≥ 3`) has no mod-`5` zero column and no `ℚ`-coloop, and two distinct
columns `j₁ ≠ j₂` are proportional modulo `5` (`∀ s, (C s j₂ : ZMod 5) = μ * (C s j₁ : ZMod 5)`),
then `charSubtorus C` contains a point `x` with `∀ j, 1 / 6 ≤ distInt (x j)`. -/
lemma exists_sixth_point_of_mod5_prop_cols {n : ℕ} (hn3 : 3 ≤ n)
    (C : Fin 5 → Fin n → ℤ)
    (hnz_mod5 : ∀ j : Fin n, ∃ s : Fin 5, (C s j : ZMod 5) ≠ 0)
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 5 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 5, lam s * (C s l : ℚ)) = if l = j then 1 else 0)
    (j₁ j₂ : Fin n) (hj12 : j₁ ≠ j₂) (μ : ZMod 5)
    (hprop5 : ∀ s : Fin 5, (C s j₂ : ZMod 5) = μ * (C s j₁ : ZMod 5)) :
    ∃ x ∈ charSubtorus C, ∀ j : Fin n, 1 / 6 ≤ distInt (x j) := by
  have hμ_nz : μ ≠ 0 := by
    intro h0
    rcases hnz_mod5 j₂ with ⟨s, hs⟩
    exact hs (by rw [hprop5 s, h0, zero_mul])
  let w₁ : Fin 5 → ℤ := fun s ↦ C s j₁
  let w₂ : Fin 5 → ℤ := fun s ↦ C s j₂
  have hw₁_nz : w₁ ≠ 0 := by
    intro h0
    rcases hnz_mod5 j₁ with ⟨s, hs⟩
    have hs0 : w₁ s = 0 := congrArg (fun f ↦ f s) h0
    dsimp [w₁] at hs0
    exact hs (by rw [hs0, Int.cast_zero])
  let N₁₂ : Submodule ℤ (Fin 5 → ℤ) :=
    { carrier := {y | ∃ q₁ q₂ : ℚ, ∀ s : Fin 5,
        (y s : ℚ) = q₁ * (w₁ s : ℚ) + q₂ * (w₂ s : ℚ)}
      add_mem' := by
        rintro a b ⟨qa1, qa2, hqa⟩ ⟨qb1, qb2, hqb⟩
        refine ⟨qa1 + qb1, qa2 + qb2, fun s ↦ ?_⟩
        change ((a s + b s : ℤ) : ℚ) = _
        push_cast; rw [hqa s, hqb s]; ring
      zero_mem' := ⟨0, 0, fun _ ↦ by simp⟩
      smul_mem' := by
        rintro c a ⟨qa1, qa2, hqa⟩
        refine ⟨(c : ℚ) * qa1, (c : ℚ) * qa2, fun s ↦ ?_⟩
        change ((c * a s : ℤ) : ℚ) = _
        push_cast; rw [hqa s]; ring }
  have hsat : IsSaturatedIntSubmodule N₁₂ := by
    intro m y hm ⟨q₁, q₂, hq⟩
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    refine ⟨q₁ / (m : ℚ), q₂ / (m : ℚ), fun s ↦ ?_⟩
    have hms : (m : ℚ) * (y s : ℚ) = q₁ * (w₁ s : ℚ) + q₂ * (w₂ s : ℚ) := by simpa using hq s
    calc (y s : ℚ) = ((m : ℚ) * (y s : ℚ)) / (m : ℚ) := (mul_div_cancel_left₀ _ hmQ).symm
      _ = (q₁ / (m : ℚ)) * (w₁ s : ℚ) + (q₂ / (m : ℚ)) * (w₂ s : ℚ) := by rw [hms]; ring
  rcases exists_basis_of_saturated N₁₂ hsat with ⟨r₀, hr₀5, bM, hN₁₂_eq⟩
  have hw₁_mem : w₁ ∈ N₁₂ := ⟨1, 0, fun _ ↦ by ring⟩
  have hw₂_mem : w₂ ∈ N₁₂ := ⟨0, 1, fun _ ↦ by ring⟩
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra hlt
    have h0 : r₀ = 0 := by omega
    subst h0
    rw [hN₁₂_eq] at hw₁_mem
    have hempty : Set.range (fun r : Fin 0 ↦ bM (Fin.castLE hr₀5 r)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨r, _⟩ ↦ Fin.elim0 r
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at hw₁_mem
    exact hw₁_nz hw₁_mem
  let vQ : Fin r₀ → (Fin 5 → ℚ) := fun r s ↦ (bM (Fin.castLE hr₀5 r) s : ℚ)
  have hvQ_li : LinearIndependent ℚ vQ := by
    have hbQ := (fieldBasisOfIntBasis ℚ bM).linearIndependent.comp _ (Fin.castLE_injective hr₀5)
    have heq : ((fieldBasisOfIntBasis ℚ bM : Fin 5 → Fin 5 → ℚ) ∘ Fin.castLE hr₀5) = vQ := by
      ext r s; simp [vQ]
    rwa [heq] at hbQ
  have hfr_vQ : Module.finrank ℚ (Submodule.span ℚ (Set.range vQ)) = r₀ := by
    simpa using finrank_span_eq_card hvQ_li
  let w₁Q : Fin 5 → ℚ := fun s ↦ (w₁ s : ℚ)
  let w₂Q : Fin 5 → ℚ := fun s ↦ (w₂ s : ℚ)
  have hr₀_le2 : r₀ ≤ 2 := by
    let L₂ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
      { toFun := fun c ↦ c 0 • w₁Q + c 1 • w₂Q
        map_add' := fun a b ↦ by simp [add_smul]; abel
        map_smul' := fun r a ↦ by simp [mul_smul, smul_add] }
    have hspan : Submodule.span ℚ (Set.range vQ) ≤ LinearMap.range L₂ := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      have hmem : bM (Fin.castLE hr₀5 r) ∈ N₁₂ := by
        rw [hN₁₂_eq]; exact Submodule.subset_span ⟨r, rfl⟩
      rcases hmem with ⟨q₁, q₂, hq⟩
      exact ⟨![q₁, q₂], by ext s; simpa [L₂, vQ, w₁Q, w₂Q] using (hq s).symm⟩
    have hle := Submodule.finrank_mono hspan
    rw [hfr_vQ] at hle
    have hgen_le : Module.finrank ℚ (LinearMap.range L₂) ≤ 2 := by
      simpa using LinearMap.finrank_range_le L₂
    omega
  let C' : Fin 5 → Fin n → ℤ := fun r j ↦ bM.repr (fun s ↦ C s j) r
  have hrepr_vanish : ∀ (y : Fin 5 → ℤ), y ∈ N₁₂ → ∀ r : Fin 5, r₀ ≤ r.1 → bM.repr y r = 0 := by
    intro y hy r hr_ge
    rw [hN₁₂_eq, Submodule.mem_span_range_iff_exists_fun] at hy
    rcases hy with ⟨c, rfl⟩
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, bM.repr_self]
    have hne : Fin.castLE hr₀5 i ≠ r := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [hne]
  have hC'_bot : ∀ r : Fin 5, r₀ ≤ r.1 → C' r j₁ = 0 ∧ C' r j₂ = 0 :=
    fun r hr ↦ ⟨hrepr_vanish w₁ hw₁_mem r hr, hrepr_vanish w₂ hw₂_mem r hr⟩
  have hC'_mod5 : ∀ r : Fin 5, (C' r j₂ : ZMod 5) = μ * (C' r j₁ : ZMod 5) := by
    have hdvd_s : ∀ s : Fin 5, (5 : ℤ) ∣ (w₂ s - (μ.val : ℤ) * w₁ s) := by
      intro s
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast; rw [ZMod.natCast_zmod_val, hprop5 s, sub_self]
    choose d_vec hd_vec using hdvd_s
    have hvec : w₂ - (μ.val : ℤ) • w₁ = (5 : ℤ) • d_vec := by
      ext s; exact hd_vec s
    intro r
    have hr := congrArg (fun v ↦ bM.repr v r) hvec
    rw [map_sub, LinearEquiv.map_smul, LinearEquiv.map_smul] at hr
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr
    have hcast := congrArg (fun x : ℤ ↦ (x : ZMod 5)) hr
    push_cast at hcast
    rw [ZMod.natCast_zmod_val] at hcast
    have h50 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
    rw [h50, zero_mul] at hcast
    exact sub_eq_zero.mp hcast
  let S_rest : Finset (Fin n) := ((Finset.univ : Finset (Fin n)).erase j₁).erase j₂
  have hm2_mem : j₂ ∈ (Finset.univ : Finset (Fin n)).erase j₁ :=
    Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j₂⟩
  have hS_rest_card : S_rest.card = n - 2 := by
    dsimp [S_rest]
    rw [Finset.card_erase_of_mem hm2_mem, Finset.card_erase_of_mem (Finset.mem_univ j₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  let eRest : Fin (n - 2) ≃ S_rest :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe S_rest).trans hS_rest_card)).symm
  let ι : Fin (n - 2) → Fin n := fun i ↦ (eRest i).1
  have hι_inj : Function.Injective ι := fun a b h ↦ eRest.injective (Subtype.ext h)
  rcases exists_sixth_on_bottom_rows_five (by omega : 0 < n - 2) hr₀_pos hr₀5 C hnot_unit
      bM ι hι_inj (fun l hl s ↦ by
        have hnot_mem : l ∉ S_rest := fun hmem ↦
          hl (eRest.symm ⟨l, hmem⟩) (by dsimp [ι]; simp)
        have hl12 : l = j₁ ∨ l = j₂ := by
          by_cases h2 : l = j₂
          · exact Or.inr h2
          · by_cases h1 : l = j₁
            · exact Or.inl h1
            · exfalso; exact hnot_mem
                (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ l⟩⟩)
        rcases hl12 with rfl | rfl
        · exact (hC'_bot ⟨r₀ + s.1, by omega⟩ (by dsimp; omega)).1
        · exact (hC'_bot ⟨r₀ + s.1, by omega⟩ (by dsimp; omega)).2) with
    ⟨x', hx'_dist, hx'_int⟩
  let θ (r : Fin 5) : ℝ := ∑ i : Fin (n - 2), (C' r (ι i) : ℝ) * x' i
  have hex_base : ∃ t₁₀ t₂₀ : ℝ,
      ∀ r : Fin 5, r.1 < r₀ →
        (C' r j₁ : ℝ) * t₁₀ + (C' r j₂ : ℝ) * t₂₀ + θ r = 0 := by
    have hr₀_cases : r₀ = 1 ∨ r₀ = 2 := by omega
    rcases hr₀_cases with hr1 | hr2
    · have hc0_nz : C' 0 j₁ ≠ 0 := by
        intro hc0
        have hall0 : bM.repr w₁ = 0 := by
          ext r
          rcases fin5_eq_cases r with rfl | hr | hr | hr | hr
          · exact hc0
          all_goals
            exact (hC'_bot r (by rw [hr]; dsimp; omega)).1
        exact hw₁_nz (bM.repr.injective (by simpa using hall0))
      have hc0R : (C' 0 j₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0_nz
      refine ⟨-θ 0 / (C' 0 j₁ : ℝ), 0, fun r hr_lt ↦ ?_⟩
      have hr0 : r = 0 := by ext; omega
      rw [hr0, mul_zero, add_zero, mul_div_cancel₀ _ hc0R, neg_add_cancel]
    · let Δ : ℤ := C' 0 j₁ * C' 1 j₂ - C' 1 j₁ * C' 0 j₂
      have hΔ_nz : Δ ≠ 0 := by
        intro hΔ0
        have h01_nz : C' 0 j₁ ≠ 0 ∨ C' 1 j₁ ≠ 0 := by
          by_contra hboth
          have h0 : C' 0 j₁ = 0 := Classical.not_not.mp fun h ↦ hboth (Or.inl h)
          have h1 : C' 1 j₁ = 0 := Classical.not_not.mp fun h ↦ hboth (Or.inr h)
          have hall0 : bM.repr w₁ = 0 := by
            ext r
            rcases fin5_eq_cases r with rfl | rfl | hr | hr | hr
            · exact h0
            · exact h1
            all_goals
              exact (hC'_bot r (by rw [hr]; dsimp; omega)).1
          exact hw₁_nz (bM.repr.injective (by simpa using hall0))
        have hΔQ : (C' 0 j₁ : ℚ) * (C' 1 j₂ : ℚ) = (C' 1 j₁ : ℚ) * (C' 0 j₂ : ℚ) := by
          have : ((Δ : ℤ) : ℚ) = 0 := by rw [hΔ0]; rfl
          dsimp [Δ] at this; push_cast at this; linarith
        have hex_q : ∃ q : ℚ, ∀ r : Fin 5, (C' r j₂ : ℚ) = q * (C' r j₁ : ℚ) := by
          rcases h01_nz with h0_nz | h1_nz
          · have h0Q : (C' 0 j₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h0_nz
            refine ⟨(C' 0 j₂ : ℚ) / (C' 0 j₁ : ℚ), fun r ↦ ?_⟩
            by_cases hr0 : r = 0
            · rw [hr0]; exact (div_mul_cancel₀ _ h0Q).symm
            · by_cases hr1 : r = 1
              · rw [hr1]; apply mul_left_cancel₀ h0Q
                calc (C' 0 j₁ : ℚ) * (C' 1 j₂ : ℚ) = (C' 1 j₁ : ℚ) * (C' 0 j₂ : ℚ) := hΔQ
                  _ = (C' 0 j₁ : ℚ) * ((C' 0 j₂ : ℚ) / (C' 0 j₁ : ℚ) * (C' 1 j₁ : ℚ)) := by
                    field_simp
              · have hge2 : r₀ ≤ r.1 := by
                  have hne0 : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
                  have hne1 : r.1 ≠ 1 := fun h ↦ hr1 (Fin.ext h)
                  omega
                rcases hC'_bot r hge2 with ⟨z1, z2⟩
                rw [z1, z2]; simp
          · have h1Q : (C' 1 j₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr h1_nz
            refine ⟨(C' 1 j₂ : ℚ) / (C' 1 j₁ : ℚ), fun r ↦ ?_⟩
            by_cases hr0 : r = 0
            · rw [hr0]; apply mul_left_cancel₀ h1Q
              calc (C' 1 j₁ : ℚ) * (C' 0 j₂ : ℚ) = (C' 0 j₁ : ℚ) * (C' 1 j₂ : ℚ) := hΔQ.symm
                _ = (C' 1 j₁ : ℚ) * ((C' 1 j₂ : ℚ) / (C' 1 j₁ : ℚ) * (C' 0 j₁ : ℚ)) := by
                  field_simp
            · by_cases hr1 : r = 1
              · rw [hr1]; exact (div_mul_cancel₀ _ h1Q).symm
              · have hge2 : r₀ ≤ r.1 := by
                  have hne0 : r.1 ≠ 0 := fun h ↦ hr0 (Fin.ext h)
                  have hne1 : r.1 ≠ 1 := fun h ↦ hr1 (Fin.ext h)
                  omega
                rcases hC'_bot r hge2 with ⟨z1, z2⟩
                rw [z1, z2]; simp
        rcases hex_q with ⟨q, hqC'⟩
        have hw2_eq_qw1 : w₂Q = q • w₁Q := by
          have hw1_sum : w₁ = ∑ r : Fin 5, C' r j₁ • bM r := (bM.sum_repr w₁).symm
          have hw2_sum : w₂ = ∑ r : Fin 5, C' r j₂ • bM r := (bM.sum_repr w₂).symm
          ext s
          have h1s := congrArg (fun f ↦ (f s : ℚ)) hw1_sum
          have h2s := congrArg (fun f ↦ (f s : ℚ)) hw2_sum
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
            Int.cast_mul] at h1s h2s
          change (w₂ s : ℚ) = q * (w₁ s : ℚ)
          rw [h2s, h1s, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hqC' r]; ring
        let L₁ : (Fin 1 → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
          { toFun := fun c ↦ c 0 • w₁Q
            map_add' := fun a b ↦ by simp [add_smul]
            map_smul' := fun r a ↦ by simp [mul_smul] }
        have hspan1 : Submodule.span ℚ (Set.range vQ) ≤ LinearMap.range L₁ := by
          rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          have hmem : bM (Fin.castLE hr₀5 r) ∈ N₁₂ := by
            rw [hN₁₂_eq]; exact Submodule.subset_span ⟨r, rfl⟩
          rcases hmem with ⟨q₁, q₂, hq⟩
          refine ⟨![q₁ + q₂ * q], ?_⟩
          ext s
          have h2s := congrArg (fun f ↦ f s) hw2_eq_qw1
          dsimp [L₁, vQ, w₁Q, w₂Q] at hq h2s ⊢
          rw [hq s, h2s]; ring
        have hle1 : r₀ ≤ 1 := by
          rw [← hfr_vQ]
          exact le_trans (Submodule.finrank_mono hspan1)
            (by simpa using LinearMap.finrank_range_le L₁)
        omega
      have hΔR : (Δ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hΔ_nz
      let t₁₀ : ℝ := (-θ 0 * (C' 1 j₂ : ℝ) + θ 1 * (C' 0 j₂ : ℝ)) / (Δ : ℝ)
      let t₂₀ : ℝ := (-(C' 0 j₁ : ℝ) * θ 1 + (C' 1 j₁ : ℝ) * θ 0) / (Δ : ℝ)
      refine ⟨t₁₀, t₂₀, fun r hr_lt ↦ ?_⟩
      have hr01 : r = 0 ∨ r = 1 := by
        rcases fin5_eq_cases r with rfl | rfl | hr | hr | hr
        · exact Or.inl rfl
        · exact Or.inr rfl
        all_goals exfalso; rw [hr] at hr_lt; dsimp at hr_lt; omega
      have hΔ_def : (Δ : ℝ) =
          (C' 0 j₁ : ℝ) * (C' 1 j₂ : ℝ) - (C' 1 j₁ : ℝ) * (C' 0 j₂ : ℝ) := by
        dsimp [Δ]; push_cast; rfl
      rcases hr01 with rfl | rfl
      · dsimp [t₁₀, t₂₀]; field_simp [hΔR]; rw [hΔ_def]; ring
      · dsimp [t₁₀, t₂₀]; field_simp [hΔR]; rw [hΔ_def]; ring
  rcases hex_base with ⟨t₁₀, t₂₀, hbase⟩
  rcases zmod5_1d_pair_good (-μ) (qMod5 t₂₀) (qMod5 t₁₀) (neg_ne_zero.mpr hμ_nz) with
    ⟨y₀, hy₀_good, hy₁_good⟩
  let y₁ : ZMod 5 := (-μ) * y₀
  let t₁ : ℝ := t₁₀ + (y₁.val : ℝ) / 5
  let t₂ : ℝ := t₂₀ + (y₀.val : ℝ) / 5
  let x : Fin n → ℝ := fun j ↦
    if j = j₁ then t₁
    else if j = j₂ then t₂
    else if h : j ∈ S_rest then x' (eRest.symm ⟨j, h⟩)
    else 0
  have hxj₁ : x j₁ = t₁ := by simp [x]
  have hxj₂ : x j₂ = t₂ := by simp [x, hj12.symm]
  have hx_ι : ∀ i : Fin (n - 2), x (ι i) = x' i := by
    intro i
    have hmem : ι i ∈ S_rest := (eRest i).2
    have hne2 : ι i ≠ j₂ := (Finset.mem_erase.mp hmem).1
    have hne1 : ι i ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
    dsimp [x]; simp only [hne1, hne2, hmem, ↓reduceIte, ↓reduceDIte]
    congr 1
    have : (⟨ι i, hmem⟩ : S_rest) = eRest i := Subtype.ext rfl
    rw [this, eRest.symm_apply_apply]
  refine ⟨x, ?_, ?_⟩
  · rw [← charSubtorus_basisRepr_eq bM C]
    intro r
    change ∃ z_int : ℤ, (∑ j : Fin n, (C' r j : ℝ) * x j) = (z_int : ℝ)
    have hsplit : (∑ j : Fin n, (C' r j : ℝ) * x j) =
        (C' r j₁ : ℝ) * t₁ + (C' r j₂ : ℝ) * t₂ + θ r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
        ← Finset.add_sum_erase _ _ hm2_mem, hxj₁, hxj₂]
      have hrest_eq : (∑ j ∈ S_rest, (C' r j : ℝ) * x j) = θ r := by
        dsimp [θ]
        rw [← Finset.sum_attach S_rest]
        symm
        refine Fintype.sum_equiv eRest _ _ fun i ↦ ?_
        rw [← hx_ι i]
      dsimp [S_rest] at hrest_eq
      rw [hrest_eq]; ring
    rw [hsplit]
    by_cases hr_lt : r.1 < r₀
    · have hdvd5 : (5 : ℤ) ∣ (C' r j₁ * (y₁.val : ℤ) + C' r j₂ * (y₀.val : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hC'_mod5 r]
        dsimp [y₁]; ring
      rcases hdvd5 with ⟨k_r, hk_r⟩
      refine ⟨k_r, ?_⟩
      have hkR : (C' r j₁ : ℝ) * (y₁.val : ℝ) + (C' r j₂ : ℝ) * (y₀.val : ℝ) =
          5 * (k_r : ℝ) := by exact_mod_cast hk_r
      have hb0 := hbase r hr_lt
      dsimp [t₁, t₂]
      linarith
    · have hr_ge : r₀ ≤ r.1 := Nat.le_of_not_lt hr_lt
      rcases hC'_bot r hr_ge with ⟨z1, z2⟩
      let s_idx : Fin (5 - r₀) := ⟨r.1 - r₀, by omega⟩
      have hs_eq : (⟨r₀ + s_idx.1, by omega⟩ : Fin 5) = r := by
        ext; dsimp [s_idx]; omega
      rcases hx'_int s_idx with ⟨zs, hzs⟩
      rw [hs_eq] at hzs
      refine ⟨zs, ?_⟩
      rw [z1, z2]; push_cast; rw [zero_mul, zero_mul, add_zero, zero_add]
      exact hzs
  · intro j
    by_cases hj1 : j = j₁
    · rw [hj1, hxj₁]; exact sixth_le_distInt_of_isGood123 t₁₀ y₁ hy₁_good
    · by_cases hj2 : j = j₂
      · rw [hj2, hxj₂]; exact sixth_le_distInt_of_isGood123 t₂₀ y₀ hy₀_good
      · have hmem : j ∈ S_rest :=
          Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j⟩⟩
        let i : Fin (n - 2) := eRest.symm ⟨j, hmem⟩
        have hιi : ι i = j := by dsimp [ι, i]; simp
        rw [← hιi, hx_ι i]
        exact hx'_dist i

/-! ### Section 2: Saturated Kernel Mod-`5` Basis Decomposition and `s ∈ {0, 1, 2, 3}` Synthesis -/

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
      · subst hS0; intro a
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
            push_cast at hr; exact hr
          intro a
          have ha5 : (z a : ZMod 5) = 0 := Fintype.linearIndependent_iff.mp hli5 _ h5_zero a
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z a) 5).mp ha5
        choose z' hz' using hall_div5
        have hS'_lt : (∑ a : Fin k, (z' a).natAbs) < S := by
          have hmul : 5 * (∑ a : Fin k, (z' a).natAbs) = S := by
            rw [← hS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hz' a, Int.natAbs_mul]; rfl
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
        calc ∑ a : Fin k, (z a : ℚ) * (P a r : ℚ)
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

private lemma rat_coord_ne_zero_of_zmod5_repr_ne_zero {k : ℕ}
    (P : Fin k → Fin k → ℤ)
    (bF : Basis (Fin k) (ZMod 5) (Fin k → ZMod 5))
    (hbF_P : ∀ (a r : Fin k), (P a r : ZMod 5) = bF a r)
    (w : Fin k → ℤ) (κ : Fin k → ℚ)
    (hκ : ∀ r : Fin k, (w r : ℚ) = ∑ b : Fin k, κ b * (P b r : ℚ))
    {a₀ : Fin k} (hR_nz : bF.repr (fun r ↦ (w r : ZMod 5)) a₀ ≠ 0) :
    κ a₀ ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hind : ∀ D : ℕ, 0 < D → ∀ M : Fin k → ℤ,
      (∀ r : Fin k, (D : ℤ) * w r = ∑ b : Fin k, M b * P b r) → M a₀ ≠ 0 := by
    intro D
    induction D using Nat.strong_induction_on with
    | h D ih =>
      intro hD_pos M hrel
      by_cases hD5 : (D : ZMod 5) = 0
      · have hdvdD : 5 ∣ D := (ZMod.natCast_eq_zero_iff D 5).mp hD5
        rcases hdvdD with ⟨D', rfl⟩
        have hD'_pos : 0 < D' := by omega
        have hD'_lt : D' < 5 * D' := by omega
        have hsum5 : ∑ b : Fin k, (M b : ZMod 5) • bF b = 0 := by
          ext r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← hbF_P]
          have hr := congrArg (fun x : ℤ ↦ (x : ZMod 5)) (hrel r)
          push_cast at hr
          have h50 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
          rw [h50, zero_mul, zero_mul] at hr
          exact hr.symm
        have hall_div5 : ∀ b : Fin k, (5 : ℤ) ∣ M b := fun b ↦
          (ZMod.intCast_zmod_eq_zero_iff_dvd (M b) 5).mp
            (Fintype.linearIndependent_iff.mp bF.linearIndependent _ hsum5 b)
        choose M' hM' using hall_div5
        have hrel' : ∀ r : Fin k, (D' : ℤ) * w r = ∑ b : Fin k, M' b * P b r := by
          intro r
          have hr := hrel r
          have h5mul : (5 : ℤ) * ((D' : ℤ) * w r) =
              (5 : ℤ) * (∑ b : Fin k, M' b * P b r) := by
            calc (5 : ℤ) * ((D' : ℤ) * w r) = ((5 * D' : ℕ) : ℤ) * w r := by push_cast; ring
              _ = ∑ b : Fin k, M b * P b r := hr
              _ = (5 : ℤ) * (∑ b : Fin k, M' b * P b r) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ by rw [hM' b]; ring
          exact mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0) h5mul
        have hM'nz := ih D' hD'_lt hD'_pos M' hrel'
        rw [hM' a₀]; exact mul_ne_zero (by decide) hM'nz
      · have hvec5 : (D : ZMod 5) • (fun r : Fin k ↦ (w r : ZMod 5)) =
            ∑ b : Fin k, (M b : ZMod 5) • bF b := by
          ext r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hbF_P]
          have hr := congrArg (fun x : ℤ ↦ (x : ZMod 5)) (hrel r)
          push_cast at hr; exact hr
        have hrepr := congrArg (fun v ↦ bF.repr v a₀) hvec5
        rw [LinearEquiv.map_smul, map_sum, Finsupp.finsetSum_apply] at hrepr
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, LinearEquiv.map_smul,
          bF.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrepr
        intro hMa0
        rw [hMa0, Int.cast_zero] at hrepr
        exact mul_ne_zero hD5 hR_nz hrepr
  rcases clear_rat_matrix_denoms (fun (_ : Fin 1) (b : Fin k) ↦ κ b) with ⟨D, M0, hD_pos, hM0⟩
  have hrel : ∀ r : Fin k, (D : ℤ) * w r = ∑ b : Fin k, M0 0 b * P b r := by
    intro r
    have hQ : (((D : ℤ) * w r : ℤ) : ℚ) = ((∑ b : Fin k, M0 0 b * P b r : ℤ) : ℚ) := by
      push_cast; rw [hκ r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [hM0 0 b]; ring
    exact_mod_cast hQ
  have hMnz := hind D hD_pos (M0 0) hrel
  intro hκ0
  have h0Q := hM0 0 a₀
  rw [hκ0, mul_zero] at h0Q
  exact hMnz (by exact_mod_cast h0Q)

private lemma saturated_kernel_basis_five {n : ℕ} (hn8 : 8 ≤ n)
    (C : Fin 5 → Fin n → ℤ)
    (hsurj : Function.Surjective (intMatVec C))
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 5 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 5, lam s * (C s l : ℚ)) = if l = j then 1 else 0) :
    ∃ u' : Fin (n - 5) → Fin n → ℤ,
      (∀ r : Fin (n - 5), intMatVec C (u' r) = 0) ∧
      (∀ j : Fin n, ∃ r : Fin (n - 5), u' r j ≠ 0) ∧
      Submodule.span (ZMod 5)
        (Set.range (fun j : Fin n ↦ fun r : Fin (n - 5) ↦ (u' r j : ZMod 5))) = ⊤ := by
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
        calc ∑ j : Fin n, C s j * (c * a j) = c * ∑ j : Fin n, C s j * a j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [ha_s, mul_zero] }
  have hN_sat : IsSaturatedIntSubmodule N := by
    intro c z hc hcz
    change intMatVec C z = 0
    ext s
    have hcs := congrArg (fun f ↦ f s) hcz
    dsimp [intMatVec] at hcs ⊢
    have hmul : c * (∑ j : Fin n, C s j * z j) = 0 := by
      calc c * (∑ j : Fin n, C s j * z j) = ∑ j : Fin n, C s j * (c * z j) := by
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
  let LC : (Fin n → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
    { toFun := fun v s ↦ ∑ j : Fin n, (C s j : ℚ) * v j
      map_add' := fun x y ↦ by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by ext s; simp [Finset.mul_sum, mul_left_comm] }
  have hLC_top : LinearMap.range LC = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    choose z hz using fun s : Fin 5 ↦ hsurj (Pi.single s 1)
    refine ⟨fun j ↦ ∑ s : Fin 5, y s * (z s j : ℚ), ?_⟩
    ext s'
    dsimp [LC]
    calc ∑ j : Fin n, (C s' j : ℚ) * (∑ s : Fin 5, y s * (z s j : ℚ))
        = ∑ s : Fin 5, y s * (∑ j : Fin n, (C s' j : ℚ) * (z s j : ℚ)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = y s' := by
          have hid : ∀ s : Fin 5,
              (∑ j : Fin n, (C s' j : ℚ) * (z s j : ℚ)) = if s = s' then 1 else 0 := by
            intro s
            have hZ : intMatVec C (z s) s' = (Pi.single s (1 : ℤ) : Fin 5 → ℤ) s' :=
              congrArg (fun f ↦ f s') (hz s)
            dsimp [intMatVec] at hZ
            by_cases hss : s = s'
            · rw [hss] at hZ ⊢; simp at hZ ⊢; exact_mod_cast hZ
            · have hne : s' ≠ s := Ne.symm hss
              rw [Pi.single_eq_of_ne hne] at hZ
              simp only [hss, ↓reduceIte]; exact_mod_cast hZ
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
          calc ∑ j : Fin n, (C s j : ℚ) * (z j : ℚ)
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
      calc ∑ r : Fin k', ((c r : ℚ) / (D : ℚ)) * (u0 r j : ℚ)
          = (∑ r : Fin k', (c r : ℚ) * (u0 r j : ℚ)) / (D : ℚ) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = v j := by rw [← hzjQ, mul_div_cancel_left₀ _ hDQ_nz]
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      ext s; dsimp [LC, u0Q]
      have hZ : intMatVec C (u0 r) s = 0 := congrArg (fun f ↦ f s) (hu0_ker r)
      dsimp [intMatVec] at hZ; exact_mod_cast hZ
  have hk'_eq : k' = n - 5 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker LC
    have hdom : Module.finrank ℚ (Fin n → ℚ) = n := by simp
    have hcod : Module.finrank ℚ (LinearMap.range LC) = 5 := by rw [hLC_top]; simp
    have hker : Module.finrank ℚ (LinearMap.ker LC) = k' := by
      rw [hker_eq]; simpa using finrank_span_eq_card hu0_liQ
    omega
  subst hk'_eq
  refine ⟨u0, hu0_ker, ?_, ?_⟩
  · rcases kernel_subtorus_of_intMatrix C with ⟨k₂, u₂, _, _, hu₂_ker, _, _, horth₂⟩
    intro j₀
    by_contra hall0
    have hall0' : ∀ r : Fin (n - 5), u0 r j₀ = 0 := fun r ↦
      Classical.not_not.mp fun h ↦ hall0 ⟨r, h⟩
    have hu₂_j₀ : ∀ r₂ : Fin k₂, u₂ r₂ j₀ = 0 := by
      intro r₂
      have hmem : (fun j : Fin n ↦ (u₂ r₂ j : ℚ)) ∈ LinearMap.ker LC := by
        ext s; dsimp [LC]
        have hZ : intMatVec C (u₂ r₂) s = 0 := congrArg (fun f ↦ f s) (hu₂_ker r₂)
        dsimp [intMatVec] at hZ; exact_mod_cast hZ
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
    · rw [hlj] at hl ⊢; simpa using hl
    · simpa [Pi.single_eq_of_ne hlj, hlj] using hl
  · rcases int_basis_dual_identities bN with ⟨hAB, _⟩
    rw [eq_top_iff]
    intro v _
    let w : Fin n → ZMod 5 := fun j ↦
      ∑ r' : Fin (n - 5), v r' * (bN.repr (Pi.single j 1) (Fin.castLE hk'n r') : ZMod 5)
    have hv_eq : v = ∑ j : Fin n, w j • (fun r : Fin (n - 5) ↦ (u0 r j : ZMod 5)) := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [w, u0]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ r' : Fin (n - 5),
          (∑ j : Fin n, v r' *
            (bN.repr (Pi.single j 1) (Fin.castLE hk'n r') : ZMod 5) *
            (bN (Fin.castLE hk'n r) j : ZMod 5)) =
          v r' * (if r = r' then 1 else 0) := by
        intro r'
        calc ∑ j : Fin n, v r' *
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
              push_cast at hZ; rw [hZ]
              by_cases hrr : r = r'
              · rw [hrr]; simp
              · have hne : Fin.castLE hk'n r ≠ Fin.castLE hk'n r' :=
                  fun h ↦ hrr (Fin.castLE_injective hk'n h)
                simp only [hrr, hne, ↓reduceIte]
      simp_rw [hterm]; simp
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma card_natAbs_image_le {m : ℕ} (v : Fin m → ℤ) :
    (Finset.univ.image (fun i : Fin m ↦ (v i).natAbs)).card ≤ m := by
  calc (Finset.univ.image (fun i : Fin m ↦ (v i).natAbs)).card
      ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by rw [Finset.card_univ, Fintype.card_fin]

private lemma exists_psi_for_s3_sixth {k : ℕ} (hk3 : 3 ≤ k)
    (A : Fin 3 → Fin k → ℚ) (hA_nz : ∀ d : Fin 3, ∃ a : Fin k, A d a ≠ 0) :
    ∃ (σ₀ σ₁ σ₂ : Fin k) (ψ : Fin k → ℝ),
      σ₀ ≠ σ₁ ∧ σ₀ ≠ σ₂ ∧ σ₁ ≠ σ₂ ∧
      (∀ a : Fin k, a ≠ σ₀ → a ≠ σ₁ → a ≠ σ₂ → ψ a = 0) ∧
      (∀ d : Fin 3, (1 : ℝ) / 6 ≤ distInt (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a)) := by
  rcases hA_nz 0 with ⟨σ₀, hA0⟩
  rcases hA_nz 1 with ⟨a₁, hA1⟩
  rcases hA_nz 2 with ⟨a₂, hA2⟩
  have hex_σ₁ : ∃ σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀,
      A 1 σ₀ ≠ 0 ∨ A 1 σ₁ ≠ 0 := by
    by_cases h10 : a₁ = σ₀
    · rw [h10] at hA1
      have hpos : 0 < ((Finset.univ : Finset (Fin k)).erase σ₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, Fintype.card_fin]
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
  have h12 : σ₁ ≠ σ₂ := (Finset.mem_erase.mp hσ₂_mem).1.symm
  have h02 : σ₀ ≠ σ₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ₂_mem).2).1.symm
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
    rcases fin3_eq_cases d with rfl | rfl | rfl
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
  rcases lonely_runner_le_five_distinct_abs V hc_nz
    (le_trans (card_natAbs_image_le V) (by omega)) with ⟨t₀, ht₀⟩
  let ψ : Fin k → ℝ := fun a ↦
    if a = σ₀ then (D : ℝ) * t₀ * (c 0 : ℝ) / 5
    else if a = σ₁ then (D : ℝ) * t₀ * (c 1 : ℝ) / 5
    else if a = σ₂ then (D : ℝ) * t₀ * (c 2 : ℝ) / 5
    else 0
  refine ⟨σ₀, σ₁, σ₂, ψ, h01, h02, h12, ?_, ?_⟩
  · intro a ha0 ha1 ha2; dsimp [ψ]; simp only [ha0, ha1, ha2, ↓reduceIte]
  · intro d
    have hsum : 5 * (∑ a : Fin k, (A d a : ℝ) * ψ a) = t₀ * (V d : ℝ) := by
      have hm0 : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
      rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hσ₁_mem,
        ← Finset.add_sum_erase _ _ hσ₂_mem]
      have hψ0 : ψ σ₀ = (D : ℝ) * t₀ * (c 0 : ℝ) / 5 := by simp [ψ]
      have hψ1 : ψ σ₁ = (D : ℝ) * t₀ * (c 1 : ℝ) / 5 := by simp [ψ, h01.symm]
      have hψ2 : ψ σ₂ = (D : ℝ) * t₀ * (c 2 : ℝ) / 5 := by simp [ψ, h02.symm, h12.symm]
      have hrest : (∑ a ∈ ((Finset.univ.erase σ₀).erase σ₁).erase σ₂, (A d a : ℝ) * ψ a) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have ha2 : a ≠ σ₂ := (Finset.mem_erase.mp ha).1
        have ha1 : a ≠ σ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        have ha0 : a ≠ σ₀ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
        simp [ψ, ha0, ha1, ha2]
      rw [hψ0, hψ1, hψ2, hrest, add_zero]
      have hM0R : ((M d 0 : ℤ) : ℝ) = (D : ℝ) * (A d σ₀ : ℝ) := by
        have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM d 0); push_cast at this; simpa [B, σ] using this
      have hM1R : ((M d 1 : ℤ) : ℝ) = (D : ℝ) * (A d σ₁ : ℝ) := by
        have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM d 1); push_cast at this; simpa [B, σ] using this
      have hM2R : ((M d 2 : ℤ) : ℝ) = (D : ℝ) * (A d σ₂ : ℝ) := by
        have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM d 2); push_cast at this; simpa [B, σ] using this
      dsimp [V]; rw [Fin.sum_univ_three]; push_cast; rw [hM0R, hM1R, hM2R]; ring
    rw [hsum]; exact ht₀ d

private lemma exists_zmod5_ne_four_bool :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦ listZ5.all fun d ↦
      listZ5.any fun s ↦
        decide (s ≠ a) && decide (s ≠ b) && decide (s ≠ c) && decide (s ≠ d)) = true := by
  decide

private lemma exists_zmod5_ne_four (a b c d : ZMod 5) :
    ∃ s : ZMod 5, s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ s ≠ d := by
  have h := exists_zmod5_ne_four_bool
  rw [List.all_eq_true] at h; have h1 := h a (mem_listZ5 a)
  rw [List.all_eq_true] at h1; have h2 := h1 b (mem_listZ5 b)
  rw [List.all_eq_true] at h2; have h3 := h2 c (mem_listZ5 c)
  rw [List.all_eq_true] at h3; have h4 := h3 d (mem_listZ5 d)
  rw [List.any_eq_true] at h4
  rcases h4 with ⟨s, _, hs⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨s, hs.1.1.1, hs.1.1.2, hs.1.2, hs.2⟩

private lemma isGood123_of_ne_two_bad (z q : ZMod 5)
    (h1 : z ≠ -q) (h2 : z ≠ 4 - q) : isGood123 (z + q) = true := by
  revert z q; decide

/-- **Character-Matrix Form of the Codimension-Five `1 / 6` Loneliness Theorem (`∀ n ≥ 8`)**:
every surjective `5 × n` (`n ≥ 8`) integer character matrix `C` with no zero column and no
`ℚ`-coloop admits a point `x ∈ charSubtorus C` with `1 / 6 ≤ distInt (x j)` for all `j : Fin n`. -/
lemma exists_sixth_point_of_charMatrix_five {n : ℕ} (hn8 : 8 ≤ n)
    (C : Fin 5 → Fin n → ℤ)
    (hsurj : Function.Surjective (intMatVec C))
    (hnz_col : ∀ j : Fin n, (fun s : Fin 5 ↦ C s j) ≠ 0)
    (hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 5 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 5, lam s * (C s l : ℚ)) = if l = j then 1 else 0) :
    ∃ x ∈ charSubtorus C, ∀ j : Fin n, 1 / 6 ≤ distInt (x j) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  -- Step 1: If any column vanishes modulo `5`, apply `exists_sixth_point_of_mod5_zero_col`:
  by_cases hex0_mod5 : ∃ j₀ : Fin n, ∀ s : Fin 5, (C s j₀ : ZMod 5) = 0
  · rcases hex0_mod5 with ⟨j₀, hj₀_mod5⟩
    exact exists_sixth_point_of_mod5_zero_col (by omega) C hnz_col hnot_unit j₀ hj₀_mod5
  have hnz_mod5 : ∀ j : Fin n, ∃ s : Fin 5, (C s j : ZMod 5) ≠ 0 := by
    intro j
    by_contra hall0
    exact hex0_mod5 ⟨j, fun s ↦ Classical.not_not.mp fun hs ↦ hall0 ⟨s, hs⟩⟩
  -- Step 2: If any two distinct columns are proportional modulo `5`, apply
  -- `exists_sixth_point_of_mod5_prop_cols`:
  by_cases hex_prop5 : ∃ (j₁ j₂ : Fin n) (μ : ZMod 5),
      j₁ ≠ j₂ ∧ ∀ s : Fin 5, (C s j₂ : ZMod 5) = μ * (C s j₁ : ZMod 5)
  · rcases hex_prop5 with ⟨j₁, j₂, μ, hj12, hprop5⟩
    exact exists_sixth_point_of_mod5_prop_cols (by omega) C hnz_mod5 hnot_unit j₁ j₂ hj12 μ hprop5
  have hnonprop_mod5 : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
      ¬ ∃ μ : ZMod 5, ∀ s : Fin 5, (C s j₂ : ZMod 5) = μ * (C s j₁ : ZMod 5) :=
    fun j₁ j₂ hne ⟨μ, hμ⟩ ↦ hex_prop5 ⟨j₁, j₂, μ, hne, hμ⟩
  -- Step 3: Build saturated integer kernel basis `u'` (`k = n - 5 ≥ 3`) and `𝔽_5`-basis `bF`:
  rcases saturated_kernel_basis_five hn8 C hsurj hnot_unit with
    ⟨u', hu'_ker, hu'_col_nz, hspan5_top⟩
  let k : ℕ := n - 5
  have hk3 : 3 ≤ k := by omega
  let col5 : Fin n → (Fin k → ZMod 5) := fun j r ↦ (u' r j : ZMod 5)
  let Sdiv5 : Finset (Fin n) := Finset.univ.filter (fun j ↦ col5 j = 0)
  let Snz : Finset (Fin n) := Finset.univ.filter (fun j ↦ col5 j ≠ 0)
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
  have hSrem_card_eq : Srem.card + Sdiv5.card = 5 := by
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
  -- Step 4: Structural properties of `R` (`hR_row`, `hR_col_wt ≥ 2`, `s_cnt ≤ 3`, `hR_col_nonprop`):
  have hR_row : ∀ i : Fin m_rem, ∃ a : Fin k, R i a ≠ 0 := by
    intro i
    by_contra hall0
    have hall0' : ∀ a : Fin k, R i a = 0 := fun a ↦
      Classical.not_not.mp fun h ↦ hall0 ⟨a, h⟩
    have hrepr0 : bF.repr (col5 (ιR i)) = 0 := by ext a; exact hall0' a
    have hcol0 : col5 (ιR i) = 0 := bF.repr.injective (by simpa using hrepr0)
    have hsnz : ιR i ∈ Snz := (Finset.mem_sdiff.mp (eR i).2).1
    exact (Finset.mem_filter.mp hsnz).2 hcol0
  -- Orthogonality of any linear functional `f : (Fin k → ZMod 5) →ₗ[ZMod 5] ZMod 5` against `C`:
  have horth_func : ∀ (f : (Fin k → ZMod 5) →ₗ[ZMod 5] ZMod 5) (s₀ : Fin 5),
      (∑ j : Fin n, (C s₀ j : ZMod 5) * f (col5 j)) = 0 := by
    intro f s₀
    let c : Fin k → ZMod 5 := fun r ↦ f (Pi.single r 1)
    have hf_eq : ∀ v : Fin k → ZMod 5, f v = ∑ r : Fin k, c r * v r := by
      intro v
      conv_lhs => rw [show v = ∑ r : Fin k, v r • Pi.single r (1 : ZMod 5) by
        ext r; simp [Pi.single_apply]]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul]; dsimp [c]; ring
    simp_rw [hf_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have horth : (∑ j : Fin n, (C s₀ j : ZMod 5) * col5 j r) = 0 := by
      have hZ := congrArg (fun x : ℤ ↦ (x : ZMod 5))
        (congrArg (fun g ↦ g s₀) (hu'_ker r))
      dsimp [intMatVec] at hZ; push_cast at hZ; simpa [col5] using hZ
    calc ∑ j : Fin n, (C s₀ j : ZMod 5) * (c r * col5 j r)
        = c r * ∑ j : Fin n, (C s₀ j : ZMod 5) * col5 j r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [horth, mul_zero]
  have hιB_ne_ιR : ∀ (a : Fin k) (i : Fin m_rem), ιB a ≠ ιR i := by
    intro a i heq
    have hmemSB : ιR i ∈ SB := heq ▸ Finset.mem_image_of_mem ιB (Finset.mem_univ a)
    exact (Finset.mem_sdiff.mp (eR i).2).2 hmemSB
  have hR_col_wt : ∀ a₀ : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin m_rem)).filter (fun i ↦ R i a₀ ≠ 0)).card := by
    intro a₀
    let NZ : Finset (Fin m_rem) := (Finset.univ : Finset (Fin m_rem)).filter (fun i ↦ R i a₀ ≠ 0)
    by_contra hlt2
    let fa₀ : (Fin k → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
      (Finsupp.lapply a₀).comp bF.repr.toLinearMap
    by_cases h0 : NZ.card = 0
    · have hall0 : ∀ i : Fin m_rem, R i a₀ = 0 := by
        intro i
        by_contra hnz
        have : i ∈ NZ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩
        rw [Finset.card_eq_zero.mp h0] at this
        exact Finset.notMem_empty i this
      have hval : ∀ j : Fin n, fa₀ (col5 j) = if j = ιB a₀ then 1 else 0 := by
        intro j
        change bF.repr (col5 j) a₀ = _
        by_cases hjdiv : col5 j = 0
        · have hne : j ≠ ιB a₀ := fun h ↦
            (Finset.mem_filter.mp (hιB_snz a₀)).2 (by rwa [← h])
          rw [hjdiv, map_zero]; simp [hne]
        · have hjsnz : j ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdiv⟩
          by_cases hjSB : j ∈ SB
          · rcases Finset.mem_image.mp hjSB with ⟨a, _, rfl⟩
            rw [hιB_eq a, bF.repr_self]
            by_cases ha : a = a₀
            · rw [ha]; simp
            · have hne_aa0 : ιB a ≠ ιB a₀ := fun h ↦ ha (hιB_inj h)
              simp [ha, hne_aa0]
          · have hjrem : j ∈ Srem := Finset.mem_sdiff.mpr ⟨hjsnz, hjSB⟩
            let i : Fin m_rem := eR.symm ⟨j, hjrem⟩
            have hi_eq : ιR i = j := by dsimp [ιR, i]; simp
            rw [← hi_eq]
            simp only [(hιB_ne_ιR a₀ i).symm, ↓reduceIte]
            exact hall0 i
      rcases hnz_mod5 (ιB a₀) with ⟨s₀, hs₀⟩
      apply hs₀
      have ho := horth_func fa₀ s₀
      simp_rw [hval] at ho
      simpa using ho
    · have h1 : NZ.card = 1 := by dsimp [NZ] at *; omega
      rcases Finset.card_eq_one.mp h1 with ⟨i₀, hi₀⟩
      have hi₀_nz : R i₀ a₀ ≠ 0 := by
        have : i₀ ∈ NZ := by rw [hi₀]; exact Finset.mem_singleton_self i₀
        exact (Finset.mem_filter.mp this).2
      have hother0 : ∀ i : Fin m_rem, i ≠ i₀ → R i a₀ = 0 := by
        intro i hi_ne
        by_contra hnz
        have : i ∈ NZ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩
        rw [hi₀] at this
        exact hi_ne (Finset.mem_singleton.mp this)
      have hval : ∀ j : Fin n,
          fa₀ (col5 j) =
            (if j = ιB a₀ then 1 else 0) + (if j = ιR i₀ then R i₀ a₀ else 0) := by
        intro j
        change bF.repr (col5 j) a₀ = _
        have hne_BR : ιB a₀ ≠ ιR i₀ := hιB_ne_ιR a₀ i₀
        by_cases hjdiv : col5 j = 0
        · have hne1 : j ≠ ιB a₀ := fun h ↦
            (Finset.mem_filter.mp (hιB_snz a₀)).2 (by rwa [← h])
          have hne2 : j ≠ ιR i₀ := fun h ↦
            (Finset.mem_filter.mp ((Finset.mem_sdiff.mp (eR i₀).2).1)).2
              (by change col5 (ιR i₀) = 0; rwa [← h])
          rw [hjdiv, map_zero]; simp [hne1, hne2]
        · have hjsnz : j ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdiv⟩
          by_cases hjSB : j ∈ SB
          · rcases Finset.mem_image.mp hjSB with ⟨a, _, rfl⟩
            rw [hιB_eq a, bF.repr_self]
            have hne2 : ιB a ≠ ιR i₀ := hιB_ne_ιR a i₀
            by_cases ha : a = a₀
            · rw [ha]; simp [hne_BR]
            · have hne_aa0 : ιB a ≠ ιB a₀ := fun h ↦ ha (hιB_inj h)
              simp [ha, hne_aa0, hne2]
          · have hjrem : j ∈ Srem := Finset.mem_sdiff.mpr ⟨hjsnz, hjSB⟩
            let i : Fin m_rem := eR.symm ⟨j, hjrem⟩
            have hi_eq : ιR i = j := by dsimp [ιR, i]; simp
            rw [← hi_eq]
            have hne1 : ιR i ≠ ιB a₀ := (hιB_ne_ιR a₀ i).symm
            by_cases hii₀ : i = i₀
            · rw [hii₀]; simp [hne_BR.symm]; rfl
            · have hne2 : ιR i ≠ ιR i₀ := fun h ↦
                hii₀ (eR.injective (Subtype.ext h))
              simp only [hne1, hne2, ↓reduceIte, zero_add]
              exact hother0 i hii₀
      apply hnonprop_mod5 (ιR i₀) (ιB a₀) (hιB_ne_ιR a₀ i₀).symm
      refine ⟨-(R i₀ a₀), fun s₀ ↦ ?_⟩
      have ho := horth_func fa₀ s₀
      simp_rw [hval, mul_add, Finset.sum_add_distrib] at ho
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at ho
      linear_combination ho
  have hm_rem_ge2 : 2 ≤ m_rem := by
    have h1 := hR_col_wt ⟨0, by omega⟩
    have h2 : ((Finset.univ : Finset (Fin m_rem)).filter (fun i ↦ R i ⟨0, by omega⟩ ≠ 0)).card ≤
        m_rem := by
      calc _ ≤ (Finset.univ : Finset (Fin m_rem)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m_rem := by rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hs_le3 : s_cnt ≤ 3 := by omega
  have hR_col_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin m_rem, R i b = μ * R i a := by
    intro a b hab ⟨μ, hμ⟩
    let fab : (Fin k → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
      (-μ) • ((Finsupp.lapply a).comp bF.repr.toLinearMap) +
        (Finsupp.lapply b).comp bF.repr.toLinearMap
    have hval : ∀ j : Fin n,
        fab (col5 j) = (if j = ιB a then -μ else 0) + (if j = ιB b then 1 else 0) := by
      intro j
      change (-μ) * bF.repr (col5 j) a + bF.repr (col5 j) b = _
      by_cases hjdiv : col5 j = 0
      · have hnea : j ≠ ιB a := fun h ↦
          (Finset.mem_filter.mp (hιB_snz a)).2 (by rwa [← h])
        have hneb : j ≠ ιB b := fun h ↦
          (Finset.mem_filter.mp (hιB_snz b)).2 (by rwa [← h])
        rw [hjdiv, map_zero]; simp [hnea, hneb]
      · have hjsnz : j ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdiv⟩
        by_cases hjSB : j ∈ SB
        · rcases Finset.mem_image.mp hjSB with ⟨c, _, rfl⟩
          rw [hιB_eq c, bF.repr_self]
          by_cases hca : c = a
          · rw [hca]
            have hne_ab : ιB a ≠ ιB b := fun h ↦ hab (hιB_inj h)
            simp [hab, hne_ab]
          · by_cases hcb : c = b
            · rw [hcb]
              have hne_ba : ιB b ≠ ιB a := fun h ↦ hab (hιB_inj h.symm)
              simp [hab.symm, hne_ba]
            · have hne_ca : ιB c ≠ ιB a := fun h ↦ hca (hιB_inj h)
              have hne_cb : ιB c ≠ ιB b := fun h ↦ hcb (hιB_inj h)
              simp [hca, hcb, hne_ca, hne_cb]
        · have hjrem : j ∈ Srem := Finset.mem_sdiff.mpr ⟨hjsnz, hjSB⟩
          let i : Fin m_rem := eR.symm ⟨j, hjrem⟩
          have hi_eq : ιR i = j := by dsimp [ιR, i]; simp
          rw [← hi_eq]
          simp only [(hιB_ne_ιR a i).symm, (hιB_ne_ιR b i).symm, ↓reduceIte, add_zero]
          change (-μ) * R i a + R i b = 0
          rw [hμ i]; ring
    apply hnonprop_mod5 (ιB a) (ιB b) (fun h ↦ hab (hιB_inj h))
    refine ⟨μ, fun s₀ ↦ ?_⟩
    have ho := horth_func fab s₀
    simp_rw [hval, mul_add, Finset.sum_add_distrib] at ho
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at ho
    linear_combination ho
  -- Step 5: `5`-divisible columns `v'`, basis submatrix `P`, rational representations `A` & `K`,
  -- and `LP_ℝ`:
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
  have hP_bF_fn : ∀ (a r : Fin k), (P a r : ZMod 5) = bF a r := fun a r ↦ by
    have h := congrArg (fun f ↦ f r) (hιB_eq a)
    simpa [P, col5] using h
  have hP_bF : (fun a : Fin k ↦ fun r : Fin k ↦ (P a r : ZMod 5)) = bF := by
    ext a r; exact hP_bF_fn a r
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
    dsimp at h1; simp [hall0'] at h1
    exact hr (by exact_mod_cast h1.symm)
  choose K hK_eq using fun i : Fin m_rem ↦ hP_bij.2 (fun r ↦ (u' r (ιR i) : ℚ))
  have hK_nz_of_R_nz : ∀ (i : Fin m_rem) (a : Fin k), R i a ≠ 0 → K i a ≠ 0 := by
    intro i a hRnz
    exact rat_coord_ne_zero_of_zmod5_repr_ne_zero P bF hP_bF_fn
      (fun r ↦ u' r (ιR i)) (K i)
      (fun r ↦ (congrArg (fun f ↦ f r) (hK_eq i)).symm) hRnz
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
      · rw [hrr] at hQ ⊢; simpa using hQ
      · rw [Pi.single_eq_of_ne hrr] at hQ; simpa [hrr] using hQ
    calc θ r₀ = ∑ r : Fin k, (if r = r₀ then (1 : ℝ) else 0) * θ r := by simp
      _ = ∑ r : Fin k, (∑ a : Fin k, (Q r₀ a : ℝ) * (P a r : ℝ)) * θ r := by simp_rw [hid]
      _ = ∑ a : Fin k, (Q r₀ a : ℝ) * (LPR θ a) := by
          dsimp [LPR]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun r _ ↦ by ring
      _ = 0 := by rw [hθ]; simp
  have hK_eval : ∀ (θ₀ ψ : Fin k → ℝ), LPR θ₀ = ψ → ∀ i : Fin m_rem,
      (∑ r : Fin k, θ₀ r * (u' r (ιR i) : ℝ)) = ∑ a : Fin k, (K i a : ℝ) * ψ a := by
    intro θ₀ ψ hθ₀ i
    have hKi : ∀ r : Fin k, (u' r (ιR i) : ℝ) = ∑ a : Fin k, (K i a : ℝ) * (P a r : ℝ) := by
      intro r
      have h := congrArg (fun f ↦ (f r : ℝ)) (hK_eq i)
      dsimp at h; push_cast at h; exact h.symm
    simp_rw [hKi, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hψa : LPR θ₀ a = ψ a := congrArg (fun f ↦ f a) hθ₀
    dsimp [LPR] at hψa
    rw [← hψa, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  -- Step 6: Unified realization lemma from `(m, ψ, θ₀, y)`:
  have hrealize : ∀ (m : ℕ) (ψ : Fin k → ℝ) (θ₀ : Fin k → ℝ) (y : Fin k → ZMod 5),
      LPR θ₀ = ψ →
      (∀ d : Fin s_cnt, (1 : ℝ) / 6 ≤
        distInt ((m : ℝ) * (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a))) →
      (∀ a : Fin k, (1 : ℝ) / 6 ≤ distInt ((m : ℝ) * ψ a + ((y a).val : ℝ) / 5)) →
      (∀ i : Fin m_rem, (1 : ℝ) / 6 ≤
        distInt ((m : ℝ) * (∑ r : Fin k, θ₀ r * (u' r (ιR i) : ℝ)) +
          ((∑ a : Fin k, R i a * y a).val : ℝ) / 5)) →
      ∃ x ∈ charSubtorus C, ∀ j : Fin n, 1 / 6 ≤ distInt (x j) := by
    intro m ψ θ₀ y hθ₀ hdiv_ok hB_ok hrem_ok
    let w5 : Fin k → ZMod 5 := fun r ↦
      ∑ a' : Fin k, y a' * bF.repr (Pi.single r 1) a'
    have hw5_P : ∀ a : Fin k, (∑ r : Fin k, (P a r : ZMod 5) * w5 r) = y a := by
      intro a
      have hbFa : bF a = ∑ r : Fin k, bF a r • Pi.single r (1 : ZMod 5) := by
        ext r; simp [Pi.single_apply]
      dsimp [w5]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hterm : ∀ a' : Fin k,
          (∑ r : Fin k, (P a r : ZMod 5) * (y a' * bF.repr (Pi.single r 1) a')) =
          y a' * (if a = a' then 1 else 0) := by
        intro a'
        let fa' : (Fin k → ZMod 5) →ₗ[ZMod 5] ZMod 5 :=
          (Finsupp.lapply a').comp bF.repr.toLinearMap
        have hval : fa' (bF a) = if a = a' then 1 else 0 := by
          change bF.repr (bF a) a' = _; rw [bF.repr_self]
          by_cases haa : a = a'
          · rw [haa]; simp
          · simp [haa]
        rw [← hval, hbFa, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, hP_bF_fn a r]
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
      push_cast; dsimp [x]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have horth : (∑ j : Fin n, (C s₀ j : ℝ) * (u' r j : ℝ)) = 0 := by
        have hZ : intMatVec C (u' r) s₀ = 0 := congrArg (fun f ↦ f s₀) (hu'_ker r)
        dsimp [intMatVec] at hZ; exact_mod_cast hZ
      calc ∑ j : Fin n, (C s₀ j : ℝ) * (θ r * (u' r j : ℝ))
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
            simp_rw [hAd, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hψa : LPR θ₀ a = ψ a := congrArg (fun f ↦ f a) hθ₀
            dsimp [LPR] at hψa
            rw [← hψa, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
          dsimp [x, θ]; push_cast
          calc ∑ r : Fin k, ((m : ℝ) * θ₀ r + (wZ r : ℝ) / 5) * (u' r (ιD d) : ℝ)
              = (m : ℝ) * (5 * ∑ r : Fin k, θ₀ r * (v' r d : ℝ)) +
                ∑ r : Fin k, (wZ r : ℝ) * (v' r d : ℝ) := by
                simp_rw [hvR, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ ↦ by ring
            _ = (m : ℝ) * (5 * ∑ a : Fin k, (A d a : ℝ) * ψ a) +
                ∑ r : Fin k, (wZ r : ℝ) * (v' r d : ℝ) := by rw [hAv]
        rw [hx_div, distInt_add_int]; exact hdiv_ok d
      · have hjsnz : j ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdiv⟩
        by_cases hjSB : j ∈ SB
        · rcases Finset.mem_image.mp hjSB with ⟨a, _, rfl⟩
          let S_int : ℤ := ∑ r : Fin k, P a r * wZ r
          have hdvd : (5 : ℤ) ∣ (S_int - ((y a).val : ℤ)) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
            dsimp [S_int, wZ]; push_cast
            simp only [ZMod.natCast_zmod_val]; rw [hw5_P a, sub_self]
          rcases hdvd with ⟨q_int, hq_int⟩
          have hx_B : x (ιB a) =
              ((m : ℝ) * ψ a + ((y a).val : ℝ) / 5) + (q_int : ℝ) := by
            have hψa : LPR θ₀ a = ψ a := congrArg (fun f ↦ f a) hθ₀
            have hSR : (S_int : ℝ) - ((y a).val : ℝ) = 5 * (q_int : ℝ) := by
              exact_mod_cast hq_int
            have hsum_split : x (ιB a) = (m : ℝ) * (LPR θ₀ a) + (S_int : ℝ) / 5 := by
              dsimp [x, θ, LPR, S_int, P]; push_cast
              rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hsum_split, hψa]; linarith
          rw [hx_B, distInt_add_int]; exact hB_ok a
        · have hjrem : j ∈ Srem := Finset.mem_sdiff.mpr ⟨hjsnz, hjSB⟩
          let i : Fin m_rem := eR.symm ⟨j, hjrem⟩
          have hi_eq : ιR i = j := by dsimp [ιR, i]; simp
          rw [← hi_eq]
          let S_int : ℤ := ∑ r : Fin k, u' r (ιR i) * wZ r
          let z_rem : ZMod 5 := ∑ a : Fin k, R i a * y a
          have hdvd : (5 : ℤ) ∣ (S_int - (z_rem.val : ℤ)) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
            have hcol_repr : col5 (ιR i) = ∑ a : Fin k, R i a • bF a := by simp [R]
            have hS_mod5 : (S_int : ZMod 5) = z_rem := by
              dsimp [S_int, wZ, z_rem]; push_cast
              simp only [ZMod.natCast_zmod_val]
              have hu_eq : ∀ r : Fin k,
                  (u' r (ιR i) : ZMod 5) = ∑ a : Fin k, R i a * (P a r : ZMod 5) := by
                intro r
                have hr := congrArg (fun f ↦ f r) hcol_repr
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
                change col5 (ιR i) r = _; rw [hr]
                refine Finset.sum_congr rfl fun a _ ↦ by rw [hP_bF_fn a r]
              simp_rw [hu_eq, Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← hw5_P a, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            push_cast; rw [hS_mod5, ZMod.natCast_zmod_val, sub_self]
          rcases hdvd with ⟨q_int, hq_int⟩
          have hx_rem : x (ιR i) =
              ((m : ℝ) * (∑ r : Fin k, θ₀ r * (u' r (ιR i) : ℝ)) +
                (z_rem.val : ℝ) / 5) + (q_int : ℝ) := by
            have hSR : (S_int : ℝ) - (z_rem.val : ℝ) = 5 * (q_int : ℝ) := by
              exact_mod_cast hq_int
            have hsum_split : x (ιR i) =
                (m : ℝ) * (∑ r : Fin k, θ₀ r * (u' r (ιR i) : ℝ)) + (S_int : ℝ) / 5 := by
              dsimp [x, θ, S_int]; push_cast
              rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hsum_split]; linarith
          rw [hx_rem, distInt_add_int]; exact hrem_ok i
  -- Step 7: Dispatch across the `𝔽_5`-coloop count `s_cnt ∈ {0, 1, 2, 3}`:
  have hreindex_R : ∀ (m₀ : ℕ) (eRm : Fin m₀ ≃ Fin m_rem),
      (∀ i : Fin m₀, ∃ a : Fin k, R (eRm i) a ≠ 0) ∧
      (∀ a : Fin k,
        2 ≤ ((Finset.univ : Finset (Fin m₀)).filter (fun i ↦ R (eRm i) a ≠ 0)).card) ∧
      (∀ a b : Fin k, a ≠ b →
        ¬ ∃ μ : ZMod 5, ∀ i : Fin m₀, R (eRm i) b = μ * R (eRm i) a) := by
    intro m₀ eRm
    refine ⟨fun i ↦ hR_row (eRm i), ?_, ?_⟩
    · intro a
      have hcard : ((Finset.univ : Finset (Fin m₀)).filter (fun i ↦ R (eRm i) a ≠ 0)).card =
          ((Finset.univ : Finset (Fin m_rem)).filter (fun i ↦ R i a ≠ 0)).card := by
        rw [← Finset.card_map eRm.toEmbedding]
        congr 1; ext i; simp
      rw [hcard]; exact hR_col_wt a
    · intro a b hab ⟨μ, hμ⟩
      refine hR_col_nonprop a b hab ⟨μ, fun i ↦ ?_⟩
      have h := hμ (eRm.symm i)
      rwa [eRm.apply_symm_apply] at h
  have hs_cases : s_cnt = 0 ∨ s_cnt = 3 ∨ s_cnt = 2 ∨ s_cnt = 1 := by omega
  rcases hs_cases with hs0 | hs3 | hs2 | hs1
  · -- Case `s_cnt = 0` (`m_rem = 5`): pure `5`-torsion lift via `f5_s0_codim5_all_k`:
    have hm5 : m_rem = 5 := by dsimp [m_rem, s_cnt] at *; omega
    let eR5 : Fin 5 ≃ Fin m_rem := finCongr hm5.symm
    let R5 : Fin 5 → Fin k → ZMod 5 := fun i a ↦ R (eR5 i) a
    rcases hreindex_R 5 eR5 with ⟨hR5_row, hR5_wt, hR5_nonprop⟩
    rcases f5_s0_codim5_all_k hk3 R5 hR5_row hR5_wt hR5_nonprop with ⟨y, hy_nz, hRy_nz⟩
    apply hrealize 1 0 0 y (map_zero LPR)
    · intro d; exact Fin.elim0 (finCongr hs0 d)
    · intro a
      simp only [Nat.cast_one, Pi.zero_apply, mul_zero, zero_add]
      exact sixth_le_distInt_zmod5_div5 (hy_nz a)
    · intro i
      have h0 : (∑ r : Fin k, (0 : Fin k → ℝ) r * (u' r (ιR i) : ℝ)) = 0 := by simp
      rw [h0, Nat.cast_one, mul_zero, zero_add]
      have hRi : (∑ a : Fin k, R i a * y a) ≠ 0 := by
        have h := hRy_nz (eR5.symm i)
        dsimp [R5] at h
        rwa [eR5.apply_symm_apply] at h
      exact sixth_le_distInt_zmod5_div5 hRi
  · -- Case `s_cnt = 3` (`m_rem = 2`): `LRC(3)` continuous step + `exists_f5_shift_s3_codim5`:
    have hm2 : m_rem = 2 := by dsimp [m_rem, s_cnt] at *; omega
    let eS3 : Fin 3 ≃ Fin s_cnt := finCongr hs3.symm
    let eR2 : Fin 2 ≃ Fin m_rem := finCongr hm2.symm
    let A3 : Fin 3 → Fin k → ℚ := fun d a ↦ A (eS3 d) a
    let R2 : Fin 2 → Fin k → ZMod 5 := fun i a ↦ R (eR2 i) a
    rcases hreindex_R 2 eR2 with ⟨_, hR2_wt, hR2_nonprop⟩
    have hall_nz : ∀ (i : Fin 2) (a : Fin k), R2 i a ≠ 0 := by
      intro i a
      have hall_eq : (Finset.univ : Finset (Fin 2)).filter (fun j ↦ R2 j a ≠ 0) =
          Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hR2_wt a)
      have hmem : i ∈ (Finset.univ : Finset (Fin 2)).filter (fun j ↦ R2 j a ≠ 0) := by
        rw [hall_eq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hmem).2
    rcases exists_psi_for_s3_sixth hk3 A3 (fun d ↦ hA_nz (eS3 d)) with
      ⟨σ₀, σ₁, σ₂, ψ, h01, h02, h12, hψ_zero, hA3_ok⟩
    rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
    let β2 : Fin 2 → ℝ := fun i ↦ ∑ r : Fin k, θ₀ r * (u' r (ιR (eR2 i)) : ℝ)
    rcases exists_f5_shift_s3_codim5 σ₀ σ₁ σ₂ h01 h02 h12 ψ hψ_zero β2 R2 hall_nz hR2_nonprop with
      ⟨y, hB_ok, hR2_ok⟩
    apply hrealize 1 ψ θ₀ y hθ₀
    · intro d
      rw [Nat.cast_one, one_mul]
      have h := hA3_ok (eS3.symm d)
      dsimp [A3] at h; rwa [eS3.apply_symm_apply] at h
    · intro a; rw [Nat.cast_one, one_mul]; exact hB_ok a
    · intro i
      rw [Nat.cast_one, one_mul]
      have h := hR2_ok (eR2.symm i)
      dsimp [β2, R2] at h; rwa [eR2.apply_symm_apply] at h
  · -- Case `s_cnt = 2` (`m_rem = 3`): overlap vs. disjoint-support split on `A2`:
    have hm3 : m_rem = 3 := by dsimp [m_rem, s_cnt] at *; omega
    let eS2 : Fin 2 ≃ Fin s_cnt := finCongr hs2.symm
    let eR3 : Fin 3 ≃ Fin m_rem := finCongr hm3.symm
    let A2 : Fin 2 → Fin k → ℚ := fun d a ↦ A (eS2 d) a
    let R3 : Fin 3 → Fin k → ZMod 5 := fun i a ↦ R (eR3 i) a
    rcases hreindex_R 3 eR3 with ⟨hR3_row, hR3_wt, hR3_nonprop⟩
    by_cases hboth : ∃ σ₀ : Fin k, A2 0 σ₀ ≠ 0 ∧ A2 1 σ₀ ≠ 0
    · -- Subcase 2a: some column `σ₀` is nonzero in both `A2 0` and `A2 1`:
      rcases hboth with ⟨σ₀, hA0, hA1⟩
      rcases clear_rat_matrix_denoms (fun (d : Fin 2) (_ : Fin 1) ↦ A2 d σ₀) with
        ⟨D, M, hD_pos, hM⟩
      have hD_nz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
      let V : Fin 2 → ℤ := fun d ↦ M d 0
      have hV_nz : ∀ d : Fin 2, V d ≠ 0 := by
        intro d h0
        have hMd := hM d 0; dsimp [V] at h0; rw [h0] at hMd
        rcases fin2_eq_cases d with rfl | rfl
        · exact hA0 ((mul_eq_zero.mp hMd.symm).resolve_left hD_nz)
        · exact hA1 ((mul_eq_zero.mp hMd.symm).resolve_left hD_nz)
      rcases lonely_runner_le_five_distinct_abs V hV_nz
        (le_trans (card_natAbs_image_le V) (by omega)) with ⟨t₀, ht₀⟩
      let ψ : Fin k → ℝ := fun a ↦ if a = σ₀ then (D : ℝ) * t₀ / 5 else 0
      have hψ_zero : ∀ a : Fin k, a ≠ σ₀ → ψ a = 0 := fun a ha ↦ by simp [ψ, ha]
      rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
      let β3 : Fin 3 → ℝ := fun i ↦ ∑ r : Fin k, θ₀ r * (u' r (ιR (eR3 i)) : ℝ)
      rcases exists_f5_shift_s2_rank1 hk3 σ₀ ψ hψ_zero β3 R3 hR3_row hR3_wt hR3_nonprop with
        ⟨y, hB_ok, hR3_ok⟩
      apply hrealize 1 ψ θ₀ y hθ₀
      · intro d
        rw [Nat.cast_one, one_mul]
        let d2 : Fin 2 := eS2.symm d
        have hd_eq : eS2 d2 = d := eS2.apply_symm_apply d
        rw [← hd_eq]
        have hsum : 5 * (∑ a : Fin k, (A2 d2 a : ℝ) * ψ a) = t₀ * (V d2 : ℝ) := by
          rw [Finset.sum_eq_single σ₀]
          · have hMR : ((V d2 : ℤ) : ℝ) = (D : ℝ) * (A2 d2 σ₀ : ℝ) := by
              have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM d2 0)
              push_cast at this; exact this
            dsimp [ψ]; simp only [↓reduceIte]; rw [hMR]; ring
          · intro a _ hne; simp [ψ, hne]
          · intro hnot; exact (hnot (Finset.mem_univ σ₀)).elim
        change (1 : ℝ) / 6 ≤ distInt (5 * ∑ a : Fin k, (A2 d2 a : ℝ) * ψ a)
        rw [hsum]; exact ht₀ d2
      · intro a; rw [Nat.cast_one, one_mul]; exact hB_ok a
      · intro i
        rw [Nat.cast_one, one_mul]
        have h := hR3_ok (eR3.symm i)
        dsimp [β3, R3] at h; rwa [eR3.apply_symm_apply] at h
    · -- Subcase 2b: `A2 0` and `A2 1` have disjoint supports (`exists_f5_shift_scale_s2_rank2`):
      rcases hA_nz (eS2 0) with ⟨σ₀, hA0⟩
      rcases hA_nz (eS2 1) with ⟨σ₁, hA1⟩
      have hA1_0 : A2 1 σ₀ = 0 := Classical.not_not.mp fun h ↦ hboth ⟨σ₀, hA0, h⟩
      have hA0_1 : A2 0 σ₁ = 0 := Classical.not_not.mp fun h ↦ hboth ⟨σ₁, h, hA1⟩
      have h01 : σ₀ ≠ σ₁ := fun heq ↦ hA1 (by rw [← heq]; exact hA1_0)
      let ψ : Fin k → ℝ := fun a ↦
        if a = σ₀ then 1 / (30 * (A2 0 σ₀ : ℝ))
        else if a = σ₁ then 1 / (30 * (A2 1 σ₁ : ℝ))
        else 0
      have hψ_zero : ∀ a : Fin k, a ≠ σ₀ → a ≠ σ₁ → ψ a = 0 := fun a ha0 ha1 ↦ by
        simp [ψ, ha0, ha1]
      rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
      let β3 : Fin 3 → ℝ := fun i ↦ ∑ r : Fin k, θ₀ r * (u' r (ιR (eR3 i)) : ℝ)
      rcases exists_f5_shift_scale_s2_rank2 hk3 σ₀ σ₁ h01 ψ hψ_zero β3 R3
          hR3_row hR3_wt hR3_nonprop with
        ⟨c, y, hc1, hc5, hB_ok, hR3_ok⟩
      apply hrealize c ψ θ₀ y hθ₀
      · intro d
        let d2 : Fin 2 := eS2.symm d
        have hd_eq : eS2 d2 = d := eS2.apply_symm_apply d
        rw [← hd_eq]
        have hsum : 5 * (∑ a : Fin k, (A2 d2 a : ℝ) * ψ a) = 1 / 6 := by
          have hm0 : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
          have hm1 : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
            Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
          rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1]
          have hrest : (∑ a ∈ (Finset.univ.erase σ₀).erase σ₁, (A2 d2 a : ℝ) * ψ a) = 0 := by
            refine Finset.sum_eq_zero fun a ha ↦ ?_
            have ha1 : a ≠ σ₁ := (Finset.mem_erase.mp ha).1
            have ha0 : a ≠ σ₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            rw [hψ_zero a ha0 ha1, mul_zero]
          rw [hrest, add_zero]
          have hψ0 : ψ σ₀ = 1 / (30 * (A2 0 σ₀ : ℝ)) := by simp [ψ]
          have hψ1 : ψ σ₁ = 1 / (30 * (A2 1 σ₁ : ℝ)) := by simp [ψ, h01.symm]
          rw [hψ0, hψ1]
          rcases fin2_eq_cases d2 with hd2 | hd2 <;> rw [hd2]
          · have hR0 : (A2 0 σ₀ : ℝ) ≠ 0 := by exact_mod_cast hA0
            rw [(by exact_mod_cast hA0_1 : (A2 0 σ₁ : ℝ) = 0), zero_mul, add_zero]
            field_simp; ring
          · have hR1 : (A2 1 σ₁ : ℝ) ≠ 0 := by exact_mod_cast hA1
            rw [(by exact_mod_cast hA1_0 : (A2 1 σ₀ : ℝ) = 0), zero_mul, zero_add]
            field_simp; ring
        change (1 : ℝ) / 6 ≤ distInt ((c : ℝ) * (5 * ∑ a : Fin k, (A2 d2 a : ℝ) * ψ a))
        rw [hsum]; exact sixth_le_distInt_mul_sixth hc1 hc5
      · exact hB_ok
      · intro i
        have h := hR3_ok (eR3.symm i)
        dsimp [β3, R3] at h; rwa [eR3.apply_symm_apply] at h
  · -- Case `s_cnt = 1` (`m_rem = 4`): three-way `s1_column_triple_dichotomy`:
    have hm4 : m_rem = 4 := by dsimp [m_rem, s_cnt] at *; omega
    let eS1 : Fin 1 ≃ Fin s_cnt := finCongr hs1.symm
    let eR4 : Fin 4 ≃ Fin m_rem := finCongr hm4.symm
    let A0 : Fin k → ℚ := fun a ↦ A (eS1 0) a
    let R4 : Fin 4 → Fin k → ZMod 5 := fun i a ↦ R (eR4 i) a
    let K4 : Fin 4 → Fin k → ℚ := fun i a ↦ K (eR4 i) a
    rcases hreindex_R 4 eR4 with ⟨hR4_row, hR4_wt, hR4_nonprop⟩
    have hK4_nz : ∀ (i : Fin 4) (a : Fin k), R4 i a ≠ 0 → K4 i a ≠ 0 :=
      fun i a h ↦ hK_nz_of_R_nz (eR4 i) a h
    have hβ4_eq : ∀ (θ₀ ψ : Fin k → ℝ), LPR θ₀ = ψ → ∀ i : Fin 4,
        (∑ r : Fin k, θ₀ r * (u' r (ιR (eR4 i)) : ℝ)) = ∑ a : Fin k, (K4 i a : ℝ) * ψ a :=
      fun θ₀ ψ h i ↦ hK_eval θ₀ ψ h (eR4 i)
    rcases hA_nz (eS1 0) with ⟨σ₀, hA0_σ₀⟩
    have hA0_R : (A0 σ₀ : ℝ) ≠ 0 := by exact_mod_cast hA0_σ₀
    have hd_eq0 : ∀ d : Fin s_cnt, d = eS1 0 := fun d ↦ by
      rw [← eS1.apply_symm_apply d]; congr 1; exact Subsingleton.elim _ _
    rcases s1_column_triple_dichotomy hk3 σ₀ R4 hR4_row hR4_wt hR4_nonprop with
      ⟨σ₁, σ₂, hgood⟩ |
      ⟨σ₁, σ₂, ρ, h01, h02, h12, hr0_0, hr1_0, z01, z02, z11, z12, nz21, nz22, nz31, nz32⟩ |
      ⟨σ₁, σ₂, ρ, μ₁, μ₂, h01, h02, h12, hμ₁, hμ₂, hprop3, nz01, nz02, hdet3⟩
    · -- Branch (I): `IsS1MaskGoodTriple R4 σ₀ σ₁ σ₂` (`exists_f5_shift_scale_s1_mask`):
      let ψ : Fin k → ℝ := fun a ↦ if a = σ₀ then 1 / (30 * (A0 σ₀ : ℝ)) else 0
      have hψ_zero : ∀ a : Fin k, a ≠ σ₀ → ψ a = 0 := fun a ha ↦ by simp [ψ, ha]
      rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
      let β4 : Fin 4 → ℝ := fun i ↦ ∑ r : Fin k, θ₀ r * (u' r (ιR (eR4 i)) : ℝ)
      rcases exists_f5_shift_scale_s1_mask ψ hψ_zero β4 R4 hR4_wt hR4_nonprop hgood with
        ⟨c, y, hc1, hc5, hB_ok, hR4_ok⟩
      apply hrealize c ψ θ₀ y hθ₀
      · intro d
        rw [hd_eq0 d]
        have hsum : 5 * (∑ a : Fin k, (A0 a : ℝ) * ψ a) = 1 / 6 := by
          rw [Finset.sum_eq_single σ₀]
          · dsimp [ψ]; simp only [↓reduceIte]; field_simp; ring
          · intro a _ hne; simp [ψ, hne]
          · intro hnot; exact (hnot (Finset.mem_univ σ₀)).elim
        change (1 : ℝ) / 6 ≤ distInt ((c : ℝ) * (5 * ∑ a : Fin k, (A0 a : ℝ) * ψ a))
        rw [hsum]; exact sixth_le_distInt_mul_sixth hc1 hc5
      · exact hB_ok
      · intro i
        have h := hR4_ok (eR4.symm i)
        dsimp [β4, R4] at h; rwa [eR4.apply_symm_apply] at h
    · -- Branch (II): two rows `ρ 0, ρ 1` vanish on `{σ₁, σ₂}` (`LRC(5)` + `exists_f5_2x2_box_good`):
      let tailSet : Finset (Fin k) :=
        (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).erase σ₂
      have hm0 : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
      have hm1 : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
      have hm2 : σ₂ ∈ ((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁ :=
        Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ σ₂⟩⟩
      have hsplit3R : ∀ f : Fin k → ℝ,
          (∑ a : Fin k, f a) = f σ₀ + (f σ₁ + (f σ₂ + ∑ a ∈ tailSet, f a)) := fun f ↦ by
        rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1,
          ← Finset.add_sum_erase _ _ hm2]
      have hsplit3Z5 : ∀ f : Fin k → ZMod 5,
          (∑ a : Fin k, f a) = f σ₀ + (f σ₁ + (f σ₂ + ∑ a ∈ tailSet, f a)) := fun f ↦ by
        rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1,
          ← Finset.add_sum_erase _ _ hm2]
      have hnot_tail_0 : σ₀ ∉ tailSet := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl
      have hnot_tail_1 : σ₁ ∉ tailSet := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hnot_tail_2 : σ₂ ∉ tailSet := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      have hK_r0 : K4 (ρ 0) σ₀ ≠ 0 := hK4_nz (ρ 0) σ₀ hr0_0
      have hK_r1 : K4 (ρ 1) σ₀ ≠ 0 := hK4_nz (ρ 1) σ₀ hr1_0
      let F : Fin 5 → Fin 2 → ℚ :=
        ![![5 * A0 σ₀, 5 * ∑ t ∈ tailSet, A0 t],
          ![1, 0],
          ![0, 1],
          ![K4 (ρ 0) σ₀, ∑ t ∈ tailSet, K4 (ρ 0) t],
          ![K4 (ρ 1) σ₀, ∑ t ∈ tailSet, K4 (ρ 1) t]]
      rcases clear_rat_matrix_denoms F with ⟨D, M, hD_pos, hM⟩
      have hD_nz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
      have hMT_col : ∀ p : Fin 5, ∃ b : Fin 2, M p b ≠ 0 := by
        intro p
        have hcell : ∀ b : Fin 2, F p b ≠ 0 → M p b ≠ 0 := by
          intro b hb h0
          have := hM p b; rw [h0] at this
          exact hb ((mul_eq_zero.mp this.symm).resolve_left hD_nz)
        rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, hcell 0 (mul_ne_zero (by norm_num) hA0_σ₀)⟩
        · exact ⟨0, hcell 0 (by norm_num [F])⟩
        · exact ⟨1, hcell 1 (by norm_num [F])⟩
        · exact ⟨0, hcell 0 hK_r0⟩
        · exact ⟨0, hcell 0 hK_r1⟩
      rcases exists_linear_comb_all_nonzero (fun b p ↦ M p b) hMT_col with ⟨c, hc_nz⟩
      let V : Fin 5 → ℤ := fun p ↦ ∑ b : Fin 2, c b * M p b
      rcases lonely_runner_le_five_distinct_abs V hc_nz (card_natAbs_image_le V) with ⟨t₀, ht₀⟩
      let ψ : Fin k → ℝ := fun a ↦
        if a = σ₀ then (D : ℝ) * t₀ * (c 0 : ℝ)
        else if a ∈ tailSet then (D : ℝ) * t₀ * (c 1 : ℝ)
        else 0
      have hψ_eval_lin : ∀ g : Fin k → ℚ,
          (∑ a : Fin k, (g a : ℝ) * ψ a) =
            (D : ℝ) * t₀ * ((g σ₀ : ℝ) * (c 0 : ℝ) +
              ((∑ t ∈ tailSet, g t : ℚ) : ℝ) * (c 1 : ℝ)) := by
        intro g
        rw [hsplit3R]
        have hψ0 : ψ σ₀ = (D : ℝ) * t₀ * (c 0 : ℝ) := by simp [ψ]
        have hψ1 : ψ σ₁ = 0 := by simp [ψ, h01.symm, hnot_tail_1]
        have hψ2 : ψ σ₂ = 0 := by simp [ψ, h02.symm, hnot_tail_2]
        have htail_sum : (∑ t ∈ tailSet, (g t : ℝ) * ψ t) =
            ((∑ t ∈ tailSet, g t : ℚ) : ℝ) * ((D : ℝ) * t₀ * (c 1 : ℝ)) := by
          push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht0 : t ≠ σ₀ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
          simp [ψ, ht0, ht]
        rw [hψ0, hψ1, hψ2, htail_sum]; ring
      have hMR : ∀ (p : Fin 5) (b : Fin 2), ((M p b : ℤ) : ℝ) = (D : ℝ) * (F p b : ℝ) := by
        intro p b
        have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM p b)
        push_cast at this; exact this
      rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
      let β4 : Fin 4 → ℝ := fun i ↦ ∑ r : Fin k, θ₀ r * (u' r (ιR (eR4 i)) : ℝ)
      rcases exists_f5_2x2_box_good (R4 (ρ 2) σ₁) (R4 (ρ 2) σ₂) (R4 (ρ 3) σ₁) (R4 (ρ 3) σ₂)
        (qMod5 (β4 (ρ 2))) (qMod5 (β4 (ρ 3)))
        (fun h ↦ nz21 h.1) (fun h ↦ nz31 h.1) (fun h ↦ nz21 h.1) (fun h ↦ nz22 h.1) with
        ⟨y₁, y₂, hy₁, hy₂, hgood2, hgood3⟩
      let y : Fin k → ZMod 5 := fun a ↦
        if a = σ₁ then y₁ else if a = σ₂ then y₂ else 0
      have hy_dot : ∀ i : Fin 4,
          (∑ a : Fin k, R4 i a * y a) = R4 i σ₁ * y₁ + R4 i σ₂ * y₂ := by
        intro i
        rw [hsplit3Z5]
        have hy0 : y σ₀ = 0 := by simp [y, h01, h02]
        have hy1 : y σ₁ = y₁ := by simp [y]
        have hy2 : y σ₂ = y₂ := by simp [y, h12.symm]
        have hyt : (∑ t ∈ tailSet, R4 i t * y t) = 0 := by
          refine Finset.sum_eq_zero fun t ht ↦ ?_
          have ht2 : t ≠ σ₂ := (Finset.mem_erase.mp ht).1
          have ht1 : t ≠ σ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          simp [y, ht1, ht2]
        rw [hy0, hy1, hy2, hyt]; ring
      apply hrealize 1 ψ θ₀ y hθ₀
      · intro d
        rw [Nat.cast_one, one_mul, hd_eq0 d]
        change (1 : ℝ) / 6 ≤ distInt (5 * ∑ a : Fin k, (A0 a : ℝ) * ψ a)
        have hV0 : 5 * (∑ a : Fin k, (A0 a : ℝ) * ψ a) = t₀ * (V 0 : ℝ) := by
          rw [hψ_eval_lin A0]
          dsimp [V]; rw [Fin.sum_univ_two]; push_cast
          rw [hMR 0 0, hMR 0 1]; dsimp [F]; push_cast; ring
        rw [hV0]; exact ht₀ 0
      · intro a
        rw [Nat.cast_one, one_mul]
        by_cases ha0 : a = σ₀
        · rw [ha0]
          have hy0 : ((y σ₀).val : ℝ) / 5 = 0 := by
            have : y σ₀ = 0 := by simp [y, h01, h02]
            rw [this]; simp
          have hV1 : ψ σ₀ = t₀ * (V 1 : ℝ) := by
            have : ψ σ₀ = (D : ℝ) * t₀ * (c 0 : ℝ) := by simp [ψ]
            rw [this]; dsimp [V]; rw [Fin.sum_univ_two]; push_cast
            rw [hMR 1 0, hMR 1 1]; dsimp [F]; push_cast; ring
          rw [hy0, add_zero, hV1]; exact ht₀ 1
        · by_cases ha1 : a = σ₁
          · rw [ha1]
            have hψ1 : ψ σ₁ = 0 := by simp [ψ, h01.symm, hnot_tail_1]
            have hy1 : y σ₁ = y₁ := by simp [y]
            rw [hψ1, zero_add, hy1]; exact sixth_le_distInt_zmod5_div5 hy₁
          · by_cases ha2 : a = σ₂
            · rw [ha2]
              have hψ2 : ψ σ₂ = 0 := by simp [ψ, h02.symm, hnot_tail_2]
              have hy2 : y σ₂ = y₂ := by simp [y, h12.symm]
              rw [hψ2, zero_add, hy2]; exact sixth_le_distInt_zmod5_div5 hy₂
            · have hat : a ∈ tailSet :=
                Finset.mem_erase.mpr ⟨ha2,
                  Finset.mem_erase.mpr ⟨ha1, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩⟩⟩
              have hya : ((y a).val : ℝ) / 5 = 0 := by
                have : y a = 0 := by simp [y, ha1, ha2]
                rw [this]; simp
              have hV2 : ψ a = t₀ * (V 2 : ℝ) := by
                have : ψ a = (D : ℝ) * t₀ * (c 1 : ℝ) := by simp [ψ, ha0, hat]
                rw [this]; dsimp [V]; rw [Fin.sum_univ_two]; push_cast
                rw [hMR 2 0, hMR 2 1]; dsimp [F]; push_cast; ring
              rw [hya, add_zero, hV2]; exact ht₀ 2
      · intro i
        rw [Nat.cast_one, one_mul]
        let i4 : Fin 4 := eR4.symm i
        have hi_eq : eR4 i4 = i := eR4.apply_symm_apply i
        rw [← hi_eq]
        change (1 : ℝ) / 6 ≤ distInt (β4 i4 + ((∑ a : Fin k, R4 i4 a * y a).val : ℝ) / 5)
        rw [← ρ.apply_symm_apply i4]
        rcases fin4_eq_cases (ρ.symm i4) with hq | hq | hq | hq <;> rw [hq]
        · rw [hy_dot (ρ 0), z01, z02]
          have h0 : ((0 * y₁ + 0 * y₂ : ZMod 5).val : ℝ) / 5 = 0 := by simp
          have hV3 : β4 (ρ 0) = t₀ * (V 3 : ℝ) := by
            dsimp [β4]; rw [hβ4_eq θ₀ ψ hθ₀ (ρ 0), hψ_eval_lin (K4 (ρ 0))]
            dsimp [V]; rw [Fin.sum_univ_two]; push_cast
            rw [hMR 3 0, hMR 3 1]; dsimp [F]; push_cast; ring
          rw [h0, add_zero, hV3]; exact ht₀ 3
        · rw [hy_dot (ρ 1), z11, z12]
          have h0 : ((0 * y₁ + 0 * y₂ : ZMod 5).val : ℝ) / 5 = 0 := by simp
          have hV4 : β4 (ρ 1) = t₀ * (V 4 : ℝ) := by
            dsimp [β4]; rw [hβ4_eq θ₀ ψ hθ₀ (ρ 1), hψ_eval_lin (K4 (ρ 1))]
            dsimp [V]; rw [Fin.sum_univ_two]; push_cast
            rw [hMR 4 0, hMR 4 1]; dsimp [F]; push_cast; ring
          rw [h0, add_zero, hV4]; exact ht₀ 4
        · rw [hy_dot (ρ 2)]
          exact sixth_le_distInt_of_isGood123 (β4 (ρ 2)) _ hgood2
        · rw [hy_dot (ρ 3)]
          exact sixth_le_distInt_of_isGood123 (β4 (ρ 3)) _ hgood3
    · -- Branch (III): three `𝔽_5`-rows `ρ 0, ρ 1, ρ 2` are globally proportional:
      let tailSet : Finset (Fin k) :=
        (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).erase σ₂
      have hm0 : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
      have hm1 : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
      have hm2 : σ₂ ∈ ((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁ :=
        Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ σ₂⟩⟩
      have hsplit3Z5 : ∀ f : Fin k → ZMod 5,
          (∑ a : Fin k, f a) = f σ₀ + (f σ₁ + (f σ₂ + ∑ a ∈ tailSet, f a)) := fun f ↦ by
        rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1,
          ← Finset.add_sum_erase _ _ hm2]
      let μ_vec : Fin 3 → ZMod 5 := ![1, μ₁, μ₂]
      have hμ_nz : ∀ m : Fin 3, μ_vec m ≠ 0 := by
        intro m
        rcases fin3_eq_cases m with rfl | rfl | rfl
        · exact one_ne_zero_z5
        · exact hμ₁
        · exact hμ₂
      have hrow_prop : ∀ (m : Fin 3) (y : Fin k → ZMod 5),
          (∑ a : Fin k, R4 (ρ m.castSucc) a * y a) =
            μ_vec m * (∑ a : Fin k, R4 (ρ 0) a * y a) := by
        intro m y
        rcases fin3_eq_cases m with rfl | rfl | rfl
        · change (∑ a : Fin k, R4 (ρ 0) a * y a) = 1 * (∑ a : Fin k, R4 (ρ 0) a * y a)
          rw [one_mul]
        · change (∑ a : Fin k, R4 (ρ 1) a * y a) = μ₁ * (∑ a : Fin k, R4 (ρ 0) a * y a)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [(hprop3 a).1]; ring
        · change (∑ a : Fin k, R4 (ρ 2) a * y a) = μ₂ * (∑ a : Fin k, R4 (ρ 0) a * y a)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [(hprop3 a).2]; ring
      let b_rat : Fin 3 → ℚ := fun m ↦ K4 (ρ m.castSucc) σ₀
      by_cases hb_all : ∀ m : Fin 3, b_rat m ≠ 0
      · -- Subbranch (IIIa): all three rational entries `K4 (ρ m) σ₀` (`m = 0, 1, 2`) are nonzero:
        let F1 : Fin 5 → Fin 1 → ℚ := fun p _ ↦
          ![5 * A0 σ₀, 1, b_rat 0, b_rat 1, b_rat 2] p
        rcases clear_rat_matrix_denoms F1 with ⟨D, M, hD_pos, hM⟩
        have hD_nz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
        let V : Fin 5 → ℤ := fun p ↦ M p 0
        have hV_nz : ∀ p : Fin 5, V p ≠ 0 := by
          intro p h0
          have hp := hM p 0; dsimp [V] at h0; rw [h0] at hp
          have hFp0 : F1 p 0 = 0 := (mul_eq_zero.mp hp.symm).resolve_left hD_nz
          rcases fin5_eq_cases p with rfl | rfl | rfl | rfl | rfl
          · exact mul_ne_zero (by norm_num) hA0_σ₀ hFp0
          · norm_num [F1] at hFp0
          · exact hb_all 0 hFp0
          · exact hb_all 1 hFp0
          · exact hb_all 2 hFp0
        have hMR : ∀ p : Fin 5, ((V p : ℤ) : ℝ) = (D : ℝ) * (F1 p 0 : ℝ) := by
          intro p
          have := congrArg (fun q : ℚ ↦ (q : ℝ)) (hM p 0)
          push_cast at this; exact this
        rcases lonely_runner_le_five_distinct_abs V hV_nz (card_natAbs_image_le V) with ⟨t₀, ht₀⟩
        let ψ : Fin k → ℝ := fun a ↦ if a = σ₀ then (D : ℝ) * t₀ else 0
        rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
        let β4 : Fin 4 → ℝ := fun i ↦ ∑ r : Fin k, θ₀ r * (u' r (ιR (eR4 i)) : ℝ)
        rcases exists_f5_line_hit_good
          (R4 (ρ 0) σ₁) (R4 (ρ 0) σ₂) (R4 (ρ 3) σ₁) (R4 (ρ 3) σ₂)
          (-(∑ t ∈ tailSet, R4 (ρ 0) t))
          ((∑ t ∈ tailSet, R4 (ρ 3) t) + qMod5 (β4 (ρ 3)))
          nz01 nz02 hdet3 with
          ⟨y₁, y₂, hy₁, hy₂, hhit0, hgood3⟩
        let y : Fin k → ZMod 5 := fun a ↦
          if a = σ₀ then 0 else if a = σ₁ then y₁ else if a = σ₂ then y₂ else 1
        have hy_tail : ∀ i : Fin 4,
            (∑ t ∈ tailSet, R4 i t * y t) = ∑ t ∈ tailSet, R4 i t := by
          intro i
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht2 : t ≠ σ₂ := (Finset.mem_erase.mp ht).1
          have ht1 : t ≠ σ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have ht0 : t ≠ σ₀ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
          simp [y, ht0, ht1, ht2]
        have hy_r0 : (∑ a : Fin k, R4 (ρ 0) a * y a) = 0 := by
          rw [hsplit3Z5, hy_tail (ρ 0)]
          have hy0 : y σ₀ = 0 := by simp [y]
          have hy1 : y σ₁ = y₁ := by simp [y, h01.symm]
          have hy2 : y σ₂ = y₂ := by simp [y, h02.symm, h12.symm]
          rw [hy0, hy1, hy2]
          calc R4 (ρ 0) σ₀ * 0 + (R4 (ρ 0) σ₁ * y₁ + (R4 (ρ 0) σ₂ * y₂ + ∑ t ∈ tailSet, R4 (ρ 0) t))
              = (R4 (ρ 0) σ₁ * y₁ + R4 (ρ 0) σ₂ * y₂) + ∑ t ∈ tailSet, R4 (ρ 0) t := by ring
            _ = -(∑ t ∈ tailSet, R4 (ρ 0) t) + ∑ t ∈ tailSet, R4 (ρ 0) t := by rw [hhit0]
            _ = 0 := neg_add_cancel _
        have hm_ok : ∀ (m : Fin 3) (p : Fin 5),
            F1 p 0 = b_rat m →
            (1 : ℝ) / 6 ≤
              distInt (β4 (ρ m.castSucc) +
                ((∑ a : Fin k, R4 (ρ m.castSucc) a * y a).val : ℝ) / 5) := by
          intro m p hFp
          rw [hrow_prop m y, hy_r0, mul_zero]
          have h0 : ((0 : ZMod 5).val : ℝ) / 5 = 0 := by simp
          have hβm : β4 (ρ m.castSucc) = t₀ * (V p : ℝ) := by
            dsimp [β4]; rw [hβ4_eq θ₀ ψ hθ₀ (ρ m.castSucc), Finset.sum_eq_single σ₀]
            · change (b_rat m : ℝ) * ψ σ₀ = _
              have hψ0 : ψ σ₀ = (D : ℝ) * t₀ := by simp [ψ]
              rw [hψ0, hMR p, hFp]; ring
            · intro a _ hne; simp [ψ, hne]
            · intro hnot; exact (hnot (Finset.mem_univ σ₀)).elim
          rw [h0, add_zero, hβm]; exact ht₀ p
        apply hrealize 1 ψ θ₀ y hθ₀
        · intro d
          rw [Nat.cast_one, one_mul, hd_eq0 d]
          change (1 : ℝ) / 6 ≤ distInt (5 * ∑ a : Fin k, (A0 a : ℝ) * ψ a)
          have hV0 : 5 * (∑ a : Fin k, (A0 a : ℝ) * ψ a) = t₀ * (V 0 : ℝ) := by
            rw [Finset.sum_eq_single σ₀]
            · have hψ0 : ψ σ₀ = (D : ℝ) * t₀ := by simp [ψ]
              rw [hψ0, hMR 0]; dsimp [F1]; push_cast; ring
            · intro a _ hne; simp [ψ, hne]
            · intro hnot; exact (hnot (Finset.mem_univ σ₀)).elim
          rw [hV0]; exact ht₀ 0
        · intro a
          rw [Nat.cast_one, one_mul]
          by_cases ha0 : a = σ₀
          · rw [ha0]
            have hy0 : ((y σ₀).val : ℝ) / 5 = 0 := by
              have : y σ₀ = 0 := by simp [y]
              rw [this]; simp
            have hV1 : ψ σ₀ = t₀ * (V 1 : ℝ) := by
              have hψ0 : ψ σ₀ = (D : ℝ) * t₀ := by simp [ψ]
              rw [hψ0, hMR 1]; dsimp [F1]; push_cast; ring
            rw [hy0, add_zero, hV1]; exact ht₀ 1
          · have hψa : ψ a = 0 := by simp [ψ, ha0]
            rw [hψa, zero_add]
            by_cases ha1 : a = σ₁
            · rw [ha1]; have : y σ₁ = y₁ := by simp [y, h01.symm]
              rw [this]; exact sixth_le_distInt_zmod5_div5 hy₁
            · by_cases ha2 : a = σ₂
              · rw [ha2]; have : y σ₂ = y₂ := by simp [y, h02.symm, h12.symm]
                rw [this]; exact sixth_le_distInt_zmod5_div5 hy₂
              · have : y a = 1 := by simp [y, ha0, ha1, ha2]
                rw [this]; exact sixth_le_distInt_zmod5_div5 one_ne_zero_z5
        · intro i
          rw [Nat.cast_one, one_mul]
          let i4 : Fin 4 := eR4.symm i
          have hi_eq : eR4 i4 = i := eR4.apply_symm_apply i
          rw [← hi_eq]
          change (1 : ℝ) / 6 ≤ distInt (β4 i4 + ((∑ a : Fin k, R4 i4 a * y a).val : ℝ) / 5)
          rw [← ρ.apply_symm_apply i4]
          rcases fin4_eq_cases (ρ.symm i4) with hq | hq | hq | hq <;> rw [hq]
          · exact hm_ok 0 2 rfl
          · exact hm_ok 1 3 rfl
          · exact hm_ok 2 4 rfl
          · apply sixth_le_distInt_of_isGood123
            have hy_r3 : (∑ a : Fin k, R4 (ρ 3) a * y a) + qMod5 (β4 (ρ 3)) =
                R4 (ρ 3) σ₁ * y₁ + R4 (ρ 3) σ₂ * y₂ +
                  ((∑ t ∈ tailSet, R4 (ρ 3) t) + qMod5 (β4 (ρ 3))) := by
              rw [hsplit3Z5, hy_tail (ρ 3)]
              have hy0 : y σ₀ = 0 := by simp [y]
              have hy1 : y σ₁ = y₁ := by simp [y, h01.symm]
              have hy2 : y σ₂ = y₂ := by simp [y, h02.symm, h12.symm]
              rw [hy0, hy1, hy2]; ring
            rw [hy_r3]; exact hgood3
      · -- Subbranch (IIIb): some `m₀ : Fin 3` has `K4 (ρ m₀) σ₀ = 0`:
        have hex_m₀ : ∃ m₀ : Fin 3, b_rat m₀ = 0 := by
          by_contra hno
          exact hb_all fun m hm0 ↦ hno ⟨m, hm0⟩
        rcases hex_m₀ with ⟨m₀, hm₀_0⟩
        have hex_cov : ∃ m₁ m₂ : Fin 3, ∀ m : Fin 3, m = m₀ ∨ m = m₁ ∨ m = m₂ := by
          rcases fin3_eq_cases m₀ with rfl | rfl | rfl
          · exact ⟨1, 2, fin3_eq_cases⟩
          · exact ⟨0, 2, fun m ↦ by rcases fin3_eq_cases m with rfl | rfl | rfl <;> simp⟩
          · exact ⟨0, 1, fun m ↦ by rcases fin3_eq_cases m with rfl | rfl | rfl <;> simp⟩
        rcases hex_cov with ⟨m₁, m₂, hm_cov⟩
        let ψ : Fin k → ℝ := fun a ↦ if a = σ₀ then 1 / (30 * (A0 σ₀ : ℝ)) else 0
        rcases hLPR_surj ψ with ⟨θ₀, hθ₀⟩
        let β4 : Fin 4 → ℝ := fun i ↦ ∑ r : Fin k, θ₀ r * (u' r (ιR (eR4 i)) : ℝ)
        have hβ_m₀ : β4 (ρ m₀.castSucc) = 0 := by
          dsimp [β4]; rw [hβ4_eq θ₀ ψ hθ₀ (ρ m₀.castSucc), Finset.sum_eq_single σ₀]
          · change (b_rat m₀ : ℝ) * ψ σ₀ = 0; rw [hm₀_0]; simp
          · intro a _ hne; simp [ψ, hne]
          · intro hnot; exact (hnot (Finset.mem_univ σ₀)).elim
        rcases exists_c_one_to_five_distInt_le_sixth (5 * β4 (ρ m₁.castSucc)) with
          ⟨c, hc1, hc5, hc_m1⟩
        have hc_m1' : distInt (5 * ((c : ℝ) * β4 (ρ m₁.castSucc))) ≤ 1 / 6 := by
          have heq : 5 * ((c : ℝ) * β4 (ρ m₁.castSucc)) =
              (c : ℝ) * (5 * β4 (ρ m₁.castSucc)) := by ring
          rwa [heq]
        rcases exists_badMod5_of_distInt_five_mul_le_sixth
          ((c : ℝ) * β4 (ρ m₁.castSucc)) hc_m1' with ⟨bad₁, hbad₁⟩
        let q₂ : ZMod 5 := qMod5 ((c : ℝ) * β4 (ρ m₂.castSucc))
        rcases exists_zmod5_ne_four 0 ((μ_vec m₁)⁻¹ * bad₁)
          ((μ_vec m₂)⁻¹ * (-q₂)) ((μ_vec m₂)⁻¹ * (4 - q₂)) with
          ⟨s_star, hs_ne0, hs_ne1, hs_ne2a, hs_ne2b⟩
        rcases zmod5_exists_good (qMod5 ((c : ℝ) * ψ σ₀)) with ⟨y₀, hy₀_good⟩
        rcases exists_f5_line_hit_good
          (R4 (ρ 0) σ₁) (R4 (ρ 0) σ₂) (R4 (ρ 3) σ₁) (R4 (ρ 3) σ₂)
          (s_star - R4 (ρ 0) σ₀ * y₀ - ∑ t ∈ tailSet, R4 (ρ 0) t)
          (R4 (ρ 3) σ₀ * y₀ + (∑ t ∈ tailSet, R4 (ρ 3) t) + qMod5 ((c : ℝ) * β4 (ρ 3)))
          nz01 nz02 hdet3 with
          ⟨y₁, y₂, hy₁, hy₂, hhit0, hgood3⟩
        let y : Fin k → ZMod 5 := fun a ↦
          if a = σ₀ then y₀ else if a = σ₁ then y₁ else if a = σ₂ then y₂ else 1
        have hy_tail : ∀ i : Fin 4,
            (∑ t ∈ tailSet, R4 i t * y t) = ∑ t ∈ tailSet, R4 i t := by
          intro i
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht2 : t ≠ σ₂ := (Finset.mem_erase.mp ht).1
          have ht1 : t ≠ σ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have ht0 : t ≠ σ₀ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
          simp [y, ht0, ht1, ht2]
        have hy_r0 : (∑ a : Fin k, R4 (ρ 0) a * y a) = s_star := by
          rw [hsplit3Z5, hy_tail (ρ 0)]
          have hy0 : y σ₀ = y₀ := by simp [y]
          have hy1 : y σ₁ = y₁ := by simp [y, h01.symm]
          have hy2 : y σ₂ = y₂ := by simp [y, h02.symm, h12.symm]
          rw [hy0, hy1, hy2]
          calc R4 (ρ 0) σ₀ * y₀ + (R4 (ρ 0) σ₁ * y₁ + (R4 (ρ 0) σ₂ * y₂ + ∑ t ∈ tailSet, R4 (ρ 0) t))
              = R4 (ρ 0) σ₀ * y₀ + (R4 (ρ 0) σ₁ * y₁ + R4 (ρ 0) σ₂ * y₂) +
                ∑ t ∈ tailSet, R4 (ρ 0) t := by ring
            _ = s_star := by rw [hhit0]; ring
        have hm_ok : ∀ m : Fin 3,
            (1 : ℝ) / 6 ≤
              distInt ((c : ℝ) * β4 (ρ m.castSucc) +
                ((∑ a : Fin k, R4 (ρ m.castSucc) a * y a).val : ℝ) / 5) := by
          intro m
          rw [hrow_prop m y, hy_r0]
          rcases hm_cov m with hm | hm | hm <;> rw [hm]
          · rw [hβ_m₀, mul_zero, zero_add]
            exact sixth_le_distInt_zmod5_div5 (mul_ne_zero (hμ_nz m₀) hs_ne0)
          · apply hbad₁
            intro hbad
            apply hs_ne1
            calc s_star = (μ_vec m₁)⁻¹ * (μ_vec m₁ * s_star) := by
                  rw [← mul_assoc, inv_mul_cancel₀ (hμ_nz m₁), one_mul]
              _ = (μ_vec m₁)⁻¹ * bad₁ := by rw [hbad]
          · apply sixth_le_distInt_of_isGood123
            apply isGood123_of_ne_two_bad
            · intro hbad
              apply hs_ne2a
              calc s_star = (μ_vec m₂)⁻¹ * (μ_vec m₂ * s_star) := by
                    rw [← mul_assoc, inv_mul_cancel₀ (hμ_nz m₂), one_mul]
                _ = (μ_vec m₂)⁻¹ * (-q₂) := by rw [hbad]
            · intro hbad
              apply hs_ne2b
              calc s_star = (μ_vec m₂)⁻¹ * (μ_vec m₂ * s_star) := by
                    rw [← mul_assoc, inv_mul_cancel₀ (hμ_nz m₂), one_mul]
                _ = (μ_vec m₂)⁻¹ * (4 - q₂) := by rw [hbad]
        apply hrealize c ψ θ₀ y hθ₀
        · intro d
          rw [hd_eq0 d]
          have hsum : 5 * (∑ a : Fin k, (A0 a : ℝ) * ψ a) = 1 / 6 := by
            rw [Finset.sum_eq_single σ₀]
            · dsimp [ψ]; simp only [↓reduceIte]; field_simp; ring
            · intro a _ hne; simp [ψ, hne]
            · intro hnot; exact (hnot (Finset.mem_univ σ₀)).elim
          change (1 : ℝ) / 6 ≤ distInt ((c : ℝ) * (5 * ∑ a : Fin k, (A0 a : ℝ) * ψ a))
          rw [hsum]; exact sixth_le_distInt_mul_sixth hc1 hc5
        · intro a
          by_cases ha0 : a = σ₀
          · rw [ha0]
            have hy0 : y σ₀ = y₀ := by simp [y]
            rw [hy0]; exact sixth_le_distInt_of_isGood123 ((c : ℝ) * ψ σ₀) y₀ hy₀_good
          · have hψa : ψ a = 0 := by simp [ψ, ha0]
            rw [hψa, mul_zero, zero_add]
            by_cases ha1 : a = σ₁
            · rw [ha1]; have : y σ₁ = y₁ := by simp [y, h01.symm]
              rw [this]; exact sixth_le_distInt_zmod5_div5 hy₁
            · by_cases ha2 : a = σ₂
              · rw [ha2]; have : y σ₂ = y₂ := by simp [y, h02.symm, h12.symm]
                rw [this]; exact sixth_le_distInt_zmod5_div5 hy₂
              · have : y a = 1 := by simp [y, ha0, ha1, ha2]
                rw [this]; exact sixth_le_distInt_zmod5_div5 one_ne_zero_z5
        · intro i
          let i4 : Fin 4 := eR4.symm i
          have hi_eq : eR4 i4 = i := eR4.apply_symm_apply i
          rw [← hi_eq]
          change (1 : ℝ) / 6 ≤
            distInt ((c : ℝ) * β4 i4 + ((∑ a : Fin k, R4 i4 a * y a).val : ℝ) / 5)
          rw [← ρ.apply_symm_apply i4]
          rcases fin4_eq_cases (ρ.symm i4) with hq | hq | hq | hq <;> rw [hq]
          · exact hm_ok 0
          · exact hm_ok 1
          · exact hm_ok 2
          · apply sixth_le_distInt_of_isGood123
            have hy_r3 : (∑ a : Fin k, R4 (ρ 3) a * y a) + qMod5 ((c : ℝ) * β4 (ρ 3)) =
                R4 (ρ 3) σ₁ * y₁ + R4 (ρ 3) σ₂ * y₂ +
                  (R4 (ρ 3) σ₀ * y₀ + (∑ t ∈ tailSet, R4 (ρ 3) t) +
                    qMod5 ((c : ℝ) * β4 (ρ 3))) := by
              rw [hsplit3Z5, hy_tail (ρ 3)]
              have hy0 : y σ₀ = y₀ := by simp [y]
              have hy1 : y σ₁ = y₁ := by simp [y, h01.symm]
              have hy2 : y σ₂ = y₂ := by simp [y, h02.symm, h12.symm]
              rw [hy0, hy1, hy2]; ring
            rw [hy_r3]; exact hgood3

/-! ### Section 3: Main Codimension-Five No-Free-Coordinate Loneliness Collapse (`n ≥ 8`) -/

/-- **Theorem 1 (Sharp Codimension-Five No-Free-Coordinate Loneliness Collapse)**:
for every `n ≥ 8` and every proper `(n - 5)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` without
a free coordinate (`¬ HasFreeCoordinate U`), `1 / 6 ≤ subtorusMaxLoneliness U` and
`subtorusCenterDist U ≤ 1 / 3`. -/
theorem no_free_coord_codim_five_loneliness_ge_sixth {n : ℕ} (hn8 : 8 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : IsSubtorusOfDim (n - 5) n U)
    (hprop : IsProperSubtorus U) (hnofree : ¬ HasFreeCoordinate U) :
    1 / 6 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 1 / 3 := by
  have hn_pos : 0 < n := by omega
  rcases exists_surjective_charMatrix_of_isSubtorusOfDim hU with
    ⟨_, C0, hC0_surj, hU_eq, hzero_free, hproper_not_unit⟩
  have hd5 : n - (n - 5) = 5 := by omega
  let eR : Fin 5 ≃ Fin (n - (n - 5)) := finCongr hd5.symm
  let C : Fin 5 → Fin n → ℤ := fun s j ↦ C0 (eR s) j
  have hsurj : Function.Surjective (intMatVec C) := by
    intro b
    rcases hC0_surj (fun s0 ↦ b (eR.symm s0)) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    ext s
    have hs := congrArg (fun f ↦ f (eR s)) hz
    dsimp [intMatVec, C] at hs ⊢
    rw [eR.symm_apply_apply] at hs
    exact hs
  have hnz_col : ∀ j : Fin n, (fun s : Fin 5 ↦ C s j) ≠ 0 := by
    intro j h0
    apply hnofree
    apply hzero_free
    refine ⟨j, fun s0 ↦ ?_⟩
    have hs : s0 = eR (eR.symm s0) := (eR.apply_symm_apply s0).symm
    rw [hs]
    exact congrArg (fun f ↦ f (eR.symm s0)) h0
  have hnot_unit : ∀ j : Fin n,
      ¬ ∃ lam : Fin 5 → ℚ, ∀ l : Fin n,
        (∑ s : Fin 5, lam s * (C s l : ℚ)) = if l = j then 1 else 0 := by
    intro j ⟨lam, hlam⟩
    apply hproper_not_unit hprop j
    refine ⟨fun s0 ↦ lam (eR.symm s0), fun l ↦ ?_⟩
    have hsum : (∑ s0 : Fin (n - (n - 5)), lam (eR.symm s0) * (C0 s0 l : ℚ)) =
        ∑ s : Fin 5, lam s * (C s l : ℚ) := by
      symm
      refine Fintype.sum_equiv eR _ _ fun s ↦ ?_
      dsimp [C]; rw [eR.symm_apply_apply]
    rw [hsum, hlam l]
  rcases exists_sixth_point_of_charMatrix_five hn8 C hsurj hnz_col hnot_unit with
    ⟨x, hx_mem, hx_dist⟩
  have hxU : x ∈ U := by
    rw [hU_eq]
    intro s0
    rcases hx_mem (eR.symm s0) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    dsimp [C] at hz
    rwa [eR.apply_symm_apply] at hz
  have hml : 1 / 6 ≤ subtorusMaxLoneliness U :=
    (le_subtorusMaxLoneliness_iff_exists hn_pos hU).mpr ⟨x, hxU, hx_dist⟩
  have hd : subtorusCenterDist U ≤ 1 / 3 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU]; linarith
  exact ⟨hml, hd⟩

/-! ### Section 4: Two-Sided Sharpness (`ML = 1 / 6` for All `n ≥ 8`; `ML = 3 / 19 < 1 / 6` at `n = 7`) -/

private lemma not_exists_int_eq_of_Ioo_five {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ¬ ∃ m : ℤ, y = (m : ℝ) := by
  rintro ⟨m, rfl⟩
  have h0 : (0 : ℤ) < m := by exact_mod_cast hy0
  have h1 : m < (1 : ℤ) := by exact_mod_cast hy1
  omega

/-- **Theorem 2a (Sharpness of the `1 / 6` Threshold for Every `n ≥ 8`)**:
for every `n ≥ 8`, the explicit `(n - 5)`-dimensional subtorus
`U_n = T_{(1, 2, 3, 4, 5)} × H_{(1, …, 1)} ⊆ (ℝ/ℤ)^n` is proper, has no free coordinate, and
achieves `subtorusMaxLoneliness U_n = 1 / 6` and `subtorusCenterDist U_n = 1 / 3`. -/
theorem exists_no_free_coord_codim_five_eq_sixth (n : ℕ) (hn8 : 8 ≤ n) :
    ∃ U : Set (Fin n → ℝ),
      IsSubtorusOfDim (n - 5) n U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 1 / 6 ∧
      subtorusCenterDist U = 1 / 3 := by
  let u : Fin (n - 5) → Fin n → ℤ := fun r j ↦
    if r.1 = 0 then
      if j.1 = 0 then 1 else if j.1 = 1 then 2 else if j.1 = 2 then 3
      else if j.1 = 3 then 4 else if j.1 = 4 then 5 else 0
    else
      if j.1 = 5 then 1 else if j.1 = 5 + r.1 then -1 else 0
  let U : Set (Fin n → ℝ) := subtorusFromGenerators u
  have hli : LinearIndependent ℝ (fun r : Fin (n - 5) ↦ fun j : Fin n ↦ (u r j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα r
    have hr_bound : r.1 < n - 5 := r.2
    by_cases hr0 : r.1 = 0
    · have hj0 := congrArg (fun f ↦ f ⟨0, by omega⟩) hα
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj0
      have hsingle : (∑ s : Fin (n - 5), α s * (u s ⟨0, by omega⟩ : ℝ)) = α r := by
        rw [Finset.sum_eq_single r]
        · simp [u, hr0]
        · intro s _ hne
          have hs0 : s.1 ≠ 0 := fun h ↦ hne (Fin.ext (h.trans hr0.symm))
          have h0_ne : (0 : ℕ) ≠ 5 + s.1 := by omega
          simp [u, hs0, h0_ne]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      linarith
    · have hjr := congrArg (fun f ↦ f ⟨5 + r.1, by omega⟩) hα
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hjr
      have hsingle : (∑ s : Fin (n - 5), α s * (u s ⟨5 + r.1, by omega⟩ : ℝ)) = -α r := by
        rw [Finset.sum_eq_single r]
        · simp [u, hr0]
        · intro s _ hne
          by_cases hs0 : s.1 = 0
          · have h1 : 5 + r.1 ≠ 1 := by omega
            have h2 : 5 + r.1 ≠ 2 := by omega
            have h3 : 5 + r.1 ≠ 3 := by omega
            have h4 : 5 + r.1 ≠ 4 := by omega
            simp [u, hs0, h1, h2, h3, h4]
          · have hrs : r.1 ≠ s.1 := fun h ↦ hne (Fin.ext h).symm
            simp [u, hs0, hr0, hrs]
        · intro hnot; exact (hnot (Finset.mem_univ r)).elim
      linarith
  have hU_dim : IsSubtorusOfDim (n - 5) n U := ⟨u, hli, rfl⟩
  have hU_prop : IsProperSubtorus U := by
    rw [isProperSubtorus_subtorusFromGenerators_iff]
    intro j
    have hj_bound : j.1 < n := j.2
    by_cases hjlt5 : j.1 < 5
    · refine ⟨⟨0, by omega⟩, ?_⟩
      have hcases : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 := by omega
      rcases hcases with h | h | h | h | h <;> simp [u, h]
    · by_cases hj5 : j.1 = 5
      · exact ⟨⟨1, by omega⟩, by simp [u, hj5]⟩
      · refine ⟨⟨j.1 - 5, by omega⟩, ?_⟩
        have hr_ne0 : j.1 - 5 ≠ 0 := by omega
        have hadd : 5 + (j.1 - 5) = j.1 := by omega
        simp [u, hr_ne0, hj5, hadd]
  have hrow0_col : ∀ (α : Fin (n - 5) → ℝ) (c : ℕ) (hc : c < 5),
      (∑ r : Fin (n - 5), α r * (u r ⟨c, by omega⟩ : ℝ)) =
        ((c + 1 : ℕ) : ℝ) * α ⟨0, by omega⟩ := by
    intro α c hc
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · interval_cases c <;> (simp [u]; try ring)
    · intro r _ hne
      have hr : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hc5 : c ≠ 5 := by omega
      have hcr : c ≠ 5 + r.1 := by omega
      simp [u, hr, hc5, hcr]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hU_nofree : ¬ HasFreeCoordinate U := by
    rintro ⟨j₀, hj₀⟩
    have h0U : (0 : Fin n → ℝ) ∈ U := zero_mem_subtorusFromGenerators u
    have hpt : Function.update (0 : Fin n → ℝ) j₀ (1 / 11 : ℝ) ∈ U := hj₀ 0 h0U (1 / 11)
    rcases hpt with ⟨α, z, hxz⟩
    let r0 : Fin (n - 5) := ⟨0, by omega⟩
    have hxc : ∀ (c : ℕ) (hc : c < 5),
        Function.update (0 : Fin n → ℝ) j₀ (1 / 11 : ℝ) ⟨c, by omega⟩ =
          ((c + 1 : ℕ) : ℝ) * α r0 + (z ⟨c, by omega⟩ : ℝ) := by
      intro c hc
      rw [hxz ⟨c, by omega⟩, hrow0_col α c hc]
    by_cases hj0_0 : j₀ = ⟨0, by omega⟩
    · rw [hj0_0] at hxc
      have hx0 := hxc 0 (by omega)
      have hx1 := hxc 1 (by omega)
      have hne1 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; norm_num at this
      simp only [Function.update_self, Nat.zero_add, Nat.cast_one, one_mul] at hx0
      simp only [Function.update_of_ne hne1, Pi.zero_apply] at hx1
      push_cast at hx1
      apply not_exists_int_eq_of_Ioo_five (y := 2 / 11) (by norm_num) (by norm_num)
      refine ⟨2 * z ⟨0, by omega⟩ - z ⟨1, by omega⟩, ?_⟩
      push_cast; linarith
    · by_cases hj_lt5 : j₀.1 < 5
      · have hx0 := hxc 0 (by omega)
        have hxj := hxc j₀.1 hj_lt5
        have hne0 : (⟨0, by omega⟩ : Fin n) ≠ j₀ := Ne.symm hj0_0
        have hjeq : (⟨j₀.1, by omega⟩ : Fin n) = j₀ := Fin.ext rfl
        simp only [Function.update_of_ne hne0, Pi.zero_apply, Nat.zero_add, Nat.cast_one,
          one_mul] at hx0
        rw [hjeq, Function.update_self] at hxj
        apply not_exists_int_eq_of_Ioo_five (y := 1 / 11) (by norm_num) (by norm_num)
        refine ⟨z j₀ - ((j₀.1 + 1 : ℕ) : ℤ) * z ⟨0, by omega⟩, ?_⟩
        push_cast at hxj ⊢
        linear_combination hxj - ((j₀.1 : ℝ) + 1) * hx0
      · have hj5 : 5 ≤ j₀.1 := by omega
        let tailSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 5 ≤ j.1)
        have hj₀_tail : j₀ ∈ tailSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj5⟩
        have hsum_lhs : (∑ j ∈ tailSet, Function.update (0 : Fin n → ℝ) j₀ (1 / 11 : ℝ) j) =
            1 / 11 := by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hne; simp [Function.update_of_ne hne]
          · intro hnot; exact (hnot hj₀_tail).elim
        have hrow_tail : ∀ r : Fin (n - 5), (∑ j ∈ tailSet, (u r j : ℝ)) = 0 := by
          intro r
          by_cases hr0 : r.1 = 0
          · refine Finset.sum_eq_zero fun j hj ↦ ?_
            have h5 : 5 ≤ j.1 := (Finset.mem_filter.mp hj).2
            have h0 : j.1 ≠ 0 := by omega
            have h1 : j.1 ≠ 1 := by omega
            have h2 : j.1 ≠ 2 := by omega
            have h3 : j.1 ≠ 3 := by omega
            have h4 : j.1 ≠ 4 := by omega
            simp [u, hr0, h0, h1, h2, h3, h4]
          · have hr_bound : r.1 < n - 5 := r.2
            let jA : Fin n := ⟨5, by omega⟩
            let jB : Fin n := ⟨5 + r.1, by omega⟩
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
              have hne5 : j.1 ≠ 5 := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
              have hner : j.1 ≠ 5 + r.1 := fun h ↦
                hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
              simp [u, hr0, hne5, hner]
            rw [hrest0, zero_add, Finset.sum_pair hjAB]
            simp [u, hr0, jA, jB]
        have hsum_rhs : (∑ j ∈ tailSet, Function.update (0 : Fin n → ℝ) j₀ (1 / 11 : ℝ) j) =
            ((∑ j ∈ tailSet, z j : ℤ) : ℝ) := by
          simp_rw [hxz, Finset.sum_add_distrib]
          have h0_sum : (∑ j ∈ tailSet, ∑ r : Fin (n - 5), α r * (u r j : ℝ)) = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [← Finset.mul_sum, hrow_tail r, mul_zero]
          rw [h0_sum, zero_add]; push_cast; rfl
        apply not_exists_int_eq_of_Ioo_five (y := 1 / 11) (by norm_num) (by norm_num)
        exact ⟨∑ j ∈ tailSet, z j, hsum_lhs.symm.trans hsum_rhs⟩
  have hge := (no_free_coord_codim_five_loneliness_ge_sixth hn8 hU_dim hU_prop hU_nofree).1
  have hle : subtorusMaxLoneliness U ≤ 1 / 6 := by
    rcases exists_mem_attains_loneliness_and_centerDist u with ⟨x₀, hx₀, hml_eq, _, _, _⟩
    rw [← hml_eq]
    by_contra hgt
    have hlt : 1 / 6 < pointLoneliness x₀ := lt_of_not_ge hgt
    rcases hx₀ with ⟨α, z, hxz⟩
    let r0 : Fin (n - 5) := ⟨0, by omega⟩
    rcases exists_c_one_to_five_distInt_le_sixth (α r0) with ⟨c, hc1, hc5, hc_le⟩
    have hc_sub : c - 1 < 5 := by omega
    have hc_add : (c - 1) + 1 = c := by omega
    have hcol_gt : 1 / 6 < distInt ((c : ℝ) * α r0) := by
      have h := lt_of_lt_of_le hlt (pointLoneliness_le x₀ ⟨c - 1, by omega⟩)
      have hxc : x₀ ⟨c - 1, by omega⟩ = (c : ℝ) * α r0 + (z ⟨c - 1, by omega⟩ : ℝ) := by
        rw [hxz ⟨c - 1, by omega⟩, hrow0_col α (c - 1) hc_sub, hc_add]
      rwa [hxc, distInt_add_int] at h
    linarith
  have hml : subtorusMaxLoneliness U = 1 / 6 := le_antisymm hle hge
  have hd : subtorusCenterDist U = 1 / 3 := by
    rw [subtorusCenterDist_eq_half_sub_maxLoneliness hU_dim, hml]; norm_num
  exact ⟨U, hU_dim, hU_prop, hU_nofree, hml, hd⟩

/-- **Theorem 2b (Failure of the `1 / 6` No-Free-Coordinate Bound at `n = 7`)**:
at `n = 7`, the proper `2`-dimensional `6x`-extended `G_2` subtorus `g2SixExtSubtorus ⊆ (ℝ/ℤ)^7`
(equivalent up to unimodular reparametrization and signed coordinate permutation to the exceptional
plane of Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`, Supplement A Theorem A3.1) has no free
coordinate and achieves `subtorusMaxLoneliness = 3 / 19 < 1 / 6` and
`subtorusCenterDist = 13 / 38 > 1 / 3`, certifying that the `n ≥ 8` cutoff in
`no_free_coord_codim_five_loneliness_ge_sixth` cannot be lowered to `n = 7`. -/
theorem no_free_coord_seven_subtorus_lt_sixth :
    ∃ U : Set (Fin 7 → ℝ),
      IsSubtorusOfDim 2 7 U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 3 / 19 ∧
      subtorusMaxLoneliness U < 1 / 6 ∧
      subtorusCenterDist U = 13 / 38 ∧
      1 / 3 < subtorusCenterDist U := by
  rcases no_free_coord_seven_subtorus_eq_three_nineteenths with
    ⟨U, hdim, hprop, hnofree, hml, hd⟩
  exact ⟨U, hdim, hprop, hnofree, hml, by rw [hml]; norm_num, hd, by rw [hd]; norm_num⟩

/-! ### Section 5: Free-Coordinate Splitting and Stabilization of `S_{n - 5}(𝕋^n) ∩ (1 / 3, 1 / 2]` -/

/-- **Free-Coordinate Splitting Dichotomy Above `1 / 3` (`n ≥ 8`)**:
every proper `(n - 5)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 8`) with
`D(U) > 1 / 3` (equivalently `ML(U) < 1 / 6`) necessarily has a free coordinate. -/
theorem codim_five_hasFreeCoordinate_of_centerDist_gt_third {n : ℕ} (hn8 : 8 ≤ n)
    {U : Set (Fin n → ℝ)} (hU : IsSubtorusOfDim (n - 5) n U)
    (hprop : IsProperSubtorus U) (hgt : 1 / 3 < subtorusCenterDist U) :
    HasFreeCoordinate U := by
  by_contra hnofree
  have hle := (no_free_coord_codim_five_loneliness_ge_sixth hn8 hU hprop hnofree).2
  linarith

/-- **Theorem 3 (Unconditional Dimension-Stabilization of Codimension-Five Lonely Runner Spectra
Above `1 / 3`, Giri & Kravitz Problem 1.6 on `(1 / 3, 1 / 2]`; Trakulthongchai Conjecture 1.1)**:
for all `n ≥ 7`, the codimension-`5` Lonely Runner spectrum `S_{n - 5}(𝕋^n)` stabilizes
completely on `(1 / 3, 1 / 2]`:
`S_{n - 5}(𝕋^n) ∩ (1 / 3, 1 / 2] = S_2(𝕋^7) ∩ (1 / 3, 1 / 2]`. -/
theorem codim_five_spectrum_stabilizes_above_third (n : ℕ) (hn7 : 7 ≤ n) :
    lonelyRunnerSpectrum (n - 5) n ∩ Set.Ioc (1 / 3) (1 / 2) =
      lonelyRunnerSpectrum 2 7 ∩ Set.Ioc (1 / 3) (1 / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn7
  induction m with
  | zero => simp
  | succ m ih =>
    have hm7 : 7 ≤ 7 + m := by omega
    rw [← ih hm7]
    apply Set.Subset.antisymm
    · rintro d ⟨⟨U, hU, hprop, rfl⟩, hd_lo, hd_hi⟩
      have hn8 : 8 ≤ 7 + (m + 1) := by omega
      have hU' : IsSubtorusOfDim ((7 + (m + 1)) - 5) (7 + (m + 1)) U := hU
      have hfree : HasFreeCoordinate U :=
        codim_five_hasFreeCoordinate_of_centerDist_gt_third hn8 hU' hprop hd_lo
      have hdim_succ : IsSubtorusOfDim (((7 + m) - 5) + 1) ((7 + m) + 1) U := by
        have hk : (7 + (m + 1)) - 5 = ((7 + m) - 5) + 1 := by omega
        change IsSubtorusOfDim ((7 + (m + 1)) - 5) (7 + (m + 1)) U at hU'
        rw [← hk]
        exact hU'
      rcases drop_free_coordinate_of_hasFreeCoordinate (by omega : 0 < 7 + m)
          hdim_succ hprop hfree with ⟨W, hW_dim, hW_prop, _, hW_d⟩
      exact ⟨⟨W, hW_dim, hW_prop, hW_d.symm⟩, ⟨hd_lo, hd_hi⟩⟩
    · rintro d ⟨hd_spec, hd_Ioc⟩
      have hmono := lonelyRunnerSpectrum_mono_succ ((7 + m) - 5) (by omega : 0 < 7 + m) hd_spec
      have hk : ((7 + m) - 5) + 1 = (7 + (m + 1)) - 5 := by omega
      have hn : (7 + m) + 1 = 7 + (m + 1) := by omega
      rw [hk, hn] at hmono
      exact ⟨hmono, hd_Ioc⟩

end TruthMines.LonelyRunnerCodimensionFive
