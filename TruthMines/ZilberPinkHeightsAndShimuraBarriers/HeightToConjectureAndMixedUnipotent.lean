import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Order.IntermediateValue
import TruthMines.ZilberPinkHeightsAndShimuraBarriers.CartanObstructionsAndCompactModels

/-!
# Cross-File Pure Shimura Structural Discharges and Mixed Shimura Unipotent Weight-Grading Theory

This module connects Levent Alpöge's `ZilberPinkHeights.lean` and `ZilberPinkConjecture.lean` across
both Pure and Mixed Shimura settings:

1. **Unconditional Structural Discharges from `ZilberPinkHeights.PureShimuraBounds.ModelHeights`**:
   - Proves scale monotonicity of `ProjectiveModel` (`projectiveModel_mono`) and the scale-`s`
     existence bridge (`scaleSModel_and_anyModelBounds_implies_modelHeights`).
   - Proves self-optimality `Subvariety L J₀ Γ W → Optimal L J₀ Γ W W` (`optimal_self_of_subvariety`)
     and embeds arbitrary arithmetic data `Arithmetic L J₀ Γ` into `ForAllData` at `(M = 3, s)`
     (`exists_data_params_of_arithmetic`).
   - Proves that `ZilberPinkHeights.PureShimuraBounds.ModelHeights` **unconditionally discharges**
     Clause 4 of `ZilberPinkConjecture.PureShimura.WellDefined` (`∃ S, IsLeast {S | Special S ∧ W ⊆ S} S`,
     with bounded integer Lie-subalgebra generator complexity) together with `OptFinite` for all
     arithmetic `(n, L, J₀, Γ)` (`modelHeights_discharges_least_special_and_optFinite`).
   - Proves that `ModelHeights` implies `AtypFinite L J₀ Γ` under `BddAbove (chains L J₀ Γ (hermitianDomain L J₀))`
     alone (Clause 3 only, without Clauses 1 or 2 of `WellDefined`), collapsing the full
     `ZilberPinkConjecture.PureShimura.ZilberPink` under `ModelHeights` strictly to Clauses 1–3 of
     `WellDefined` (`modelHeights_reduces_pureShimura_zilberPink_to_three_base_clauses`).

2. **Mixed Shimura 3-Step Weight Grading, Unipotent Lie Automorphisms, and Clause 2 Hull Dichotomy**:
   - Formalizes `OptimalSubvarieties`, `MixedShimura`, `MixedShimuraBounds`, and
     `MixedShimuraBounds.Models` verbatim from `ZilberPinkHeights.lean` and
     `ZilberPinkConjecture.lean`.
   - From `D.deg : ad(w)(ad(w) - 1)(ad(w) - 2) = 0`, constructs explicit Lagrange weight projectors
     decomposing `Fin n → R` into `gradedPart 0 ⊕ gradedPart 1 ⊕ gradedPart 2`, proves
     `gradedPart k = {0}` for all `k ≥ 3`, Jacobi weight additivity, `ad(s₁) * ad(s₂) = 0` on
     `gradedPart 2`, `ad(v)^3 = 0` on `gradedPart 1`, and the exact unipotent Lie-automorphism
     conjugation identity `(1 + ad(s)) * ad(x) * (1 - ad(s)) = ad((1 + ad(s)) *ᵥ x)`.
   - Under `Arithmetic D μ₀ Γ`, proves `Equivalence (OrbitEquivalent D Γ)`, invariance of
     `periodPoints D` and `hermitianDomain D μ₀` (via continuous real unipotent paths), and exact
     frame transport `IsFrame D μ₀ μ B → IsFrame D μ₀ μ' B'`.
   - Proves an exact iff dichotomy for Clause 2 (`∀ W, Closed W → hull (OrbitEquivalent D Γ) W = W`)
     of `OptimalSubvarieties.ZilberPinkHolds`: it holds if and only if every non-singleton
     `OrbitEquivalent D Γ` equivalence class in `hermitianDomain D μ₀` lies in the frame-admitting
     locus `{μ | ∃ B, IsFrame D μ₀ μ B}` (unconditionally discharging Clause 2 when all domain
     points admit frames, and exhibiting an explicit separating indicator form in `forms D μ₀ Γ`
     otherwise).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace TruthMines.ZilberPinkHeightsAndShimuraBarriers

/-! ## Section 1: Cross-File Structural Discharges from `PureShimuraBounds.ModelHeights` -/

section PureHeightToConjecture

open Matrix PureShimura PureShimuraBounds

theorem sizeAtMost_mono {κ : Type} {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) {P : MvPolynomial κ ℤ}
    (hP : SizeAtMost R₁ P) :
    SizeAtMost R₂ P :=
  ⟨le_trans hP.1 hR, fun m => le_trans (hP.2 m) (by exact_mod_cast hR)⟩

theorem projectiveModel_mono {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ} {r : ℕ}
    {θ : Fin r → FrameMatrix L J₀ → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)}
    {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) {ζ : ℂ}
    (hpm : ProjectiveModel L J₀ θ Λ R₁ ζ) :
    ProjectiveModel L J₀ θ Λ R₂ ζ where
  card := le_trans hpm.card hR
  form := by
    rcases hpm.form with ⟨k, hk0, hkR, hθ, hgen⟩
    exact ⟨k, hk0, le_trans hkR hR, hθ, hgen⟩
  ne := hpm.ne
  sep := hpm.sep
  alg := by
    rcases hpm.alg with ⟨P, hP0, hPsz, hPζ⟩
    exact ⟨P, hP0, sizeAtMost_mono hR hPsz, hPζ⟩
  eqn := by
    rcases hpm.eqn with ⟨𝓔, 𝓧, hsz, hcone⟩
    exact ⟨𝓔, 𝓧, fun P hP => sizeAtMost_mono hR (hsz P hP), hcone⟩

/-- Existence of a scale-`s` projective model on `(Γ ⊓ congruenceSubgroup L J₀ M)`, the exact input
premise required by `PureShimuraBounds.AnyModelBounds`. -/
def ScaleSProjectiveModelExists : Prop :=
  ForAllData fun {_} L J₀ M s => ∀ Γ, Index L J₀ Γ s →
    ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J₀ → ℂ), ∃ ζ,
      ProjectiveModel L J₀ θ (Γ ⊓ congruenceSubgroup L J₀ M) s ζ

/-- Combining `ScaleSProjectiveModelExists` with `AnyModelBounds` immediately yields
`ModelHeights`. -/
theorem scaleSModel_and_anyModelBounds_implies_modelHeights
    (hex : ScaleSProjectiveModelExists) (hany : AnyModelBounds) :
    ModelHeights := by
  intro n L J₀ M s hJ₀ hsm hM0 h3M hMs Γ hIdx
  rcases hex n L J₀ M s hJ₀ hsm hM0 h3M hMs Γ hIdx with ⟨r, θ, ζ, hpm⟩
  rcases hany n L J₀ M s hJ₀ hsm hM0 h3M hMs Γ hIdx r θ ζ hpm with ⟨ξ, hpm', hmb, hoh⟩
  exact ⟨r, θ, ξ, hpm', hmb, hoh⟩

/-- Every subvariety `W` is optimal inside itself (`Optimal L J₀ Γ W W`). -/
theorem optimal_self_of_subvariety {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)}
    (hW : Subvariety L J₀ Γ W) :
    Optimal L J₀ Γ W W := by
  refine ⟨hW, Set.Subset.rfl, fun W' _ hss hW'W => ?_⟩
  exact False.elim (hss.2 hW'W)

/-- Every arithmetic subgroup `Arithmetic L J₀ Γ` embeds into `ForAllData` at level `M = 3` and an
explicit finite scale `s ≥ 3` satisfying `Small L s` and `Index L J₀ Γ s`. -/
theorem exists_data_params_of_arithmetic {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hArith : Arithmetic L J₀ Γ) :
    ∃ s : ℕ, Small L s ∧ (0 : ℕ) < 3 ∧ (3 : ℕ) ∣ 3 ∧ 3 ≤ s ∧ Index L J₀ Γ s := by
  rcases hArith with ⟨hAut, T, hTfin, hTcov⟩
  let T₀ : Finset (GL (Fin n) ℤ) := hTfin.toFinset
  let Bc : ℕ := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (L.c i j k).natAbs
  let s : ℕ := max (max n Bc) (max T₀.card 3)
  refine ⟨s, ⟨?_, ?_⟩, by omega, dvd_rfl, ?_, ⟨hAut, T₀, ?_, ?_⟩⟩
  · exact le_trans (le_max_left n Bc) (le_max_left _ _)
  · intro i j k
    have h1 : (L.c i j k).natAbs ≤ Bc := by
      have hk : (L.c i j k).natAbs ≤ ∑ k' : Fin n, (L.c i j k').natAbs :=
        Finset.single_le_sum (f := fun k' : Fin n => (L.c i j k').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have hj :
          (∑ k' : Fin n, (L.c i j k').natAbs) ≤
            ∑ j' : Fin n, ∑ k' : Fin n, (L.c i j' k').natAbs :=
        Finset.single_le_sum (f := fun j' : Fin n => ∑ k' : Fin n, (L.c i j' k').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hi :
          (∑ j' : Fin n, ∑ k' : Fin n, (L.c i j' k').natAbs) ≤ Bc :=
        Finset.single_le_sum
          (f := fun i' : Fin n => ∑ j' : Fin n, ∑ k' : Fin n, (L.c i' j' k').natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact le_trans hk (le_trans hj hi)
    have h2 : Bc ≤ s := le_trans (le_max_right n Bc) (le_max_left _ _)
    have habs : |L.c i j k| = ((L.c i j k).natAbs : ℤ) := Int.abs_eq_natAbs (L.c i j k)
    rw [habs]
    exact_mod_cast le_trans h1 h2
  · exact le_trans (le_max_right T₀.card 3) (le_max_right _ _)
  · exact le_trans (le_max_left T₀.card 3) (le_max_right _ _)
  · intro γ hγ
    rcases hTcov γ hγ with ⟨t, ht, htγ⟩
    exact ⟨t, hTfin.mem_toFinset.mpr ht, htγ⟩

/-- Any `ModelBound L J₀ θ Γ ζ C κ` unconditionally discharges Clause 4 of `PureShimura.WellDefined`
(existence of a least containing `Special` set for every `Subvariety`, strengthened by bounded
integer generator complexity) together with `OptFinite`. -/
theorem modelBound_discharges_least_special_and_optFinite {n : ℕ} {L : LieLattice n}
    {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → FrameMatrix L J₀ → ℂ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ}
    (hmb : ModelBound L J₀ θ Γ ζ C κ) :
    (∀ W, Subvariety L J₀ Γ W →
      ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S ∧
        ∃ δ D : ℕ, ComplexityAtMost L J₀ Γ ((C δ 1 * D : ℝ) ^ κ) S) ∧
    (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) := by
  refine ⟨?_, ?_⟩
  · intro W hW
    rcases (hmb W hW.1).1 with ⟨δ, D, K, hFG, hζ, hCut⟩
    have hfew := (hmb W hW.1).2 δ D 1 K Nat.zero_lt_one hFG hζ hCut
    rcases (hfew.2.2 W (optimal_self_of_subvariety hW)).2 with ⟨S, hLeast, hComp⟩
    exact ⟨S, hLeast, δ, D, hComp⟩
  · intro V hV
    rcases (hmb V hV.1).1 with ⟨δ, D, K, hFG, hζ, hCut⟩
    exact ((hmb V hV.1).2 δ D 1 K Nat.zero_lt_one hFG hζ hCut).1

/-- `ZilberPinkHeights.PureShimuraBounds.ModelHeights` unconditionally proves Clause 4 of
`ZilberPinkConjecture.PureShimura.WellDefined` and `OptFinite` for all arithmetic Pure Shimura data
`(n, L, J₀, Γ)`. -/
theorem modelHeights_discharges_least_special_and_optFinite
    (hmh : ModelHeights) {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hJ₀ : J₀ ∈ periodPoints L) (hArith : Arithmetic L J₀ Γ) :
    (∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S) ∧
    (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) := by
  rcases exists_data_params_of_arithmetic L J₀ Γ hArith with ⟨s, hsm, hM0, h3M, hMs, hIdx⟩
  rcases hmh n L J₀ 3 s hJ₀ hsm hM0 h3M hMs Γ hIdx with ⟨r, θ, ζ, _, hmb, _⟩
  have hdis := modelBound_discharges_least_special_and_optFinite hmb
  exact ⟨fun W hW => let ⟨S, hS, _⟩ := hdis.1 W hW; ⟨S, hS⟩, hdis.2⟩

theorem closed_subset_hermitianDomain {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)} (hW : Closed L J₀ Γ W) :
    W ⊆ hermitianDomain L J₀ := by
  rcases hW with ⟨_, _, rfl⟩
  exact fun _ hx => hx.1

theorem chains_subset_domain {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} (Z : Set (Fin n → ℝ)) :
    chains L J₀ Γ Z ⊆ chains L J₀ Γ (hermitianDomain L J₀) := by
  intro m ⟨c, hmono, hc⟩
  exact ⟨c, hmono, fun i => ⟨(hc i).1, closed_subset_hermitianDomain (hc i).1.1⟩⟩

theorem bddAbove_chains_of_domain {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (hBdd : BddAbove (chains L J₀ Γ (hermitianDomain L J₀))) (Z : Set (Fin n → ℝ)) :
    BddAbove (chains L J₀ Γ Z) :=
  hBdd.mono (chains_subset_domain Z)

theorem zero_mem_chains_of_subvariety {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)} (hW : Subvariety L J₀ Γ W) :
    (0 : ℕ) ∈ chains L J₀ Γ W := by
  refine ⟨fun _ => W, ?_, fun _ => ⟨hW, Set.Subset.rfl⟩⟩
  intro i j hij
  fin_cases i
  fin_cases j
  exact False.elim (lt_irrefl _ hij)

theorem krullDimension_mono_of_bddAbove {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (hBdd : BddAbove (chains L J₀ Γ (hermitianDomain L J₀)))
    {Z₁ Z₂ : Set (Fin n → ℝ)} (hsub : Z₁ ⊆ Z₂) :
    krullDimension L J₀ Γ Z₁ ≤ krullDimension L J₀ Γ Z₂ := by
  by_cases hne : (chains L J₀ Γ Z₁).Nonempty
  · refine csSup_le_csSup (bddAbove_chains_of_domain hBdd Z₂) hne ?_
    intro m ⟨c, hmono, hc⟩
    exact ⟨c, hmono, fun i => ⟨(hc i).1, (hc i).2.trans hsub⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [krullDimension, hne]

theorem krullDimension_lt_of_ssubset {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (hBdd : BddAbove (chains L J₀ Γ (hermitianDomain L J₀)))
    {Y₁ Y₂ : Set (Fin n → ℝ)} (hY₁ : Subvariety L J₀ Γ Y₁) (hY₂ : Subvariety L J₀ Γ Y₂)
    (hss : Y₁ ⊂ Y₂) :
    krullDimension L J₀ Γ Y₁ < krullDimension L J₀ Γ Y₂ := by
  set m : ℕ := krullDimension L J₀ Γ Y₁
  have hm_mem : m ∈ chains L J₀ Γ Y₁ :=
    Nat.sSup_mem ⟨0, zero_mem_chains_of_subvariety hY₁⟩ (bddAbove_chains_of_domain hBdd Y₁)
  rcases hm_mem with ⟨c, hmono, hc⟩
  let c' : Fin (m + 2) → Set (Fin n → ℝ) :=
    Fin.snoc c Y₂
  have hc'_mem : m + 1 ∈ chains L J₀ Γ Y₂ := by
    refine ⟨c', ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
          exfalso
          exact Nat.not_lt_of_ge (Fin.le_last j) hij
      | cast i₀ =>
          induction j using Fin.lastCases with
          | last =>
              simp only [c', Fin.snoc_castSucc, Fin.snoc_last]
              exact lt_of_le_of_lt (hc i₀).2 hss
          | cast j₀ =>
              simp only [c', Fin.snoc_castSucc]
              exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      induction i using Fin.lastCases with
      | last =>
          simp only [c', Fin.snoc_last]
          exact ⟨hY₂, Set.Subset.rfl⟩
      | cast i₀ =>
          simp only [c', Fin.snoc_castSucc]
          exact ⟨(hc i₀).1, (hc i₀).2.trans hss.1⟩
  have hle : m + 1 ≤ krullDimension L J₀ Γ Y₂ :=
    le_csSup (bddAbove_chains_of_domain hBdd Y₂) hc'_mem
  omega

theorem defect_le_of_special_superset {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)} {W S : Set (Fin n → ℝ)}
    (hS : Special L J₀ Γ S) (hWS : W ⊆ S) :
    defect L J₀ Γ W ≤ (krullDimension L J₀ Γ S : ℤ) - (krullDimension L J₀ Γ W : ℤ) := by
  unfold defect
  have hle :
      sInf {m | ∃ S', Special L J₀ Γ S' ∧ W ⊆ S' ∧ krullDimension L J₀ Γ S' = m} ≤
        krullDimension L J₀ Γ S :=
    Nat.sInf_le ⟨S, hS, hWS, rfl⟩
  omega

theorem defect_eq_of_isLeast_special {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (hBdd : BddAbove (chains L J₀ Γ (hermitianDomain L J₀)))
    {W T : Set (Fin n → ℝ)}
    (hLeast : IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} T) :
    defect L J₀ Γ W = (krullDimension L J₀ Γ T : ℤ) - (krullDimension L J₀ Γ W : ℤ) := by
  unfold defect
  have hle1 :
      sInf {m | ∃ S', Special L J₀ Γ S' ∧ W ⊆ S' ∧ krullDimension L J₀ Γ S' = m} ≤
        krullDimension L J₀ Γ T :=
    Nat.sInf_le ⟨T, hLeast.1.1, hLeast.1.2, rfl⟩
  have hmem :
      sInf {m | ∃ S', Special L J₀ Γ S' ∧ W ⊆ S' ∧ krullDimension L J₀ Γ S' = m} ∈
        {m | ∃ S', Special L J₀ Γ S' ∧ W ⊆ S' ∧ krullDimension L J₀ Γ S' = m} :=
    Nat.sInf_mem ⟨krullDimension L J₀ Γ T, T, hLeast.1.1, hLeast.1.2, rfl⟩
  rcases hmem with ⟨S', hS', hWS', hdim⟩
  have hTS' : T ⊆ S' := hLeast.2 ⟨hS', hWS'⟩
  have hle2 : krullDimension L J₀ Γ T ≤ krullDimension L J₀ Γ S' :=
    krullDimension_mono_of_bddAbove hBdd hTS'
  omega

theorem exists_optimal_superset_with_defect_le {n : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}
    {Γ : Subgroup (GL (Fin n) ℤ)}
    (hBdd : BddAbove (chains L J₀ Γ (hermitianDomain L J₀)))
    {V W : Set (Fin n → ℝ)} (hW : Subvariety L J₀ Γ W) (hWV : W ⊆ V) :
    ∃ Q, Optimal L J₀ Γ V Q ∧ W ⊆ Q ∧ defect L J₀ Γ Q ≤ defect L J₀ Γ W := by
  let 𝒜 : Set (Set (Fin n → ℝ)) :=
    {Y | Subvariety L J₀ Γ Y ∧ W ⊆ Y ∧ Y ⊆ V ∧ defect L J₀ Γ Y ≤ defect L J₀ Γ W}
  have hW𝒜 : W ∈ 𝒜 := ⟨hW, Set.Subset.rfl, hWV, le_rfl⟩
  let Dset : Set ℕ := (krullDimension L J₀ Γ) '' 𝒜
  have hDne : Dset.Nonempty := ⟨krullDimension L J₀ Γ W, W, hW𝒜, rfl⟩
  have hDbdd : BddAbove Dset := by
    refine ⟨krullDimension L J₀ Γ V, ?_⟩
    intro d ⟨Y, hY, hd⟩
    rw [← hd]
    exact krullDimension_mono_of_bddAbove hBdd hY.2.2.1
  rcases Nat.sSup_mem hDne hDbdd with ⟨Q, hQ𝒜, hQdim⟩
  refine ⟨Q, ⟨hQ𝒜.1, hQ𝒜.2.2.1, ?_⟩, hQ𝒜.2.1, hQ𝒜.2.2.2⟩
  intro W' hW' hQW' hW'V
  have hdim_lt : krullDimension L J₀ Γ Q < krullDimension L J₀ Γ W' :=
    krullDimension_lt_of_ssubset hBdd hQ𝒜.1 hW' hQW'
  have hnot : W' ∉ 𝒜 := by
    intro hW'𝒜
    have hle : krullDimension L J₀ Γ W' ≤ sSup Dset :=
      le_csSup hDbdd ⟨W', hW'𝒜, rfl⟩
    omega
  have hdef : ¬ (defect L J₀ Γ W' ≤ defect L J₀ Γ W) := by
    intro hle
    exact hnot ⟨hW', hQ𝒜.2.1.trans hQW'.1, hW'V, hle⟩
  have hQdef : defect L J₀ Γ Q ≤ defect L J₀ Γ W := hQ𝒜.2.2.2
  omega

/-- Under `BddAbove (chains L J₀ Γ (hermitianDomain L J₀))` alone (without Clauses 1 or 2 of
`WellDefined`), `LeastSpecial` and `OptFinite` imply `AtypFinite L J₀ Γ`. -/
theorem atypFinite_of_bddAbove_leastSpecial_optFinite {n : ℕ} {L : LieLattice n}
    {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)}
    (hBdd : BddAbove (chains L J₀ Γ (hermitianDomain L J₀)))
    (hLeast : ∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S)
    (hOptFin : ∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) :
    AtypFinite L J₀ Γ := by
  intro S V hS hV hVS
  refine ⟨{Q | Optimal L J₀ Γ V Q ∧ Atypical L J₀ Γ S V Q}, ?_,
    fun _ hQ => hQ.2, ?_⟩
  · exact (hOptFin V hV).subset fun _ hQ => hQ.1
  · intro W ⟨T, hT, _, hWmax, hdim⟩
    have hWsub : Subvariety L J₀ Γ W := hWmax.1.1
    have hWV : W ⊆ V := fun _ hx => (hWmax.1.2 hx).1
    have hWT : W ⊆ T := fun _ hx => (hWmax.1.2 hx).2
    rcases exists_optimal_superset_with_defect_le hBdd hWsub hWV with ⟨Q, hQopt, hWQ, hQdef⟩
    rcases hLeast Q hQopt.1 with ⟨TQ, hTQleast⟩
    have hAtypQ : Atypical L J₀ Γ S V Q := by
      refine ⟨TQ, hTQleast.1.1, hTQleast.2 ⟨hS, hQopt.2.1.trans hVS⟩, ?_, ?_⟩
      · refine ⟨⟨hQopt.1, fun _ hx => ⟨hQopt.2.1 hx, hTQleast.1.2 hx⟩⟩, ?_⟩
        intro Y ⟨hYsub, hYVT⟩ hQY
        by_contra hnot
        have hss : Q ⊂ Y := ⟨hQY, hnot⟩
        have hdef_lt : defect L J₀ Γ Q < defect L J₀ Γ Y :=
          hQopt.2.2 Y hYsub hss (fun _ hx => (hYVT hx).1)
        have hYdef :
            defect L J₀ Γ Y ≤
              (krullDimension L J₀ Γ TQ : ℤ) - (krullDimension L J₀ Γ Y : ℤ) :=
          defect_le_of_special_superset hTQleast.1.1 (fun _ hx => (hYVT hx).2)
        have hQeq :
            defect L J₀ Γ Q =
              (krullDimension L J₀ Γ TQ : ℤ) - (krullDimension L J₀ Γ Q : ℤ) :=
          defect_eq_of_isLeast_special hBdd hTQleast
        have hdimQY : krullDimension L J₀ Γ Q < krullDimension L J₀ Γ Y :=
          krullDimension_lt_of_ssubset hBdd hQopt.1 hYsub hss
        omega
      · have hWdef :
            defect L J₀ Γ W ≤
              (krullDimension L J₀ Γ T : ℤ) - (krullDimension L J₀ Γ W : ℤ) :=
          defect_le_of_special_superset hT hWT
        have hQeq :
            defect L J₀ Γ Q =
              (krullDimension L J₀ Γ TQ : ℤ) - (krullDimension L J₀ Γ Q : ℤ) :=
          defect_eq_of_isLeast_special hBdd hTQleast
        omega
    exact ⟨Q, ⟨hQopt, hAtypQ⟩, hWQ⟩

/-- Cross-file reduction theorem: `ZilberPinkHeights.PureShimuraBounds.ModelHeights` unconditionally
proves Clause 4 of `WellDefined` and `OptFinite`, implies `AtypFinite` from `BddAbove (chains ...)`
alone, and collapses `ZilberPinkConjecture.PureShimura.ZilberPink` strictly to the three base
geometric clauses (Clauses 1–3) of `WellDefined`. -/
theorem modelHeights_reduces_pureShimura_zilberPink_to_three_base_clauses
    (hmh : ModelHeights) :
    (∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
      J₀ ∈ periodPoints L → Arithmetic L J₀ Γ →
        (∀ W, Subvariety L J₀ Γ W → ∃ S, IsLeast {S | Special L J₀ Γ S ∧ W ⊆ S} S) ∧
        (∀ V, Subvariety L J₀ Γ V → {W | Optimal L J₀ Γ V W}.Finite) ∧
        (BddAbove (chains L J₀ Γ (hermitianDomain L J₀)) → AtypFinite L J₀ Γ)) ∧
    (PureShimura.ZilberPink ↔
      ∀ (n : ℕ) (L : LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
        J₀ ∈ periodPoints L → Arithmetic L J₀ Γ →
          (∀ J ∈ hermitianDomain L J₀,
            Subvariety L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ J}) ∧
          (∀ S, Special L J₀ Γ S → Subvariety L J₀ Γ S) ∧
          IsGreatest (chains L J₀ Γ (hermitianDomain L J₀)) (complexDimension L J₀)) := by
  refine ⟨?_, ?_⟩
  · intro n L J₀ Γ hJ₀ hArith
    have ⟨hLeast, hOptFin⟩ :=
      modelHeights_discharges_least_special_and_optFinite hmh L J₀ Γ hJ₀ hArith
    exact ⟨hLeast, hOptFin, fun hBdd =>
      atypFinite_of_bddAbove_leastSpecial_optFinite hBdd hLeast hOptFin⟩
  · refine ⟨fun hZP n L J₀ Γ hJ₀ hArith => ?_, fun hBase n L J₀ Γ hJ₀ hArith => ?_⟩
    · have hw := (hZP n L J₀ Γ hJ₀ hArith).1
      exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
    · have ⟨c1, c2, c3⟩ := hBase n L J₀ Γ hJ₀ hArith
      have ⟨hLeast, hOptFin⟩ :=
        modelHeights_discharges_least_special_and_optFinite hmh L J₀ Γ hJ₀ hArith
      have hBdd : BddAbove (chains L J₀ Γ (hermitianDomain L J₀)) := ⟨complexDimension L J₀, c3.2⟩
      exact ⟨⟨c1, c2, c3, hLeast⟩, hOptFin,
        atypFinite_of_bddAbove_leastSpecial_optFinite hBdd hLeast hOptFin⟩

end PureHeightToConjecture

/-! ## Verbatim OptimalSubvarieties, MixedShimura, and MixedShimuraBounds Definitions -/

namespace OptimalSubvarieties

open Matrix Complex

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section

variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (SpecialSet : Set A → Prop)

def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}

def Subvariety (W : Set A) : Prop :=
  Closed X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z

def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}

def krullDimension (W : Set A) : ℕ := sSup (chains X 𝓕 W)

def defect (W : Set A) : ℤ :=
  (sInf {n | ∃ S, SpecialSet S ∧ W ⊆ S ∧ krullDimension X 𝓕 S = n} : ℕ) -
    (krullDimension X 𝓕 W : ℤ)

def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 SpecialSet W < defect X 𝓕 SpecialSet W'

def Atypical (S V W : Set A) : Prop :=
  ∃ T, SpecialSet T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    krullDimension X 𝓕 V + krullDimension X 𝓕 T < krullDimension X 𝓕 W + krullDimension X 𝓕 S

def OptFinite : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 SpecialSet V W}.Finite

def AtypFinite : Prop :=
  ∀ S V, SpecialSet S → Subvariety X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical X 𝓕 SpecialSet S V Q) ∧ ∀ W, Atypical X 𝓕 SpecialSet S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def hull (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}

def ZilberPinkHolds (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety X 𝓕 (hull R {p})) ∧ (∀ W, Closed X 𝓕 W → hull R W = W) ∧
    (∀ S, SpecialSet S → Subvariety X 𝓕 S) ∧ IsGreatest (chains X 𝓕 X) N ∧
    ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | SpecialSet S ∧ W ⊆ S} S) ∧
  OptFinite X 𝓕 SpecialSet ∧ AtypFinite X 𝓕 SpecialSet

end

def exponentialCharacter (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)

def spanOver (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

end OptimalSubvarieties

namespace MixedShimura

open Matrix Complex PureShimura

variable {n : ℕ}

def cast (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def gradedPart (L : LieLattice n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) :
    Set (Fin n → R) :=
  {x | adjointMatrix L R (cast R w) *ᵥ x = (k : R) • x}

structure Datum (n : ℕ) where
  L : LieLattice n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : adjointMatrix L ℚ w * (adjointMatrix L ℚ w - 1) * (adjointMatrix L ℚ w - 2) = 0
  cen : ∀ x ∈ gradedPart L w ℚ 0, x ⬝ᵥ killingMatrix L ℚ *ᵥ w = 0 →
    ∀ s ∈ gradedPart L w ℚ 2, adjointMatrix L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ gradedPart L w ℚ 2

variable (D : Datum n)

def Pure (J : Fin n → ℝ) : Prop :=
  J ∈ gradedPart D.L D.w ℝ 0 ∧
  (∀ x ∈ gradedPart D.L D.w ℝ 0,
    (adjointMatrix D.L ℝ J ^ 3) *ᵥ x = -(adjointMatrix D.L ℝ J *ᵥ x) ∧
    (x ≠ 0 → x ⬝ᵥ killingMatrix D.L ℝ *ᵥ cast ℝ D.w = 0 →
      x ⬝ᵥ (killingMatrix D.L ℝ * (1 + (2 : ℝ) • adjointMatrix D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ gradedPart D.L D.w ℝ 1,
    ((4 : ℝ) • adjointMatrix D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ adjointMatrix D.L ℝ v *ᵥ adjointMatrix D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ gradedPart D.L D.w ℝ 2, adjointMatrix D.L ℝ J *ᵥ s = 0

def periodPoints : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, Pure D J ∧ v ∈ gradedPart D.L D.w ℝ 1 ∧ s ∈ gradedPart D.L D.w ℂ 2 ∧
    μ = ((1 + adjointMatrix D.L ℂ s) *
      (1 + adjointMatrix D.L ℝ v + (2 : ℝ)⁻¹ • adjointMatrix D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def hermitianDomain : Set (Fin n → ℂ) := connectedComponentIn (periodPoints D) μ₀

def complexDimension : ℕ := n - (adjointMatrix D.L ℂ μ₀ + 1).rank

abbrev FrameMatrix := Fin n → Fin (complexDimension D μ₀) → ℂ

def IsFrame (μ : Fin n → ℂ) (B : FrameMatrix D μ₀) : Prop :=
  μ ∈ hermitianDomain D μ₀ ∧
    (adjointMatrix D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧
    (Matrix.of B).rank = complexDimension D μ₀

def IsAut (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * adjointMatrix D.L ℝ x = adjointMatrix D.L ℝ (a *ᵥ x) * a) ∧
    (∀ s ∈ gradedPart D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' hermitianDomain D μ₀ = hermitianDomain D μ₀

def Arithmetic (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm (k : ℕ) (χ : Fin n → ℚ) (f : FrameMatrix D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IsFrame D μ₀ μ B}
  wt : ∀ μ B, IsFrame D μ₀ μ B →
    ∀ g : Matrix (Fin (complexDimension D μ₀)) (Fin (complexDimension D μ₀)) ℂ, g.det ≠ 0 →
      f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, IsFrame D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ gradedPart D.L D.w ℂ 2, ∀ μ B, IsFrame D μ₀ μ B →
    f ((1 + adjointMatrix D.L ℂ s)ᵀ * Matrix.of B) =
      OptimalSubvarieties.exponentialCharacter (cast ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, IsFrame D μ₀ μ B → ∃ C : ℝ, ∀ a, IsAut D μ₀ a →
    ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def forms : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, IsForm D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def OrbitEquivalent (μ μ' : Fin n → ℂ) : Prop :=
  ∃ γ ∈ Γ, ∃ s ∈ OptimalSubvarieties.spanOver ℂ (D.u : Set (Fin n → ℚ)),
    μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ

def domain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ hermitianDomain D μ₀ | μ ∈ OptimalSubvarieties.spanOver ℂ (U : Set (Fin n → ℚ))}

def Special (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) ∧
    D.u ≤ U ∧ (domain D μ₀ U).Nonempty ∧
    S = OptimalSubvarieties.hull (OrbitEquivalent D Γ) (domain D μ₀ U)

def ZilberPink : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)),
    μ₀ ∈ periodPoints D → Arithmetic D μ₀ Γ →
      OptimalSubvarieties.ZilberPinkHolds
        (hermitianDomain D μ₀) (forms D μ₀ Γ) (Special D μ₀ Γ) (OrbitEquivalent D Γ)
        (complexDimension D μ₀ - Module.finrank ℚ D.u)

end MixedShimura

namespace MixedShimuraBounds

open Matrix PureShimura MixedShimura

variable {n : ℕ}

def HeightAtMost (s : ℕ) (x : Fin n → ℚ) : Prop :=
  ∀ i, (x i).num.natAbs ≤ s ∧ (x i).den ≤ s

variable (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def Small (s : ℕ) : Prop :=
  n ≤ s ∧ (∀ i j k, |D.L.c i j k| ≤ s) ∧ HeightAtMost s D.w ∧
    D.u ≤ Submodule.span ℚ {x ∈ D.u | HeightAtMost s x}

def Index (s : ℕ) : Prop :=
  (∀ γ ∈ Γ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧
    ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧
      ∀ γ : GL (Fin n) ℤ, MixedShimura.IsAut D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) →
        ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def formsLe (δ : ℕ) : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ k ≤ δ, ∃ (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → MixedShimura.FrameMatrix D μ₀ → ℂ),
    (∀ χ ∈ s, HeightAtMost δ χ ∧ MixedShimura.IsForm D μ₀ Γ k χ (f χ) ∧
      ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def CutOutInWeight (δ : ℕ) (V : Set (Fin n → ℂ)) : Prop :=
  OptimalSubvarieties.Closed (MixedShimura.hermitianDomain D μ₀) (formsLe D μ₀ Γ δ) V

def OptimalWithin (V W : Set (Fin n → ℂ)) : Prop :=
  OptimalSubvarieties.Optimal
    (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ)
    (MixedShimura.Special D μ₀ Γ) V W

def Comp (W Z : Set (Fin n → ℂ)) : Prop :=
  Maximal
    (fun Y => OptimalSubvarieties.Subvariety
      (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) Y ∧ Y ⊆ Z) W

def OptimalBound (C : ℕ → ℕ) : Prop :=
  ∀ V, OptimalSubvarieties.Closed
      (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V →
    (∃ δ, CutOutInWeight D μ₀ Γ δ V) ∧
    ∀ δ, CutOutInWeight D μ₀ Γ δ V →
      {W | OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ C δ ∧
        ∀ W, OptimalWithin D μ₀ Γ V W → ∃ Z, CutOutInWeight D μ₀ Γ (C δ) Z ∧ Comp D μ₀ Γ W Z

def EffectiveBound : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
    μ₀ ∈ MixedShimura.periodPoints D → Small D s → Index D μ₀ Γ s →
      OptimalBound D μ₀ Γ fun δ => ack 26 (δ + s + 1)

end MixedShimuraBounds

namespace MixedShimuraBounds.Models

open Matrix PureShimura MixedShimura MvPolynomial

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop :=
  P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

def AlgebraicOfSize (R : ℕ) (η : ℂ) : Prop :=
  ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ))
  {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def cone (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure Model (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ MixedShimura.hermitianDomain D μ₀, ∃ k ≤ R,
    ∃ (χ : κ → Fin n → ℚ) (f : κ → MixedShimura.FrameMatrix D μ₀ → ℂ),
      (∀ i, HeightAtMost R (χ i) ∧ MixedShimura.IsForm D μ₀ Λ k (χ i) (f i)) ∧
        ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ cone θ (MixedShimura.hermitianDomain D μ₀)
  sep : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, ∀ μ' ∈ MixedShimura.hermitianDomain D μ₀,
    cone θ {μ} = cone θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, OptimalSubvarieties.Closed
      (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Λ) V →
    ∃ 𝒢 : Set (MvPolynomial κ ℂ),
      V = {μ ∈ MixedShimura.hermitianDomain D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone θ {μ}, eval x P = 0}
  eqn : ∃ ζ, AlgebraicOfSize R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ),
    (∀ P ∈ 𝓔 ∪ 𝓧, SizeAtMost R P) ∧ cone θ (MixedShimura.hermitianDomain D μ₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧
        ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, AlgebraicOfSize b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, SizeAtMost b P) ∧
    S = {μ ∈ MixedShimura.hermitianDomain D μ₀ |
      ∀ P ∈ 𝓔, ∀ x ∈ cone θ {μ}, aeval (fun o => o.elim η x) P = 0}

def Eqns (c : ℕ → ℕ) : Prop :=
  ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)),
    (∀ x ∈ U, ∀ y ∈ U, adjointMatrix D.L ℚ x *ᵥ y ∈ U) →
    U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost ω x} →
      CutOutOverIntegers D μ₀ θ (c ω)
        {μ | ∃ γ ∈ Λ, ∃ μ' ∈ MixedShimura.domain D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def HeightsAtMost (c : ℕ → ℕ) : Prop :=
  ∀ Γ, Λ ≤ Γ → MixedShimura.Arithmetic D μ₀ Γ → ∀ V b,
    OptimalSubvarieties.Closed
      (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V →
    CutOutOverIntegers D μ₀ θ b V →
      {W | OptimalWithin D μ₀ Γ V W}.Finite ∧ {W | OptimalWithin D μ₀ Γ V W}.ncard ≤ c b ∧
      ∀ W, OptimalWithin D μ₀ Γ V W → CutOutOverIntegers D μ₀ θ (c b) W

def ackermannBound (s : ℕ) : ℕ := ack 26 (s + 1)

def Heights : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (N s : ℕ),
    μ₀ ∈ MixedShimura.periodPoints D → Small D s → 0 < N → N ≤ s →
      ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ),
        Index D μ₀ Λ (ackermannBound s) ∧
        (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ Model D μ₀ Λ θ (ackermannBound s) ∧
        Eqns D μ₀ Λ θ (fun ω => ackermannBound (ω + s)) ∧
        HeightsAtMost D μ₀ Λ θ fun b => ackermannBound (b + s)

end MixedShimuraBounds.Models

/-- Verbatim top-level `Statement` of Alpöge's `ZilberPinkHeights.lean`. -/
def ZilberPinkHeightsStatement : Prop :=
  PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧
    MixedShimuraBounds.Models.Heights

/-- Verbatim top-level `Statement` of Alpöge's `ZilberPinkConjecture.lean`. -/
def ZilberPinkConjectureStatement : Prop :=
  PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧
    PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound

/-! ## Section 2: Mixed Shimura 3-Step Weight Grading, Unipotent Lie Automorphisms, and Hull Dichotomy -/

section MixedUnipotentAndHullDichotomy

open Matrix Complex PureShimura OptimalSubvarieties MixedShimura

/-- The base-changed weight operator `ad(w)` over any characteristic-zero field `R` satisfies
`W * (W - 1) * (W - 2) = 0`. -/
theorem weightMatrix_cubic_eq_zero {n : ℕ} (D : Datum n) (R : Type) [Field R] [CharZero R] :
    let W := adjointMatrix D.L R (MixedShimura.cast R D.w)
    W * (W - 1) * (W - (2 : R) • 1) = 0 := by
  intro W
  have hmapW : (adjointMatrix D.L ℚ D.w).map (Rat.castHom R) = W := by
    ext a b
    simp [W, adjointMatrix_apply, MixedShimura.cast]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom R) = 1 := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have h2 : (2 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom R) = (2 : R) • 1 := by
    have h2eq : (2 : Matrix (Fin n) (Fin n) ℚ) = 1 + 1 := one_add_one_eq_two.symm
    have hadd :
        ((1 + 1 : Matrix (Fin n) (Fin n) ℚ)).map (Rat.castHom R) =
          (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom R) +
            (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom R) := by
      ext a b
      by_cases h : a = b <;> simp [h]
    rw [h2eq, hadd, h1, two_smul]
  have hmul : ∀ A B : Matrix (Fin n) (Fin n) ℚ,
      (A * B).map (Rat.castHom R) = A.map (Rat.castHom R) * B.map (Rat.castHom R) := by
    intro A B
    ext a b
    simp [Matrix.mul_apply]
  have hsub : ∀ A B : Matrix (Fin n) (Fin n) ℚ,
      (A - B).map (Rat.castHom R) = A.map (Rat.castHom R) - B.map (Rat.castHom R) := by
    intro A B
    ext a b
    simp
  have hdeg := congr_arg (fun M : Matrix (Fin n) (Fin n) ℚ => M.map (Rat.castHom R)) D.deg
  rw [hmul, hmul, hsub, hsub, hmapW, h1, h2] at hdeg
  simpa using hdeg

/-- Lagrange projector onto `gradedPart D.L D.w R 0`. -/
def weightProj0 {n : ℕ} (D : Datum n) (R : Type) [Field R] (x : Fin n → R) : Fin n → R :=
  let W := adjointMatrix D.L R (MixedShimura.cast R D.w)
  ((2 : R)⁻¹ • ((W - 1) * (W - (2 : R) • 1))) *ᵥ x

/-- Lagrange projector onto `gradedPart D.L D.w R 1`. -/
def weightProj1 {n : ℕ} (D : Datum n) (R : Type) [Field R] (x : Fin n → R) : Fin n → R :=
  let W := adjointMatrix D.L R (MixedShimura.cast R D.w)
  (-(W * (W - (2 : R) • 1))) *ᵥ x

/-- Lagrange projector onto `gradedPart D.L D.w R 2`. -/
def weightProj2 {n : ℕ} (D : Datum n) (R : Type) [Field R] (x : Fin n → R) : Fin n → R :=
  let W := adjointMatrix D.L R (MixedShimura.cast R D.w)
  ((2 : R)⁻¹ • (W * (W - 1))) *ᵥ x

/-- Complete 3-step Mixed Shimura weight-grading decomposition: every vector `x : Fin n → R` over
any characteristic-zero field `R` decomposes as `x = P₀ x + P₁ x + P₂ x` with
`P_k x ∈ gradedPart D.L D.w R k`. -/
theorem mixed_weight_decomposition {n : ℕ} (D : Datum n) (R : Type) [Field R] [CharZero R]
    (x : Fin n → R) :
    weightProj0 D R x ∈ gradedPart D.L D.w R 0 ∧
    weightProj1 D R x ∈ gradedPart D.L D.w R 1 ∧
    weightProj2 D R x ∈ gradedPart D.L D.w R 2 ∧
    x = weightProj0 D R x + weightProj1 D R x + weightProj2 D R x := by
  set W : Matrix (Fin n) (Fin n) R := adjointMatrix D.L R (MixedShimura.cast R D.w)
  have hcub : W * (W - 1) * (W - (2 : R) • 1) = 0 := weightMatrix_cubic_eq_zero D R
  have h2ne : (2 : R) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · change W *ᵥ (((2 : R)⁻¹ • ((W - 1) * (W - (2 : R) • 1))) *ᵥ x) = ((0 : ℕ) : R) • _
    have hM : W * ((2 : R)⁻¹ • ((W - 1) * (W - (2 : R) • 1))) = 0 := by
      rw [mul_smul_comm, ← Matrix.mul_assoc, hcub, smul_zero]
    rw [mulVec_mulVec, hM, zero_mulVec, Nat.cast_zero, zero_smul]
  · change W *ᵥ ((-(W * (W - (2 : R) • 1))) *ᵥ x) = ((1 : ℕ) : R) • ((-(W * (W - (2 : R) • 1))) *ᵥ x)
    have hcomm1 : (W - 1) * W = W * (W - 1) := by
      rw [sub_mul, mul_sub, one_mul, mul_one]
    have hM : W * (-(W * (W - (2 : R) • 1))) - (-(W * (W - (2 : R) • 1))) = 0 := by
      have hEq :
          W * (-(W * (W - (2 : R) • 1))) - (-(W * (W - (2 : R) • 1))) =
            -(W * (W - 1) * (W - (2 : R) • 1)) := by
        calc
          W * (-(W * (W - (2 : R) • 1))) - (-(W * (W - (2 : R) • 1)))
              = -(W * (W * (W - (2 : R) • 1)) - 1 * (W * (W - (2 : R) • 1))) := by
                rw [mul_neg, one_mul]; abel
          _ = -(((W - 1) * W) * (W - (2 : R) • 1)) := by
                rw [← sub_mul, Matrix.mul_assoc]
          _ = -(W * (W - 1) * (W - (2 : R) • 1)) := by rw [hcomm1]
      rw [hEq, hcub, neg_zero]
    rw [mulVec_mulVec, Nat.cast_one, one_smul, ← sub_eq_zero, ← sub_mulVec, hM, zero_mulVec]
  · change W *ᵥ (((2 : R)⁻¹ • (W * (W - 1))) *ᵥ x) =
      ((2 : ℕ) : R) • (((2 : R)⁻¹ • (W * (W - 1))) *ᵥ x)
    have hcomm2 : W * (W * (W - 1)) = W * (W - 1) * W := by
      rw [mul_sub, mul_sub, mul_one, sub_mul, Matrix.mul_assoc]
    have hM : W * ((2 : R)⁻¹ • (W * (W - 1))) - (2 : R) • ((2 : R)⁻¹ • (W * (W - 1))) = 0 := by
      have hEq :
          W * ((2 : R)⁻¹ • (W * (W - 1))) - (2 : R) • ((2 : R)⁻¹ • (W * (W - 1))) =
            (2 : R)⁻¹ • (W * (W - 1) * (W - (2 : R) • 1)) := by
        rw [mul_smul_comm, smul_comm (2 : R) (2 : R)⁻¹, ← smul_sub, hcomm2]
        congr 1
        symm
        rw [mul_sub, mul_smul_comm, mul_one]
      rw [hEq, hcub, smul_zero]
    have hcast2 : ((2 : ℕ) : R) = (2 : R) := Nat.cast_two
    rw [mulVec_mulVec, hcast2, ← sub_eq_zero, ← smul_mulVec, ← sub_mulVec, hM, zero_mulVec]
  · simp only [weightProj0, weightProj1, weightProj2]
    have hsum :
        (2 : R)⁻¹ • ((W - 1) * (W - (2 : R) • 1)) + -(W * (W - (2 : R) • 1)) +
          (2 : R)⁻¹ • (W * (W - 1)) = 1 := by
      have hexp1 : (W - 1) * (W - (2 : R) • 1) = W * W - (3 : R) • W + (2 : R) • 1 := by
        rw [sub_mul, one_mul, mul_sub, mul_smul_comm, mul_one]
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hexp2 : W * (W - (2 : R) • 1) = W * W - (2 : R) • W := by
        rw [mul_sub, mul_smul_comm, mul_one]
      have hexp3 : W * (W - 1) = W * W - W := by
        rw [mul_sub, mul_one]
      rw [hexp1, hexp2, hexp3]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      field_simp [h2ne]
      ring
    rw [← add_mulVec, ← add_mulVec, hsum, one_mulVec]

/-- Direct-sum independence of `gradedPart 0`, `gradedPart 1`, and `gradedPart 2`. -/
theorem gradedPart_direct_sum_zero {n : ℕ} (D : Datum n) (R : Type) [Field R] [CharZero R]
    {x₀ x₁ x₂ : Fin n → R}
    (h0 : x₀ ∈ gradedPart D.L D.w R 0)
    (h1 : x₁ ∈ gradedPart D.L D.w R 1)
    (h2 : x₂ ∈ gradedPart D.L D.w R 2)
    (hsum : x₀ + x₁ + x₂ = 0) :
    x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 := by
  set W : Matrix (Fin n) (Fin n) R := adjointMatrix D.L R (MixedShimura.cast R D.w)
  have hx0 : W *ᵥ x₀ = 0 := by simpa [gradedPart, W] using h0
  have hx1 : W *ᵥ x₁ = x₁ := by simpa [gradedPart, W] using h1
  have hx2 : W *ᵥ x₂ = (2 : R) • x₂ := by
    change W *ᵥ x₂ = ((2 : ℕ) : R) • x₂ at h2
    simpa [Nat.cast_two] using h2
  have hW1 : x₁ + (2 : R) • x₂ = 0 := by
    have h := congr_arg (W *ᵥ ·) hsum
    simpa [mulVec_add, mulVec_zero, hx0, hx1, hx2] using h
  have hW2 : x₁ + (4 : R) • x₂ = 0 := by
    have h := congr_arg (W *ᵥ ·) hW1
    rw [mulVec_add, mulVec_smul, hx1, hx2, mulVec_zero, smul_smul] at h
    norm_num at h
    exact h
  have h2ne : (2 : R) ≠ 0 := two_ne_zero
  have hx2_zero : x₂ = 0 := by
    ext i
    have a1 := congr_fun hW1 i
    have a2 := congr_fun hW2 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at a1 a2
    have hsub : (2 : R) * x₂ i = 0 := by
      calc
        (2 : R) * x₂ i = (x₁ i + 4 * x₂ i) - (x₁ i + 2 * x₂ i) := by ring
        _ = 0 := by rw [a2, a1, sub_zero]
    exact (mul_eq_zero.mp hsub).resolve_left h2ne
  have hx1_zero : x₁ = 0 := by
    simpa [hx2_zero] using hW1
  have hx0_zero : x₀ = 0 := by
    simpa [hx1_zero, hx2_zero] using hsum
  exact ⟨hx0_zero, hx1_zero, hx2_zero⟩

/-- Every weight space `gradedPart D.L D.w R k` with `3 ≤ k` vanishes identically. -/
theorem gradedPart_eq_zero_of_three_le {n : ℕ} (D : Datum n) (R : Type) [Field R] [CharZero R]
    {k : ℕ} (hk : 3 ≤ k) {x : Fin n → R} (hx : x ∈ gradedPart D.L D.w R k) :
    x = 0 := by
  set W : Matrix (Fin n) (Fin n) R := adjointMatrix D.L R (MixedShimura.cast R D.w)
  have hcub : W * (W - 1) * (W - (2 : R) • 1) = 0 := weightMatrix_cubic_eq_zero D R
  have hWx : W *ᵥ x = (k : R) • x := hx
  have h1 : (W - (2 : R) • 1) *ᵥ x = ((k : R) - 2) • x := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hWx, sub_smul]
  have h2 : (W - 1) *ᵥ ((W - (2 : R) • 1) *ᵥ x) = (((k : R) - 1) * ((k : R) - 2)) • x := by
    rw [h1, mulVec_smul, sub_mulVec, one_mulVec, hWx]
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h3 :
      ((k : R) * (((k : R) - 1) * ((k : R) - 2))) • x = 0 := by
    calc
      ((k : R) * (((k : R) - 1) * ((k : R) - 2))) • x
          = W *ᵥ ((W - 1) *ᵥ ((W - (2 : R) • 1) *ᵥ x)) := by
            rw [h2, mulVec_smul, hWx, smul_smul, mul_comm]
      _ = (W * (W - 1) * (W - (2 : R) • 1)) *ᵥ x := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hcub, zero_mulVec]
  have hc0 : (k : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : (k : R) - 1 ≠ 0 := by
    have hk1 : ((k - 1 : ℕ) : R) = (k : R) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← hk1]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hc2 : (k : R) - 2 ≠ 0 := by
    have hk2 : ((k - 2 : ℕ) : R) = (k : R) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_two]
    rw [← hk2]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hprod_ne : (k : R) * (((k : R) - 1) * ((k : R) - 2)) ≠ 0 :=
    mul_ne_zero hc0 (mul_ne_zero hc1 hc2)
  exact (smul_eq_zero.mp h3).resolve_left hprod_ne

theorem gradedPart_zero_mem {n : ℕ} (L : LieLattice n) (w : Fin n → ℚ)
    (R : Type) [Field R] (k : ℕ) :
    (0 : Fin n → R) ∈ gradedPart L w R k := by
  change adjointMatrix L R (MixedShimura.cast R w) *ᵥ 0 = (k : R) • 0
  simp

theorem gradedPart_add_mem {n : ℕ} (L : LieLattice n) (w : Fin n → ℚ)
    (R : Type) [Field R] {k : ℕ} {x y : Fin n → R}
    (hx : x ∈ gradedPart L w R k) (hy : y ∈ gradedPart L w R k) :
    x + y ∈ gradedPart L w R k := by
  change adjointMatrix L R (MixedShimura.cast R w) *ᵥ (x + y) = (k : R) • (x + y)
  rw [mulVec_add, hx, hy, smul_add]

theorem gradedPart_neg_mem {n : ℕ} (L : LieLattice n) (w : Fin n → ℚ)
    (R : Type) [Field R] {k : ℕ} {x : Fin n → R}
    (hx : x ∈ gradedPart L w R k) :
    -x ∈ gradedPart L w R k := by
  change adjointMatrix L R (MixedShimura.cast R w) *ᵥ (-x) = (k : R) • (-x)
  rw [mulVec_neg, hx, smul_neg]

theorem gradedPart_smul_mem {n : ℕ} (L : LieLattice n) (w : Fin n → ℚ)
    (R : Type) [Field R] {k : ℕ} (c : R) {x : Fin n → R}
    (hx : x ∈ gradedPart L w R k) :
    c • x ∈ gradedPart L w R k := by
  change adjointMatrix L R (MixedShimura.cast R w) *ᵥ (c • x) = (k : R) • (c • x)
  rw [mulVec_smul, hx, smul_comm]

/-- Jacobi weight additivity: `[gradedPart j, gradedPart k] ⊆ gradedPart (j + k)`. -/
theorem gradedPart_mulVec_add {n : ℕ} (L : LieLattice n) (w : Fin n → ℚ)
    (R : Type) [Field R] {j k : ℕ} {x y : Fin n → R}
    (hx : x ∈ gradedPart L w R j) (hy : y ∈ gradedPart L w R k) :
    adjointMatrix L R x *ᵥ y ∈ gradedPart L w R (j + k) := by
  set W : Matrix (Fin n) (Fin n) R := adjointMatrix L R (MixedShimura.cast R w)
  have hcomm :
      W * adjointMatrix L R x =
        adjointMatrix L R x * W + adjointMatrix L R (W *ᵥ x) := by
    have h := adjointMatrix_commutator L R (MixedShimura.cast R w) x
    change W * adjointMatrix L R x - adjointMatrix L R x * W = adjointMatrix L R (W *ᵥ x) at h
    rw [← h]
    abel
  change W *ᵥ (adjointMatrix L R x *ᵥ y) = ((j + k : ℕ) : R) • (adjointMatrix L R x *ᵥ y)
  calc
    W *ᵥ (adjointMatrix L R x *ᵥ y)
        = (W * adjointMatrix L R x) *ᵥ y := by rw [mulVec_mulVec]
    _ = (adjointMatrix L R x * W + adjointMatrix L R (W *ᵥ x)) *ᵥ y := by rw [hcomm]
    _ = adjointMatrix L R x *ᵥ (W *ᵥ y) + adjointMatrix L R (W *ᵥ x) *ᵥ y := by
          rw [add_mulVec, ← mulVec_mulVec]
    _ = adjointMatrix L R x *ᵥ ((k : R) • y) + adjointMatrix L R ((j : R) • x) *ᵥ y := by
          rw [hy, hx]
    _ = ((j + k : ℕ) : R) • (adjointMatrix L R x *ᵥ y) := by
          rw [mulVec_smul, adjointMatrix_smul, smul_mulVec, ← add_smul, Nat.cast_add, add_comm]

/-- Mapping any vector `x` by `ad(s)` for `s ∈ gradedPart 2` lands inside `gradedPart 2` and kills
`gradedPart 1` and `gradedPart 2`. -/
theorem adjointMatrix_gradedTwo_mulVec_mem_two {n : ℕ} (D : Datum n)
    (R : Type) [Field R] [CharZero R]
    {s : Fin n → R} (hs : s ∈ gradedPart D.L D.w R 2) (x : Fin n → R) :
    adjointMatrix D.L R s *ᵥ x ∈ gradedPart D.L D.w R 2 := by
  obtain ⟨h0, h1, h2, hdecomp⟩ := mixed_weight_decomposition D R x
  have hs0 : adjointMatrix D.L R s *ᵥ weightProj0 D R x ∈ gradedPart D.L D.w R 2 := by
    simpa using gradedPart_mulVec_add D.L D.w R hs h0
  have hs1 : adjointMatrix D.L R s *ᵥ weightProj1 D R x = 0 :=
    gradedPart_eq_zero_of_three_le D R (by omega : 3 ≤ 2 + 1)
      (gradedPart_mulVec_add D.L D.w R hs h1)
  have hs2 : adjointMatrix D.L R s *ᵥ weightProj2 D R x = 0 :=
    gradedPart_eq_zero_of_three_le D R (by omega : 3 ≤ 2 + 2)
      (gradedPart_mulVec_add D.L D.w R hs h2)
  rw [hdecomp, mulVec_add, mulVec_add, hs1, hs2, add_zero, add_zero]
  exact hs0

/-- Product vanishing of weight-2 adjoint operators: for any `s₁, s₂ ∈ gradedPart 2`,
`ad(s₁) * ad(s₂) = 0` (in particular `ad(s)^2 = 0` and `(1 + ad(s)) * (1 - ad(s)) = 1`). -/
theorem adjointMatrix_mul_eq_zero_of_gradedPart_two {n : ℕ} (D : Datum n)
    (R : Type) [Field R] [CharZero R]
    {s₁ s₂ : Fin n → R}
    (hs₁ : s₁ ∈ gradedPart D.L D.w R 2) (hs₂ : s₂ ∈ gradedPart D.L D.w R 2) :
    adjointMatrix D.L R s₁ * adjointMatrix D.L R s₂ = 0 := by
  have hvec : ∀ x : Fin n → R, (adjointMatrix D.L R s₁ * adjointMatrix D.L R s₂) *ᵥ x = 0 := by
    intro x
    rw [← mulVec_mulVec]
    have hx2 : adjointMatrix D.L R s₂ *ᵥ x ∈ gradedPart D.L D.w R 2 :=
      adjointMatrix_gradedTwo_mulVec_mem_two D R hs₂ x
    exact gradedPart_eq_zero_of_three_le D R (by omega : 3 ≤ 2 + 2)
      (gradedPart_mulVec_add D.L D.w R hs₁ hx2)
  ext i j
  have hij := congr_fun (hvec (Pi.single j 1)) i
  simpa [mulVec, dotProduct, Pi.single_apply] using hij

/-- Cube-nilpotency of weight-1 adjoint operators: for any `v ∈ gradedPart 1`, `ad(v)^3 = 0`. -/
theorem adjointMatrix_pow_three_eq_zero_of_gradedPart_one {n : ℕ} (D : Datum n)
    (R : Type) [Field R] [CharZero R]
    {v : Fin n → R} (hv : v ∈ gradedPart D.L D.w R 1) :
    adjointMatrix D.L R v ^ 3 = 0 := by
  have hvec : ∀ x : Fin n → R, (adjointMatrix D.L R v ^ 3) *ᵥ x = 0 := by
    intro x
    obtain ⟨h0, h1, h2, hdecomp⟩ := mixed_weight_decomposition D R x
    have hstep : ∀ {k : ℕ} {y : Fin n → R}, y ∈ gradedPart D.L D.w R k →
        (adjointMatrix D.L R v ^ 3) *ᵥ y ∈ gradedPart D.L D.w R (1 + (1 + (1 + k))) := by
      intro k y hy
      have hy1 := gradedPart_mulVec_add D.L D.w R hv hy
      have hy2 := gradedPart_mulVec_add D.L D.w R hv hy1
      have hy3 := gradedPart_mulVec_add D.L D.w R hv hy2
      have hpow :
          (adjointMatrix D.L R v ^ 3) *ᵥ y =
            adjointMatrix D.L R v *ᵥ (adjointMatrix D.L R v *ᵥ (adjointMatrix D.L R v *ᵥ y)) := by
        rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
      rwa [hpow]
    have z0 : (adjointMatrix D.L R v ^ 3) *ᵥ weightProj0 D R x = 0 :=
      gradedPart_eq_zero_of_three_le D R (by omega) (hstep h0)
    have z1 : (adjointMatrix D.L R v ^ 3) *ᵥ weightProj1 D R x = 0 :=
      gradedPart_eq_zero_of_three_le D R (by omega) (hstep h1)
    have z2 : (adjointMatrix D.L R v ^ 3) *ᵥ weightProj2 D R x = 0 :=
      gradedPart_eq_zero_of_three_le D R (by omega) (hstep h2)
    rw [hdecomp, mulVec_add, mulVec_add, z0, z1, z2, add_zero, add_zero]
  ext i j
  have hij := congr_fun (hvec (Pi.single j 1)) i
  simpa [mulVec, dotProduct, Pi.single_apply] using hij

theorem unipotent_gradedTwo_mul {n : ℕ} (D : Datum n) (R : Type) [Field R] [CharZero R]
    {s₁ s₂ : Fin n → R}
    (hs₁ : s₁ ∈ gradedPart D.L D.w R 2) (hs₂ : s₂ ∈ gradedPart D.L D.w R 2) :
    (1 + adjointMatrix D.L R s₁) * (1 + adjointMatrix D.L R s₂) =
      1 + adjointMatrix D.L R (s₁ + s₂) := by
  rw [add_mul, one_mul, mul_add, mul_one,
    adjointMatrix_mul_eq_zero_of_gradedPart_two D R hs₁ hs₂, add_zero, adjointMatrix_add]
  abel

theorem unipotent_gradedTwo_mul_inv {n : ℕ} (D : Datum n) (R : Type) [Field R] [CharZero R]
    {s : Fin n → R} (hs : s ∈ gradedPart D.L D.w R 2) :
    (1 + adjointMatrix D.L R s) * (1 - adjointMatrix D.L R s) = 1 ∧
    (1 - adjointMatrix D.L R s) * (1 + adjointMatrix D.L R s) = 1 := by
  have hneg : -s ∈ gradedPart D.L D.w R 2 := gradedPart_neg_mem D.L D.w R hs
  have h1 := unipotent_gradedTwo_mul D R hs hneg
  have h2 := unipotent_gradedTwo_mul D R hneg hs
  rw [adjointMatrix_neg, ← sub_eq_add_neg, add_neg_cancel, adjointMatrix_zero, add_zero] at h1
  rw [adjointMatrix_neg, ← sub_eq_add_neg, neg_add_cancel, adjointMatrix_zero, add_zero] at h2
  exact ⟨h1, h2⟩

/-- Exact unipotent Lie-automorphism conjugation: for any `s ∈ gradedPart 2` and any `x`,
`(1 + ad(s)) * ad(x) * (1 - ad(s)) = ad((1 + ad(s)) *ᵥ x)`. -/
theorem unipotent_gradedTwo_conj_adjoint {n : ℕ} (D : Datum n)
    (R : Type) [Field R] [CharZero R]
    {s : Fin n → R} (hs : s ∈ gradedPart D.L D.w R 2) (x : Fin n → R) :
    (1 + adjointMatrix D.L R s) * adjointMatrix D.L R x * (1 - adjointMatrix D.L R s) =
      adjointMatrix D.L R ((1 + adjointMatrix D.L R s) *ᵥ x) := by
  set S : Matrix (Fin n) (Fin n) R := adjointMatrix D.L R s
  set X : Matrix (Fin n) (Fin n) R := adjointMatrix D.L R x
  have hcomm : S * X - X * S = adjointMatrix D.L R (S *ᵥ x) :=
    adjointMatrix_commutator D.L R s x
  have hSX : X * S = S * X - adjointMatrix D.L R (S *ᵥ x) := by
    rw [← hcomm]
    abel
  have hSx2 : S *ᵥ x ∈ gradedPart D.L D.w R 2 :=
    adjointMatrix_gradedTwo_mulVec_mem_two D R hs x
  have hSS : S * S = 0 :=
    adjointMatrix_mul_eq_zero_of_gradedPart_two D R hs hs
  have hS_adSx : S * adjointMatrix D.L R (S *ᵥ x) = 0 :=
    adjointMatrix_mul_eq_zero_of_gradedPart_two D R hs hSx2
  have hSXS : S * X * S = 0 := by
    calc
      S * X * S = S * (X * S) := by rw [Matrix.mul_assoc]
      _ = S * (S * X - adjointMatrix D.L R (S *ᵥ x)) := by rw [hSX]
      _ = (S * S) * X - S * adjointMatrix D.L R (S *ᵥ x) := by
            rw [mul_sub, Matrix.mul_assoc]
      _ = 0 := by rw [hSS, zero_mul, hS_adSx, sub_zero]
  have hexp : (1 + S) * X * (1 - S) = X + (S * X - X * S) - S * X * S := by
    rw [add_mul, one_mul, mul_sub, mul_one, add_mul]
    abel
  rw [hexp, hcomm, hSXS, sub_zero, add_mulVec, one_mulVec, adjointMatrix_add]

theorem spanOver_u_subset_gradedPart_two {n : ℕ} (D : Datum n) :
    (spanOver ℂ (D.u : Set (Fin n → ℚ)) : Set (Fin n → ℂ)) ⊆
      gradedPart D.L D.w ℂ 2 := by
  let M : Submodule ℂ (Fin n → ℂ) :=
    { carrier := gradedPart D.L D.w ℂ 2
      add_mem' := fun hx hy => gradedPart_add_mem D.L D.w ℂ hx hy
      zero_mem' := gradedPart_zero_mem D.L D.w ℂ 2
      smul_mem' := fun c _ hx => gradedPart_smul_mem D.L D.w ℂ c hx }
  change (Submodule.span ℂ ((fun (b : Fin n → ℚ) i => (b i : ℂ)) '' (D.u : Set (Fin n → ℚ))) :
      Set (Fin n → ℂ)) ⊆ (M : Set (Fin n → ℂ))
  rw [SetLike.coe_subset_coe, Submodule.span_le]
  rintro _ ⟨b, hb, rfl⟩
  have hb2 : b ∈ gradedPart D.L D.w ℚ 2 := D.low hb
  change adjointMatrix D.L ℂ (MixedShimura.cast ℂ D.w) *ᵥ (fun i => (b i : ℂ)) =
    ((2 : ℕ) : ℂ) • (fun i => (b i : ℂ))
  ext a
  have hba := congr_fun hb2 a
  have hcast := congr_arg (Rat.cast : ℚ → ℂ) hba
  simpa [mulVec, dotProduct, adjointMatrix_apply, MixedShimura.cast] using hcast

theorem isAut_complex_conj_and_fix_two {n : ℕ} {D : Datum n} {μ₀ : Fin n → ℂ}
    {a : Matrix (Fin n) (Fin n) ℝ} (ha : MixedShimura.IsAut D μ₀ a) :
    (∀ z : Fin n → ℂ,
      a.map ofReal * adjointMatrix D.L ℂ z =
        adjointMatrix D.L ℂ (a.map ofReal *ᵥ z) * a.map ofReal) ∧
    (∀ s ∈ gradedPart D.L D.w ℂ 2, a.map ofReal *ᵥ s = s) ∧
    (∀ s ∈ gradedPart D.L D.w ℂ 2,
      a.map ofReal * (1 + adjointMatrix D.L ℂ s) =
        (1 + adjointMatrix D.L ℂ s) * a.map ofReal) := by
  have hreal_conj : ∀ x : Fin n → ℝ,
      a.map ofReal * adjointMatrix D.L ℂ (fun i => (x i : ℂ)) =
        adjointMatrix D.L ℂ (a.map ofReal *ᵥ (fun i => (x i : ℂ))) * a.map ofReal := by
    intro x
    ext p q
    have h0 := congr_arg (fun M : Matrix (Fin n) (Fin n) ℝ => (M p q : ℂ)) (ha.2.1 x)
    simpa [Matrix.mul_apply, mulVec, dotProduct, adjointMatrix_apply] using h0
  have hconj : ∀ z : Fin n → ℂ,
      a.map ofReal * adjointMatrix D.L ℂ z =
        adjointMatrix D.L ℂ (a.map ofReal *ᵥ z) * a.map ofReal := by
    intro z
    let zr : Fin n → ℝ := fun i => (z i).re
    let zi : Fin n → ℝ := fun i => (z i).im
    have hz : z = (fun i => (zr i : ℂ)) + I • (fun i => (zi i : ℂ)) := by
      ext i
      simp [zr, zi, mul_comm I]
    rw [hz, adjointMatrix_add, adjointMatrix_smul, mul_add, mul_smul_comm,
      hreal_conj zr, hreal_conj zi, mulVec_add, mulVec_smul,
      adjointMatrix_add, adjointMatrix_smul, add_mul, smul_mul_assoc]
  have hfix : ∀ s ∈ gradedPart D.L D.w ℂ 2, a.map ofReal *ᵥ s = s := by
    intro s hs
    let sr : Fin n → ℝ := fun i => (s i).re
    let si : Fin n → ℝ := fun i => (s i).im
    have hsr : sr ∈ gradedPart D.L D.w ℝ 2 := by
      ext p
      have hp := congr_arg Complex.re (congr_fun hs p)
      simpa [sr, mulVec, dotProduct, adjointMatrix_apply, MixedShimura.cast] using hp
    have hsi : si ∈ gradedPart D.L D.w ℝ 2 := by
      ext p
      have hp := congr_arg Complex.im (congr_fun hs p)
      simpa [si, mulVec, dotProduct, adjointMatrix_apply, MixedShimura.cast] using hp
    have har := ha.2.2.1 sr hsr
    have hai := ha.2.2.1 si hsi
    have hsdecomp : s = (fun i => (sr i : ℂ)) + I • (fun i => (si i : ℂ)) := by
      ext i
      simp [sr, si, mul_comm I]
    have hmap_vec : ∀ x : Fin n → ℝ,
        a.map ofReal *ᵥ (fun i => (x i : ℂ)) = fun i => ((a *ᵥ x) i : ℂ) := by
      intro x
      ext p
      simp [mulVec, dotProduct]
    rw [hsdecomp, mulVec_add, mulVec_smul, hmap_vec sr, hmap_vec si, har, hai]
  refine ⟨hconj, hfix, ?_⟩
  intro s hs
  rw [mul_add, mul_one, add_mul, one_mul, hconj s, hfix s hs]

theorem intCast_complex_eq_ofReal_intCast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    M.map (Int.cast : ℤ → ℂ) = (M.map (Int.cast : ℤ → ℝ)).map ofReal := by
  ext i j
  simp

theorem gl_int_complex_mul {n : ℕ} (γ₁ γ₂ : GL (Fin n) ℤ) :
    ((γ₁ * γ₂).1.map (Int.cast : ℤ → ℂ)) =
      γ₁.1.map (Int.cast : ℤ → ℂ) * γ₂.1.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

theorem gl_int_complex_one {n : ℕ} :
    ((1 : GL (Fin n) ℤ).1.map (Int.cast : ℤ → ℂ)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Under `Arithmetic D μ₀ Γ`, `OrbitEquivalent D Γ` is an equivalence relation on `Fin n → ℂ`. -/
theorem orbitEquivalent_equivalence {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hArith : MixedShimura.Arithmetic D μ₀ Γ) :
    Equivalence (OrbitEquivalent D Γ) where
  refl μ := by
    refine ⟨1, Γ.one_mem, 0, Submodule.zero_mem _, ?_⟩
    rw [gl_int_complex_one, adjointMatrix_zero, add_zero, one_mul, one_mulVec]
  symm := by
    rintro μ μ' ⟨γ, hγ, s, hs, rfl⟩
    have hs2 : s ∈ gradedPart D.L D.w ℂ 2 := spanOver_u_subset_gradedPart_two D hs
    refine ⟨γ⁻¹, Γ.inv_mem hγ, -s, Submodule.neg_mem _ hs, ?_⟩
    have hinvγ :
        (γ⁻¹).1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ) = 1 := by
      rw [← gl_int_complex_mul, inv_mul_cancel, gl_int_complex_one]
    have hinvS :
        (1 + adjointMatrix D.L ℂ (-s)) * (1 + adjointMatrix D.L ℂ s) = 1 := by
      rw [adjointMatrix_neg, ← sub_eq_add_neg]
      exact (unipotent_gradedTwo_mul_inv D ℂ hs2).2
    have hcommγ :
        (1 + adjointMatrix D.L ℂ (-s)) * γ.1.map (Int.cast : ℤ → ℂ) =
          γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ (-s)) := by
      rw [intCast_complex_eq_ofReal_intCast]
      exact ((isAut_complex_conj_and_fix_two (hArith.1 γ hγ)).2.2 (-s)
        (gradedPart_neg_mem D.L D.w ℂ hs2)).symm
    calc
      μ = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ μ := by rw [one_mulVec]
      _ = (((γ⁻¹).1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ)) *
            ((1 + adjointMatrix D.L ℂ (-s)) * (1 + adjointMatrix D.L ℂ s))) *ᵥ μ := by
          rw [hinvγ, hinvS, one_mul]
      _ = (((γ⁻¹).1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ (-s))) *
            (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s))) *ᵥ μ := by
          have hmat :
              ((γ⁻¹).1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ)) *
                ((1 + adjointMatrix D.L ℂ (-s)) * (1 + adjointMatrix D.L ℂ s)) =
              ((γ⁻¹).1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ (-s))) *
                (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) := by
            calc
              ((γ⁻¹).1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ)) *
                  ((1 + adjointMatrix D.L ℂ (-s)) * (1 + adjointMatrix D.L ℂ s))
                  = (γ⁻¹).1.map (Int.cast : ℤ → ℂ) *
                      ((γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ (-s))) *
                        (1 + adjointMatrix D.L ℂ s)) := by
                    simp only [Matrix.mul_assoc]
              _ = (γ⁻¹).1.map (Int.cast : ℤ → ℂ) *
                    (((1 + adjointMatrix D.L ℂ (-s)) * γ.1.map (Int.cast : ℤ → ℂ)) *
                      (1 + adjointMatrix D.L ℂ s)) := by
                    rw [← hcommγ]
              _ = ((γ⁻¹).1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ (-s))) *
                    (γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) := by
                    simp only [Matrix.mul_assoc]
          rw [hmat]
      _ = ((γ⁻¹).1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ (-s))) *ᵥ
            ((γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ) := by
          rw [← mulVec_mulVec]
  trans := by
    rintro μ₁ μ₂ μ₃ ⟨γ₁, hγ₁, s₁, hs₁, rfl⟩ ⟨γ₂, hγ₂, s₂, hs₂, rfl⟩
    have hs₁2 : s₁ ∈ gradedPart D.L D.w ℂ 2 := spanOver_u_subset_gradedPart_two D hs₁
    have hs₂2 : s₂ ∈ gradedPart D.L D.w ℂ 2 := spanOver_u_subset_gradedPart_two D hs₂
    refine ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, s₂ + s₁, Submodule.add_mem _ hs₂ hs₁, ?_⟩
    have hcomm :
        (1 + adjointMatrix D.L ℂ s₂) * γ₁.1.map (Int.cast : ℤ → ℂ) =
          γ₁.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s₂) := by
      rw [intCast_complex_eq_ofReal_intCast]
      exact ((isAut_complex_conj_and_fix_two (hArith.1 γ₁ hγ₁)).2.2 s₂ hs₂2).symm
    rw [mulVec_mulVec, gl_int_complex_mul]
    have hmat :
        (γ₂.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s₂)) *
          (γ₁.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s₁)) =
        (γ₂.1.map (Int.cast : ℤ → ℂ) * γ₁.1.map (Int.cast : ℤ → ℂ)) *
          (1 + adjointMatrix D.L ℂ (s₂ + s₁)) := by
      calc
        (γ₂.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s₂)) *
            (γ₁.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s₁))
            = γ₂.1.map (Int.cast : ℤ → ℂ) *
                (((1 + adjointMatrix D.L ℂ s₂) * γ₁.1.map (Int.cast : ℤ → ℂ)) *
                  (1 + adjointMatrix D.L ℂ s₁)) := by
              simp only [Matrix.mul_assoc]
        _ = γ₂.1.map (Int.cast : ℤ → ℂ) *
              ((γ₁.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s₂)) *
                (1 + adjointMatrix D.L ℂ s₁)) := by
              rw [hcomm]
        _ = (γ₂.1.map (Int.cast : ℤ → ℂ) * γ₁.1.map (Int.cast : ℤ → ℂ)) *
              ((1 + adjointMatrix D.L ℂ s₂) * (1 + adjointMatrix D.L ℂ s₁)) := by
              simp only [Matrix.mul_assoc]
        _ = (γ₂.1.map (Int.cast : ℤ → ℂ) * γ₁.1.map (Int.cast : ℤ → ℂ)) *
              (1 + adjointMatrix D.L ℂ (s₂ + s₁)) := by
              rw [unipotent_gradedTwo_mul D ℂ hs₂2 hs₁2]
    rw [hmat]

/-- Unipotent weight-2 translations preserve `MixedShimura.periodPoints D`. -/
theorem periodPoints_mem_of_unipotent_gradedTwo {n : ℕ} (D : Datum n)
    {s' : Fin n → ℂ} (hs' : s' ∈ gradedPart D.L D.w ℂ 2)
    {μ : Fin n → ℂ} (hμ : μ ∈ MixedShimura.periodPoints D) :
    (1 + adjointMatrix D.L ℂ s') *ᵥ μ ∈ MixedShimura.periodPoints D := by
  rcases hμ with ⟨J, v, s, hJ, hv, hs, rfl⟩
  refine ⟨J, v, s' + s, hJ, hv, gradedPart_add_mem D.L D.w ℂ hs' hs, ?_⟩
  rw [mulVec_mulVec, ← Matrix.mul_assoc, unipotent_gradedTwo_mul D ℂ hs' hs]

/-- Continuous path connectivity along `τ ↦ (1 + ad(τ • s')) *ᵥ μ` proves that every weight-2
unipotent translation preserves the connected component `MixedShimura.hermitianDomain D μ₀`. -/
theorem hermitianDomain_mem_of_unipotent_gradedTwo {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ)
    {s' : Fin n → ℂ} (hs' : s' ∈ gradedPart D.L D.w ℂ 2)
    {μ : Fin n → ℂ} (hμ : μ ∈ MixedShimura.hermitianDomain D μ₀) :
    (1 + adjointMatrix D.L ℂ s') *ᵥ μ ∈ MixedShimura.hermitianDomain D μ₀ := by
  have hμ_per : μ ∈ MixedShimura.periodPoints D :=
    connectedComponentIn_subset (MixedShimura.periodPoints D) μ₀ hμ
  let g : ℝ → (Fin n → ℂ) := fun τ => (1 + adjointMatrix D.L ℂ ((τ : ℂ) • s')) *ᵥ μ
  have hg_cont : Continuous g := by
    refine continuous_pi fun a => ?_
    have hformula :
        (fun τ : ℝ => g τ a) =
          fun τ : ℝ =>
            ∑ b : Fin n,
              ((1 : Matrix (Fin n) (Fin n) ℂ) a b +
                ∑ i : Fin n, ((τ : ℂ) * s' i) * (D.L.c i a b : ℂ)) * μ b := by
      funext τ
      simp [g, mulVec, dotProduct, adjointMatrix_apply]
    rw [hformula]
    refine continuous_finsetSum Finset.univ fun b _ => ?_
    refine Continuous.mul ?_ continuous_const
    refine Continuous.add continuous_const ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact Continuous.mul
      (Continuous.mul Complex.continuous_ofReal continuous_const) continuous_const
  have hconn : IsConnected (g '' Set.Icc (0 : ℝ) 1) :=
    (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).image g hg_cont.continuousOn
  have h0mem : μ ∈ g '' Set.Icc (0 : ℝ) 1 := by
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    simp [g, adjointMatrix_zero]
  have h1mem : (1 + adjointMatrix D.L ℂ s') *ᵥ μ ∈ g '' Set.Icc (0 : ℝ) 1 := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    simp [g]
  have hsub : g '' Set.Icc (0 : ℝ) 1 ⊆ MixedShimura.periodPoints D := by
    rintro _ ⟨τ, _, rfl⟩
    exact periodPoints_mem_of_unipotent_gradedTwo D
      (gradedPart_smul_mem D.L D.w ℂ (τ : ℂ) hs') hμ_per
  have hcomp_μ :
      (1 + adjointMatrix D.L ℂ s') *ᵥ μ ∈
        connectedComponentIn (MixedShimura.periodPoints D) μ :=
    hconn.isPreconnected.subset_connectedComponentIn h0mem hsub h1mem
  have heq :
      connectedComponentIn (MixedShimura.periodPoints D) μ =
        connectedComponentIn (MixedShimura.periodPoints D) μ₀ :=
    (connectedComponentIn_eq hμ).symm
  rwa [heq] at hcomp_μ

/-- Under `Arithmetic D μ₀ Γ`, `OrbitEquivalent D Γ` preserves `MixedShimura.hermitianDomain D μ₀`. -/
theorem hermitianDomain_mem_of_orbitEquivalent {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hArith : MixedShimura.Arithmetic D μ₀ Γ)
    {μ μ' : Fin n → ℂ} (hμ : μ ∈ MixedShimura.hermitianDomain D μ₀)
    (horb : OrbitEquivalent D Γ μ μ') :
    μ' ∈ MixedShimura.hermitianDomain D μ₀ := by
  rcases horb with ⟨γ, hγ, s, hs, rfl⟩
  have h1 : (1 + adjointMatrix D.L ℂ s) *ᵥ μ ∈ MixedShimura.hermitianDomain D μ₀ :=
    hermitianDomain_mem_of_unipotent_gradedTwo D μ₀ (spanOver_u_subset_gradedPart_two D hs) hμ
  rw [← mulVec_mulVec, intCast_complex_eq_ofReal_intCast]
  have hdom_eq := (hArith.1 γ hγ).2.2.2
  rw [← hdom_eq]
  exact ⟨(1 + adjointMatrix D.L ℂ s) *ᵥ μ, h1, rfl⟩

/-- Frame transport under `MixedShimura.IsAut` and weight-2 unipotent translations: if `(μ, B)` is a
Mixed Shimura frame and `μ' = (γ * (1 + ad(s))) *ᵥ μ`, then
`B' = (((γ⁻¹)ᵀ * (1 - ad(s))ᵀ) * B)` is a Mixed Shimura frame at `μ'`. -/
theorem isFrame_transport {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hArith : MixedShimura.Arithmetic D μ₀ Γ)
    {μ : Fin n → ℂ} {B : MixedShimura.FrameMatrix D μ₀}
    (hB : MixedShimura.IsFrame D μ₀ μ B)
    {γ : GL (Fin n) ℤ} (hγ : γ ∈ Γ)
    {s : Fin n → ℂ} (hs : s ∈ gradedPart D.L D.w ℂ 2) :
    MixedShimura.IsFrame D μ₀
      ((γ.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s)) *ᵥ μ)
      (fun i j =>
        ((((γ⁻¹).1.map (Int.cast : ℤ → ℂ))ᵀ *
          ((1 : Matrix (Fin n) (Fin n) ℂ) - adjointMatrix D.L ℂ s)ᵀ) *
          Matrix.of B) i j) := by
  set γC : Matrix (Fin n) (Fin n) ℂ := γ.1.map (Int.cast : ℤ → ℂ)
  set γiC : Matrix (Fin n) (Fin n) ℂ := (γ⁻¹).1.map (Int.cast : ℤ → ℂ)
  set U : Matrix (Fin n) (Fin n) ℂ := 1 + adjointMatrix D.L ℂ s
  set Ui : Matrix (Fin n) (Fin n) ℂ := 1 - adjointMatrix D.L ℂ s
  have hγ_inv1 : γiC * γC = 1 := by
    change (γ⁻¹).1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ) = 1
    rw [← gl_int_complex_mul, inv_mul_cancel, gl_int_complex_one]
  have hγ_inv2 : γC * γiC = 1 := by
    change γ.1.map (Int.cast : ℤ → ℂ) * (γ⁻¹).1.map (Int.cast : ℤ → ℂ) = 1
    rw [← gl_int_complex_mul, mul_inv_cancel, gl_int_complex_one]
  have hU_inv : U * Ui = 1 ∧ Ui * U = 1 := unipotent_gradedTwo_mul_inv D ℂ hs
  have hcomm_γi :
      γiC * Ui = Ui * γiC := by
    have hneg : -s ∈ gradedPart D.L D.w ℂ 2 := gradedPart_neg_mem D.L D.w ℂ hs
    have hUi_eq : Ui = 1 + adjointMatrix D.L ℂ (-s) := by
      simp [Ui, adjointMatrix_neg, sub_eq_add_neg]
    rw [hUi_eq]
    change (γ⁻¹).1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ (-s)) =
      (1 + adjointMatrix D.L ℂ (-s)) * (γ⁻¹).1.map (Int.cast : ℤ → ℂ)
    rw [intCast_complex_eq_ofReal_intCast]
    exact (isAut_complex_conj_and_fix_two (hArith.1 γ⁻¹ (Γ.inv_mem hγ))).2.2 (-s) hneg
  set P : Matrix (Fin n) (Fin n) ℂ := γiCᵀ * Uiᵀ
  set Q : Matrix (Fin n) (Fin n) ℂ := (γC * U)ᵀ
  have hQP : Q * P = 1 := by
    calc
      Q * P = (Uᵀ * γCᵀ) * (γiCᵀ * Uiᵀ) := by simp [Q, P, transpose_mul]
      _ = Uᵀ * (γCᵀ * γiCᵀ) * Uiᵀ := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (γiC * γC)ᵀ * Uiᵀ := by rw [← transpose_mul]
      _ = Uᵀ * Uiᵀ := by rw [hγ_inv1, transpose_one, mul_one]
      _ = (Ui * U)ᵀ := by rw [← transpose_mul]
      _ = 1 := by rw [hU_inv.2, transpose_one]
  have hPQ : P * Q = 1 := by
    have hP_eq : P = (γiC * Ui)ᵀ := by
      rw [hcomm_γi, transpose_mul]
    calc
      P * Q = (γiC * Ui)ᵀ * (γC * U)ᵀ := by rw [hP_eq]
      _ = ((γC * U) * (γiC * Ui))ᵀ := by rw [← transpose_mul]
      _ = ((γC * U) * (Ui * γiC))ᵀ := by rw [hcomm_γi]
      _ = (γC * (U * Ui) * γiC)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_inv.1, mul_one, hγ_inv2, transpose_one]
  have had_μ' :
      adjointMatrix D.L ℂ ((γC * U) *ᵥ μ) = (γC * U) * adjointMatrix D.L ℂ μ * (Ui * γiC) := by
    have h1 := unipotent_gradedTwo_conj_adjoint D ℂ hs μ
    have h2 :
        γC * adjointMatrix D.L ℂ (U *ᵥ μ) =
          adjointMatrix D.L ℂ (γC *ᵥ (U *ᵥ μ)) * γC := by
      change γ.1.map (Int.cast : ℤ → ℂ) * adjointMatrix D.L ℂ (U *ᵥ μ) =
        adjointMatrix D.L ℂ (γ.1.map (Int.cast : ℤ → ℂ) *ᵥ (U *ᵥ μ)) *
          γ.1.map (Int.cast : ℤ → ℂ)
      rw [intCast_complex_eq_ofReal_intCast]
      exact (isAut_complex_conj_and_fix_two (hArith.1 γ hγ)).1 (U *ᵥ μ)
    have h3 :
        adjointMatrix D.L ℂ (γC *ᵥ (U *ᵥ μ)) =
          γC * adjointMatrix D.L ℂ (U *ᵥ μ) * γiC := by
      calc
        adjointMatrix D.L ℂ (γC *ᵥ (U *ᵥ μ))
            = adjointMatrix D.L ℂ (γC *ᵥ (U *ᵥ μ)) * (γC * γiC) := by rw [hγ_inv2, mul_one]
        _ = (adjointMatrix D.L ℂ (γC *ᵥ (U *ᵥ μ)) * γC) * γiC := by rw [Matrix.mul_assoc]
        _ = γC * adjointMatrix D.L ℂ (U *ᵥ μ) * γiC := by rw [← h2]
    rw [← mulVec_mulVec, h3, ← h1]
    simp only [U, Ui, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : U *ᵥ μ ∈ MixedShimura.hermitianDomain D μ₀ :=
      hermitianDomain_mem_of_unipotent_gradedTwo D μ₀ hs hB.1
    rw [← mulVec_mulVec]
    change γ.1.map (Int.cast : ℤ → ℂ) *ᵥ (U *ᵥ μ) ∈ MixedShimura.hermitianDomain D μ₀
    rw [intCast_complex_eq_ofReal_intCast, ← (hArith.1 γ hγ).2.2.2]
    exact ⟨U *ᵥ μ, h1, rfl⟩
  · have hof : Matrix.of (fun i j => (P * Matrix.of B) i j) = P * Matrix.of B := rfl
    rw [hof, had_μ']
    have htr : ((γC * U) * adjointMatrix D.L ℂ μ * (Ui * γiC))ᵀ =
        P * (adjointMatrix D.L ℂ μ)ᵀ * Q := by
      simp [P, Q, transpose_mul, Matrix.mul_assoc]
    rw [htr]
    calc
      (P * (adjointMatrix D.L ℂ μ)ᵀ * Q) * (P * Matrix.of B)
          = P * (adjointMatrix D.L ℂ μ)ᵀ * (Q * P) * Matrix.of B := by
            simp only [Matrix.mul_assoc]
      _ = P * ((adjointMatrix D.L ℂ μ)ᵀ * Matrix.of B) := by
            rw [hQP, mul_one, Matrix.mul_assoc]
      _ = -(P * Matrix.of B) := by rw [hB.2.1, Matrix.mul_neg]
  · have hof : Matrix.of (fun i j => (P * Matrix.of B) i j) = P * Matrix.of B := rfl
    rw [hof]
    have hdetP : IsUnit P.det := by
      refine isUnit_iff_exists_inv.mpr ⟨Q.det, ?_⟩
      rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    rw [Matrix.rank_mul_eq_right_of_isUnit_det P (Matrix.of B) hdetP]
    exact hB.2.2

/-- Existence of a Mixed Shimura frame is invariant under `OrbitEquivalent D Γ`. -/
theorem exists_isFrame_iff_of_orbitEquivalent {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hArith : MixedShimura.Arithmetic D μ₀ Γ)
    {μ μ' : Fin n → ℂ} (horb : OrbitEquivalent D Γ μ μ') :
    (∃ B, MixedShimura.IsFrame D μ₀ μ B) ↔ (∃ B', MixedShimura.IsFrame D μ₀ μ' B') := by
  refine ⟨fun ⟨B, hB⟩ => ?_, fun ⟨B', hB'⟩ => ?_⟩
  · rcases horb with ⟨γ, hγ, s, hs, rfl⟩
    exact ⟨_, isFrame_transport D μ₀ Γ hArith hB hγ (spanOver_u_subset_gradedPart_two D hs)⟩
  · have hsymm := (orbitEquivalent_equivalence D μ₀ Γ hArith).symm horb
    rcases hsymm with ⟨γ, hγ, s, hs, rfl⟩
    exact ⟨_, isFrame_transport D μ₀ Γ hArith hB' hγ (spanOver_u_subset_gradedPart_two D hs)⟩

theorem cast_dotProduct_spanOver_eq {n : ℕ} {U : Submodule ℚ (Fin n → ℚ)}
    {χ χ' : Fin n → ℚ} (hχ : ∀ x ∈ U, χ ⬝ᵥ x = χ' ⬝ᵥ x)
    {s : Fin n → ℂ} (hs : s ∈ spanOver ℂ (U : Set (Fin n → ℚ))) :
    MixedShimura.cast ℂ χ ⬝ᵥ s = MixedShimura.cast ℂ χ' ⬝ᵥ s := by
  let Lsub : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {z | MixedShimura.cast ℂ χ ⬝ᵥ z = MixedShimura.cast ℂ χ' ⬝ᵥ z}
      add_mem' := by
        intro z₁ z₂ hz₁ hz₂
        change MixedShimura.cast ℂ χ ⬝ᵥ (z₁ + z₂) = MixedShimura.cast ℂ χ' ⬝ᵥ (z₁ + z₂)
        rw [dotProduct_add, dotProduct_add, hz₁, hz₂]
      zero_mem' := by
        change MixedShimura.cast ℂ χ ⬝ᵥ 0 = MixedShimura.cast ℂ χ' ⬝ᵥ 0
        simp
      smul_mem' := by
        intro c z hz
        change MixedShimura.cast ℂ χ ⬝ᵥ (c • z) = MixedShimura.cast ℂ χ' ⬝ᵥ (c • z)
        rw [dotProduct_smul, dotProduct_smul, hz] }
  have hle : spanOver ℂ (U : Set (Fin n → ℚ)) ≤ Lsub := by
    rw [spanOver, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change MixedShimura.cast ℂ χ ⬝ᵥ (fun i => (x i : ℂ)) =
      MixedShimura.cast ℂ χ' ⬝ᵥ (fun i => (x i : ℂ))
    have hrat := congr_arg (Rat.cast : ℚ → ℂ) (hχ x hx)
    simpa [dotProduct, MixedShimura.cast] using hrat
  exact hle hs

/-- Zero-locus invariance of Mixed Shimura forms across framed `OrbitEquivalent` points. -/
theorem forms_zero_iff_of_framed_orbitEquivalent {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hArith : MixedShimura.Arithmetic D μ₀ Γ)
    {F : (Fin n → ℂ) → ℂ} (hF : F ∈ MixedShimura.forms D μ₀ Γ)
    {μ μ' : Fin n → ℂ} (horb : OrbitEquivalent D Γ μ μ')
    (hfr : ∃ B, MixedShimura.IsFrame D μ₀ μ B) :
    F μ = 0 ↔ F μ' = 0 := by
  have hstep :
      ∀ {ν ν' : Fin n → ℂ}, OrbitEquivalent D Γ ν ν' →
        (∃ B, MixedShimura.IsFrame D μ₀ ν B) → F ν = 0 → F ν' = 0 := by
    intro ν ν' hνν' ⟨B, hB⟩ hFν
    rcases hF with ⟨k, S, f, hSf, hFzero⟩
    rcases hνν' with ⟨γ₁, hγ₁, s₁, hs₁, rfl⟩
    have hs₁2 : s₁ ∈ gradedPart D.L D.w ℂ 2 := spanOver_u_subset_gradedPart_two D hs₁
    let B₁ : MixedShimura.FrameMatrix D μ₀ :=
      fun i j =>
        (((1 : Matrix (Fin n) (Fin n) ℂ) - adjointMatrix D.L ℂ s₁)ᵀ * Matrix.of B) i j
    have hB₁ : MixedShimura.IsFrame D μ₀ ((1 + adjointMatrix D.L ℂ s₁) *ᵥ ν) B₁ := by
      have htr := isFrame_transport D μ₀ Γ hArith hB Γ.one_mem hs₁2
      simpa [B₁, gl_int_complex_one] using htr
    let B' : MixedShimura.FrameMatrix D μ₀ :=
      fun i j => (((γ₁⁻¹).1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B₁) i j
    have hB' :
        MixedShimura.IsFrame D μ₀
          ((γ₁.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s₁)) *ᵥ ν) B' := by
      have htr := isFrame_transport D μ₀ Γ hArith hB₁ hγ₁ (gradedPart_zero_mem D.L D.w ℂ 2)
      have hB'eq :
          (fun i j =>
            ((((γ₁⁻¹).1.map (Int.cast : ℤ → ℂ))ᵀ *
              ((1 : Matrix (Fin n) (Fin n) ℂ) -
                adjointMatrix D.L ℂ (0 : Fin n → ℂ))ᵀ) * Matrix.of B₁) i j) = B' := by
        funext i j
        simp [B']
      have hμ'eq :
          (γ₁.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ (0 : Fin n → ℂ))) *ᵥ
            ((1 + adjointMatrix D.L ℂ s₁) *ᵥ ν) =
          (γ₁.1.map (Int.cast : ℤ → ℂ) * (1 + adjointMatrix D.L ℂ s₁)) *ᵥ ν := by
        rw [adjointMatrix_zero, add_zero, mul_one, mulVec_mulVec]
      rwa [hB'eq, hμ'eq] at htr
    have hf_trans : ∀ χ ∈ S,
        f χ B' = exponentialCharacter (MixedShimura.cast ℂ χ ⬝ᵥ (-s₁)) * f χ B := by
      intro χ hχ
      have hform : MixedShimura.IsForm D μ₀ Γ k χ (f χ) := (hSf χ hχ).1
      have hinv := hform.inv (γ₁⁻¹) (Γ.inv_mem hγ₁)
        ((1 + adjointMatrix D.L ℂ s₁) *ᵥ ν) B₁ hB₁
      have hB'_mat : ((γ₁⁻¹).1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B₁ = B' := rfl
      rw [hB'_mat] at hinv
      rw [hinv]
      have hneg1 : -s₁ ∈ gradedPart D.L D.w ℂ 2 := gradedPart_neg_mem D.L D.w ℂ hs₁2
      have hind := hform.index (-s₁) hneg1 ν B hB
      have hB₁_mat : (1 + adjointMatrix D.L ℂ (-s₁))ᵀ * Matrix.of B = B₁ := by
        have hsub_eq :
            (1 : Matrix (Fin n) (Fin n) ℂ) + adjointMatrix D.L ℂ (-s₁) =
              (1 : Matrix (Fin n) (Fin n) ℂ) - adjointMatrix D.L ℂ s₁ := by
          rw [adjointMatrix_neg, ← sub_eq_add_neg]
        rw [hsub_eq]
        rfl
      rwa [hB₁_mat] at hind
    have hsum_B : ∑ χ ∈ S, f χ B = 0 := (hFzero ν B hB).mp hFν
    refine (hFzero _ B' hB').mpr ?_
    by_cases hS : S.Nonempty
    · rcases hS with ⟨χ₀, hχ₀⟩
      have hneg_span : -s₁ ∈ spanOver ℂ (D.u : Set (Fin n → ℚ)) :=
        Submodule.neg_mem _ hs₁
      have hsum_eq :
          ∑ χ ∈ S, f χ B' =
            exponentialCharacter (MixedShimura.cast ℂ χ₀ ⬝ᵥ (-s₁)) * ∑ χ ∈ S, f χ B := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ hχ => ?_
        rw [hf_trans χ hχ]
        have hdot :
            MixedShimura.cast ℂ χ ⬝ᵥ (-s₁) = MixedShimura.cast ℂ χ₀ ⬝ᵥ (-s₁) :=
          cast_dotProduct_spanOver_eq ((hSf χ hχ).2 χ₀ hχ₀) hneg_span
        rw [hdot]
      rw [hsum_eq, hsum_B, mul_zero]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
  exact ⟨hstep horb hfr,
    hstep ((orbitEquivalent_equivalence D μ₀ Γ hArith).symm horb)
      ((exists_isFrame_iff_of_orbitEquivalent D μ₀ Γ hArith horb).mp hfr)⟩

/-- Exact iff dichotomy for Clause 2 (`∀ W, Closed W → hull (OrbitEquivalent D Γ) W = W`) of
`OptimalSubvarieties.ZilberPinkHolds` in the Mixed Shimura setting:
Clause 2 holds if and only if every pair of distinct `OrbitEquivalent D Γ` points in
`hermitianDomain D μ₀` lies in the frame-admitting locus `{μ | ∃ B, IsFrame D μ₀ μ B}`. -/
theorem mixedShimura_closed_hull_invariance_iff {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ)
    (Γ : Subgroup (GL (Fin n) ℤ)) (hArith : MixedShimura.Arithmetic D μ₀ Γ) :
    (∀ W, OptimalSubvarieties.Closed
        (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) W →
      OptimalSubvarieties.hull (OrbitEquivalent D Γ) W = W) ↔
    (∀ μ₁ ∈ MixedShimura.hermitianDomain D μ₀,
      ∀ μ₂ ∈ MixedShimura.hermitianDomain D μ₀,
        OrbitEquivalent D Γ μ₁ μ₂ → μ₁ ≠ μ₂ →
          ∃ B, MixedShimura.IsFrame D μ₀ μ₁ B) := by
  refine ⟨fun hhull μ₁ hμ₁ μ₂ _ horb hne => ?_, fun hframed W hW => ?_⟩
  · by_contra hno1
    have hno2 : ¬ ∃ B, MixedShimura.IsFrame D μ₀ μ₂ B := by
      intro h2
      exact hno1 ((exists_isFrame_iff_of_orbitEquivalent D μ₀ Γ hArith horb).mpr h2)
    classical
    let Fsep : (Fin n → ℂ) → ℂ := fun μ => if μ = μ₂ then 1 else 0
    have hFsep_mem : Fsep ∈ MixedShimura.forms D μ₀ Γ := by
      refine ⟨0, ∅, fun _ _ => 0, by simp, ?_⟩
      intro μ B hB
      have hμ_ne : μ ≠ μ₂ := by
        intro hEq
        subst hEq
        exact hno2 ⟨B, hB⟩
      simp [Fsep, hμ_ne]
    let Wsep : Set (Fin n → ℂ) :=
      {μ ∈ MixedShimura.hermitianDomain D μ₀ | ∀ f ∈ ({Fsep} : Set ((Fin n → ℂ) → ℂ)), f μ = 0}
    have hWsep_closed :
        OptimalSubvarieties.Closed
          (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) Wsep :=
      ⟨{Fsep}, Set.singleton_subset_iff.mpr hFsep_mem, rfl⟩
    have hμ₁_mem : μ₁ ∈ Wsep := by
      refine ⟨hμ₁, ?_⟩
      intro f hf
      rw [Set.mem_singleton_iff.mp hf]
      simp [Fsep, hne]
    have hμ₂_hull : μ₂ ∈ OptimalSubvarieties.hull (OrbitEquivalent D Γ) Wsep :=
      ⟨μ₁, hμ₁_mem, horb⟩
    rw [hhull Wsep hWsep_closed] at hμ₂_hull
    have h10 : Fsep μ₂ = 0 := hμ₂_hull.2 Fsep (Set.mem_singleton Fsep)
    simp [Fsep] at h10
  · rcases hW with ⟨T, hT, rfl⟩
    apply Set.Subset.antisymm
    · rintro μ₂ ⟨μ₁, ⟨hμ₁_dom, hμ₁_zero⟩, horb⟩
      have hμ₂_dom : μ₂ ∈ MixedShimura.hermitianDomain D μ₀ :=
        hermitianDomain_mem_of_orbitEquivalent D μ₀ Γ hArith hμ₁_dom horb
      by_cases hEq : μ₁ = μ₂
      · subst hEq
        exact ⟨hμ₁_dom, hμ₁_zero⟩
      · have hfr : ∃ B, MixedShimura.IsFrame D μ₀ μ₁ B :=
          hframed μ₁ hμ₁_dom μ₂ hμ₂_dom horb hEq
        refine ⟨hμ₂_dom, fun f hf => ?_⟩
        exact (forms_zero_iff_of_framed_orbitEquivalent
          D μ₀ Γ hArith (hT hf) horb hfr).mp (hμ₁_zero f hf)
    · intro μ hμ
      exact ⟨μ, hμ, (orbitEquivalent_equivalence D μ₀ Γ hArith).refl μ⟩

/-- Unconditional discharge of Clause 2 of `OptimalSubvarieties.ZilberPinkHolds` whenever every
point of `MixedShimura.hermitianDomain D μ₀` admits a frame. -/
theorem mixedShimura_closed_hull_eq_self_of_every_point_framed {n : ℕ}
    (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))
    (hArith : MixedShimura.Arithmetic D μ₀ Γ)
    (hframes : ∀ μ ∈ MixedShimura.hermitianDomain D μ₀, ∃ B, MixedShimura.IsFrame D μ₀ μ B) :
    ∀ W, OptimalSubvarieties.Closed
        (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) W →
      OptimalSubvarieties.hull (OrbitEquivalent D Γ) W = W :=
  (mixedShimura_closed_hull_invariance_iff D μ₀ Γ hArith).mpr
    (fun μ₁ hμ₁ _ _ _ _ => hframes μ₁ hμ₁)

end MixedUnipotentAndHullDichotomy

end TruthMines.ZilberPinkHeightsAndShimuraBarriers
