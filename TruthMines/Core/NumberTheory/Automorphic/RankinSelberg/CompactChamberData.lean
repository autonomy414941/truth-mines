/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.ChamberRowTest
public import TruthMines.Core.NumberTheory.Automorphic.CompactInvariants.Exactness
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WeilQuotient
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite right-compact data for arbitrary Whittaker and Schwartz tests

There are finitely many simultaneous data even for nonspherical
integrands. The entire integer profile of the row test has only finitely
many nonconstant coordinates, by the uniform central cutoffs.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix Filter NumberField Topology Representation _root_.MeasureTheory
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Whittaker Finset

/-- All fibers of a locally constant map on a compact open set give
one finite measurable partition, which can be used for any function
of its data (including the absolute value of a complex test). -/
theorem finite_fiber_setIntegral {A B E : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Set A) (hSo : IsOpen S) (hSc : IsCompact S)
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (f : S → B) (hf : IsLocallyConstant f) :
    ∃ F : Finset B, (∀ b, b ∈ F ↔ b ∈ Set.range f) ∧
      ∀ (g : A → E) (h : B → E),
        (∀ x : S, g x.val = h (f x)) →
        IntegrableOn g S μ ∧
        (∫ x in S, g x ∂μ) =
          ∑ b ∈ F, μ.real (Subtype.val '' (f ⁻¹' {b})) • h b := by
  classical
  let _ : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  let F := hf.range_finite.toFinset
  have hF (b : B) : b ∈ F ↔ b ∈ Set.range f := Set.Finite.mem_toFinset _
  let T (b : B) : Set A := Subtype.val '' (f ⁻¹' {b})
  have hT (b : B) : MeasurableSet (T b) :=
    (hSo.isOpenEmbedding_subtypeVal.isOpenMap _ (hf {b})).measurableSet
  have hsub (b : B) : T b ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hfinite (b : B) : μ (T b) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (hsub b)) hSc.measure_lt_top).ne
  have hdis : Set.Pairwise (F : Set B) (fun b c => Disjoint (T b) (T c)) := by
    intro b hb c hc hbc
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy : x = y := Subtype.ext he.symm
    apply hbc
    exact ((Set.mem_singleton_iff.mp hx).symm.trans ((congrArg f hxy).trans
      (Set.mem_singleton_iff.mp hy)))
  have hunion : (⋃ b ∈ F, T b) = S := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, _, hb⟩ := Set.mem_iUnion₂.mp ha
      exact hsub b hb
    · intro ha
      let x : S := ⟨a, ha⟩
      exact Set.mem_iUnion₂.mpr ⟨f x, (hF _).2 ⟨x, rfl⟩, ⟨x, rfl, rfl⟩⟩
  refine ⟨F, hF, fun g h hg => ?_⟩
  have he (b : B) : Set.EqOn g (fun _ => h b) (T b) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hg x).trans (congrArg h (Set.mem_singleton_iff.mp hx))
  have hi (b : B) : IntegrableOn g (T b) μ :=
    (integrableOn_const (C := h b) (hfinite b)).congr_fun (he b).symm (hT b)
  refine ⟨?_, ?_⟩
  · rw [← hunion]
    exact integrableOn_finset_iUnion.2 fun b _ => hi b
  · change (∫ x in S, g x ∂μ) = ∑ b ∈ F, μ.real (T b) • h b
    conv_lhs => rw [← hunion]
    rw [integral_biUnion_finset F (fun b _ => hT b) hdis (fun b _ => hi b)]
    refine sum_congr rfl fun b _ => ?_
    rw [setIntegral_congr_fun (hT b) (he b), setIntegral_const]

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)
local notation "G" => FinitePlaceGL (n+1) v
local notation "K₀" => finitePlaceIntegralSubgroup (n+1) v

/-- The complete integer central profile of the true matrix-row test. -/
noncomputable def chamberRowProfile (Φ : (Fin (n+1) → Fv) → ℂ) (k : K₀) : ℤ → ℂ :=
  fun b => Φ (((v.uniformizer ^ b : Fvˣ).val) • lastMatrixRow k.val)

theorem isLocallyConstant_chamberRowProfile (Φ : (Fin (n+1) → Fv) → ℂ)
    (hΦ : IsLocallyConstant Φ) (hΦc : HasCompactSupport Φ) :
    IsLocallyConstant (chamberRowProfile v Φ) := by
  classical
  let S := lastMatrixRow '' (K₀ : Set G)
  have hS : IsCompact S := (finitePlaceIntegralSubgroup_isCompact (n+1) v).image
    continuous_lastMatrixRow
  have hn : S.Nonempty := ⟨lastMatrixRow (1 : G), ⟨1, (finitePlaceIntegralSubgroup (n+1) v).one_mem, rfl⟩⟩
  have h0 : 0 ∉ S := by
    rintro ⟨g, _, hg⟩
    exact lastMatrixRow_ne_zero g hg
  obtain ⟨L, U, hLU, hlo, hhi⟩ := exists_chamberRowTest_cutoffs v Φ hΦ hΦc S hS hn h0
  have hmem (k : K₀) : lastMatrixRow k.val ∈ S := ⟨k.val, k.property, rfl⟩
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro k
  have hlocal (b : ℤ) : IsLocallyConstant (fun z : K₀ => chamberRowProfile v Φ z b) :=
    hΦ.comp_continuous ((continuous_const_smul ((v.uniformizer ^ b : Fvˣ).val)).comp
      (continuous_lastMatrixRow.comp continuous_subtype_val))
  have hfin : ∀ᶠ z in 𝓝 k, ∀ b ∈ Finset.Icc L U,
      chamberRowProfile v Φ z b = chamberRowProfile v Φ k b :=
    (eventually_all_finset _).2 fun b _ => (hlocal b).eventually_eq k
  filter_upwards [hfin] with z hz
  funext b
  by_cases hb : b < L
  · exact (hlo _ (hmem z) _ hb).trans (hlo _ (hmem k) _ hb).symm
  by_cases hb' : U ≤ b
  · exact (hhi _ (hmem z) _ hb').trans (hhi _ (hmem k) _ hb').symm
  exact hz b (Finset.mem_Icc.2 ⟨le_of_not_gt hb, (lt_of_not_ge hb').le⟩)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The joint right-compact data of the two actual representations
and the complete central Schwartz profile. -/
noncomputable def chamberRightData (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (w : V) (z : W) (Φ : (Fin (n+1) → Fv) → ℂ) (k : K₀) :
    (V × W) × (ℤ → ℂ) :=
  ((ρ k.val w, τ k.val z), chamberRowProfile v Φ k)

theorem isLocallyConstant_chamberRightData (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (τ : Representation ℂ G W) (hτ : IsSmooth τ) (w : V) (z : W)
    (Φ : (Fin (n+1) → Fv) → ℂ) (hΦ : IsLocallyConstant Φ) (hΦc : HasCompactSupport Φ) :
    IsLocallyConstant (chamberRightData v ρ τ w z Φ) :=
  ((orbit_isLocallyConstant K₀ hρ w).prodMk (orbit_isLocallyConstant K₀ hτ z)).prodMk
    (isLocallyConstant_chamberRowProfile v Φ hΦ hΦc)

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
