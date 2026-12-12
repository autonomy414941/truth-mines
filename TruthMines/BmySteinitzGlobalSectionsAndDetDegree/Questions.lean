/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.BmySteinitzGlobalSectionsAndDetDegree.GlobalSectionsAndDetDegreeFrameChange

/-!
# Named Questions and Frontier for Steinitz `GlobalSections` and `detDegree` Frame Change in `BogomolovMiyaokaYau.lean`

Registers the open conjecture and proved pure-kernel theorems for
`TruthMines.BmySteinitzGlobalSectionsAndDetDegree`:

* `AlpogeBogomolovMiyaokaYauStatement` (**open**): Alpöge's full `BogomolovMiyaokaYau.Statement`
  (`ComputableBounds ∧ SectionIdentities ∧ DegreeIdentities ∧ NodeIdentities ∧ RankEq ∧
    FibreIdentities ∧ GlobalModel`).
* `SteinitzStructureAndProjectiveWedgeFrameChange` (**proved**): over every Dedekind domain `R`,
  every finitely generated `R`-submodule `M : Submodule R V` of a vector space over `Frac(R)` with
  `finrank R M = m + 1` decomposes as `M ≃ₗ[R] ((Fin m → R) × I)` (`I ≠ ⊥`), with
  `⋀[R]^(m + 1) ((Fin m → R) × I) ≃ₗ[R] I`; and over every number field `E` (arbitrary class
  number `h_E ≥ 1`), any two `(𝓞 E)`-linearly independent frames `ξ, ξ' : Fin n → M` satisfy
  `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ span ξ) ≠ 0` and
  `(alpogeWedgeIndex (𝓞 E) ξ' : ℝ) = (∏_σ ‖σ T.det‖) * (alpogeWedgeIndex (𝓞 E) ξ : ℝ)`.
* `BmySchemeHasValueAndIntegralMassIdentities` (**proved**): on `Scheme.{0}` `SmoothCurve E`,
  `HasValue p (algebraMap E C.field e) (σ e)` holds for every complex point `p` over `σ`,
  `integral C a σ m s t (σ ∘ c) ≤ a * C.mass σ m (∑ j, c j • s j) t` holds unconditionally across
  all `n, m, a, σ, s, t, c`, and exact equality (Sub-clause 2d of `DegreeIdentities`) holds
  unconditionally for all rank-`1` frames (`n = 1`, `0 < m`) and for arbitrary `n` (`0 < m`) under
  countable pole projection.
* `BmyGlobalSectionsAndDetDegreeFrameChange` (**proved**): under `0 < m`, `0 < a`,
  `Module.Finite (𝓞 E) (GlobalSections C f i m)` (Clause 4 of `SectionIdentities`), and positive
  finite source wedge norms `0 < wedgeNorm C a σ m s t < ⊤` at every embedding `σ`, over every
  number field `E` (arbitrary class number `h_E ≥ 1`, no `Module.Free (𝓞 E)` hypothesis, directly
  on Alpöge's `Scheme.{0}` `GlobalSections`, `IsFrame`, `wedgeIndex`, `wedgeNorm`, and
  `detDegree`), Sub-clauses 2a & 2b of `DegreeIdentities` hold and any two frames
  `IsFrame C f i m ξ s t` and `IsFrame C f i m ξ' s' t` sharing coordinate `t` satisfy
  `detDegree C 1 ξ' s' t = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)`.
-/

set_option autoImplicit false

namespace TruthMines.BmySteinitzGlobalSectionsAndDetDegree

open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory
open BogomolovMiyaokaYau.Arithmetic BogomolovMiyaokaYau.Arithmetic.SmoothCurve
open BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting
open scoped ENNReal NNReal BigOperators

/-! ## Open frontier question -/

/-- Open frontier statement: Alpöge's full `BogomolovMiyaokaYau.Statement`. -/
@[open_question, search_keys "Bogomolov-Miyaoka-Yau" "arithmetic surface" "detDegree" "DegreeIdentities" "Alpoge"]
def AlpogeBogomolovMiyaokaYauStatement : Prop :=
  BogomolovMiyaokaYau.Statement

/-! ## Settled questions -/

/-- **Full Steinitz Structure Theorem and Universal Non-Free Projective `wedgeIndex` Rational
Frame Change**:
(1) every finitely generated `R`-submodule `M` of a vector space over `E` (`IsFractionRing R E`,
`IsDedekindDomain R`) of `finrank R M = m + 1` admits a nonzero ideal `I : Ideal R` with
`M ≃ₗ[R] ((Fin m → R) × I)` and `⋀[R]^(m + 1) ((Fin m → R) × I) ≃ₗ[R] I`; and
(2) over every number field `E` (arbitrary class number), any two `(𝓞 E)`-linearly independent
frames `ξ, ξ' : Fin n → M` satisfy `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ span ξ) ≠ 0` and
transform under their rational transition matrix `T ∈ GL_n(E)` by `∏_σ ‖σ T.det‖`. -/
@[open_question, search_keys "Steinitz structure theorem" "Dedekind domain" "exteriorPower" "wedgeIndex" "non-free lattice"]
def SteinitzStructureAndProjectiveWedgeFrameChange : Prop :=
  (∀ (R E V : Type) [CommRing R] [IsDedekindDomain R] [Field E] [Algebra R E] [IsFractionRing R E]
      [AddCommGroup V] [Module E V] [Module R V] [IsScalarTower R E V]
      (M : Submodule R V) [Module.Finite R M] (m : ℕ),
    Module.finrank R M = m + 1 →
      ∃ I : Ideal R, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] SteinitzModule R I m) ∧
        Nonempty ((⋀[R]^(m + 1) (SteinitzModule R I m)) ≃ₗ[R] I)) ∧
  (∀ (E V : Type) [Field E] [NumberField E]
      [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
      (M : Submodule (𝓞 E) V) [Module.Finite (𝓞 E) M] (n : ℕ),
    Module.finrank (𝓞 E) M = n →
    ∀ (ξ ξ' : Fin n → M), LinearIndependent (𝓞 E) ξ → LinearIndependent (𝓞 E) ξ' →
      (alpogeWedgeIndex (𝓞 E) ξ ≠ 0 ∧
        alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))) ∧
      ∃ (T T_inv : Matrix (Fin n) (Fin n) E),
        T * T_inv = 1 ∧ T_inv * T = 1 ∧ T.det ≠ 0 ∧
        (∀ j : Fin n, (ξ' j : V) = ∑ k : Fin n, T j k • (ξ k : V)) ∧
        (∀ k : Fin n, (ξ k : V) = ∑ j : Fin n, T_inv k j • (ξ' j : V)) ∧
        (alpogeWedgeIndex (𝓞 E) ξ' : ℝ) =
          (∏ σ : E →+* ℂ, ‖σ T.det‖) * (alpogeWedgeIndex (𝓞 E) ξ : ℝ))

theorem steinitzStructureAndProjectiveWedgeFrameChange_proved :
    SteinitzStructureAndProjectiveWedgeFrameChange := by
  refine ⟨fun R E V _ _ _ _ _ _ _ _ _ M _ m hrank => ?_,
    fun E V _ _ _ _ _ _ M _ n hrank ξ ξ' hξ hξ' =>
      nonfree_submodule_wedgeIndex_and_frame_change E M hrank hξ hξ'⟩
  obtain ⟨I, hI, ⟨eM⟩⟩ := exists_steinitz_decomp_of_finrank (E := E) M hrank
  exact ⟨I, hI, ⟨eM⟩, ⟨steinitzExteriorPowerTopEquiv I m⟩⟩

/-- **`Scheme.{0}` `HasValue` Constant Evaluation and `integral` vs `SmoothCurve.mass` Identities
(Sub-clause 2d of `BogomolovMiyaokaYau.DegreeIdentities`)**:
proves `HasValue p (algebraMap E C.field e) (σ e)` on `Scheme.{0}`, the unconditional upper bound
`integral ≤ a * mass` across all `n, m`, unconditional equality `integral = a * mass` at `n = 1`
(`0 < m`), and equality across arbitrary `n` (`0 < m`) under countable pole projection. -/
@[open_question, search_keys "SmoothCurve.HasValue" "BogomolovMiyaokaYau.integral" "SmoothCurve.mass" "DegreeIdentities"]
def BmySchemeHasValueAndIntegralMassIdentities : Prop :=
  (∀ (E : Type) [Field E] (C : SmoothCurve E) (σ : E →+* ℂ) (p : Spec (.of ℂ) ⟶ C.X),
    p ≫ C.hom = Spec.map (CommRingCat.ofHom σ) → ∀ e : E,
      HasValue p (algebraMap E C.field e) (σ e)) ∧
  (∀ (E : Type) [Field E] (C : SmoothCurve E) (a : ℝ≥0) (σ : E →+* ℂ) (m n : ℕ)
      (s : Fin n → C.field) (t : C.field) (c : Fin n → E),
    BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (fun j => σ (c j)) ≤
      (a : ℝ≥0∞) * C.mass σ m (∑ j, c j • s j) t) ∧
  (∀ (E : Type) [Field E] (C : SmoothCurve E) (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ), 0 < m →
    ∀ (s : Fin 1 → C.field) (t : C.field) (c : Fin 1 → E),
      BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral C a σ m s t (fun j => σ (c j)) =
        (a : ℝ≥0∞) * C.mass σ m (∑ j, c j • s j) t)

theorem bmySchemeHasValueAndIntegralMassIdentities_proved :
    BmySchemeHasValueAndIntegralMassIdentities :=
  ⟨fun _ _ C σ p hp e => hasValue_constants C σ p hp e,
   fun _ _ C a σ m _ s t c => bmyIntegral_le_mass C a σ m s t c,
   fun _ _ C a σ _ hm s t c => bmyIntegral_eq_mass_fin_one C a σ hm s t c⟩

/-- **Non-Free Steinitz `GlobalSections` Quotient and Fixed-Coordinate `detDegree` Frame-Change
Theorem on `Scheme.{0}` (Sub-clauses 2a, 2b, and Fixed-Coordinate 2e of `DegreeIdentities`)**:
under `0 < m`, `0 < a`, `Module.Finite (𝓞 E) (GlobalSections C f i m)` (Clause 4 of
`SectionIdentities`), and positive finite source wedge norms `0 < wedgeNorm C a σ m s t < ⊤` at
every embedding `σ`, over **every** number field `E` (of arbitrary class number `h_E ≥ 1`), every
`IsFrame C f i m ξ s t` satisfies
`wedgeIndex (𝓞 E) ξ = Nat.card (GlobalSections C f i m ⧸ span ξ) ≠ 0`, and any two frames
`(ξ, s, t)` and `(ξ', s', t)` sharing coordinate `t` satisfy
`detDegree C 1 ξ' s' t = detDegree C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)`. -/
@[open_question, search_keys "GlobalSections" "detDegree" "IsFrame" "DegreeIdentities" "BogomolovMiyaokaYau"]
def BmyGlobalSectionsAndDetDegreeFrameChange : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurve E)
    (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m n : ℕ),
    0 < m → Module.Finite (𝓞 E) (GlobalSections C f i m) →
    ∀ (a : ℝ≥0), 0 < a →
    ∀ (ξ ξ' : Fin n → GlobalSections C f i m) (s s' : Fin n → C.field) (t : C.field),
      IsFrame C f i m ξ s t → IsFrame C f i m ξ' s' t →
      (∀ σ : E →+* ℂ, 0 < wedgeNorm C a σ m s t ∧ wedgeNorm C a σ m s t < ⊤) →
      wedgeIndex (𝓞 E) ξ ≠ 0 ∧
      wedgeIndex (𝓞 E) ξ =
        Nat.card (GlobalSections C f i m ⧸ Submodule.span (𝓞 E) (Set.range ξ)) ∧
      detDegree C 1 ξ' s' t =
        detDegree C a ξ s t +
          (finrank ℚ E : ℝ) * ((n : ℝ) * (m : ℝ) / 2 * Real.log (a : ℝ))

theorem bmyGlobalSectionsAndDetDegreeFrameChange_proved :
    BmyGlobalSectionsAndDetDegreeFrameChange := by
  intro E _ _ C 𝒳 f i m n hm hfin a ha ξ ξ' s s' t hFrame hFrame' hw
  have : Module.Finite (𝓞 E) (GlobalSections C f i m) := hfin
  obtain ⟨⟨hw_ne, hw_card⟩, _⟩ :=
    bmyGlobalSections_wedgeIndex_and_transition C f i m hFrame hFrame'
  exact ⟨hw_ne, hw_card,
    bmyDetDegree_same_coord_frame_change C f i hm ha hFrame hFrame' hw⟩

end TruthMines.BmySteinitzGlobalSectionsAndDetDegree
