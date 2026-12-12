import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import TruthMines.Frontier
import TruthMines.ArtinDedekindGramBarriers.ArtinEulerFactorWellDefined
import TruthMines.StepanovWeilEquivariantGramBreakthrough.EquivariantWeilSchurPositivity
import TruthMines.StepanovWeilEquivariantGramBreakthrough.SplitPlaceTwistsAndNonCmGramEngine

/-!
# Named Questions and Frontier for `StepanovWeilEquivariantGramBreakthrough`

Registers the core Stepanov / Weil / Gram-determinant breakthrough theorems and the open totally
real icosahedral (`A₅`) Artin holomorphy frontier over `ℚ` for Route C of Levent Alpöge's
7 December 2026 `L`-function release (`ExtendedRiemannHypothesis.lean`, `ArtinHolomorphy.lean`,
`DedekindConjecture.lean`):

1. `IcosahedralEquivariantWeilSchurThreeBarrierResolution`: threshold-free Schur sum-of-squares
   positivity of isometric `G`-equivariant Gram kernels on `alternatingGroup (Fin 5)`, breaking the
   `1 / 11` uniform `L^∞` off-identity Weil correspondence barrier, refuting the base-field rational
   quartic pole `a5RationalQuarticPole = ![1, 1, 1, -1, 0]` without baseline shift, and certifying
   the non-monomial `(6, 6)` sextic compositum `a5SexticSexticCompositum = ![0, 1, 1, 2, 1]` while
   excluding its dual pole `![2, 1, 1, -2, 1]`.
2. `NonCmPartnerGramFischerCofactorAndSplitPlaceResolution`: non-CM partner-embedding algebraic Gram
   determinant identity and bijective partner Archimedean product bound (removing CM complex
   conjugation commutation), Fischer block-Gram basis completion, baseline-subtraction cofactor
   cancellation `m * rem ≤ 7 * E + 4 * δ / D`, and the conditional `(n 1, n 2)` split-place twist
   reduction refuting the Galois-blind conjugate dipole `Θ_blind = ![0, -1, 1, 1, 0]` under
   `IsA5RationalOrbitNonneg` (while proving that `a5RationalQuarticPole = ![1, 1, 1, -1, 0]` passes
   both `(n 1, n 2)` twist tests and requires independent `0 ≤ n 3` certification).
3. `IcosahedralComplexMonomialSubfieldNonvanishingReduction`: simultaneous non-vanishing of the
   quintic (`n 0 + n 3 = 0`) and sextic (`n 0 + n 4 = 0`) subfield Dedekind zetas under full
   class-field-theory monomial Hecke non-negativity (`IsA5MonomialNonneg n`) forces `0 ≤ n i` for all
   `i : Fin 5`, whereas rational `(n 1, n 2)`-symmetric integer linear forms alone cannot exclude
   `![0, -1, 1, 0, 0]`.
4. `TotallyRealIcosahedralArtinHolomorphyConjecture` (open target): Artin's holomorphy conjecture
   for totally real (`nrComplexPlaces L = 0`, even/Maass) icosahedral Galois extensions `L/ℚ` with
   `Gal(L/ℚ) ≃* alternatingGroup (Fin 5)` (Booker 2006).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.StepanovWeilEquivariantGramBreakthrough

open NumberField IsDedekindDomain
open TruthMines.ArtinDedekindGramBarriers
open TruthMines.ArtinGRHStepanovBarriers
open scoped BigOperators Matrix InnerProductSpace

/-! ## Complex monomial subfield-nonvanishing pole-elimination reduction -/

/-- **Complex Monomial Quintic-and-Sextic Subfield Non-Vanishing Pole Elimination**:
under full `A₅` monomial Hecke non-negativity (`IsA5MonomialNonneg n`, specifically using rows `16`,
`15`, `8`, and `9` of `a5MonomialMult`), simultaneous non-vanishing of a quintic (`A₄`) subfield
Dedekind zeta (`n 0 + n 3 = 0`) and a sextic (`D₁₀`) subfield Dedekind zeta (`n 0 + n 4 = 0`)
forces `n 0 = n 3 = n 4 = 0` and `0 ≤ n i` for every `i : Fin 5`. -/
theorem icosahedral_monomial_quintic_sextic_nonvanishing_eliminates_poles
    (n : Fin 5 → ℤ)
    (hmon : IsA5MonomialNonneg n)
    (h_quintic_zeta : n 0 + n 3 = 0)
    (h_sextic_zeta : n 0 + n 4 = 0) :
    (n 0 = 0 ∧ n 3 = 0 ∧ n 4 = 0) ∧ ∀ i : Fin 5, 0 ≤ n i := by
  have h_triv := hmon 16
  simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h_triv
  have h_sextic_ind := hmon 15
  simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h_sextic_ind
  have h_cyc_left := hmon 8
  simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h_cyc_left
  have h_cyc_right := hmon 9
  simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h_cyc_right
  have hn_zero : n 0 = 0 := by omega
  have hn_four : n 4 = 0 := by omega
  have hn_three : n 3 = 0 := by omega
  refine ⟨⟨hn_zero, hn_three, hn_four⟩, ?_⟩
  intro i
  fin_cases i
  · change 0 ≤ n 0; omega
  · change 0 ≤ n 1; omega
  · change 0 ≤ n 2; omega
  · change 0 ≤ n 3; omega
  · change 0 ≤ n 4; omega

/-- **Indispensability of Individual Complex `C₅` Monomial Rows**:
the conjugate-antisymmetric order vector `n = ![0, -1, 1, 0, 0]` satisfies `n 0 + n 3 = 0`,
`n 0 + n 4 = 0`, and `0 ≤ a * n 0 + b * (n 1 + n 2) + c * n 3 + d * n 4` for **every** rational
`(n 1, n 2)`-symmetrized integer linear form, yet still exhibits the pole `n 1 = -1 < 0`. -/
theorem icosahedral_rational_symmetrized_cone_needs_complex_cyclic_rows :
    let n : Fin 5 → ℤ := ![0, -1, 1, 0, 0]
    n 0 + n 3 = 0 ∧
    n 0 + n 4 = 0 ∧
    (∀ a b c d : ℤ,
      0 ≤ a * n 0 + b * (n 1 + n 2) + c * n 3 + d * n 4) ∧
    n 1 < 0 := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro a b c d
  show 0 ≤ a * (0 : ℤ) + b * ((-1 : ℤ) + 1) + c * 0 + d * 0
  omega

/-! ## Settled questions -/

/-- Threshold-free Schur sum-of-squares positivity of isometric `A₅`-equivariant Weil–Gram kernels,
simultaneously resolving on `alternatingGroup (Fin 5)`:
(1) exclusion of the `M₀ / 11 < ε < M₀ / 5` sign-flipping class-function family alongside explicit
`|f(u)| / f(1) = 1 > 1 / 11` equivariant Gram kernels,
(2) unshifted negative Weil value `-60 < 0` on `a5RationalQuarticPole = ![1, 1, 1, -1, 0]`, and
(3) positive Weil certification on the non-monomial `(6, 6)` sextic compositum
`a5SexticSexticCompositum = ![0, 1, 1, 2, 1]` with value `-120 < 0` on its dual pole
`![2, 1, 1, -2, 1]`. -/
@[open_question, search_keys "ArtinHolomorphy" "DedekindConjecture" "StepanovMethod"]
def IcosahedralEquivariantWeilSchurThreeBarrierResolution : Prop :=
    (let w_triv : Fin 5 → ℝ := ![60, 0, 0, 0, 0]
     (∀ u : alternatingGroup (Fin 5), spectralClassKernel a5CharacterSystem w_triv u = 1) ∧
     (∀ c : alternatingGroup (Fin 5) → ℂ,
       0 ≤ (weilCorrespondenceForm (spectralClassKernel a5CharacterSystem w_triv) c).re)) ∧
    (∀ {M₀ ε : ℝ}, 0 < M₀ → (1 / 11 : ℝ) * M₀ < ε → ε < (1 / 5 : ℝ) * M₀ →
      let f_pert : alternatingGroup (Fin 5) → ℂ :=
        fun u => (((![M₀, ε, -ε, ε, ε] : Fin 5 → ℝ) (a5Class u)) : ℂ)
      (weilCorrespondenceForm f_pert (a5CharacterSystem.χ 3)).re = 15 * (4 * M₀ - 44 * ε) ∧
      (weilCorrespondenceForm f_pert (a5CharacterSystem.χ 3)).re < 0) ∧
    ((weilCorrespondenceForm
        (spectralClassKernel a5CharacterSystem (fun i => (a5RationalQuarticPole i : ℝ)))
        (a5CharacterSystem.χ 3)).re = -60) ∧
    ((∀ (n : Fin 5 → ℤ),
        (∀ c : alternatingGroup (Fin 5) → ℂ,
          0 ≤ (weilCorrespondenceForm
            (spectralClassKernel a5CharacterSystem (fun i => (n i : ℝ))) c).re) →
        0 ≤ ∑ i : Fin 5, a5SexticSexticCompositum i * n i) ∧
     (weilCorrespondenceForm
        (spectralClassKernel a5CharacterSystem (fun i => (a5SexticCompositumDualPole i : ℝ)))
        (a5CharacterSystem.χ 3)).re = -120)

theorem icosahedralEquivariantWeilSchurThreeBarrierResolution_proved :
    IcosahedralEquivariantWeilSchurThreeBarrierResolution :=
  icosahedral_equivariant_gram_breaks_all_three_barriers

/-- Non-CM partner-embedding algebraic Gram determinant engine (`σ(det((X.map conjMap)ᵀ X)) =
det((X.map (partnerEmbedding conjMap σ))ᴴ (X.map σ))`), Cholesky-free cross-Gram determinant bound,
baseline-subtraction cofactor cancellation `m * rem ≤ 7 * E + 4 * δ / D`, and conditional
`(n 1, n 2)` split-place twist reduction refuting the Galois-blind conjugate dipole
`![0, -1, 1, 1, 0]` under `IsA5RationalOrbitNonneg` (paired with the sharpness fact that
`a5RationalQuarticPole = ![1, 1, 1, -1, 0]` passes all non-negative `(n 1, n 2)` twist tests and
requires independent `0 ≤ n 3` certification). -/
@[open_question, search_keys "ExtendedRiemannHypothesis" "ArtinHolomorphy" "StepanovMethod"]
def NonCmPartnerGramFischerCofactorAndSplitPlaceResolution : Prop :=
  (∀ (E μ ν : Type) [CommRing E] [Fintype μ] [Fintype ν] [DecidableEq ν]
    (conjMap : E →+* E) (σ : E →+* ℂ) (X : Matrix μ ν E),
    σ (algebraicGramMatrix conjMap X).det =
      ((X.map (partnerEmbedding conjMap σ)).conjTranspose * X.map σ).det ∧
    ‖σ (algebraicGramMatrix conjMap X).det‖ ^ 2 ≤
      (((X.map (partnerEmbedding conjMap σ))ᴴ * X.map (partnerEmbedding conjMap σ)).det).re *
        (((X.map σ)ᴴ * X.map σ).det).re) ∧
  (∀ {D n m c h rem E δ : ℝ},
    0 < D → D / 2 ≤ n → n ≤ D →
    0 ≤ h → 0 ≤ E → 0 ≤ δ →
    c ≤ n * (h - m * rem + E) →
    D * (h - 3 * E) ≤ c + 2 * δ →
    m * rem ≤ 7 * E + 4 * δ / D) ∧
  ((∀ {α_lo α_hi : ℝ}, 0 ≤ α_lo → α_lo < α_hi →
      (let n_blind : Fin 5 → ℤ := ![0, -1, 1, 1, 0]
       α_hi * (n_blind 1 : ℝ) + α_lo * (n_blind 2 : ℝ) < 0) ∧
      (∀ n : Fin 5 → ℤ,
        IsA5MonomialNonneg n →
        IsA5RationalOrbitNonneg n →
        heilbronnZetaOrder a5CharacterSystem n ≤ 5 →
        0 ≤ α_hi * (n 1 : ℝ) + α_lo * (n 2 : ℝ) →
        0 ≤ α_lo * (n 1 : ℝ) + α_hi * (n 2 : ℝ) →
        ∀ i : Fin 5, 0 ≤ n i)) ∧
    (∀ {α_hi : ℝ}, 0 < α_hi →
      ∀ n : Fin 5 → ℤ,
        IsA5RationalOrbitNonneg n →
        0 ≤ α_hi * (n 1 : ℝ) →
        0 ≤ α_hi * (n 2 : ℝ) →
        ∀ i : Fin 5, 0 ≤ n i)) ∧
  (IsA5MonomialNonneg a5RationalQuarticPole ∧
    (∀ (α_lo α_hi : ℝ), 0 ≤ α_lo → 0 ≤ α_hi →
      0 ≤ α_hi * (a5RationalQuarticPole 1 : ℝ) + α_lo * (a5RationalQuarticPole 2 : ℝ) ∧
      0 ≤ α_lo * (a5RationalQuarticPole 1 : ℝ) + α_hi * (a5RationalQuarticPole 2 : ℝ)) ∧
    a5RationalQuarticPole 3 = -1 ∧
    ¬ IsA5RationalOrbitNonneg a5RationalQuarticPole)

theorem nonCmPartnerGramFischerCofactorAndSplitPlaceResolution_proved :
    NonCmPartnerGramFischerCofactorAndSplitPlaceResolution := by
  refine ⟨?_, ?_, icosahedral_split_place_twist_eliminates_poles,
    icosahedral_quartic_pole_passes_split_place_twists⟩
  · intro E μ ν _ _ _ _ conjMap σ X
    exact ⟨noncm_partner_gram_det_eq conjMap σ X,
      noncm_partner_gram_archimedean_bound conjMap σ X⟩
  · intro D n m c h rem E δ hD hn_lo hn_hi hh hE hδ hA hBC
    exact theorems_abc_baseline_cofactor_cancellation hD hn_lo hn_hi hh hE hδ hA hBC

/-- Arithmetic reduction eliminating all `A₅` Artin poles via quintic (`n 0 + n 3 = 0`) and sextic
(`n 0 + n 4 = 0`) subfield Dedekind-zeta non-vanishing under `IsA5MonomialNonneg n`, paired with
the `![0, -1, 1, 0, 0]` obstruction to purely `(n 1, n 2)`-symmetrized cones. -/
@[open_question, search_keys "ArtinHolomorphy" "Booker2006"]
def IcosahedralComplexMonomialSubfieldNonvanishingReduction : Prop :=
  (∀ n : Fin 5 → ℤ,
    IsA5MonomialNonneg n →
    n 0 + n 3 = 0 →
    n 0 + n 4 = 0 →
    (n 0 = 0 ∧ n 3 = 0 ∧ n 4 = 0) ∧ ∀ i : Fin 5, 0 ≤ n i) ∧
  (let n : Fin 5 → ℤ := ![0, -1, 1, 0, 0];
    n 0 + n 3 = 0 ∧
    n 0 + n 4 = 0 ∧
    (∀ a b c d : ℤ,
      0 ≤ a * n 0 + b * (n 1 + n 2) + c * n 3 + d * n 4) ∧
    n 1 < 0)

theorem icosahedralComplexMonomialSubfieldNonvanishingReduction_proved :
    IcosahedralComplexMonomialSubfieldNonvanishingReduction :=
  ⟨icosahedral_monomial_quintic_sextic_nonvanishing_eliminates_poles,
   icosahedral_rational_symmetrized_cone_needs_complex_cyclic_rows⟩

/-! ## Open next questions in the vein -/

/-- **Totally Real Icosahedral (`A₅`) Artin Holomorphy Conjecture over `ℚ`**
(Booker 2006, *Artin's conjecture, Turing's method, and the Riemann hypothesis*):
whereas odd 2-dimensional / icosahedral Artin representations over `ℚ` are modular via Serre's
conjecture (Khare–Wintenberger 2009), Artin's holomorphy conjecture remains open for **totally real**
(`nrComplexPlaces L = 0`, even / Maass-form) Galois extensions `L/ℚ` with
`Gal(L/ℚ) ≃* alternatingGroup (Fin 5)`: every nontrivial finite-dimensional irreducible complex
representation `ρ` of `L ≃ₐ[ℚ] L` admits an entire completion `f : ℂ → ℂ` of its canonical local
Artin Euler product on `1 < s.re`. -/
@[open_question, search_keys "ArtinHolomorphy" "Booker2006" "TotallyRealIcosahedral"]
def TotallyRealIcosahedralArtinHolomorphyConjecture : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L],
    NumberField.InfinitePlace.nrComplexPlaces L = 0 →
    Nonempty ((L ≃ₐ[ℚ] L) ≃* alternatingGroup (Fin 5)) →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V), Nontrivial V →
      (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∃ g, ρ g ≠ 1) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        ∀ s : ℂ, 1 < s.re →
          HasProd
            (fun v : HeightOneSpectrum (𝓞 ℚ) =>
              (TruthMines.ArtinDedekindGramBarriers.canonicalEulerFactor ρ v
                ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
            (f s)

end TruthMines.StepanovWeilEquivariantGramBreakthrough
