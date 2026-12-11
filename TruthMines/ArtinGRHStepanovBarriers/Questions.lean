import TruthMines.Frontier
import TruthMines.ArtinGRHStepanovBarriers.ExtendedRiemannToArtinCriticalLine
import TruthMines.ArtinGRHStepanovBarriers.FixedEmbeddingAndCompositumBarriers
import TruthMines.ArtinGRHStepanovBarriers.StepanovTraceAndCorrespondenceBarriers

/-!
# Named Questions and Frontier for `ArtinGRHStepanovBarriers`

Registers the four settled reductions and structural barrier theorems proved in this package for
Route C of Levent Alpöge's 7 December 2026 `L`-function release (`ExtendedRiemannHypothesis.lean`,
`ArtinHolomorphy.lean`, `DedekindConjecture.lean`), together with the remaining open conjectures
`ExtendedRiemannHypothesisConjecture` and `ArtinGeneralizedRiemannHypothesisConjecture`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinGRHStepanovBarriers

open NumberField IsDedekindDomain
open scoped BigOperators

/-! ## Settled questions -/

/-- Conditional analytic continuation, critical-line GRH confinement, closed half-plane `Re(s) ≥ 1`
non-vanishing, and `ℕ`-valued complex Taylor-order identity from `ExtendedRiemannHypothesisStatement`
given an explicit `Re(s) > 1` entire zeta factorization as input, paired with the algebraic Maschke
matrix-coefficient regular-representation splitting `regularRep G ≅ 1 ⊕ ρ ⊕ U` (`U^G = ⊥`). -/
@[open_question, search_keys "ExtendedRiemannHypothesis" "ArtinHolomorphy"]
def ExtendedRiemannToArtinCriticalLineAndTaylorOrder : Prop :=
  (ExtendedRiemannHypothesisStatement →
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    {ι : Type} [Fintype ι] (d : ι → ℕ), (∀ i : ι, 1 ≤ d i) →
    ∀ (f : ι → ℂ → ℂ), (∀ i : ι, Differentiable ℂ (f i)) →
    (∀ s : ℂ, 1 < s.re →
      NumberField.dedekindZeta L s =
        NumberField.dedekindZeta K s * ∏ i : ι, f i s ^ d i) →
    ∃ Z_K Z_L : ℂ → ℂ,
      Differentiable ℂ Z_K ∧ Differentiable ℂ Z_L ∧
      (∀ s : ℂ, 1 < s.re → Z_K s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 1 < s.re → Z_L s = (s - 1) * NumberField.dedekindZeta L s) ∧
      (∀ s : ℂ, Z_L s = Z_K s * ∏ i : ι, f i s ^ d i) ∧
      (∀ (i : ι) (s : ℂ), 0 < s.re → f i s = 0 → s.re = 1 / 2) ∧
      (∀ (i : ι) (s : ℂ), 1 ≤ s.re → f i s ≠ 0) ∧
      (∀ (i : ι) (s₀ : ℂ), analyticOrderAt (f i) s₀ ≠ ⊤) ∧
      (∀ s₀ : ℂ,
        analyticOrderNatAt Z_L s₀ =
          analyticOrderNatAt Z_K s₀ + ∑ i : ι, d i * analyticOrderNatAt (f i) s₀)) ∧
  (∀ (G V : Type) [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Nontrivial V],
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g : G, ρ g ≠ 1) →
    ∃ (U : Submodule ℂ (G → ℂ))
      (ρU : Representation ℂ G U)
      (e : ((ℂ × V) × U) ≃ₗ[ℂ] (G → ℂ)),
      Representation.invariants ρU = ⊥ ∧
      ∀ (g : G) (c : ℂ) (v : V) (u : U),
        regularRep G g (e ((c, v), u)) = e ((c, ρ g v), ρU g u))

theorem extendedRiemannToArtinCriticalLineAndTaylorOrder_proved :
    ExtendedRiemannToArtinCriticalLineAndTaylorOrder := by
  constructor
  · intro hERH K L _ _ _ _ ι _ d hd f hf hfac
    exact erh_and_entire_factorization_implies_artin_grh_and_taylor_orders hERH K L d hd f hf hfac
  · intro G V _ _ _ _ _ ρ _ hirr hnontriv
    exact nontrivial_irrep_splits_from_regularRep ρ hirr hnontriv

/-- Two-regime fixed-embedding dichotomy for icosahedral (`A₅`) Artin order vectors:
away from base-field zeros (`n 0 = 0`), single-character non-negativity on the conjugate `3`-dim
pair excludes all monomial-admissible poles; at simple base-field zeros (`n 0 = 1`, `ord ζ_L ≤ 3`),
`a5RationalQuarticPole = ![1, 1, 1, -1, 0]` is the unique monomial-admissible pole satisfying
`0 ≤ n 1 ∧ 0 ≤ n 2` and is invariant under every degree-preserving permutation of `Fin 5`. -/
@[open_question, search_keys "ArtinHolomorphy" "Booker2006"]
def IcosahedralFixedEmbeddingBaseZeroPoleRigidity : Prop :=
  (∀ n : Fin 5 → ℤ, IsBookerA5MonomialNonneg n → n 0 = 0 →
    0 ≤ n 3 ∧ 0 ≤ n 4 ∧ ((0 ≤ n 1 ∧ 0 ≤ n 2) → ∀ i : Fin 5, 0 ≤ n i)) ∧
  (a5RationalQuarticPole 0 = 1 ∧
    a5ZetaOrder a5RationalQuarticPole = 3 ∧
    IsBookerA5MonomialNonneg a5RationalQuarticPole ∧
    (0 < a5RationalQuarticPole 1 ∧ 0 < a5RationalQuarticPole 2) ∧
    (∀ τ : Equiv.Perm (Fin 5),
      (∀ i : Fin 5, a5IrrepDeg (τ i) = a5IrrepDeg i) →
        ∀ i : Fin 5, a5RationalQuarticPole (τ i) = a5RationalQuarticPole i) ∧
    (∑ i : Fin 5, a5RationalQuarticPole i ^ 2 ≤ a5ZetaOrder a5RationalQuarticPole ^ 2) ∧
    a5RationalQuarticPole 3 = -1) ∧
  (∀ n : Fin 5 → ℤ, IsBookerA5MonomialNonneg n →
    0 ≤ n 1 → 0 ≤ n 2 → a5ZetaOrder n ≤ 3 → (∃ i : Fin 5, n i < 0) →
    n = a5RationalQuarticPole)

theorem icosahedralFixedEmbeddingBaseZeroPoleRigidity_proved :
    IcosahedralFixedEmbeddingBaseZeroPoleRigidity :=
  ⟨a5_off_base_zeros_poles_confined_to_conjugate_pair,
   a5_fixed_embedding_rational_quartic_pole_barrier,
   a5_zetaOrder_le_three_unique_fixed_embedding_pole⟩

/-- Maximal-subfield compositum monomial dichotomy for `DedekindConjecture.Compositum` in `A₅`:
the `(5, 5)` (`A₄ × A₄'`) and `(5, 6)` (`A₄ × D₁₀`) compositum characters lie in the non-negative
integer monomial cone `ℕ[Mon(A₅)]`, whereas the `(6, 6)` (`D₁₀ × D₁₀'`, `D₁₀ ∩ D₁₀' = C₂`)
compositum character `![0, 1, 1, 2, 1]` lies strictly outside the real conical hull
`ℝ_{≥ 0}[Mon(A₅)]`. -/
@[open_question, search_keys "DedekindConjecture" "Booker2006"]
def IcosahedralMaximalSubfieldCompositumMonomialDichotomy : Prop :=
  (a5QuinticQuinticCompositum = ![0, 1, 1, 0, 1] ∧
    ∀ i : Fin 5, a5QuinticQuinticCompositum i = a5BookerRow 3 i + a5BookerRow 1 i) ∧
  (a5QuinticSexticCompositum = ![0, 1, 1, 1, 2] ∧
    ∀ i : Fin 5, a5QuinticSexticCompositum i = a5BookerRow 6 i + 2 * a5BookerRow 1 i) ∧
  (a5SexticSexticCompositum = ![0, 1, 1, 2, 1] ∧
    (∀ i : Fin 5, 0 ≤ a5SexticSexticCompositum i) ∧
    ¬ ∃ c : Fin 7 → ℝ, (∀ b : Fin 7, 0 ≤ c b) ∧
      ∀ i : Fin 5, (a5SexticSexticCompositum i : ℝ) =
        ∑ b : Fin 7, c b * (a5BookerRow b i : ℝ))

theorem icosahedralMaximalSubfieldCompositumMonomialDichotomy_proved :
    IcosahedralMaximalSubfieldCompositumMonomialDichotomy :=
  ⟨a5_quintic_quintic_compositum_in_monomial_cone,
   a5_quintic_sextic_compositum_in_monomial_cone,
   ⟨a5_sextic_sextic_compositum_not_in_real_monomial_cone.1,
    a5_sextic_sextic_compositum_not_in_real_monomial_cone.2.1,
    a5_sextic_sextic_compositum_not_in_real_monomial_cone.2.2.2.2.2.2⟩⟩

/-- Quantitative thresholds and regime-specific obstructions for Stepanov adaptations to
non-abelian Artin `L`-functions:
universal non-trivial character negativity with baseline-shift pole leakage at base-field zeros,
and the sharp `ε = M₀ / 11` uniform `L^∞` off-identity threshold on Weil's `A₅` correspondence
matrix (strict `χ₄`-positivity `≥ 4 M₀ - 44 ε > 0` for all perturbations with `|f c| ≤ ε < M₀ / 11`,
versus an explicit perturbation in `M₀ / 11 < ε < M₀ / 5` keeping all 9 subgroup/subfield Weil
traces strictly positive while driving the `χ₄`-isotypic sum strictly negative). -/
@[open_question, search_keys "ArtinHolomorphy" "StepanovMethod"]
def StepanovBaselineShiftAndCorrespondenceSignCollapse : Prop :=
  (∀ {G : Type} [Group G] [Fintype G] [DecidableEq G],
    2 ≤ Fintype.card G → ∀ (χ : G → ℂ) {d : ℝ}, 0 < d →
    (χ 1).re = d → ∑ g : G, χ g = 0 →
    ∃ g : G, g ≠ 1 ∧ (χ g).re ≤ -d / ((Fintype.card G : ℝ) - 1) ∧
      -d / ((Fintype.card G : ℝ) - 1) < 0) ∧
  (∀ {G : Type} (χ : G → ℂ) (g₀ : G) {m : ℕ}, 1 ≤ m → ∀ {c : ℝ},
    (∀ g : G, 0 ≤ c + (χ g).re) → (χ g₀).re ≤ -(m : ℝ) →
    ∀ {n₀ : ℤ}, 1 ≤ n₀ →
      (m : ℝ) ≤ c ∧ ∃ n_χ : ℤ, n_χ = -(m : ℤ) * n₀ ∧ n_χ ≤ -1 ∧
        -(c * (n₀ : ℝ) + (n_χ : ℝ)) ≤ 0) ∧
  (∀ {M₀ ε : ℝ} (f : Fin 5 → ℝ),
    f 0 = M₀ → (∀ c : Fin 5, c ≠ 0 → |f c| ≤ ε) →
    4 * M₀ - (20 + 12 + 12) * ε ≤
      (∑ c : Fin 5, (a5ConjClassCard c : ℝ) * f c * (a5QuarticCharVal c : ℝ)) ∧
    (ε < (1 / 11 : ℝ) * M₀ →
      0 < ∑ c : Fin 5, (a5ConjClassCard c : ℝ) * f c * (a5QuarticCharVal c : ℝ))) ∧
  (∀ {M₀ ε : ℝ}, 0 < M₀ → (1 / 11 : ℝ) * M₀ < ε → ε < (1 / 5 : ℝ) * M₀ →
    let f : Fin 5 → ℝ := ![M₀, ε, -ε, ε, ε]
    f 0 = M₀ ∧
    (∀ c : Fin 5, c ≠ 0 → |f c| ≤ ε) ∧
    (∀ t : Fin 9, 0 < ∑ c : Fin 5, (a5SubgroupClassInter t c : ℝ) * f c) ∧
    (∑ c : Fin 5, (a5ConjClassCard c : ℝ) * f c * (a5QuarticCharVal c : ℝ)) < 0)

theorem stepanovBaselineShiftAndCorrespondenceSignCollapse_proved :
    StepanovBaselineShiftAndCorrespondenceSignCollapse := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ _ hcard χ d hd h1 hortho
    exact nontrivial_character_min_re_le_neg_deg_div hcard χ hd h1 hortho
  · intro G χ g₀ m hm c hW hmin n₀ hn₀
    exact shifted_stepanov_weight_permits_critical_line_pole χ g₀ hm hW hmin hn₀
  · intro M₀ ε f hf0 hfoff
    exact a5_correspondence_quartic_pos_below_one_eleventh f hf0 hfoff
  · intro M₀ ε hM hlo hhi
    exact a5_correspondence_all_subgroups_pos_yet_quartic_neg hM hlo hhi

/-! ## Open next questions in the vein -/

/-- Exact statement of Alpöge's `ExtendedRiemannHypothesis.lean` (7 December 2026):
every number field `F` admits an entire completion `Z(s) = (s - 1) ζ_F(s)` on `Re(s) > 1`
whose zeros in `Re(s) > 0` all lie on `Re(s) = 1 / 2`. -/
@[open_question, search_keys "ExtendedRiemannHypothesis"]
def ExtendedRiemannHypothesisConjecture : Prop :=
  ExtendedRiemannHypothesisStatement

/-- **Artin Generalized Riemann Hypothesis** (`ArtinHolomorphy.lean` +
`ExtendedRiemannHypothesis.lean`): every nontrivial finite-dimensional irreducible complex
representation `ρ` of a finite Galois group `Gal(L/K)` admits an entire completion `f` of its
local Artin Euler product whose zeros in `Re(s) > 0` all lie on the critical line `Re(s) = 1 / 2`. -/
@[open_question, search_keys "ArtinHolomorphy" "ExtendedRiemannHypothesis"]
def ArtinGeneralizedRiemannHypothesisConjecture : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
    (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∃ g, ρ g ≠ 1) →
    (∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor ρ v P) ∧
    ∀ P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ, (∀ v, IsEulerFactor ρ v (P v)) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)) ∧
        (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2)

/-- Conditional deduction of `ArtinGeneralizedRiemannHypothesisConjecture` from
`ExtendedRiemannHypothesisStatement` and `ArtinConjecture` together with the explicit `Re(s) > 1`
regular-representation Dedekind–Artin cofactor factorization `ArtinRegularCofactorFactorization`. -/
theorem erh_artin_and_cofactor_factorization_implies_artin_grh_conjecture
    (hERH : ExtendedRiemannHypothesisStatement)
    (hArtin : ArtinConjecture)
    (hFac : ArtinRegularCofactorFactorization) :
    ArtinGeneralizedRiemannHypothesisConjecture := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ hV hirr hnontriv
  have : Nontrivial V := hV
  obtain ⟨hP_ex, hmain⟩ :=
    erh_and_artin_implies_artin_grh_of_entire_cofactor hERH hArtin K L V ρ hirr hnontriv
  refine ⟨hP_ex, fun P hP => ?_⟩
  obtain ⟨f, hf_diff, hf_prod, hcond⟩ := hmain P hP
  obtain ⟨g, hg_diff, hg_fac⟩ := hFac K L V ρ hV hirr hnontriv P hP f hf_diff hf_prod
  exact ⟨f, hf_diff, hf_prod, (hcond g hg_diff hg_fac).1⟩

end TruthMines.ArtinGRHStepanovBarriers
