/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar
public import TruthMines.Results.YangMills4DStationaryGap.Statement

/-!
# Result Statement: Non-Abelian Strictly Aligned Stationary `SU(2)` Wilson Critical Points, All-Amplitude Cartan Action Gap, and Quaternionic Bochner Bounds on `(ℤ / L ℤ)⁴` and `ℤ⁴`

Establishes five unbundled classical structure and action-gap theorems for critical points of the
unimproved four-dimensional `SU(2)` Wilson lattice gauge defect action on untwisted even periodic
four-tori `(ℤ / L ℤ)⁴` and on `ℤ⁴`, building on the definitions of
`TruthMines.Results.YangMills4DStationaryGap`:

1. **Even-Torus Existence of Strictly Aligned, Cut-Locus-Free, Genuinely Non-Abelian Stationary
   `SU(2)` Wilson Critical Points (`Claim.evenTorusNonAbelianAlignedStationaryCriticalPointSU2`)**:
   For every even `L ≥ 4`, `Spin(4)`-equivariant minimization over `(ℤ / L ℤ)⁴` together with a
   central-inversion axis-loop holonomy obstruction (`-I₂` through `0` vs. `+I₂` through
   `(0, L / 2, 0, 0)`) and an exact rational three-shell trial upper bound yields an exact
   stationary (`IsStationaryWilsonTorus4D U`), non-pure-gauge (`¬ IsPureGaugeTorus4D U`), genuinely
   non-Abelian (`¬ IsAbelianGaugeReducibleTorus4D U`) `SU(2)` configuration `U` satisfying
   `0 < S_def(U) < 371 / 20` (hence `< 2 π² ≈ 19.7392`), strict link alignment
   `∀ e, D_e(U) ≤ S_def(U) / 4` (`< 371 / 80 < 6`), and cut-locus avoidance
   `∀ p, d_p(U) ≤ S_def(U) / 24` (`< 371 / 480 < 1`). No claim of full (non-equivariant) local
   minimization, self-duality, or vanishing Morse index is made.

2. **Infinite-Lattice `ℤ⁴` Existence of Strictly Aligned, Cut-Locus-Free, Genuinely Non-Abelian
   Stationary `SU(2)` Wilson Critical Points
   (`Claim.z4NonAbelianAlignedStationaryCriticalPointSU2`)**:
   On `ℤ⁴`, there exists an exact stationary (`IsStationaryWilsonZ4 U`), non-pure-gauge
   (`¬ IsPureGaugeZ4 U`), genuinely non-Abelian (`¬ IsAbelianGaugeReducibleZ4 U`) finite-action
   `SU(2)` configuration `U` satisfying `0 < S_def(U) < 169967 / 10000` (hence `< 2 π²`),
   `∀ e, D_e(U) ≤ S_def(U) / 4` (`< 17 / 4 < 6`), and `∀ p, d_p(U) ≤ S_def(U) / 24` (`< 1`).

3. **All-Amplitude Cartan Stationary Action Gap on `ℤ⁴`
   (`Claim.allAmplitudeCartanStationaryActionGapSU2`)**:
   Every non-pure-gauge finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` that is
   gauge-reducible to an Abelian / Cartan subgroup (`IsAbelianGaugeReducibleZ4 U`, equivalently
   having pairwise commuting based loop holonomies, with **no** pointwise plaquette-defect cap up
   to the maximal defect `2`) satisfies `(54 / 5 : ℝ) < S_def(U)` (and hence
   `12 π² / 11 < S_def(U)`).

4. **Scale-Critical `ℝP²` Adjoint-Line `ℓ⁴` Torsion Bound on Sub-Threshold Stationary Fields
   (`Claim.subThresholdAdjointLineL4TorsionLowerBoundSU2`)**:
   Every hypothetical non-pure-gauge finite-action stationary `SU(2)` field `U` on `ℤ⁴` with
   `S_def(U) ≤ 12 π² / 11` obeys the scale-critical unoriented adjoint-line `ℓ⁴` torsion lower
   bound `(1 / 50) ^ 4 < ∑'_e τ_L(U, e) ^ 4` for every sitewise unit adjoint field
   `L : ℤ⁴ → S(𝔰𝔲(2))` with summable fourth-power link angles. Note that no non-pure-gauge
   stationary `SU(2)` field on `ℤ⁴` with `S_def(U) ≤ 12 π² / 11` is currently known (the smallest
   known non-pure-gauge stationary defect action is `12` in the Abelian cut-locus sector and
   `< 16.9967` in the strictly aligned non-Abelian sector), so the sub-threshold class constrained
   here may be empty.

5. **Exact 16-Sign Quaternionic Bochner Identity and Determinant-Controlled Curvature Exclusion on
   `ℤ⁴` (`Claim.quaternionicBochnerAndDeterminantExclusionGapSU2`)**:
   Establishes an exact all-amplitude 16-sign-averaged quaternionic Bochner identity valid for
   every finite-action `SU(2)` link configuration on `ℤ⁴` without stationarity or smallness
   assumptions, and combines it with the discrete Gaussian Knothe–Rosenblatt `ℓ³`
   Gagliardo–Nirenberg bound (`c_GN < 3903 / 50000`) to prove the sign-consistent determinant
   ratio bound
   `1 ≤ (√(32 / 3) η(U) + 3 √6 b) ((3903 / 50000) √(2 S_def(U)) + (√6 / 2) b)`
   (where `η(U) = max(0, -𝒯(U)) / (√(32 / 3) 𝒜(U)) ∈ [0, 1]` reflects the negative triple
   determinant `𝒯(U) < 0` of continuum self-dual/anti-self-dual curvature). In particular, any
   hypothetical non-pure-gauge stationary `SU(2)` field on `ℤ⁴` with `0 ≤ 𝒯(U)` and
   `∀ p, |I₂ - U_p|_ℍ ≤ 21 / 100` (`d_p(U) ≤ 441 / 20000`) satisfies `12 π² / 11 < S_def(U)`
   (again disclosing that the sub-threshold small/intermediate-curvature stationary class on `ℤ⁴`
   may be empty).

## Literature Context and Mathematical Delta
- **Untwisted `T⁴` instanton non-existence, Wilson cooling shrinkage, and `Spin(4)` critical points**:
  On a continuum untwisted periodic 4-torus `T⁴`, **P. J. Braam and P. van Baal**, *Nahm's
  transformation for instantons*, Commun. Math. Phys. **122**, 267–280 (1989) prove that no smooth
  charge-one self-dual instanton exists. On the unimproved Wilson lattice, **M. García Pérez,
  A. González-Arroyo, J. Snippe, and P. van Baal**, *Instantons from over-improved cooling*,
  Nucl. Phys. B **413**, 535–552 (1994) (`arXiv:hep-lat/9309009`, Eq. (19) at `ε = 1`) show that
  smooth discretized instantons of scale `ρ ≫ a` have Wilson defect action
  `2 π² {1 - (1/5)(a/ρ)² + …} < 2 π²` and lose local stability (shrinking under relaxation toward
  lattice-scale configurations studied numerically by **M. Kremer et al.**, Nucl. Phys. B **305**,
  109–125 (1988); **D. J. R. Pugh and M. Teper**, Phys. Lett. B **224**, 159–165 (1989);
  **M. Göckeler et al.**, Phys. Lett. B **233**, 192–196 (1989); and **T. DeGrand, A. Hasenfratz,
  and D. Zhu**, Nucl. Phys. B **475**, 321–338 (1996), `arXiv:hep-lat/9603015`). Continuum
  equivariant non-self-dual saddles on `S⁴` (**L. Sadun and J. Segert**, Commun. Math. Phys.
  **145**, 363–391 (1992); **G. Bor**, Commun. Math. Phys. **145**, 393–410 (1992); **T. Parker**,
  Invent. Math. **107**, 397–429 (1992)) occur strictly above `2 π²`, while in `d = 3`,
  **B. Yates** (`https://zenodo.org/records/25555451`, Dec 2026) classifies finite-index stationary
  `SU(2)` fields on `ℤ³` whose holonomy reduces to central `±I₂` links in a suitable gauge.
  Claims 1 and 2 establish exact, genuinely non-Abelian (`¬ IsAbelianGaugeReducible`), cut-locus-free
  (`d_p < 1`), strictly aligned (`D_e < 6`) stationary `SU(2)` Wilson critical points strictly
  below `2 π²` in four dimensions (where equivariant minimization produces a critical point that
  may be an unstable saddle in non-equivariant directions, consistent with cooling instability).
- **All-amplitude Abelian / Cartan stationary gap, `ℝP²` torsion, and quaternionic Bochner bounds**:
  **V. K. Mitrjushkin**, *Classical solutions on lattices and abelian dominance*, Phys. Lett. B
  **495**, 211–217 (2000) (`arXiv:hep-lat/0002027`, §2) studies periodic Abelian lattice monopole
  solutions governed by the discrete `sin θ` stationarity equation, while prior continuum and
  lattice stationary Yang–Mills gap theorems (**J.-P. Bourguignon and H. B. Lawson**, Commun. Math.
  Phys. **79**, 189–230 (1981); **P. M. N. Feehan**, Adv. Math. **296**, 55–84 (2016);
  **M. J. Gursky, C. L. Kelleher, and J. Streets**, Commun. Math. Phys. **361**, 1155–1167 (2018);
  **B. Yates**, Zenodo `25556265`, `25552076`, `25561251`, `25552228`; **L. Eriksson**, Zenodo
  `25245361`; and `YangMills4DStationaryGap` Clauses 2–5) require pointwise small curvature, small
  global critical norm, or `d = 3` finite index. Claim 3 removes all pointwise defect restrictions
  across the entire Abelian-reducible sector on `ℤ⁴` (`S_def > 54 / 5`, approached by the `S_def = 12`
  center-flip fluxon), Claim 4 forces uniform scale-critical `ℝP²` non-commutativity on any
  sub-`12 π² / 11` stationary candidate, and Claim 5 provides an all-amplitude quaternionic
  Bochner identity and intermediate-curvature determinant exclusion up to `|I₂ - U_p|_ℍ ≤ 21 / 100`.
  All results concern deterministic classical critical points of the Wilson action rather than
  quantum Gibbs spectral gaps.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DStationaryGap
open scoped BigOperators Matrix

/-! ## Section 1: Coordinate-Free Quaternionic and `𝔰𝔲(2)` Matrix Operations -/

/-- Normalized quaternion real part `Re(tr A) / 2` of a `2 × 2` complex matrix `A`. -/
noncomputable def quatMatRe (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  A.trace.re / 2

/-- Normalized real Frobenius / quaternion inner product `Re(tr(A Bᴴ)) / 2` on `2 × 2` complex
matrices, matching `SU(2) ⊂ ℍ ⊂ M₂(ℂ)`. -/
noncomputable def quatMatInner (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ((A * B.conjTranspose).trace.re) / 2

/-- Normalized squared Euclidean norm `Re(tr(A Aᴴ)) / 2` on `2 × 2` complex matrices. -/
noncomputable def quatMatNormSq (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  quatMatInner A A

/-- Normalized Euclidean norm `√(Re(tr(A Aᴴ)) / 2)` on `2 × 2` complex matrices, matching the
quaternion modulus `|q|_ℍ` on `ℍ ⊂ M₂(ℂ)`. -/
noncomputable def quatMatNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (quatMatNormSq A)

/-- Skew-Hermitian projection `(A - Aᴴ) / 2`, extracting the pure imaginary quaternion
(`𝔰𝔲(2)`) component of `A ∈ SU(2) ⊂ ℍ`. -/
noncomputable def quatMatIm (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (A - A.conjTranspose)

/-- Unit sphere `S(𝔰𝔲(2)) ≅ S²` of skew-Hermitian, traceless `2 × 2` complex matrices of unit
quaternionic norm. -/
def IsUnitImaginaryQuatMat (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  X.conjTranspose = -X ∧ X.trace = 0 ∧ quatMatNormSq X = 1

/-- Coordinate-free scalar triple product `det(X₁, X₂, X₃) = -Re_ℍ(X₁ X₂ X₃)` for pure imaginary
quaternions `X₁, X₂, X₃ ∈ 𝔰𝔲(2) ⊂ M₂(ℂ)` (taking the value `+1` on the right-handed basis
`(i σ₃, i σ₂, i σ₁)` and `< 0` on continuum self-dual and anti-self-dual `SU(2)` curvatures). -/
noncomputable def su2TripleDet (X₁ X₂ X₃ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  -quatMatRe (X₁ * X₂ * X₃)

/-! ## Section 2: Link Alignment, Abelian Gauge Reducibility, Periodic 4-Tori, and `ℝP²` Torsion -/

/-- Backward unit lattice shift `x - e_μ` on `ℤ⁴`. -/
def unShiftSiteZ4 (x : SiteZ4) (μ : Fin 4) : SiteZ4 :=
  Function.update x μ (x μ - 1)

/-- Elementary plaquette on `ℤ⁴` based at `x` spanned by distinct axes `μ ≠ ν`, ordered positively. -/
def unorderedPlaquetteZ4 (x : SiteZ4) (μ ν : Fin 4) (h : μ ≠ ν) : PlaquetteZ4 :=
  if hlt : μ < ν then ⟨(x, μ, ν), hlt⟩
  else ⟨(x, ν, μ), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩

/-- Total defect `D_e(U) = ∑_{p ∋ e} d_p(U) ∈ [0, 12]` of the 6 elementary plaquettes incident to a
directed link `e = (x, μ)` on `ℤ⁴`; strict link alignment corresponds to `D_e(U) < 6`. -/
noncomputable def linkDefectSumZ4 {N : ℕ} (U : LinkField (SUN N)) (e : LinkZ4) : ℝ :=
  ∑ ν : { ν : Fin 4 // e.2 ≠ ν },
    (plaquetteDefectZ4 U (unorderedPlaquetteZ4 e.1 e.2 ν.1 ν.2) +
      plaquetteDefectZ4 U (unorderedPlaquetteZ4 (unShiftSiteZ4 e.1 ν.1) e.2 ν.1 ν.2))

/-- Quaternionic plaquette chordal distance `f_p(U) = |I₂ - U_p|_ℍ = √(2 d_p(U)) ∈ [0, 2]` on `ℤ⁴`. -/
noncomputable def plaquetteChordZ4 (U : LinkField (SUN 2)) (p : PlaquetteZ4) : ℝ :=
  quatMatNorm (1 - (plaquetteHolonomyZ4 U p).1)

/-- Gauge reducibility to an Abelian (Cartan torus) subgroup on `ℤ⁴`: there exists a local `SU(N)`
gauge transformation `g` after which all link matrices commute pairwise. -/
def IsAbelianGaugeReducibleZ4 {N : ℕ} (U : LinkField (SUN N)) : Prop :=
  ∃ g : SiteZ4 → SUN N, ∀ e₁ e₂ : LinkZ4,
    gaugeTransformZ4 g U e₁ * gaugeTransformZ4 g U e₂ =
      gaugeTransformZ4 g U e₂ * gaugeTransformZ4 g U e₁

/-- Unoriented `ℝP²` covariant rotation angle
`τ_L(U, e) = arccos |⟨L(x), U_e L(x + e_μ) U_e⁻¹⟩_ℍ| ∈ [0, π / 2]`
of a unit adjoint direction field `L : SiteZ4 → S(𝔰𝔲(2))` across link `e = (x, μ)` on `ℤ⁴`
(invariant under arbitrary sitewise sign flips `L(x) ↦ ± L(x)`). -/
noncomputable def adjointLineAngleZ4 (U : LinkField (SUN 2))
    (L : SiteZ4 → Matrix (Fin 2) (Fin 2) ℂ) (e : LinkZ4) : ℝ :=
  Real.arccos (|quatMatInner (L e.1) ((U e).1 * L (shiftSiteZ4 e.1 e.2) * ((U e)⁻¹).1)|)

/-- Isotropic 4D periodic torus side-length profile `(L, L, L, L)` representing `(ℤ / L ℤ)⁴`. -/
abbrev isoTorus4D (L : ℕ) : Fin 4 → ℕ :=
  fun _ => L

/-- Backward unit lattice shift `x - e_μ` on a periodic 4D torus `Site4D L`. -/
def unShiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  Function.update x μ (x μ - 1)

/-- Elementary plaquette on `Site4D L` based at `x` spanned by distinct axes `μ ≠ ν`. -/
def unorderedPlaquette4D {L : Fin 4 → ℕ} (x : Site4D L) (μ ν : Fin 4) (h : μ ≠ ν) :
    Plaquette4D L :=
  if hlt : μ < ν then ⟨(x, μ, ν), hlt⟩
  else ⟨(x, ν, μ), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩

/-- Normalized elementary Wilson plaquette defect `1 - Re(tr U_p) / N ∈ [0, 2]` on `Plaquette4D L`. -/
noncomputable def plaquetteDefectTorus4D {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) : ℝ :=
  1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)

/-- Unscaled 4D Wilson defect action `S_def(U) = wilsonAction 1 U` on a periodic 4D torus. -/
noncomputable def wilsonDefectActionTorus4D {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) : ℝ :=
  wilsonAction 1 U

/-- Total defect `D_e(U) = ∑_{p ∋ e} d_p(U)` of the 6 incident elementary plaquettes of a link
`e = (x, μ)` on a periodic 4D torus `Site4D L` (with `L_ν ≥ 2`). -/
noncomputable def linkDefectSumTorus4D {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (e : Link4D L) : ℝ :=
  ∑ ν : { ν : Fin 4 // e.2 ≠ ν },
    (plaquetteDefectTorus4D U (unorderedPlaquette4D e.1 e.2 ν.1 ν.2) +
      plaquetteDefectTorus4D U (unorderedPlaquette4D (unShiftSite e.1 ν.1) e.2 ν.1 ν.2))

/-- Global pure-gauge equivalence to the trivial vacuum configuration `1` on a periodic 4D torus. -/
def IsPureGaugeTorus4D {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) : Prop :=
  ∃ g : Site4D L → SUN N, U = gaugeTransform g (fun _ => 1)

/-- Gauge reducibility to an Abelian subgroup on a periodic 4D torus `Site4D L`. -/
def IsAbelianGaugeReducibleTorus4D {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) : Prop :=
  ∃ g : Site4D L → SUN N, ∀ e₁ e₂ : Link4D L,
    gaugeTransform g U e₁ * gaugeTransform g U e₂ =
      gaugeTransform g U e₂ * gaugeTransform g U e₁

/-- Manifold-intrinsic first-variation stationarity of `wilsonDefectActionTorus4D` on `Site4D L`. -/
def IsStationaryWilsonTorus4D {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) : Prop :=
  ∀ γ : ℝ → GaugeConfig N L,
    γ 0 = U →
    (∀ (e : Link4D L) (i j : Fin N), DifferentiableAt ℝ (fun t : ℝ => (γ t e).1 i j) 0) →
    HasDerivAt (fun t : ℝ => wilsonDefectActionTorus4D (γ t)) 0 0

/-! ## Section 3: 16-Sign Quaternionic Bochner Operators and Curvature Triple-Product Functionals -/

/-- The 16 spacetime axis-sign vectors `s ∈ {±1}⁴` encoded via `Bool` (`true ↦ +1`, `false ↦ -1`). -/
abbrev AxisSign4D : Type :=
  Fin 4 → Bool

/-- Ordered pairs of spacetime axes `(i, j)` with `0 ≤ i < j < 4` (6 coordinate planes). -/
abbrev PlanePair4D : Type :=
  { p : Fin 4 × Fin 4 // p.1 < p.2 }

/-- Ordered triples of spacetime axes `(i, j, k)` with `0 ≤ i < j < k < 4` (4 coordinate 3-spaces). -/
abbrev AxisTriple4D : Type :=
  { t : Fin 4 × Fin 4 × Fin 4 // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

/-- Signed unit lattice step `x + s_μ e_μ` on `ℤ⁴`. -/
def signedShiftZ4 (x : SiteZ4) (μ : Fin 4) (s : Bool) : SiteZ4 :=
  if s then shiftSiteZ4 x μ else unShiftSiteZ4 x μ

/-- Signed link parallel transport `U_{x, s_μ e_μ}` from `x` to `signedShiftZ4 x μ s` on `ℤ⁴`. -/
def signedLinkZ4 {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) (μ : Fin 4) (s : Bool) : G :=
  if s then U (x, μ) else (U (unShiftSiteZ4 x μ, μ))⁻¹

/-- Elementary plaquette holonomy based at `e.1` starting along link `e = (x, μ)` and turning along
`ε e_ν`, so all 6 incident plaquettes around `e` are transported to the common local gauge frame
at `x`. -/
def linkOrientedPlaquetteZ4 {G : Type*} [Group G]
    (U : LinkField G) (e : LinkZ4) (ν : Fin 4) (ε : Bool) : G :=
  U e * signedLinkZ4 U (shiftSiteZ4 e.1 e.2) ν ε *
    (U (signedShiftZ4 e.1 ν ε, e.2))⁻¹ * (signedLinkZ4 U e.1 ν ε)⁻¹

/-- Gauge-covariant discrete Euler–Lagrange link force
`J_e(U) = ∑_{p ∋ e} Im_ℍ(U_p) ∈ 𝔰𝔲(2) ⊂ M₂(ℂ)` at link `e = (x, μ)` on `ℤ⁴`
(vanishing for all `e` precisely on stationary configurations `IsStationaryWilsonZ4 U`). -/
noncomputable def linkForceMatZ4 (U : LinkField (SUN 2)) (e : LinkZ4) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ ν : { ν : Fin 4 // e.2 ≠ ν },
    (quatMatIm (linkOrientedPlaquetteZ4 U e ν.1 true).1 +
      quatMatIm (linkOrientedPlaquetteZ4 U e ν.1 false).1)

/-- Two-step signed covariant transport `U_{x, s_i e_i} U_{x + s_i e_i, s_j e_j}` from `x` to
`x + s_i e_i + s_j e_j` on `ℤ⁴`. -/
def twoStepTransportZ4 {G : Type*} [Group G]
    (U : LinkField G) (s : AxisSign4D) (x : SiteZ4) (i j : Fin 4) : G :=
  signedLinkZ4 U x i (s i) * signedLinkZ4 U (signedShiftZ4 x i (s i)) j (s j)

/-- Quadrant plaquette holonomy
`P_{i j}^s(U, x) = U_{x, s_i e_i} U_{x + s_i e_i, s_j e_j} U_{x + s_j e_j, s_i e_i}⁻¹ U_{x, s_j e_j}⁻¹`
based at `x` in the signed `(s_i e_i, s_j e_j)` quadrant on `ℤ⁴`. -/
def signedPlaquetteHolonomyZ4 {G : Type*} [Group G]
    (U : LinkField G) (s : AxisSign4D) (x : SiteZ4) (i j : Fin 4) : G :=
  twoStepTransportZ4 U s x i j * (twoStepTransportZ4 U s x j i)⁻¹

/-- Quadrant plaquette defect matrix `B_{i j}^s(U, x) = I₂ - P_{i j}^s(U, x) ∈ M₂(ℂ)`. -/
def signedPlaquetteDefectMatZ4 (U : LinkField (SUN 2)) (s : AxisSign4D)
    (x : SiteZ4) (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 - (signedPlaquetteHolonomyZ4 U s x i j).1

/-- Multiplier matrix `C_{i j}^s(U, x)` of the covariant shift commutator `F_{i j}^s = [T_i^s, T_j^s]`
where `(T_i^s u)(x) = U_{x, s_i e_i} u(x + s_i e_i)`. -/
def covariantCommutatorMatZ4 (U : LinkField (SUN 2)) (s : AxisSign4D)
    (x : SiteZ4) (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (twoStepTransportZ4 U s x i j).1 - (twoStepTransportZ4 U s x j i).1

/-- Multiplier matrix `Δ_k^s C_{i j}^s(U, x)` of the iterated covariant commutator
`∂_k^s F_{i j}^s = [T_k^s, [T_i^s, T_j^s]]` at site `x` on `ℤ⁴`. -/
def covariantDerivCommutatorMatZ4 (U : LinkField (SUN 2)) (s : AxisSign4D)
    (x : SiteZ4) (i j k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  let x_k := signedShiftZ4 x k (s k)
  let x_ij := signedShiftZ4 (signedShiftZ4 x i (s i)) j (s j)
  (signedLinkZ4 U x k (s k)).1 * covariantCommutatorMatZ4 U s x_k i j -
    covariantCommutatorMatZ4 U s x i j * (signedLinkZ4 U x_ij k (s k)).1

/-- Quadrant vertex curvature norm `H_s(U, x) = √(∑_{i < j} |I₂ - P_{i j}^s(U, x)|_ℍ²)` on `ℤ⁴`,
satisfying `∑'_{x ∈ ℤ⁴} H_s(U, x)² = 2 S_def(U)` for every sign vector `s ∈ {±1}⁴`. -/
noncomputable def vertexCurvatureNormZ4 (U : LinkField (SUN 2)) (s : AxisSign4D)
    (x : SiteZ4) : ℝ :=
  Real.sqrt (∑ p : PlanePair4D,
    quatMatNormSq (signedPlaquetteDefectMatZ4 U s x p.1.1 p.1.2))

/-- 16-sign-averaged cubic vertex-curvature moment `𝒜(U) = 𝔼_s ∑'_{x ∈ ℤ⁴} H_s(U, x)³`. -/
noncomputable def bochnerCubicMomentZ4 (U : LinkField (SUN 2)) : ℝ :=
  (1 / 16 : ℝ) * ∑ s : AxisSign4D, ∑' x : SiteZ4, vertexCurvatureNormZ4 U s x ^ 3

/-- 16-sign-averaged determinant triple-product functional
`𝒯(U) = 12 𝔼_s ∑'_{x ∈ ℤ⁴} ∑_{i < j < k} det(Im_ℍ P_{i j}^s, Im_ℍ P_{j k}^s, Im_ℍ P_{k i}^s)`.
Under `B_r = d_r I₂ - X_r`, `-12 Re_ℍ(B₁ B₂ B₃)` contributes `-𝒯(U)` to the Bochner RHS. -/
noncomputable def bochnerTripleDetFunctionalZ4 (U : LinkField (SUN 2)) : ℝ :=
  (12 / 16 : ℝ) * ∑ s : AxisSign4D, ∑' x : SiteZ4, ∑ t : AxisTriple4D,
    su2TripleDet
      (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.1 t.1.2.1).1)
      (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.1 t.1.2.2).1)
      (quatMatIm (signedPlaquetteHolonomyZ4 U s x t.1.2.2 t.1.1).1)

/-- Sign-consistent normalized gauge-invariant determinant ratio
`η(U) = max(0, -𝒯(U)) / (√(32 / 3) · 𝒜(U)) ∈ [0, 1]` on non-flat finite-action `SU(2)` fields. -/
noncomputable def bochnerDetRatioZ4 (U : LinkField (SUN 2)) : ℝ :=
  max 0 (-bochnerTripleDetFunctionalZ4 U) /
    (Real.sqrt (32 / 3 : ℝ) * bochnerCubicMomentZ4 U)

/-! ## Section 4: Flagship Claims -/

/-- **Even-Torus Existence of Strictly Aligned, Cut-Locus-Free, Genuinely Non-Abelian Stationary
`SU(2)` Wilson Critical Points on `(ℤ / L ℤ)⁴`**:
For every even `L ≥ 4`, the untwisted periodic 4-torus `(ℤ / L ℤ)⁴` admits an exact stationary,
non-pure-gauge, genuinely non-Abelian (`¬ IsAbelianGaugeReducibleTorus4D U`) `SU(2)` configuration
`U` satisfying `0 < S_def(U) < 371 / 20` (hence `< 2 π²`), strict link alignment
`∀ e, D_e(U) ≤ S_def(U) / 4` (`< 6`), and cut-locus avoidance `∀ p, d_p(U) ≤ S_def(U) / 24`
(`< 1`). -/
def Claim.evenTorusNonAbelianAlignedStationaryCriticalPointSU2 : Prop :=
  ∀ (L : ℕ) [NeZero L],
    4 ≤ L → Even L →
    ∃ U : GaugeConfig 2 (isoTorus4D L),
      IsStationaryWilsonTorus4D U ∧
      ¬ IsPureGaugeTorus4D U ∧
      ¬ IsAbelianGaugeReducibleTorus4D U ∧
      0 < wilsonDefectActionTorus4D U ∧
      wilsonDefectActionTorus4D U < 371 / 20 ∧
      (∀ e : Link4D (isoTorus4D L),
        linkDefectSumTorus4D U e ≤ wilsonDefectActionTorus4D U / 4) ∧
      (∀ p : Plaquette4D (isoTorus4D L),
        plaquetteDefectTorus4D U p ≤ wilsonDefectActionTorus4D U / 24)

/-- **Infinite-Lattice `ℤ⁴` Existence of Strictly Aligned, Cut-Locus-Free, Genuinely Non-Abelian
Stationary `SU(2)` Wilson Critical Points**:
There exists an exact stationary, non-pure-gauge, genuinely non-Abelian
(`¬ IsAbelianGaugeReducibleZ4 U`) finite-action `SU(2)` link configuration `U` on `ℤ⁴` satisfying
`0 < S_def(U) < 169967 / 10000` (hence `< 2 π²`), strict link alignment
`∀ e, D_e(U) ≤ S_def(U) / 4` (`< 17 / 4 < 6`), and cut-locus avoidance
`∀ p, d_p(U) ≤ S_def(U) / 24` (`< 1`). -/
def Claim.z4NonAbelianAlignedStationaryCriticalPointSU2 : Prop :=
  ∃ U : LinkField (SUN 2),
    IsStationaryWilsonZ4 U ∧
    ¬ IsPureGaugeZ4 U ∧
    ¬ IsAbelianGaugeReducibleZ4 U ∧
    0 < wilsonDefectActionZ4 U ∧
    wilsonDefectActionZ4 U < 169967 / 10000 ∧
    (∀ e : LinkZ4, linkDefectSumZ4 U e ≤ wilsonDefectActionZ4 U / 4) ∧
    (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ wilsonDefectActionZ4 U / 24)

/-- **All-Amplitude Cartan Stationary Action Gap (`S_def > 54 / 5`) on `ℤ⁴`**:
Every non-pure-gauge finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` that is
gauge-reducible to an Abelian subgroup (`IsAbelianGaugeReducibleZ4 U`, with zero pointwise
plaquette-defect cap) satisfies `(54 / 5 : ℝ) < wilsonDefectActionZ4 U` (and therefore
`12 * π ^ 2 / 11 < wilsonDefectActionZ4 U`). -/
def Claim.allAmplitudeCartanStationaryActionGapSU2 : Prop :=
  ∀ U : LinkField (SUN 2),
    IsStationaryWilsonZ4 U →
    IsAbelianGaugeReducibleZ4 U →
    ¬ IsPureGaugeZ4 U →
    (54 / 5 : ℝ) < wilsonDefectActionZ4 U

/-- **Scale-Critical `ℝP²` Adjoint-Line `ℓ⁴` Torsion Lower Bound on Sub-Threshold Stationary
`SU(2)` Fields on `ℤ⁴`**:
For every hypothetical non-pure-gauge finite-action stationary `SU(2)` link configuration `U` on
`ℤ⁴` with `wilsonDefectActionZ4 U ≤ 12 * π ^ 2 / 11` (a class that may be empty) and every
sitewise unit adjoint field `L : SiteZ4 → S(𝔰𝔲(2))`, if `e ↦ τ_L(U, e) ^ 4` is summable on
`LinkZ4`, then `(1 / 50) ^ 4 < ∑' e : LinkZ4, adjointLineAngleZ4 U L e ^ 4`. -/
def Claim.subThresholdAdjointLineL4TorsionLowerBoundSU2 : Prop :=
  ∀ (U : LinkField (SUN 2)) (L : SiteZ4 → Matrix (Fin 2) (Fin 2) ℂ),
    IsStationaryWilsonZ4 U →
    ¬ IsPureGaugeZ4 U →
    wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11 →
    (∀ x : SiteZ4, IsUnitImaginaryQuatMat (L x)) →
    Summable (fun e : LinkZ4 => adjointLineAngleZ4 U L e ^ 4) →
    (1 / 50 : ℝ) ^ 4 < ∑' e : LinkZ4, adjointLineAngleZ4 U L e ^ 4

/-- **Exact 16-Sign Quaternionic Bochner Identity and Sign-Consistent Determinant-Controlled
Intermediate-Curvature Action Gap on `ℤ⁴`**:
1. *(Exact 16-sign quaternionic Bochner identity)*: For every finite-action `SU(2)` link
   configuration `U` on `ℤ⁴` (with no stationarity or smallness hypothesis), all three infinite
   series converge and satisfy
   `𝔼_s ∑_{i < j, k} ‖∂_k^s F_{i j}^s‖₂² = ∑_e (D_e² + |J_e|_ℍ²) - 12 𝔼_s ∑_x ∑_{i < j < k} Re_ℍ(B_{i j}^s B_{j k}^s B_{k i}^s)`.
2. *(Sign-consistent determinant ratio bound and exclusion up to `|I₂ - U_p|_ℍ ≤ 21 / 100`)*:
   Every hypothetical non-pure-gauge stationary `SU(2)` field `U` on `ℤ⁴` with
   `∀ p, |I₂ - U_p|_ℍ ≤ b` satisfies `0 < 𝒜(U)`, `0 ≤ η(U) ≤ 1`, and
   `1 ≤ (√(32 / 3) η(U) + 3 √6 b) ((3903 / 50000) √(2 S_def(U)) + (√6 / 2) b)`; in particular, if
   `0 ≤ 𝒯(U)` and `∀ p, |I₂ - U_p|_ℍ ≤ 21 / 100`, then `12 * π ^ 2 / 11 < wilsonDefectActionZ4 U`
   (noting that the sub-threshold small/intermediate-curvature stationary class on `ℤ⁴` may be
   empty). -/
def Claim.quaternionicBochnerAndDeterminantExclusionGapSU2 : Prop :=
  (∀ U : LinkField (SUN 2),
      HasFiniteWilsonActionZ4 U →
      (∀ (s : AxisSign4D) (p : PlanePair4D) (k : Fin 4),
        Summable (fun x : SiteZ4 =>
          quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k))) ∧
      Summable (fun e : LinkZ4 =>
        linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e)) ∧
      (∀ (s : AxisSign4D) (t : AxisTriple4D),
        Summable (fun x : SiteZ4 =>
          quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
            signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
            signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1))) ∧
      ((1 / 16 : ℝ) * ∑ s : AxisSign4D, ∑ p : PlanePair4D, ∑ k : Fin 4,
          ∑' x : SiteZ4, quatMatNormSq (covariantDerivCommutatorMatZ4 U s x p.1.1 p.1.2 k)) =
        (∑' e : LinkZ4, (linkDefectSumZ4 U e ^ 2 + quatMatNormSq (linkForceMatZ4 U e))) -
        (12 / 16 : ℝ) * ∑ s : AxisSign4D, ∑ t : AxisTriple4D, ∑' x : SiteZ4,
          quatMatRe (signedPlaquetteDefectMatZ4 U s x t.1.1 t.1.2.1 *
            signedPlaquetteDefectMatZ4 U s x t.1.2.1 t.1.2.2 *
            signedPlaquetteDefectMatZ4 U s x t.1.2.2 t.1.1)) ∧
  (∀ (U : LinkField (SUN 2)) (b : ℝ),
      IsStationaryWilsonZ4 U →
      ¬ IsPureGaugeZ4 U →
      (∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ b) →
      0 < bochnerCubicMomentZ4 U ∧
        0 ≤ bochnerDetRatioZ4 U ∧
        bochnerDetRatioZ4 U ≤ 1 ∧
        (1 : ℝ) ≤
          (Real.sqrt (32 / 3 : ℝ) * bochnerDetRatioZ4 U + 3 * Real.sqrt 6 * b) *
            ((3903 / 50000 : ℝ) * Real.sqrt (2 * wilsonDefectActionZ4 U) +
              (Real.sqrt 6 / 2) * b)) ∧
  (∀ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U →
      ¬ IsPureGaugeZ4 U →
      0 ≤ bochnerTripleDetFunctionalZ4 U →
      (∀ p : PlaquetteZ4, plaquetteChordZ4 U p ≤ 21 / 100) →
      12 * Real.pi ^ 2 / 11 < wilsonDefectActionZ4 U)

end TruthMines.Results.YangMills4DStationaryInstantonAndGap
