import TruthMines.Frontier
import TruthMines.BorsukLowDimension.ThreeContactContinuousObstruction
import TruthMines.BorsukLowDimension.AdaptiveRadialObstruction
import TruthMines.BorsukLowDimension.DoubleTriangleFiveCover
import TruthMines.BorsukLowDimension.FixedContactFrameBlocker
import TruthMines.BorsukLowDimension.TwoContactFrameBlocker
import TruthMines.BorsukLowDimension.EighteenFrameBlocker
import TruthMines.BorsukLowDimension.WeierstrassNineFrameBlocker
import TruthMines.BorsukLowDimension.FourContactJungDeficit
import TruthMines.BorsukLowDimension.FourContactHyperplaneFiveCover

/-!
# Named Questions and Frontier for Four-Dimensional Borsuk Partitions

Borsuk (1933) asked whether every bounded subset of `ℝᵈ` of diameter `1` can be partitioned into
`d + 1` subsets of diameter strictly less than `1`. While positive for `d ≤ 3` (Eggleston 1955;
Grünbaum 1957; Heppes 1957) and negative for `d ≥ 64` (Bondarenko 2014; Jenrich–Brouwer 2014),
dimension `d = 4` (`b(4) ∈ {5, 6}`, Chalmers 2026, `arXiv:2611.17375v1`) remains open.

Recent computer-assisted preprints resolve five-part coverings at opposite ends of the nontrivial
squared circumradius range `[1/4, 2/5]` given by Jung's theorem in dimension `d = 4`
(`R² ≤ d / (2(d + 1)) = 2/5 = 0.4`, while `R² = 3/8 = 0.375` is the `d = 3` / four-contact
threshold above which five contacts are forced): small squared circumradii `R² ≤ 773/2500 = 0.3092`
(Pullagurla 2026) and near-Jung large squared circumradii (`R² ≥ 97/250 = 0.388`, Yu 2026;
`R² ≥ 187/500 = 0.374`, Peng–Wu 2026 v3.0.0, `doi:10.5281/zenodo.24895332`; improved to
`R² ≥ 373/1000 = 0.373` in Peng–Wu 2026 v3.1.0, `https://github.com/zxcipo753/borsuk4d-five-partition`,
Theorem 1.1, whose Theorem 2.1 also covers the four-contact lens on `[373/1000, 3/8]`
(squared chamber diameter at most `0.999892900` on `[0.373, 0.3739]`) and whose Theorem 5.6
gives diameter `< 0.9925` at the regular tetrahedron),
leaving the intermediate band `R² ∈ (0.3092, 0.373)` open. An earlier August 2026 ProofAtlas
workspace preview (`https://www.proofatlas.ai/collaboration/borsuk-problem-r4/`,
`research-preview.borsuk-problem-r4.v001`, tagged `not formally verified`) records `r ≥ 303/800`
solely for five-contact configurations above `3/8` and lists an intermediate `Four-contact strip`
route node (`BP4-T10`/`T11`/`T20`/`T21`) whose public record discloses no theorem statement, no
lower `R²` endpoint below `3/8`, no diameter bound, and no executed or downloadable certificate
(marked `reported unreproduced`).

This package advances the four-dimensional problem on two fronts:
1. **Minimal-Circumball Jung–Gram Contact Stratification and the Four-Contact Strip
   `R² ∈ [93/250, 3/8] = [0.372, 0.375]` (`FourContactJungDeficit`, `FourContactHyperplaneFiveCover`)**:
   Every nonempty diameter-one subset `S ⊆ ℝ⁴` admits a minimal enclosing ball `B̄(c₀, R)`
   supported by an affinely independent boundary contact simplex of size `1 ≤ m ≤ 5` satisfying the
   exact `m`-contact Jung–Gram identity (`R² > 1/3 ⟹ m ≥ 4`, `m = 4 ⟹ R² ≤ 3/8`), and *every*
   four-contact configuration across `93/250 ≤ R²` (`0.372 ≤ R² ≤ 0.375`, extending the four-contact
   range strictly below Peng–Wu's `373/1000 = 0.373` Theorem 2.1 endpoint into `(0.3092, 0.373)`)
   admits a pure-halfspace five-part cover of Euclidean diameter `≤ √(999/1000) < 1`
   (`≤ √(985/1000) < 0.9925 ≤ 199/200` at `R² = 3/8`), reducing `b(4) = 5` on `[93/250, 3/8]`
   strictly to full-dimensional five-contact boundary simplices `m = 5` (which remain open on
   `[93/250, 373/1000)`).
2. **Equilateral Three-Contact Adaptive Frames and Plane-2 Chebyshev–Jung Regimes at `R² = 1/3`
   (`ThreeContactAdaptiveFrames`, `AcuteChebyshevCore`, `PolarCapAdaptiveSplit`)**:
   At the midpoint `R² = 1/3 ≈ 0.3333`, compact convex diameter-one bodies `K ⊆ H₃(1/3)`
   (`Admissible K`), six-contact orthogonal double-triangle hulls, and continuous/finite-frame
   obstructions are resolved across the Plane-2 Chebyshev–Jung staircase (`‖c_V‖ ≥ 7/50`), the
   polar acute cap (`ρ ≥ 23/40`), and all Plane-2 `SO(2)`-invariant bodies (`PlaneTwoRotInvariant K`).

All polyhedral diameter bounds are certified inside the Lean 4 kernel via exact GMP `Nat`
vertex-enumeration certificates (`SimplePolytopeCert.PolyCertZ.diam_le`, `checkBipartite3Z_sound`)
with zero `native_decide`.
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension

open ThreeContactAdaptiveFrames (Admissible FrameSplits)
open PlaneTwoRotationallyInvariantSplit (PlaneTwoRotInvariant
  forall_angle_exists_frameSplits_of_planeTwoRotInvariant)
open ChebyshevJungStaircase (IsPlane2ChebyshevDisk admissible_exists_plane2_chebyshev_disk
  chebyshev_disk_pythagorean_le)
open AcuteChebyshevCore (acute_chebyshev_jung_le)
open PolarCapAdaptiveSplit (exists_frameSplits_of_chebyshev_radius_ge_23_40)
open ThreeContactContinuousObstruction (
  admissible_connected_cell_arc_lt_eight_arctan_inv_three
  not_admissible_two_chords_cover_circle_by_connected_arcs
  unsplit_angle_multi_chord_or_diagonal_pinhole
  admissible_five_part_cover_of_chebyshev_or_rotInvariant)
open FourContactJungDeficit (IsMinimalCircumball IsContactSimplex IsFourContactConfig
  exists_minimal_circumball exists_minimal_circumball_contacts_of_isMinimalCircumball
  jung_four_dim_rad_sq_le_two_fifths)
open FourContactHyperplaneFiveCover (four_contact_three_eighths_five_cover
  four_contact_strip_93_250_five_cover
  minimal_circumball_strip_93_250_five_cover_or_five_contacts)

/-! ## Settled questions -/

/-- **Five-Part Hyperplane-Slab Cover Across the Four-Contact Strip `R² ∈ [93 / 250, 3 / 8]`**:
Every subset `S ⊆ ℝ⁴` of diameter at most `1` admitting a four-contact circumball configuration
(`IsFourContactConfig S c₀ R p lam`, which forces `R² ≤ 3 / 8 = 0.375`) with squared circumradius
`93 / 250 ≤ R²` (`R² ≥ 0.372`, extending the four-contact range strictly below Peng–Wu 2026 v3.1.0
Theorem 2.1's `373 / 1000 = 0.373` four-contact lens endpoint into `(0.3092, 0.373)`) can be
covered by five subsets of uniform Euclidean diameter at most `√(999 / 1000) < 1`, and at the
regular-tetrahedron ceiling `R² = 3 / 8` by five subsets of Euclidean diameter at most
`√(985 / 1000) < 0.9925 ≤ 199 / 200 = 0.995` (Peng–Wu's certificates for Theorem 5.6 give squared diameter
at most `0.98408851763685` at this endpoint). -/
@[open_question, search_keys "four-dimensional Borsuk problem" "four-contact circumball configuration" "squared circumradius 93/250 to 3/8" "ordered Hadamard frame" "simple polytope vertex certificate"]
def FourContactHyperplaneStripFiveCover : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin 4))) (c0 : EuclideanSpace ℝ (Fin 4)) (R : ℝ)
    (p : Fin 4 → EuclideanSpace ℝ (Fin 4)) (lam : Fin 4 → ℝ),
    IsFourContactConfig S c0 R p lam →
    ((R ^ 2 = 3 / 8 →
      ∃ parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)),
        (S ⊆ ⋃ i, parts i) ∧
        ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i,
          dist x y ≤ Real.sqrt (985 / 1000) ∧ dist x y ≤ 199 / 200) ∧
     (93 / 250 ≤ R ^ 2 →
      ∃ parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)),
        (S ⊆ ⋃ i, parts i) ∧
        ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i,
          dist x y ≤ Real.sqrt (999 / 1000) ∧ Real.sqrt (999 / 1000) < 1))

/-- Proof of `FourContactHyperplaneStripFiveCover` via the 12-leaf (`60`-polytope) pure-kernel
Hadamard–Gram–Schmidt certificate tree. -/
theorem fourContactHyperplaneStripFiveCover_proved :
    FourContactHyperplaneStripFiveCover :=
  fun _ _ _ _ _ hcfg =>
    ⟨fun hR => four_contact_three_eighths_five_cover hcfg hR,
     fun hR => four_contact_strip_93_250_five_cover hcfg hR⟩

/-- **Minimal-Circumball Jung–Gram Contact Stratification and Reduction to Five-Contact Simplices
on `R² ∈ [93 / 250, 3 / 8]`**:
Every nonempty subset `S ⊆ ℝ⁴` of Euclidean diameter at most `1` admits a minimal enclosing closed
ball `B̄(c₀, R)` (`IsMinimalCircumball S c₀ R`) satisfying `R² ≤ 2 / 5` and supported by an
affinely independent boundary contact simplex `p : Fin m → closure S` of cardinality `1 ≤ m ≤ 5`
with strictly positive barycentric weights summing to `c₀` (`IsContactSimplex S c₀ R m p lam`);
furthermore, whenever `93 / 250 ≤ R² ≤ 3 / 8`, either `S` admits a five-part cover of Euclidean
diameter at most `√(999 / 1000) < 1` (covering all `m ≤ 4` configurations, since `R² > 1 / 3`
excludes `m ≤ 3`), or `c₀` lies in the strict interior of a full-dimensional five-vertex boundary
contact simplex (`m = 5`). -/
@[open_question, search_keys "Borsuk conjecture in R^4" "minimal enclosing ball contact simplex" "Jung-Gram deficit stratification" "squared circumradius 0.372 to 0.375" "five-contact simplex reduction"]
def MinimalCircumballFourContactStripFiveContactReduction : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 4)),
    S.Nonempty →
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
    ∃ (c0 : EuclideanSpace ℝ (Fin 4)) (R : ℝ),
      IsMinimalCircumball S c0 R ∧
      R ^ 2 ≤ 2 / 5 ∧
      (∃ (m : ℕ), 1 ≤ m ∧ m ≤ 5 ∧
        ∃ (p : Fin m → EuclideanSpace ℝ (Fin 4)) (lam : Fin m → ℝ),
          IsContactSimplex S c0 R m p lam) ∧
      (93 / 250 ≤ R ^ 2 → R ^ 2 ≤ 3 / 8 →
        (∃ parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)),
          (S ⊆ ⋃ i, parts i) ∧
          ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i,
            dist x y ≤ Real.sqrt (999 / 1000) ∧ Real.sqrt (999 / 1000) < 1) ∨
        (∃ (p : Fin 5 → EuclideanSpace ℝ (Fin 4)) (lam : Fin 5 → ℝ),
          IsContactSimplex S c0 R 5 p lam))

/-- Proof of `MinimalCircumballFourContactStripFiveContactReduction`. -/
theorem minimalCircumballFourContactStripFiveContactReduction_proved :
    MinimalCircumballFourContactStripFiveContactReduction := by
  intro S hne hdiam
  have hdiam_norm : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1 := by
    intro x hx y hy; simpa [dist_eq_norm] using hdiam x hx y hy
  obtain ⟨c0, R, hmin⟩ := exists_minimal_circumball hne hdiam_norm
  refine ⟨c0, R, hmin, jung_four_dim_rad_sq_le_two_fifths hne hdiam_norm hmin,
    exists_minimal_circumball_contacts_of_isMinimalCircumball hne hdiam_norm hmin,
    fun hlo hhi =>
      minimal_circumball_strip_93_250_five_cover_or_five_contacts hne hdiam hmin hlo hhi⟩

/-- **All-Angle Adaptive-Frame Splitting for Plane-2 `SO(2)`-Invariant Bodies on `H₃(1/3)`**:
For every compact convex diameter-one body `K ⊆ ℝ⁴` enclosed in the equilateral three-contact
circumball hull `H₃(1/3)` (`Admissible K`) that is invariant under rotations of the second
coordinate plane (`PlaneTwoRotInvariant K`, permitting arbitrary asymmetric first-plane fibers up
to the sharp antipodal/diametral radius ceiling `ρ_V = 1/2`), and for *every* second-plane angle
`θ ∈ ℝ`, at least one of the three contact-anchored five-cell frames `(k, θ)` (`k ∈ Fin 3`) splits
`K` into five pieces of uniform Euclidean diameter strictly below `1`. -/
@[open_question, search_keys "four-dimensional Borsuk problem" "circumradius 1/sqrt(3)" "equilateral three-contact hull" "SO(2)-invariant adaptive frame" "bipartite Weierstrass polytope certificate"]
def PlaneTwoRotInvariantAllAngleAdaptiveSplit : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)),
    Admissible K → PlaneTwoRotInvariant K → ∀ θ : ℝ, ∃ k : Fin 3, FrameSplits K k θ

/-- Proof of `PlaneTwoRotInvariantAllAngleAdaptiveSplit` via the 55-box 3D bipartite Weierstrass
certificate suite (`1,540` simple 3D vertices). -/
theorem planeTwoRotInvariantAllAngleAdaptiveSplit_proved :
    PlaneTwoRotInvariantAllAngleAdaptiveSplit :=
  fun _ hK hrot θ => forall_angle_exists_frameSplits_of_planeTwoRotInvariant hK hrot θ

/-- **Three-Contact Adaptive-Frame Splitting on the Polar Acute Chebyshev Cap (`ρ ≥ 23 / 40`)**:
For every compact convex diameter-one body `K ⊆ ℝ⁴` enclosed in `H₃(1/3)` (`Admissible K`) whose
minimal-radius second-plane Chebyshev disk `(c₂, c₃, ρ)` satisfies `23 / 40 ≤ ρ` (`ρ ≥ 0.575`, up
to the 2D Jung / Plane-2 equilateral ceiling `ρ = 1 / √3 ≈ 0.57735`), aligning the second-plane
frame angle with the primary Chebyshev boundary witness direction forces at least one of the three
contact-anchored five-cell frames `(k, θ)` (`k ∈ Fin 3`) to split `K` into five pieces of uniform
Euclidean diameter strictly below `1`. -/
@[open_question, search_keys "four-dimensional Borsuk problem" "circumradius 1/sqrt(3)" "polar acute Chebyshev cap 23/40" "three-contact adaptive frame split" "4D bipartite polytope certificate"]
def PolarAcuteCapThreeContactAdaptiveSplit : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Admissible K →
    ∀ c2 c3 rho : ℝ, IsPlane2ChebyshevDisk K c2 c3 rho →
      23 / 40 ≤ rho → ∃ k : Fin 3, ∃ θ : ℝ, FrameSplits K k θ

/-- Proof of `PolarAcuteCapThreeContactAdaptiveSplit` via `PolarCapAdaptiveSplit`. -/
theorem polarAcuteCapThreeContactAdaptiveSplit_proved :
    PolarAcuteCapThreeContactAdaptiveSplit :=
  fun _ hK _ _ _ hcheb hrho => exists_frameSplits_of_chebyshev_radius_ge_23_40 hK hcheb hrho

/-- **Plane-2 Chebyshev Pythagorean & Acute Jung Laws and Unified Five-Part Cover on `H₃(1/3)`**:
Every admissible body `K ⊆ H₃(1/3)` (`Admissible K`) admits a minimal-radius second-plane
Chebyshev disk `(c₂, c₃, ρ)` obeying the Pythagorean inequality `c₂² + c₃² + ρ² ≤ 1 / 3` and—via
three acute/non-obtuse boundary witnesses for strict `1 / 2 < ρ` and Pythagorean boundary closure
at `ρ = 1 / 2`—the sharp Chebyshev–Jung inequality
`√(c₂² + c₃²) + √(ρ² - 1 / 4) ≤ 1 / (2 * √3)` for `1 / 2 ≤ ρ`, and admits a five-part cover of
uniform Euclidean diameter `< 1` whenever `(c₂, c₃, ρ)` lies in the Chebyshev–Jung staircase
(`√(c₂² + c₃²) + ρ ≤ 89/200`, or `‖c_V‖ ≥ 3/50 ∧ ρ ≤ 47/100`, or `‖c_V‖ ≥ 11/100 ∧ ρ ≤ 1/2`, or
`‖c_V‖ ≥ 7/50` unconditionally), in the polar acute cap `23 / 40 ≤ ρ`, or `K` is
`PlaneTwoRotInvariant K`. -/
@[open_question, search_keys "Borsuk conjecture R^4" "acute Chebyshev-Jung inequality" "c_2^2 + c_3^2 + rho^2 <= 1/3" "unconditional Chebyshev threshold 7/50" "squared circumradius 1/3"]
def EquilateralThreeContactChebyshevAndUnifiedFiveCover : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Admissible K →
    (∃ c2 c3 rho : ℝ, IsPlane2ChebyshevDisk K c2 c3 rho ∧
      c2 ^ 2 + c3 ^ 2 + rho ^ 2 ≤ 1 / 3 ∧
      (1 / 2 ≤ rho →
        Real.sqrt (c2 ^ 2 + c3 ^ 2) + Real.sqrt (rho ^ 2 - 1 / 4) ≤ 1 / (2 * Real.sqrt 3))) ∧
    (∀ c2 c3 rho : ℝ, IsPlane2ChebyshevDisk K c2 c3 rho →
      (Real.sqrt (c2 ^ 2 + c3 ^ 2) + rho ≤ 89 / 200 ∨
       ((3 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∧ rho ≤ 47 / 100) ∨
       ((11 / 100 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∧ rho ≤ 1 / 2) ∨
       (7 / 50 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2 ∨
       23 / 40 ≤ rho ∨
       PlaneTwoRotInvariant K) →
      ∃ (parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4))) (d : ℝ),
        d < 1 ∧ (K ⊆ ⋃ i, parts i) ∧
        ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ d)

/-- Proof of `EquilateralThreeContactChebyshevAndUnifiedFiveCover`. -/
theorem equilateralThreeContactChebyshevAndUnifiedFiveCover_proved :
    EquilateralThreeContactChebyshevAndUnifiedFiveCover := by
  intro K hK
  refine ⟨?_, fun _ _ _ hcheb hcond =>
    admissible_five_part_cover_of_chebyshev_or_rotInvariant hK hcheb hcond⟩
  obtain ⟨c2, c3, rho, hcheb⟩ := admissible_exists_plane2_chebyshev_disk hK
  exact ⟨c2, c3, rho, hcheb, chebyshev_disk_pythagorean_le hK hcheb,
    fun hrho => acute_chebyshev_jung_le hK hcheb hrho⟩

/-- **Connected-Arc `< 8 arctan(1/3)` Bound, Three-Chord Circle Minimality, and Unsplit-Angle
Dichotomy on `H₃(1/3)`**:
On every admissible body `K ⊆ H₃(1/3)`, every connected single-cell angular interval
`Set.Icc θ₁ θ₂` blocked by a unit chord of `K` has length `< 8 * Real.arctan (1 / 3)` (`< 5π/6`,
so no two unit chords cover `[θ₀, θ₀ + 2π]` via connected single-cell arcs), and every angle `θ`
at which all three contact frames fail to split `K` witnesses either two distinct unordered unit
chords in `K` or a single unit chord in the simultaneous second-plane diagonal `(2, 2, 2)` or
`(3, 3, 3)` that exits whenever `Real.cos (θ' - θ) ≤ 7 / 8`. -/
@[open_question, search_keys "Borsuk four dimensions" "8 arctan(1/3)" "connected angular span unit chord" "125 triple simultaneous exclusion" "diagonal pinhole cos <= 7/8"]
def EquilateralThreeContactConnectedArcAndPinholeObstruction : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 4)), Admissible K →
    (∀ (k : Fin 3) (j : Fin 5) {θ₁ θ₂ : ℝ} {p q : EuclideanSpace ℝ (Fin 4)},
      p ∈ K → q ∈ K →
      (∀ θ ∈ Set.Icc θ₁ θ₂,
        p ∈ ThreeContactAdaptiveFrames.cell k θ j ∧ q ∈ ThreeContactAdaptiveFrames.cell k θ j) →
      dist p q = 1 → θ₂ - θ₁ < 8 * Real.arctan (1 / 3)) ∧
    (∀ (k₁ k₂ : Fin 3) (j₁ j₂ : Fin 5) (θ₀ a₁ a₂ b₁ b₂ : ℝ)
      {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 4)},
      p₁ ∈ K → q₁ ∈ K → dist p₁ q₁ = 1 →
      (∀ θ ∈ Set.Icc a₁ a₂,
        p₁ ∈ ThreeContactAdaptiveFrames.cell k₁ θ j₁ ∧
        q₁ ∈ ThreeContactAdaptiveFrames.cell k₁ θ j₁) →
      p₂ ∈ K → q₂ ∈ K → dist p₂ q₂ = 1 →
      (∀ θ ∈ Set.Icc b₁ b₂,
        p₂ ∈ ThreeContactAdaptiveFrames.cell k₂ θ j₂ ∧
        q₂ ∈ ThreeContactAdaptiveFrames.cell k₂ θ j₂) →
      ¬ Set.Icc θ₀ (θ₀ + 2 * Real.pi) ⊆ Set.Icc a₁ a₂ ∪ Set.Icc b₁ b₂) ∧
    (∀ {θ : ℝ}, (∀ k : Fin 3, ¬ FrameSplits K k θ) →
      (∃ p₁ ∈ K, ∃ q₁ ∈ K, ∃ p₂ ∈ K, ∃ q₂ ∈ K,
        dist p₁ q₁ = 1 ∧ dist p₂ q₂ = 1 ∧ ({p₁, q₁} : Set _) ≠ {p₂, q₂}) ∨
      (∃ p ∈ K, ∃ q ∈ K, dist p q = 1 ∧
        ∃ j : Fin 5, (j = 2 ∨ j = 3) ∧
          (∀ k : Fin 3,
            p ∈ ThreeContactAdaptiveFrames.cell k θ j ∧
            q ∈ ThreeContactAdaptiveFrames.cell k θ j) ∧
          (∀ θ' : ℝ, Real.cos (θ' - θ) ≤ 7 / 8 →
            ¬ (p ∈ ThreeContactAdaptiveFrames.cell 0 θ' j ∧
               q ∈ ThreeContactAdaptiveFrames.cell 0 θ' j))))

/-- Proof of `EquilateralThreeContactConnectedArcAndPinholeObstruction`. -/
theorem equilateralThreeContactConnectedArcAndPinholeObstruction_proved :
    EquilateralThreeContactConnectedArcAndPinholeObstruction :=
  fun _ hK =>
    ⟨fun k j => admissible_connected_cell_arc_lt_eight_arctan_inv_three hK k j,
     fun k₁ k₂ j₁ j₂ θ₀ a₁ a₂ b₁ b₂ =>
      not_admissible_two_chords_cover_circle_by_connected_arcs hK k₁ k₂ j₁ j₂ θ₀ a₁ a₂ b₁ b₂,
     fun hunsplit => unsplit_angle_multi_chord_or_diagonal_pinhole hK hunsplit⟩

/-- **Continuous All-Angle Two-Contact Adaptive-Frame Obstruction on `H₃(1/3)`**:
For every pair of contact indices `k₁, k₂ ∈ Fin 3`, restricting the adaptive five-cell frame
`(k, θ)` to `k ∈ {k₁, k₂}`—even while letting the second-plane angle `θ ∈ ℝ` vary freely over the
entire continuum—fails to split every admissible diameter-one body `K ⊆ H₃(1/3)` into five pieces
of uniform diameter strictly below `1` (`∀ k₁ k₂ : Fin 3, ¬ TwoContactStatement k₁ k₂`, subsuming
the single-contact obstruction `¬ FixedContactStatement` at `k₁ = k₂ = 0`; finite three-contact
grids are likewise obstructed by `EighteenFrameBlocker.counterexample` and
`WeierstrassNineFrameBlocker.weierstrass_nine_false`). -/
@[open_question, search_keys "four-dimensional Borsuk problem" "circumradius 1/sqrt(3)" "continuous two-contact adaptive frame obstruction" "equilateral three-contact circumball hull"]
def EquilateralThreeContactTwoContactObstruction : Prop :=
  ∀ k₁ k₂ : Fin 3, ¬ ThreeContactAdaptiveFrames.TwoContactStatement k₁ k₂

/-- Proof of `EquilateralThreeContactTwoContactObstruction` via `TwoContactFrameBlocker.counterexample`. -/
theorem equilateralThreeContactTwoContactObstruction_proved :
    EquilateralThreeContactTwoContactObstruction :=
  TwoContactFrameBlocker.counterexample

/-- **Enlarged Six-Contact Orthogonal Double-Triangle Five-Cover (`dist² ≤ 385/384`)**:
Every subset of `ℝ⁴` inside the circumball `‖x‖² ≤ 1/3` and the six slightly enlarged contact
balls `dist(x, contact b i)² ≤ 385/384` around two orthogonal equilateral boundary contact
triangles admits a single fixed five-cell affine partition of uniform Euclidean diameter
`≤ 999 / 1000 < 1` (despite the impossibility of five-colouring the `3 × 3` double-triangle
sector product, `DoubleTriangleSectors.counterexample`). -/
@[open_question, search_keys "four-dimensional Borsuk" "orthogonal double triangle contacts" "385/384 enlarged contact hull" "999/1000 affine five-cover"]
def OrthogonalDoubleTriangleEnlargedFiveCover : Prop :=
  ∃ colour : EuclideanSpace ℝ (Fin 4) → Fin 5,
    ∀ x ∈ DoubleTriangleFiveCover.enlargedHull,
      ∀ y ∈ DoubleTriangleFiveCover.enlargedHull,
        colour x = colour y → dist x y ≤ 999 / 1000

/-- Proof of `OrthogonalDoubleTriangleEnlargedFiveCover` via `DoubleTriangleFiveCover.five_cover`. -/
theorem orthogonalDoubleTriangleEnlargedFiveCover_proved :
    OrthogonalDoubleTriangleEnlargedFiveCover :=
  DoubleTriangleFiveCover.five_cover

/-! ## Open next questions in the vein -/

/-- **Continuous Three-Contact Adaptive-Frame Conjecture on `H₃(1/3)`**:
Does every compact convex diameter-one body `K ⊆ ℝ⁴` enclosed in `B(0, 1/√3)` and containing the
equilateral boundary contact triangle (`Admissible K`) admit a contact index `k ∈ Fin 3` and a
continuous second-plane angle `θ ∈ ℝ` such that the stronger origin-centered contact-frame property
`FrameSplits K k θ` holds? (`FrameSplits K k θ` is established here for `PlaneTwoRotInvariant K`
and on the polar acute cap `ρ ≥ 23/40`, whereas the Chebyshev–Jung staircase regimes
`√(c₂² + c₃²) + ρ ≤ 89/200` and `‖c_V‖ ≥ 7/50` establish existence of a shifted five-part cover
without asserting `FrameSplits`. The remaining cases for the five-part cover are among bodies
without Plane-2 rotation invariance satisfying `‖c_V‖ + ρ > 89/200`, `‖c_V‖ < 7/50`, and
`ρ < 23/40`, outside the two intermediate staircase regimes.) -/
@[open_question, search_keys "Borsuk conjecture dimension 4" "circumradius 1/sqrt(3)" "three-contact adaptive frame" "FrameSplits vs shifted Chebyshev five-cover"]
def EquilateralThreeContactAdaptiveFramesConjecture : Prop :=
  ThreeContactAdaptiveFrames.Statement

/-- **Four-Dimensional Borsuk Five-Part Conjecture (`b(4) = 5`, Borsuk 1933; Chalmers 2026)**:
Can every bounded subset `S ⊆ ℝ⁴` of Euclidean diameter at most `1` be covered by `5` subsets of
uniform Euclidean diameter strictly less than `1`? (Chalmers 2026, `arXiv:2611.17375v1`, proved
`b(4) ∈ {5, 6}`; on `[93/250, 3/8] = [0.372, 0.375]`,
`MinimalCircumballFourContactStripFiveContactReduction` settles all `m ≤ 4` minimal-circumball
contact configurations and reduces `[93/250, 373/1000)` strictly to full-dimensional five-contact
boundary simplices `m = 5`.) -/
@[open_question, search_keys "Borsuk's conjecture in dimension 4" "four-dimensional Borsuk number is five" "b(4) = 5" "Logan Chalmers 2611.17375"]
def FourDimensionalBorsukFivePartConjecture : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 4)),
    Bornology.IsBounded S →
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1) →
    ∃ (parts : Fin 5 → Set (EuclideanSpace ℝ (Fin 4))) (d : ℝ),
      d < 1 ∧ (S ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ d

end TruthMines.BorsukLowDimension
