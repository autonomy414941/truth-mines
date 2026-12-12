import TruthMines.Frontier
import TruthMines.HadwigerCoveringFourDim.TwoSkeletonAreaObstruction
import TruthMines.HadwigerCoveringFourDim.MaxDetIncompatibleTipsWitness
import TruthMines.HadwigerCoveringFourDim.SymmetricGroupAndPinchingObstructions

/-!
# Named Questions and Frontier for Four-Dimensional Hadwiger Covering Obstructions and Polar Reductions

Registers three machine-checked obstruction and non-weakening reduction theorems for the
four-dimensional Hadwiger covering / Boltjanski illumination problem (`hadwiger-covering-d4`),
together with the exact remaining finite-dimensional polar inconsistency question implying
`H_4 ≤ 91`:

1. **`EightyEightBoxTwoSkeletonAreaBarrier`**: Any cover of the two-skeleton of `[0, 1]^4` by
   valid axis-aligned boxes of side-length sum at most `1` with pairwise distinct positive-area
   vertex owners requires at least `88` boxes (`eighty_eight_boxes_area_lower_bound`), matching
   `symmetricQuarterBox_covers_unitTwoSkeleton` and `symmetricQuarterBox_unique_vertex_cover`.
2. **`ExtremeMaxDetIncompatibleTipsObstruction`**: The `30`-vertex rational polytope `K_tips`
   is compact, convex, has nonempty interior, satisfies the full extreme maximum-determinant
   width-frame bound `|(Matrix.of u).det| ≤ 1` on `(K_tips - K_tips)^o`
   (`abs_det_le_one_on_polar_K_tips`, correcting the `36`-vertex parallel-width-`1` witness in
   Uyar, Dec 2026, Remark 2.3, whose difference-body polar attains `|det| = 2`), contains four
   unit coordinate chords, and has four unique upper sharp tips no two of which share a common
   illuminating direction (`K_tips_no_shared_illuminating_direction`).
3. **`FourDimNinetyOneSymmetricGroupPolarReduction`**: Every compact convex body `K ⊆ ℝ^4` with
   nonempty interior is covered by `92` strictly smaller positive homothets
   (`coveredBySmallerHomothets_ninety_two`), and either is covered by `91` strictly smaller
   positive homothets or admits an upper-contact matrix `c : Fin 4 → (Fin 4 → ℝ)` carrying an
   `S_4`-equivariant `232`-box finite-dimensional polar blocking certificate
   `HasSymmetricGroupPolarCertificate c` with an inner-ring witness coordinate in `[1 / 4, 3 / 4]`
   in every row (`coveredBySmallerHomothets_ninety_one_symmetricGroup_polar_reduction`), with the
   open midpoint hypercube `|c_{i,k} - 1 / 2| < 1 / 256` and symmetric contact locus already
   eliminated (`coveredBySmallerHomothets_ninety_one_near_midpoint_wide`,
   `coveredBySmallerHomothets_ninety_one_of_symmetric_contacts`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace TruthMines.HadwigerCoveringFourDim

/-! ## Settled literature obstructions and non-weakening polar reduction -/

/-- **Sharp 88-Box Two-Skeleton Area Barrier on `[0, 1]^4`**:
every valid axis-aligned box of side-length sum at most `1` intercepts at most `3 / 8` total
two-skeleton area on `[0, 1]^4` (and at most `1 / 4` if vertex-free), so any two-skeleton cover
with unique positive-area vertex owners uses at least `88` boxes, achieved by
`symmetricQuarterBox`. -/
@[open_question, search_keys "Hadwiger covering conjecture" "illumination conjecture" "two-skeleton" "orthotope cover" "88 boxes"]
def EightyEightBoxTwoSkeletonAreaBarrier : Prop :=
  (∀ x : Fin 4 → ℝ, InUnitTwoSkeleton x → ∃ m : Fin 88, (symmetricQuarterBox m).Contains x) ∧
  (∀ (m₁ m₂ : Fin 88) (v : Fin 4 → Bool),
    (symmetricQuarterBox m₁).Contains (boolVertex v) →
    (symmetricQuarterBox m₂).Contains (boolVertex v) → m₁ = m₂) ∧
  (∀ (N : ℕ) (B : Fin N → RBox),
    (∀ m, (B m).Valid) →
    (∀ m, (B m).sideSum ≤ 1) →
    (∀ (m₁ m₂ : Fin N) (v : Fin 4 → Bool),
      0 < totalTwoSkeletonArea (B m₁) → 0 < totalTwoSkeletonArea (B m₂) →
      (B m₁).Contains (boolVertex v) → (B m₂).Contains (boolVertex v) → m₁ = m₂) →
    (∀ x, InUnitTwoSkeleton x → ∃ m : Fin N, (B m).Contains x) →
    88 ≤ N)

/-- Unconditional formal proof of `EightyEightBoxTwoSkeletonAreaBarrier`. -/
theorem eightyEightBoxTwoSkeletonAreaBarrier_proved : EightyEightBoxTwoSkeletonAreaBarrier :=
  ⟨fun _ hx => symmetricQuarterBox_covers_unitTwoSkeleton hx,
   fun _ _ _ h₁ h₂ => symmetricQuarterBox_unique_vertex_cover h₁ h₂,
   fun _ B hvalid hsum hvert hcov =>
     eighty_eight_boxes_area_lower_bound B hvalid hsum hvert hcov⟩

/-- **Extreme Maximum-Determinant 30-Vertex Incompatible-Tips Obstruction**:
there exists a compact convex body `K ⊆ [0, 1]^4` with nonempty interior, four unit coordinate
chords, unique upper facet contact points `tipContact i`, and full extreme maximum-determinant
polar bound `|(Matrix.of u).det| ≤ 1` on `(K - K)^o` such that no two distinct upper tips share a
common illuminating direction. -/
@[open_question, search_keys "Hadwiger covering conjecture" "maximum-determinant width frame" "incompatible sharp tips" "Ali Uyar Remark 2.3"]
def ExtremeMaxDetIncompatibleTipsObstruction : Prop :=
  IsCompact K_tips ∧
  Convex ℝ K_tips ∧
  (interior K_tips).Nonempty ∧
  (∀ i : Fin 4, lowerChordContact i ∈ K_tips ∧
    lowerChordContact i + stdBasis i = tipContact i ∧ tipContact i ∈ K_tips) ∧
  (∀ (i : Fin 4) (x : Fin 4 → ℝ), x ∈ K_tips → x i = 1 → x = tipContact i) ∧
  (∀ u : Fin 4 → Fin 4 → ℝ,
    (∀ r : Fin 4, ∀ x ∈ K_tips, ∀ y ∈ K_tips,
      |∑ k : Fin 4, u r k * (x k - y k)| ≤ 1) →
    |(Matrix.of u).det| ≤ 1) ∧
  (∀ i j : Fin 4, i ≠ j →
    ¬ ∃ u : Fin 4 → ℝ, Illuminates K_tips u (tipContact i) ∧
      Illuminates K_tips u (tipContact j))

/-- Unconditional formal proof of `ExtremeMaxDetIncompatibleTipsObstruction`. -/
theorem extremeMaxDetIncompatibleTipsObstruction_proved :
    ExtremeMaxDetIncompatibleTipsObstruction := by
  refine ⟨K_tips_isCompact, K_tips_convex, K_tips_interior_nonempty, ?_, ?_,
    abs_det_le_one_on_polar_K_tips, fun i j hij => K_tips_no_shared_illuminating_direction hij⟩
  · intro i
    refine ⟨lowerChordContact_mem i, ?_, tipContact_mem i⟩
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [lowerChordContact, tipContact, stdBasis]
  · intro i x hx hxi
    exact K_tips_upper_contact_unique i hx hxi

/-- **Unconditional `H_4 ≤ 92` and Non-Weakening `S_4`-Equivariant 232-Box Polar Reduction for
`H_4 ≤ 91`**:
every four-dimensional convex body is covered by `92` smaller positive homothets, and either is
covered by `91` smaller positive homothets or realizes an upper-contact matrix `c ∈ (0, 1)^{12}`
admitting an `S_4`-equivariant `232`-box polar blocking certificate with an inner-ring coordinate
in `[1 / 4, 3 / 4]` per row. -/
@[open_question, search_keys "Hadwiger covering conjecture" "H_4 <= 91" "H_4 <= 92" "polar reduction" "232-box equivariant"]
def FourDimNinetyOneSymmetricGroupPolarReduction : Prop :=
  (∀ K : Set (Fin 4 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    CoveredBySmallerHomothets K 92) ∧
  (∀ K : Set (Fin 4 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    CoveredBySmallerHomothets K 91 ∨
      ∃ c : Fin 4 → (Fin 4 → ℝ),
        HasSymmetricGroupPolarCertificate c ∧
        (∀ i : Fin 4, ∃ k : Fin 4, k ≠ i ∧ (1 / 4 : ℝ) ≤ c i k ∧ c i k ≤ 3 / 4))

/-- Unconditional formal proof of `FourDimNinetyOneSymmetricGroupPolarReduction`. -/
theorem fourDimNinetyOneSymmetricGroupPolarReduction_proved :
    FourDimNinetyOneSymmetricGroupPolarReduction :=
  ⟨fun _ hcomp hconv hint => coveredBySmallerHomothets_ninety_two hcomp hconv hint,
   fun _ hcomp hconv hint =>
     coveredBySmallerHomothets_ninety_one_symmetricGroup_polar_reduction hcomp hconv hint⟩

/-! ## Open finite-dimensional polar inconsistency and `H_4 ≤ 91` questions -/

/-- **Open Question (`S_4`-Equivariant 232-Box Polar Certificate Inconsistency)**:
no upper-contact matrix `c : Fin 4 → (Fin 4 → ℝ)` with at least one off-diagonal coordinate in
`[1 / 4, 3 / 4]` per row admits an `S_4`-equivariant `232`-box maximum-determinant polar blocking
certificate `HasSymmetricGroupPolarCertificate c`. -/
@[open_question, search_keys "Hadwiger covering conjecture" "H_4 <= 91" "HasSymmetricGroupPolarCertificate" "maximum-determinant polar"]
def FourDimNinetyOneSymmetricGroupPolarInconsistencyQuestion : Prop :=
  ¬ ∃ c : Fin 4 → (Fin 4 → ℝ),
      HasSymmetricGroupPolarCertificate c ∧
      (∀ i : Fin 4, ∃ k : Fin 4, k ≠ i ∧ (1 / 4 : ℝ) ≤ c i k ∧ c i k ≤ 3 / 4)

/-- **Open Question (`H_4 ≤ 91` for General Four-Dimensional Convex Bodies)**:
every compact convex body `K ⊆ ℝ^4` with nonempty interior can be covered by `91` strictly
smaller positive homothetic copies of `K`. -/
@[open_question, search_keys "Hadwiger covering conjecture" "illumination conjecture" "H_4 <= 91" "four-dimensional convex bodies"]
def HadwigerFourDimNinetyOneCoveringQuestion : Prop :=
  ∀ K : Set (Fin 4 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    CoveredBySmallerHomothets K 91

/-- Settling the finite-dimensional polar inconsistency question immediately yields `H_4 ≤ 91`
for all compact convex bodies `K ⊆ ℝ^4` with nonempty interior. -/
theorem hadwigerFourDimNinetyOne_of_polarInconsistency
    (hNoCert : FourDimNinetyOneSymmetricGroupPolarInconsistencyQuestion) :
    HadwigerFourDimNinetyOneCoveringQuestion := by
  intro K hcomp hconv hint
  rcases coveredBySmallerHomothets_ninety_one_symmetricGroup_polar_reduction hcomp hconv hint with
    hCov | hCert
  · exact hCov
  · exact False.elim (hNoCert hCert)

end TruthMines.HadwigerCoveringFourDim
