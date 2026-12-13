/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TruthMines.Frontier
import TruthMines.SmoothPoincare4D.MarkedExteriorTopology
import TruthMines.SmoothPoincare4D.FrickeMatchingRigidity
import TruthMines.SmoothPoincare4D.SurgerySkeinObstruction
import TruthMines.SmoothPoincare4D.GlobalMatchingElimination
import TruthMines.SmoothPoincare4D.DottedCobordismSweeps

/-!
# Settled Theorems and Open Frontier Questions for the 4D Smooth Poincaré Conjecture Campaign

Records the machine-checked algebraic, combinatorial, and conditional-invariant theorems of
`TruthMines.SmoothPoincare4D` (Pillars I–V) together with the flagship open frontier question
(`SmoothPoincareConjecture4DQuestion`) bound directly to Mathlib's
`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4`.

Scope separation between Lean-verified statements and remaining geometric bridges:
* `MarkedExteriorMeridianBasisAndWitness` (settled, Pillar I): non-abelian `S₃` permutation witness
  inside `Equiv.Perm (Fin 4)` for `CapBundleRelations` (`p * q ≠ q * p`) paired with the explicit
  rank-`4` free-group automorphism `polygonMeridianAuto` (`MarkedExteriorTopology.lean`). Note that
  the Seifert–van Kampen identification of these algebraic presentations with the topological
  fundamental groups of `O` and `X` remains an external geometric bridge not yet formalized in Lean.
* `MarkoffCubicAffineRigidity` (settled, Pillar II): Vieta degree-descent and transcendence-matroid
  `𝔸¹`-rigidity theorem on Markoff-type affine cubic surfaces
  `x² + y² + z² + x y z = A x + B y + C₀ z + D` (`FrickeMatchingRigidity.lean`, Ren Lemma 8.5).
* `SkeinLasagnaObstructionConsequences` (settled, Pillar III): conditional consequences for any
  abstract `SkeinLasagnaSystem` satisfying diffeomorphism invariance, `dim(B⁴) = 1`, and bigraded
  Künneth supermultiplicativity (`m X # N ≇ B⁴`, infinitely many non-diffeomorphic powers under
  multiplicativity, and exclusion of positive-dimension ball-complement splittings)
  (`SurgerySkeinObstruction.lean`). Bridging a smooth embedding `X^\circ ↪ S⁴` to a
  positive-dimension complement splitting in `SkeinLasagnaSystem` remains part of the unformalized
  geometric/functorial layer.
* `YamabeManuscriptLeanGapAudit` (settled, Pillar III): real-inequality model proving that the
  existential bound `-8√2 π ≤ Y ≤ -c` (`c > 0`) admits counterexamples `Y ≠ -8√2 π`, whereas
  combining `-8√2 π ≤ Y` with `Y ≤ -8√2 π` uniquely determines `Y = -8√2 π < 0`.
* `GlobalThreeBarPinAndDegenerateRulingAudit` (settled, Pillar IV): sharpness audit exhibiting
  explicit non-constant `𝔸¹`-rulings on Bar `03` at `t₀ ∈ {0, 4}` and on Bar `12` at rank-`2`
  degenerate leg `P_a = 0`, paired with the rank-`64` global three-bar matching chart and
  maximal-ideal residue pin field theorem keeping all four polygon traces `(t₀, t₁, t₂, t₃)`
  jointly algebraically independent and all leg, pants, and bar discriminants nonzero
  (`GlobalMatchingElimination.lean`, Ren Lemma 4.2 & Definition 4.3).
* `UniversalSweepFrickeAndGlobalLaurentPoleElimination` (settled, Pillar V): matrix-free universal
  derivation of determinant multiplicativity `d(a b) = d(a) d(b)` and `PGL₂` Fricke Eq. (9)
  `FrickeEq9 (P a) (P b) (P [a, b]) (P (a b))` from the 6-term `gl₂` sweep trace law, monic
  total-residue principal-part uniqueness, and end-to-end two-stage global `HahnSeries ℤ`
  Newton-rescaled Laurent pole elimination (`DottedCobordismSweeps.lean`).
* `SmoothPoincareConjecture4DQuestion` (open): the 4-dimensional smooth Poincaré conjecture
  `∀ (M : Type) [TopologicalSpace M] [T2Space M], NonemptyDiffeomorphSphere M 4`.
-/

namespace TruthMines.SmoothPoincare4D

/-- **Marked Surface Exterior Non-Abelian Permutation Witness and Meridian Free-Basis Isomorphism**:
the algebraic cap-bundle relations admit a non-abelian `S₃` image inside `Equiv.Perm (Fin 4)` while
the four polygon meridian words generate `FreeGroup (Fin 4)` via an explicit group automorphism
(`MarkedExteriorTopology.lean`). -/
@[open_question, search_keys "marked surface exterior" "exotic four-sphere"
  "Khovanov skein lasagna" "fundamental group trivialization" "smooth Poincare conjecture"]
def MarkedExteriorMeridianBasisAndWitness : Prop :=
  (∃ p q y b : Equiv.Perm (Fin 4), CapBundleRelations p q y b ∧ p * q ≠ q * p) ∧
    Function.Bijective (polygonMeridianAuto : FreeGroup (Fin 4) → FreeGroup (Fin 4))

theorem markedExteriorMeridianBasisAndWitness_proved :
    MarkedExteriorMeridianBasisAndWitness :=
  ⟨capBundleRelations_nonAbelian_S4_witness, polygonMeridianAuto.bijective⟩

/-- **Affine `𝔸¹`-Rigidity of Markoff-Type Fricke Cubic Surfaces at Generic Basepoints**
(Ren Lemma 8.5, `FrickeMatchingRigidity.lean`): over any field extension `L / F`, every polynomial
curve `(x(t), y(t), z(t)) ∈ L[X]³` on `x² + y² + z² + x y z = A x + B y + C₀ z + D` (`A, B, C₀, D ∈ F`)
whose basepoint `(x(0), y(0), z(0))` has `F`-transcendence rank at least `2` is constant. -/
@[open_question, search_keys "Markoff cubic surface" "Vieta involution"
  "A1-rigidity" "Fricke matching variety" "skein lasagna" "smooth Poincare conjecture"]
def MarkoffCubicAffineRigidity : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [Algebra F L]
    (A B C₀ D : F) (x y z : Polynomial L),
    MarkoffCubicPt
      (Polynomial.C (algebraMap F L A)) (Polynomial.C (algebraMap F L B))
      (Polynomial.C (algebraMap F L C₀)) (Polynomial.C (algebraMap F L D))
      x y z →
    2 ≤ (AlgebraicIndependent.matroid F L).eRk
      ({x.eval 0, y.eval 0, z.eval 0} : Set L) →
    x.natDegree = 0 ∧ y.natDegree = 0 ∧ z.natDegree = 0

theorem markoffCubicAffineRigidity_proved : MarkoffCubicAffineRigidity := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hcubic hrk
  exact markoff_cubic_polynomial_curve_constant hcubic hrk

/-- **Functorial `gl₂` Skein Lasagna Connected-Sum Non-Torsion, Infinite Powers, and `S⁴`
Non-Embeddability (`X-head.tex` Corollary 1.2, `SurgerySkeinObstruction.lean`)**. -/
@[open_question, search_keys "skein lasagna" "exotic four-sphere"
  "connected-sum monoid" "homotopy four-ball" "smooth Poincare conjecture"]
def SkeinLasagnaObstructionConsequences : Prop :=
  (∀ (Ball4 : Type) (sys : SkeinLasagnaSystem Ball4) (X₀ N₀ : Ball4),
    2 ≤ sys.lasagnaDim X₀ → 1 ≤ sys.lasagnaDim N₀ →
    ∀ (m : ℕ), 1 ≤ m →
      2 ^ m ≤ sys.lasagnaDim (sys.bdySum (iterBdySum sys m X₀) N₀) ∧
        ¬ sys.Diffeo (sys.bdySum (iterBdySum sys m X₀) N₀) sys.B4) ∧
  (∀ (Ball4 : Type) (sys : SkeinLasagnaSystem Ball4),
    (∀ U V, sys.lasagnaDim (sys.bdySum U V) = sys.lasagnaDim U * sys.lasagnaDim V) →
    ∀ (X₀ : Ball4), 2 ≤ sys.lasagnaDim X₀ →
    ∀ (m₁ m₂ : ℕ), m₁ ≠ m₂ →
      ¬ sys.Diffeo (iterBdySum sys m₁ X₀) (iterBdySum sys m₂ X₀)) ∧
  (∀ (Ball4 : Type) (sys : SkeinLasagnaSystem Ball4) (X₀ : Ball4),
    2 ≤ sys.lasagnaDim X₀ →
      ¬ ∃ C : Ball4, 1 ≤ sys.lasagnaDim C ∧ sys.Diffeo (sys.bdySum X₀ C) sys.B4)

theorem skeinLasagnaObstructionConsequences_proved :
    SkeinLasagnaObstructionConsequences :=
  ⟨fun _ sys _ _ hX hN _ hm => no_torsion_connected_sum_of_lasagna_ge_two sys hX hN hm,
   fun _ sys hmul _ hX _ _ hne =>
     infinitely_many_pairwise_non_diffeomorph_powers sys hmul hX hne,
   fun _ sys _ hX => no_ball_complement_splitting_of_lasagna_ge_two sys hX⟩

/-- **Exact Logical Audit of the Yamabe Invariant Manuscript-vs-Lean Discrepancy**
(`SurgerySkeinObstruction.lean`, Section 3): Kähler–Einstein lower bound plus monopole upper bound
uniquely pins down `Y = -8√2 π < 0`, whereas the weaker existential bound `-8√2 π ≤ Y ≤ -c`
(`c > 0`) admits countermodels `Y ≠ -8√2 π`. -/
@[open_question, search_keys "Yamabe invariant" "exotic four-sphere"
  "monopole degree" "Kahler-Einstein" "smooth Poincare conjecture"]
def YamabeManuscriptLeanGapAudit : Prop :=
  (∀ {Y : ℝ}, KahlerEinsteinYamabeLowerBound Y → MonopoleYamabeUpperBound Y →
    Y = exactExoticYamabeTarget ∧ Y < 0) ∧
  (∃ Y : ℝ, WeakExistentialYamabeBound Y ∧ Y ≠ exactExoticYamabeTarget)

theorem yamabeManuscriptLeanGapAudit_proved : YamabeManuscriptLeanGapAudit :=
  ⟨fun hlo hhi => exact_yamabe_of_kahler_and_monopole hlo hhi,
   weak_yamabe_does_not_determine_exact_value⟩

/-- **Global Three-Bar Matching Pin Field Existence and Degenerate `𝔸¹`-Ruling Sharpness Audit**
(`GlobalMatchingElimination.lean`, Ren Lemma 4.2 & Definition 4.3): Bar `03` contains explicit
degree-`1` polynomial `𝔸¹`-rulings at both degenerate leg roots `t₀ ∈ {0, 4}`, Bar `12` admits a
degree-`1` polynomial `𝔸¹`-ruling at `P_a = 0` with constant `P_d = u²` and arbitrary `(u, v)`,
while the rank-`64` global three-bar matching algebra produces a field extension `L / F` where
`(t₀, t₁, t₂, t₃)` remain jointly algebraically independent over `F`, all three product bars
satisfy `FrickeEq9`, and every leg, pants, and bar matching discriminant is nonzero. -/
@[open_question, search_keys "global Fricke matching variety" "etale rank-64 chart"
  "degenerate A1 ruling" "algebraically independent pin" "skein lasagna"]
def GlobalThreeBarPinAndDegenerateRulingAudit : Prop :=
  (∀ (R : Type) [CommRing R] [Nontrivial R],
    FrickeEq9 (4 : Polynomial R) Polynomial.X 4 Polynomial.X ∧
      FrickeEq9 (0 : Polynomial R) Polynomial.X 0 (2 - Polynomial.X) ∧
      (∀ u v : R,
        FrickeEq9 (0 : Polynomial R) (Polynomial.C v + Polynomial.X)
          (Polynomial.C (u ^ 2)) (Polynomial.C (2 + u - v) - Polynomial.X)) ∧
      (Polynomial.X : Polynomial R).natDegree = 1) ∧
  (∀ (F : Type) [Field F], (16 : F) ≠ 0 →
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L)
      (t : Fin 4 → L) (P_ab03 P_ab12 P_ab45 : L),
      AlgebraicIndependent F t ∧
      FrickeEq9 (t 0) (t 1) (t 0) P_ab03 ∧
      FrickeEq9 (t 2) (t 3) (t 1) P_ab12 ∧
      FrickeEq9 (t 2) (t 0) (t 3) P_ab45 ∧
      (∀ i : Fin 4, t i ≠ 0 ∧ t i * (t i - 4) ≠ 0) ∧
      (∀ i₁ i₂ i₃ : Fin 4, pantsReducibilityPoly (t i₁) (t i₂) (t i₃) ≠ 0) ∧
      barMatchingDiscriminant (t 0) (t 1) (t 0) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 3) (t 1) ≠ 0 ∧
      barMatchingDiscriminant (t 2) (t 0) (t 3) ≠ 0)

theorem globalThreeBarPinAndDegenerateRulingAudit_proved :
    GlobalThreeBarPinAndDegenerateRulingAudit :=
  ⟨fun R _ _ =>
    ⟨(bar03_parabolic_A1_ruling R).1,
     (bar03_zero_trace_A1_ruling R).1,
     fun u v => (bar12_rank2_zero_leg_A1_ruling R u v).1,
     (bar03_parabolic_A1_ruling R).2.2⟩,
   fun F _ h16 => exists_global_three_bar_pin_field F h16⟩

/-- **Universal 6-Term Sweep Trace `PGL₂` Fricke Theorem, Monic Total-Residue Principal-Part
Uniqueness, and Global `HahnSeries ℤ` Laurent Pole Elimination**
(`DottedCobordismSweeps.lean`, `F-sweep.tex` §4 & Ren Lemma 8.6). -/
@[open_question, search_keys "sweep trace algebra" "dotted gl2 cobordism"
  "total residue principal part" "HahnSeries Laurent pole rescaling" "skein lasagna"]
def UniversalSweepFrickeAndGlobalLaurentPoleElimination : Prop :=
  (∀ (G A : Type) [Group G] [CommRing A] (S : SweepTraceAlgebra G A) (a b : G),
    S.det (a * b) = S.det a * S.det b ∧
      FrickeEq9 (S.paired a) (S.paired b)
        (S.paired (a * b * a⁻¹ * b⁻¹)) (S.paired (a * b))) ∧
  (∀ (R : Type) [CommRing R] (D : Polynomial R), D.Monic →
    ∀ (a : ℕ) (F₁ F₂ : Polynomial R),
      (∀ k : ℕ, k < a * D.natDegree →
        totalResidue D a (Polynomial.X ^ k * F₁) =
          totalResidue D a (Polynomial.X ^ k * F₂)) →
      F₁ %ₘ (D ^ a) = F₂ %ₘ (D ^ a)) ∧
  (∀ (F 𝒪 L : Type) [Field F] [CharZero F] [CommRing 𝒪] [Field L] [Algebra F L]
    (π : 𝒪 →+* L) (fT₀ fT₁ fT₂ fT₃ fP03 fP12 : HahnSeries ℤ 𝒪),
    FrickeEq9 fT₀ fT₁ fT₀ fP03 →
    FrickeEq9 fT₂ fT₃ fT₁ fP12 →
    (∀ m : ℤ, 0 < m →
      π (fT₀.coeff m) = 0 ∧ π (fT₁.coeff m) = 0 ∧ π (fT₂.coeff m) = 0 ∧
        π (fT₃.coeff m) = 0 ∧ π (fP03.coeff m) = 0 ∧ π (fP12.coeff m) = 0) →
    AlgebraicIndependent F
      ![π (fT₀.coeff 0), π (fT₁.coeff 0), π (fT₂.coeff 0), π (fT₃.coeff 0)] →
    ∀ k : ℕ, 1 ≤ k →
      π (fT₀.coeff (-(k : ℤ))) = 0 ∧ π (fT₁.coeff (-(k : ℤ))) = 0 ∧
      π (fT₂.coeff (-(k : ℤ))) = 0 ∧ π (fT₃.coeff (-(k : ℤ))) = 0 ∧
      π (fP03.coeff (-(k : ℤ))) = 0 ∧ π (fP12.coeff (-(k : ℤ))) = 0)

theorem universalSweepFrickeAndGlobalLaurentPoleElimination_proved :
    UniversalSweepFrickeAndGlobalLaurentPoleElimination :=
  ⟨fun _ _ _ _ S a b => ⟨S.det_mul a b, S.paired_commutator_frickeEq9 a b⟩,
   fun _ _ _ hD _ _ _ hmom => principal_part_eq_of_totalResidue_mul_pow_eq hD hmom,
   fun _ _ _ _ _ _ _ _ π _ _ _ _ _ _ h03 h12 hpos hind =>
     global_four_polygon_rescaled_laurent_no_poles π h03 h12 hpos hind⟩

/-- **The 4-Dimensional Smooth Poincaré Conjecture (SPC4)**:
every Hausdorff topological 4-manifold `M` equipped with a `C^∞` smooth structure that is homotopy
equivalent to the standard unit 4-sphere `𝕊⁴ ⊂ ℝ⁵` is `C^∞`-diffeomorphic to `𝕊⁴`. -/
@[open_question, search_keys "4-dimensional smooth Poincare conjecture"
  "exotic four-sphere" "NonemptyDiffeomorphSphere" "Khovanov skein lasagna"
  "Seiberg-Witten monopole"]
def SmoothPoincareConjecture4DQuestion : Prop :=
  SmoothPoincareConjecture4D

end TruthMines.SmoothPoincare4D
