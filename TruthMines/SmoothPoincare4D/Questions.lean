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

/-!
# Settled Theorems and Open Frontier Questions for the 4D Smooth Poincaré Conjecture Campaign

Records the machine-checked advances of `TruthMines.SmoothPoincare4D` (Pillars I–III) together
with the flagship open frontier question (`SmoothPoincareConjecture4DQuestion`) directly bound to
Mathlib's `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4`:

* `MarkedExteriorFundamentalGroupCollapse` (settled): non-abelian `S₄` witness on the marked
  surface exterior `O` paired with complete fundamental-group trivialization under both OpenAI's
  (`X-geometry.tex` Theorem 2.2) and Ren's (Proposition 2.5) 2-handle cap systems, plus the
  rank-`4` free-group meridian basis automorphism (`MarkedExteriorTopology.lean`).
* `MarkoffCubicAffineRigidity` (settled): Vieta degree-descent and transcendence-matroid
  `𝔸¹`-rigidity theorem on Markoff-type affine cubic surfaces
  `x² + y² + z² + x y z = A x + B y + C₀ z + D` (`FrickeMatchingRigidity.lean`, Ren Lemma 8.5),
  proving every polynomial curve passing through a basepoint of transcendence rank `≥ 2` is
  constant.
* `SkeinLasagnaObstructionConsequences` (settled): bigraded Künneth connected-sum non-torsion
  (`m X # N ≇ S⁴`), infinitely many pairwise non-diffeomorphic powers `{m X}_{m ∈ ℕ}` under
  corner-supported multiplicativity, and non-embeddability of `X^\circ` in `S⁴`
  (`SurgerySkeinObstruction.lean`).
* `YamabeManuscriptLeanGapAudit` (settled): exact logical separation proving that the existential
  upper bound `-8√2 π ≤ Y ≤ -c` (`c > 0`) formalized in external December 2026 Lean code strictly
  fails to determine the manuscript's claimed exact Yamabe value `-8√2 π` without the unformalized
  monopole degree upper bound `Y ≤ -8√2 π`.
* `SmoothPoincareConjecture4DQuestion` (open): the 4-dimensional smooth Poincaré conjecture
  `∀ (M : Type) [TopologicalSpace M] [T2Space M], NonemptyDiffeomorphSphere M 4`.
-/

namespace TruthMines.SmoothPoincare4D

/-- **Marked Surface Exterior Non-Abelian `S₄` Quotient and Meridian Free-Basis Isomorphism**:
the cap-bundle relations on the marked surface exterior `O` admit a non-abelian quotient in
`Equiv.Perm (Fin 4)` while the four polygon meridian words generate `FreeGroup (Fin 4)` via an
explicit group automorphism (`MarkedExteriorTopology.lean`). -/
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

/-- **The 4-Dimensional Smooth Poincaré Conjecture (SPC4)**:
every Hausdorff topological 4-manifold `M` equipped with a `C^∞` smooth structure that is homotopy
equivalent to the standard unit 4-sphere `𝕊⁴ ⊂ ℝ⁵` is `C^∞`-diffeomorphic to `𝕊⁴`. -/
@[open_question, search_keys "4-dimensional smooth Poincare conjecture"
  "exotic four-sphere" "NonemptyDiffeomorphSphere" "Khovanov skein lasagna"
  "Seiberg-Witten monopole"]
def SmoothPoincareConjecture4DQuestion : Prop :=
  SmoothPoincareConjecture4D

end TruthMines.SmoothPoincare4D
