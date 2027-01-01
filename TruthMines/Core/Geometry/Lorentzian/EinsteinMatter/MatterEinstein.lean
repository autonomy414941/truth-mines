module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.MatterConservation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Einstein equations coupled to the actual classical matter sources

The same arbitrary-dimensional Einstein equation with arbitrary constant
cosmological term and coupling is specialized to the real scalar, Maxwell
and massive Proca tensors. The trace reversal uses the physical stresses
already constructed from the native metric and differential forms.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian

open TruthMines.Core.AlgebraicGeometry.Hodge CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
namespace LorentzianMetric
variable (g : LorentzianMetric I₀ M) (D : Conn)
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
  (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
variable (ht : D.torsion = 0)

/-- Trace-reversal of a quadratic stress minus a scalar metric term.
This single tensor identity gives all three classical matter cases below. -/
theorem einsteinEquation_quadratic_traceReversed (g : LorentzianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (ht : D.torsion = 0) (Λ κ : ℝ)
    (Q : ∀ p : M, TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ)
    (s : M → ℝ) (hn : Module.finrank ℝ E ≠ 2) :
    EinsteinEquation g D hs ht Λ κ (fun p => Q p - s p • g.form p) ↔
      ∀ p : M, ricciTensor D hs ht p = κ • Q p +
        ((2*Λ - κ*g.toPseudoRiemannianMetric.metricTrace p (Q p) + 2*κ*s p) /
          ((Module.finrank ℝ E : ℝ)-2)) • g.form p := by
  let G := g.toPseudoRiemannianMetric
  let n : ℝ := Module.finrank ℝ E
  have hn' : n - 2 ≠ 0 := sub_ne_zero.mpr (by dsimp [n]; exact_mod_cast hn)
  rw [einsteinEquation_iff_traceReversed g D hs ht Λ κ _ hn]
  have htrace (p : M) :
      G.metricTrace p (Q p - s p • g.form p) = G.metricTrace p (Q p) - s p*n := by
    calc
      _ = G.metricTrace p (Q p) - G.metricTrace p (s p • g.form p) :=
        (G.metricTrace p).map_sub (Q p) (s p • g.form p)
      _ = _ := by
        have e := (G.metricTrace p).map_smul (s p) (g.form p)
        rw [e,G.metricTrace_form]
        rfl
  have he (p : M) :
      κ • (Q p - s p • g.form p) +
        ((2*Λ - κ*G.metricTrace p (Q p-s p•g.form p))/(n-2)) • g.form p =
      κ • Q p + ((2*Λ - κ*G.metricTrace p (Q p)+2*κ*s p)/(n-2)) • g.form p := by
    rw [htrace p]
    have ec : -κ*s p + (2*Λ - κ*(G.metricTrace p (Q p)-s p*n))/(n-2) =
        (2*Λ - κ*G.metricTrace p (Q p)+2*κ*s p)/(n-2) := by
      field_simp [hn']
      ring
    ext u v
    simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
    rw [←ec]
    ring
  constructor
  · intro h p
    exact (h p).trans (he p)
  · intro h p
    exact (h p).trans (he p).symm

/-- The arbitrary-dimensional intrinsic Einstein–Maxwell trace reversal,
with real field strength and no restriction on the cosmological constant. -/
theorem einsteinEquation_maxwell_traceReversed (g : LorentzianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (ht : D.torsion = 0) (Λ κ : ℝ)
    (A : CoefficientSmoothForm E M ℝ 2) (hn : Module.finrank ℝ E ≠ 2) :
    EinsteinEquation g D hs ht Λ κ (maxwellStress g.toPseudoRiemannianMetric A) ↔
      ∀ p : M, ricciTensor D hs ht p = κ • maxwellQuadratic g.toPseudoRiemannianMetric A p +
        ((2*Λ - κ*maxwellNormSq g.toPseudoRiemannianMetric A p/2) /
          ((Module.finrank ℝ E : ℝ)-2)) • g.form p := by
  let G := g.toPseudoRiemannianMetric
  let Q := maxwellQuadratic G A
  let s := fun p => maxwellNormSq G A p / 4
  have h := einsteinEquation_quadratic_traceReversed g D hs ht Λ κ Q s hn
  have e (p : M) : 2*Λ - κ*G.metricTrace p (Q p) + 2*κ*s p =
      2*Λ - κ*maxwellNormSq G A p/2 := by
    dsimp [Q,s,maxwellNormSq]
    ring
  simp only [Q,s] at h ⊢
  constructor
  · intro m p
    have r := h.mp m p
    rw [show 2*Λ - κ*G.metricTrace p (maxwellQuadratic G A p) +
        2*κ*(maxwellNormSq G A p/4) = 2*Λ-κ*maxwellNormSq G A p/2 from e p] at r
    exact r
  · intro m
    apply h.mpr
    intro p
    rw [show 2*Λ - κ*G.metricTrace p (maxwellQuadratic G A p) +
        2*κ*(maxwellNormSq G A p/4) = 2*Λ-κ*maxwellNormSq G A p/2 from e p]
    exact m p

/-- The scalar field trace reversal, for any smooth real potential. The
kinetic trace cancels in the scalar curvature term exactly. -/
theorem einsteinEquation_scalar_traceReversed (g : LorentzianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (ht : D.torsion = 0) (Λ κ : ℝ)
    (φ : M → ℝ) (hφ : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ φ) (V : ℝ → ℝ)
    (hn : Module.finrank ℝ E ≠ 2) :
    EinsteinEquation g D hs ht Λ κ (scalarStress g.toPseudoRiemannianMetric φ hφ V) ↔
      ∀ p, ricciTensor D hs ht p =
        κ • ((mvfderiv I₀ φ p).smulRight (mvfderiv I₀ φ p)) +
        ((2*Λ + 2*κ*V (φ p))/((Module.finrank ℝ E : ℝ)-2)) • g.form p := by
  let G := g.toPseudoRiemannianMetric
  let A := (scalarZeroForm φ hφ).exteriorDerivative
  let Q := fun p => (formOne A p).smulRight (formOne A p)
  let s := fun p => oneFormNormSq G A p / 2 + V (φ p)
  have h := einsteinEquation_quadratic_traceReversed g D hs ht Λ κ Q s hn
  have e (p : M) : 2*Λ - κ*G.metricTrace p (Q p) + 2*κ*s p = 2*Λ + 2*κ*V (φ p) := by
    rw [show G.metricTrace p (Q p) = oneFormNormSq G A p from
      (G.covectorPair_eq_metricTrace p _ _).symm]
    dsimp [s]
    ring
  constructor
  · intro m p
    have r := h.mp m p
    rw [e p] at r
    simpa only [Q,A,scalarZeroForm_differential] using r
  · intro m
    apply h.mpr
    intro p
    rw [e p]
    simpa only [Q,A,scalarZeroForm_differential] using m p

/-- The intrinsic massive Einstein–Proca trace reversal. The massive term
contributes the vector tensor product itself; its trace adjustment cancels. -/
theorem einsteinEquation_proca_traceReversed (g : LorentzianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (ht : D.torsion = 0) (Λ κ μ : ℝ)
    (A : CoefficientSmoothForm E M ℝ 1) (hn : Module.finrank ℝ E ≠ 2) :
    EinsteinEquation g D hs ht Λ κ (procaStress g A μ) ↔
      ∀ p : M, ricciTensor D hs ht p =
        κ • (maxwellQuadratic g.toPseudoRiemannianMetric A.exteriorDerivative p +
          μ • (formOne A p).smulRight (formOne A p)) +
        ((2*Λ - κ*maxwellNormSq g.toPseudoRiemannianMetric A.exteriorDerivative p/2) /
          ((Module.finrank ℝ E : ℝ)-2)) • g.form p := by
  let G := g.toPseudoRiemannianMetric
  let Q := fun p => maxwellQuadratic G A.exteriorDerivative p +
    μ • (formOne A p).smulRight (formOne A p)
  let s := fun p => maxwellNormSq G A.exteriorDerivative p/4 + μ*oneFormNormSq G A p/2
  have h := einsteinEquation_quadratic_traceReversed g D hs ht Λ κ Q s hn
  have hs' : procaStress g A μ = fun p => Q p-s p•g.form p := by
    funext p
    ext u v
    simp only [procaStress,maxwellStress,covectorStress,Q,s,add_apply,sub_apply,
      smul_apply,smul_eq_mul,zero_add,add_zero]
    ring
  have e (p : M) : 2*Λ - κ*G.metricTrace p (Q p) + 2*κ*s p =
      2*Λ - κ*maxwellNormSq G A.exteriorDerivative p/2 := by
    unfold Q
    rw [map_add,map_smul,←G.covectorPair_eq_metricTrace]
    change 2*Λ - κ*(maxwellNormSq G A.exteriorDerivative p + μ*oneFormNormSq G A p) +
      2*κ*s p = _
    dsimp [s]
    ring
  rw [hs']
  constructor
  · intro m p
    have r := h.mp m p
    rw [e p] at r
    exact r
  · intro m
    apply h.mpr
    intro p
    rw [e p]
    exact m p

end LorentzianMetric
end TruthMines.Core.Geometry.Lorentzian
