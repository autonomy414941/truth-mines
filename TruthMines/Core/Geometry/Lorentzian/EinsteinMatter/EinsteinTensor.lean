/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The intrinsic Einstein tensor with cosmological constant

The scalar curvature is the metric trace of the existing genuine
Ricci tensor, and the Einstein tensor is its trace-adjusted form.
The equation with constant Λ and coupling κ is an equality of actual
bilinear tensors, in every tangent fibre. The trace reversal, vacuum
comparison, and two-dimensional degeneration use the native metric
and curvature, not a separate component model.

Reference: Carroll, Lecture Notes on General Relativity, §3,
equations (3.87)–(3.96); §4, Einstein's field equation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Bundle
open scoped Manifold ContDiff Topology BigOperators

namespace TruthMines.Core.Geometry.Lorentzian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace PseudoRiemannianMetric

variable (g : PseudoRiemannianMetric I M) (p : M)
local notation "V" => TangentSpace I p
local notation "Bilin" => (V →L[ℝ] V →L[ℝ] ℝ)

/-- Metric contraction as a linear map on the actual covariant two-tensors.
It uses the previously adopted intrinsic trace contraction. -/
def metricTrace : Bilin →ₗ[ℝ] ℝ where
  toFun B := traceContraction (g.musical p).symm (fun u v => B u v)
  map_add' B C := by
    unfold traceContraction
    simp only [ContinuousLinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' r B := by
    unfold traceContraction
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]

/-- The contraction in any basis is the same intrinsic trace. -/
theorem metricTrace_in_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (B : Bilin) :
    g.metricTrace p B = ∑ i, B (b i) ((g.musical p).symm (b.coord i)) := by
  let L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => B u v)
      (fun u u' v => by simp)
      (fun r u v => by simp)
      (fun u v v' => by simp)
      (fun r u v => by simp)
  exact TraceContraction.trace_contraction_in_basis b (g.musical p).symm.toLinearMap L

/-- In particular, tracing the metric itself gives the true dimension. -/
@[simp] theorem metricTrace_form :
    g.metricTrace p (g.form p) = (Module.finrank ℝ E : ℝ) := by
  classical
  let b := Module.finBasis ℝ V
  rw [g.metricTrace_in_basis p b]
  have h (i : Fin (Module.finrank ℝ V)) :
      g.form p (b i) ((g.musical p).symm (b.coord i)) = 1 := by
    rw [g.symmetric p]
    have e := congrArg (fun l : Module.Dual ℝ V => l (b i))
      ((g.musical p).apply_symm_apply (b.coord i))
    change g.form p ((g.musical p).symm (b.coord i)) (b i) = b.coord i (b i) at e
    rw [e,Module.Basis.coord_apply]
    simp
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

/-- Scalar curvature of the given actual smooth torsion-free connection. -/
def scalarCurvature
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) : ℝ :=
  g.metricTrace p (CurvatureOperator.ricciTensor D hs ht p)

/-- The actual covariant Einstein tensor, with the usual sign convention
Ric − (Scal/2) g. The cosmological term is added in the field equation. -/
def einsteinTensor
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) : Bilin :=
  CurvatureOperator.ricciTensor D hs ht p - (g.scalarCurvature p D hs ht / 2) • g.form p

variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)

/-- The scalar trace relation, valid in every finite dimension. -/
theorem metricTrace_einsteinTensor :
    g.metricTrace p (g.einsteinTensor p D hs ht) =
      (1 - (Module.finrank ℝ E : ℝ) / 2) * g.scalarCurvature p D hs ht := by
  let R := CurvatureOperator.ricciTensor D hs ht p
  let S := g.scalarCurvature p D hs ht
  change g.metricTrace p (R - (S/2) • g.form p) = (1 - (Module.finrank ℝ E : ℝ)/2)*S
  calc
    _ = g.metricTrace p R - g.metricTrace p ((S/2) • g.form p) :=
      (g.metricTrace p).map_sub R ((S/2) • g.form p)
    _ = (1 - (Module.finrank ℝ E : ℝ)/2)*S := by
      have hs' := (g.metricTrace p).map_smul (S/2) (g.form p)
      rw [hs',metricTrace_form]
      change S - (S/2)*(Module.finrank ℝ E : ℝ) = _
      ring

end PseudoRiemannianMetric

namespace LorentzianMetric

variable (g : LorentzianMetric I M)
variable (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)


/-- The intrinsic Einstein equation with arbitrary constant Λ and a
constant coupling κ. All tensors have their actual tangent-fibre types. -/
def EinsteinEquation (Λ κ : ℝ) (T : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) : Prop :=
  ∀ p : M, g.toPseudoRiemannianMetric.einsteinTensor p D hs ht + Λ • g.form p = κ • T p

/-- In the Einstein equation the connection must be a genuine smooth
metric-compatible torsion-free tangent connection. -/
def IsEinsteinWith (Λ κ : ℝ) (T : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) : Prop :=
  ∃ C : CovariantDerivative I E (TangentSpace I : M → Type _),
    g.toPseudoRiemannianMetric.Compatible C ∧ ∃ htors : C.torsion = 0,
      ∃ hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ C.toFun U,
        EinsteinEquation g C hreg htors Λ κ T

/-- The exact trace-reversed equation, in every dimension other than two.
No restriction on the sign or size of Λ or κ is used. -/
theorem einsteinEquation_iff_traceReversed
    (Λ κ : ℝ) (T : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) (hn : Module.finrank ℝ E ≠ 2) :
    EinsteinEquation g D hs ht Λ κ T ↔
      ∀ p : M, CurvatureOperator.ricciTensor D hs ht p = κ • T p +
        ((2*Λ - κ*g.toPseudoRiemannianMetric.metricTrace p (T p)) /
          ((Module.finrank ℝ E : ℝ)-2)) • g.form p := by
  let n : ℝ := Module.finrank ℝ E
  have hn' : n - 2 ≠ 0 := sub_ne_zero.mpr (by dsimp [n]; exact_mod_cast hn)
  let G := g.toPseudoRiemannianMetric
  constructor
  · intro h p
    have e := congrArg (G.metricTrace p) (h p)
    rw [map_add,G.metricTrace_einsteinTensor,map_smul,G.metricTrace_form,map_smul] at e
    change (1-n/2)*G.scalarCurvature p D hs ht + Λ*n =
      κ*G.metricTrace p (T p) at e
    have hR : G.scalarCurvature p D hs ht / 2 - Λ =
        (2*Λ-κ*G.metricTrace p (T p))/(n-2) := by
      apply (eq_div_iff hn').2
      nlinarith only [e]
    change CurvatureOperator.ricciTensor D hs ht p = κ • T p +
      ((2*Λ-κ*G.metricTrace p (T p))/(n-2)) • g.form p
    rw [← hR]
    have hp := h p
    change CurvatureOperator.ricciTensor D hs ht p -
      (G.scalarCurvature p D hs ht/2) • g.form p + Λ • g.form p = κ • T p at hp
    calc
      CurvatureOperator.ricciTensor D hs ht p =
          (CurvatureOperator.ricciTensor D hs ht p -
            (G.scalarCurvature p D hs ht/2) • g.form p + Λ • g.form p) +
            (G.scalarCurvature p D hs ht/2 - Λ) • g.form p := by
        ext u v
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
        ring
      _ = _ := by rw [hp]
  · intro h p
    let c := (2*Λ-κ*G.metricTrace p (T p))/(n-2)
    have hp : CurvatureOperator.ricciTensor D hs ht p = κ • T p + c • g.form p := h p
    have ec := (div_mul_cancel₀ (2*Λ-κ*G.metricTrace p (T p)) hn' :
      c*(n-2) = 2*Λ-κ*G.metricTrace p (T p))
    have e := congrArg (G.metricTrace p) hp
    rw [map_add,map_smul,map_smul,G.metricTrace_form] at e
    change G.scalarCurvature p D hs ht = κ*G.metricTrace p (T p)+c*n at e
    have hR : G.scalarCurvature p D hs ht/2 - Λ = c := by
      nlinarith only [e,ec]
    change CurvatureOperator.ricciTensor D hs ht p -
      (G.scalarCurvature p D hs ht/2) • g.form p + Λ • g.form p = κ • T p
    rw [hp,← hR]
    ext u v
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

/-- At zero cosmological constant and zero stress, in dimensions other
than two the old intrinsic Ricci-flat vacuum condition is precisely
the Einstein equation. Its existing definition is not altered. -/
theorem isEinsteinWith_zero_iff_isVacuum
    (κ : ℝ) (hn : Module.finrank ℝ E ≠ 2) :
    IsEinsteinWith g 0 κ (fun _ => 0) ↔ IsVacuum g := by
  constructor
  · rintro ⟨C,hc,ht',hs',hfield⟩
    refine ⟨C,hc,ht',hs',?_⟩
    intro p
    have he := (einsteinEquation_iff_traceReversed g C hs' ht' 0 κ (fun _ => 0) hn).1 hfield p
    rw [he]
    ext u v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul, map_zero, mul_zero, zero_mul,
      sub_zero,zero_div,zero_add]
  · rintro ⟨C,hc,ht',hs',hRic⟩
    refine ⟨C,hc,ht',hs',?_⟩
    apply (einsteinEquation_iff_traceReversed g C hs' ht' 0 κ (fun _ => 0) hn).2
    intro p
    rw [hRic p]
    ext u v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul, map_zero, mul_zero, zero_mul,
      sub_zero,zero_div,zero_add]

/-- In two dimensions the trace of the left-hand side of the Einstein
equation imposes the correct source-trace condition rather than solving
for scalar curvature. -/
theorem einsteinEquation_dim_two_trace
    (Λ κ : ℝ) (T : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) (hn : Module.finrank ℝ E = 2)
    (h : EinsteinEquation g D hs ht Λ κ T) (p : M) :
    2*Λ = κ*g.toPseudoRiemannianMetric.metricTrace p (T p) := by
  let G := g.toPseudoRiemannianMetric
  have e := congrArg (G.metricTrace p) (h p)
  rw [map_add,G.metricTrace_einsteinTensor,map_smul,G.metricTrace_form,map_smul] at e
  norm_num [hn] at e
  simpa only [mul_comm] using e

end LorentzianMetric

end TruthMines.Core.Geometry.Lorentzian
