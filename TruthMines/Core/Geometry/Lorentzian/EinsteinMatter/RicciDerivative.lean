/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.CurvatureRegularity
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.TraceRate
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.CovariantSecondForm
import Mathlib.Tactic.Abel
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! # Ricci curvature and covariant trace commutation

The existing geometric trace derivative is applied to the actual
curvature endomorphism x ↦ (curvatureTensor D hs ht)(x,Z)Y. Subtracting differentiation of
the two argument fields gives the trace of the actual covariant
derivative of curvature. This is valid on differentiable germs and
requires neither a special frame nor a field equation.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology

namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M

/-- Covariant derivative of the actual Ricci bilinear form on two test
fields and one differentiating vector. This is the existing second-form
derivative, with the direction represented by its point value. -/
def ricciRate (C : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hC : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ C.toFun U)
    (hT : C.torsion = 0) (Y Z : Fld) (p : M) (t : TangentSpace I₀ p) : ℝ :=
  mvfderiv I₀ (fun q => ricciTensor C hC hT q (Y q) (Z q)) p t -
    ricciTensor C hC hT p (C Y p t) (Z p) - ricciTensor C hC hT p (Y p) (C Z p t)

/-- Commutation of covariant differentiation and actual tangent trace.
The linear map whose trace is taken is constructed from genuine
tensorial curvature differentiation, not postulated. -/
theorem ricciRate_trace (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0)
    {p : M} (Y Z : Fld) (hY : MDiffAt (T% Y) p)
    (hZ : MDiffAt (T% Z) p) (t : TangentSpace I₀ p) :
    MDiffAt (fun q => (ricciTensor D hs ht) q (Y q) (Z q)) p ∧
      ∃ L : TangentSpace I₀ p →ₗ[ℝ] TangentSpace I₀ p,
        (∀ X : Fld, MDiffAt (T% X) p →
          L (X p) = covariantCurvatureEndomorphism D hs ht X Z Y p t) ∧
        ricciRate D hs ht Y Z p t = LinearMap.trace ℝ (TangentSpace I₀ p) L := by
  classical
  let V := TangentSpace I₀ p
  let A (q : M) : TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q :=
    (((curvatureTensor D hs ht) q).flip (Z q)).flip (Y q)
  have hreg := fun X Y Z => riemannOnFields_mdifferentiableAt D hs ht (p := p) X Y Z
  have ten := covariantCurvatureEndomorphism_tensorial_first D hs ht hreg Z Y hZ hY
  let Q := TensorialAt.mkHom (fun X => covariantCurvatureEndomorphism D hs ht X Z Y p) p ten
  let L : V →ₗ[ℝ] V := (Q.flip t).toLinearMap
  have hL (X : Fld) (hX : MDiffAt (T% X) p) :
      L (X p) = covariantCurvatureEndomorphism D hs ht X Z Y p t :=
    DFunLike.congr_fun (TensorialAt.mkHom_apply ten hX) t
  let L₁ : V →ₗ[ℝ] V := ((((curvatureTensor D hs ht) p).flip (D Z p t)).flip (Y p)).toLinearMap
  let L₂ : V →ₗ[ℝ] V := ((((curvatureTensor D hs ht) p).flip (Z p)).flip (D Y p t)).toLinearMap
  let B := L + L₁ + L₂
  have hb (X : Fld) (hX : MDiffAt (T% X) p) :
      B (X p) = D (fun q => A q (X q)) p t - A p (D X p t) := by
    change L (X p) + (curvatureTensor D hs ht) p (X p) (D Z p t) (Y p) +
      (curvatureTensor D hs ht) p (X p) (Z p) (D Y p t) =
      D (riemannOnFields D hs ht X Z Y) p t - (curvatureTensor D hs ht) p (D X p t) (Z p) (Y p)
    rw [hL X hX,covariantCurvatureEndomorphism_apply]
    abel
  let e := trivializationAt E (TangentSpace I₀) p
  let β := Module.finBasis ℝ E
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) p
  let b := e.basisAt β hp
  let s := e.localFrame β
  let P (j : Fin (Module.finrank ℝ E)) : Fld := fun q => A q (s j q)
  let c (i j : Fin (Module.finrank ℝ E)) (q : M) := e.localFrameCoeff I₀ β i q (P j q)
  have ds (j : Fin (Module.finrank ℝ E)) : MDiffAt (T% (s j)) p :=
    (contMDiffAt_localFrame_of_mem 1 e β j hp).mdifferentiableAt one_ne_zero
  have dP (j : Fin (Module.finrank ℝ E)) : MDiffAt (T% (P j)) p :=
    hreg (s j) Z Y (ds j) hZ hY
  have dc (i j : Fin (Module.finrank ℝ E)) : MDiffAt (c i j) p :=
    mdifferentiableAt_localFrameCoeff β hp (dP j) i
  have htrace : (fun q => LinearMap.trace ℝ (TangentSpace I₀ q) (A q).toLinearMap)
      =ᶠ[𝓝 p] (∑ i, c i i) := by
    filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
    rw [LinearMap.trace_eq_matrix_trace ℝ (e.basisAt β hq)]
    simp only [Finset.sum_apply, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [c,P,s,e.localFrame_apply_of_mem_baseSet β hq,ContinuousLinearMap.coe_coe] using
      (e.localFrameCoeff_apply_of_mem_baseSet (I := I₀) β hq (P i) i).symm
  obtain ⟨dtr,htr⟩ := NullOptics.trace_rate_of_frame D t A B b s c
    (fun j => e.localFrame_apply_of_mem_baseSet β hp) ds dP dc
    (fun j => e.eventually_eq_localFrame_sum_coeff_smul (I := I₀) β (s := P j) hp)
    htrace (fun j => hb (s j) (ds j))
  refine ⟨dtr,L,hL,?_⟩
  change mvfderiv I₀ (fun q => (ricciTensor D hs ht) q (Y q) (Z q)) p t =
    LinearMap.trace ℝ V B at htr
  have hB : LinearMap.trace ℝ V B =
      LinearMap.trace ℝ V L + (ricciTensor D hs ht) p (Y p) (D Z p t) + (ricciTensor D hs ht) p (D Y p t) (Z p) := by
    simp only [B,map_add]; rfl
  unfold ricciRate
  rw [htr,hB]
  abel

/-- The same native Ricci derivative may be evaluated on arbitrary
differentiable extensions of the given tangent values. -/
theorem ricciRate_eqAt (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0)
    {p : M} (Y Z : Fld) (hY : MDiffAt (T% Y) p)
    (hZ : MDiffAt (T% Z) p) (t : TangentSpace I₀ p) :
    SpacelikeMarking.covariantSecondFormAt D (ricciTensor D hs ht) p t (Y p) (Z p) =
      ricciRate D hs ht Y Z p t := by
  let Y₀ := extend E (Y p)
  let Z₀ := extend E (Z p)
  have hY₀ : MDiffAt (T% Y₀) p := mdifferentiableAt_extend I₀ E (Y p)
  have hZ₀ : MDiffAt (T% Z₀) p := mdifferentiableAt_extend I₀ E (Z p)
  obtain ⟨_,L₀,hL₀,htrace₀⟩ := ricciRate_trace D hs ht Y₀ Z₀ hY₀ hZ₀ t
  obtain ⟨_,L,hL,htrace⟩ := ricciRate_trace D hs ht Y Z hY hZ t
  have hreg := fun X Y Z => riemannOnFields_mdifferentiableAt D hs ht (p := p) X Y Z
  have he : L₀ = L := by
    apply LinearMap.ext
    intro u
    let X := extend E u
    have hX : MDiffAt (T% X) p := mdifferentiableAt_extend I₀ E u
    have h₂ := (covariantCurvatureEndomorphism_tensorial_second D hs ht hreg X Y₀ hX hY₀).pointwise
      hZ₀ hZ (show Z₀ p = Z p by simp [Z₀])
    have h₃ := (covariantCurvatureEndomorphism_tensorial_third D hs ht hreg X Z hX hZ).pointwise
      hY₀ hY (show Y₀ p = Y p by simp [Y₀])
    calc
      _ = covariantCurvatureEndomorphism D hs ht X Z₀ Y₀ p t := by
        simpa only [X,extend_apply_self] using hL₀ X hX
      _ = covariantCurvatureEndomorphism D hs ht X Z Y₀ p t := DFunLike.congr_fun h₂ t
      _ = covariantCurvatureEndomorphism D hs ht X Z Y p t := DFunLike.congr_fun h₃ t
      _ = _ := by simpa only [X,extend_apply_self] using (hL X hX).symm
  have rate : ricciRate D hs ht Y₀ Z₀ p t = ricciRate D hs ht Y Z p t := by rw [htrace₀,htrace,he]
  unfold SpacelikeMarking.covariantSecondFormAt SpacelikeMarking.covariantSecondFormAlong
  simpa only [ricciRate,Y₀,Z₀,extend_apply_self] using rate

/-- Linearity of the actual Ricci derivative in its last field. -/
theorem ricciRate_tensorial_final (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0)
    {p : M} (Y : Fld) (hY : MDiffAt (T% Y) p)
    (t : TangentSpace I₀ p) :
    TensorialAt I₀ E (fun Z => ricciRate D hs ht Y Z p t) p := by
  have hreg := fun X Y Z => riemannOnFields_mdifferentiableAt D hs ht (p := p) X Y Z
  constructor
  · intro f Z hf hZ
    obtain ⟨_,L,hL,htrace⟩ := ricciRate_trace D hs ht Y Z hY hZ t
    obtain ⟨_,L',hL',htrace'⟩ := ricciRate_trace D hs ht Y (f • Z) hY
      (hf.smul_section hZ) t
    have he : L' = f p • L := by
      apply LinearMap.ext
      intro u
      let X := extend E u
      have hX : MDiffAt (T% X) p := mdifferentiableAt_extend I₀ E u
      have eq := (covariantCurvatureEndomorphism_tensorial_second D hs ht hreg X Y hX hY).smul hf hZ
      calc
        _ = covariantCurvatureEndomorphism D hs ht X (f • Z) Y p t := by
          simpa only [X,extend_apply_self] using hL' X hX
        _ = f p • covariantCurvatureEndomorphism D hs ht X Z Y p t :=
          DFunLike.congr_fun eq t
        _ = _ := by
          rw [LinearMap.smul_apply]
          congr 1
          simpa only [X,extend_apply_self] using (hL X hX).symm
    rw [htrace',htrace,he,map_smul]
  · intro Z Z' hZ hZ'
    obtain ⟨_,L,hL,htrace⟩ := ricciRate_trace D hs ht Y Z hY hZ t
    obtain ⟨_,K,hK,hk⟩ := ricciRate_trace D hs ht Y Z' hY hZ' t
    obtain ⟨_,P,hP,hp⟩ := ricciRate_trace D hs ht Y (Z+Z') hY (mdifferentiableAt_add_section hZ hZ') t
    have he : P = L + K := by
      apply LinearMap.ext
      intro u
      let X := extend E u
      have hX : MDiffAt (T% X) p := mdifferentiableAt_extend I₀ E u
      have eq := (covariantCurvatureEndomorphism_tensorial_second D hs ht hreg X Y hX hY).add hZ hZ'
      calc
        _ = covariantCurvatureEndomorphism D hs ht X (Z+Z') Y p t := by
          simpa only [X,extend_apply_self] using hP X hX
        _ = covariantCurvatureEndomorphism D hs ht X Z Y p t +
            covariantCurvatureEndomorphism D hs ht X Z' Y p t :=
          DFunLike.congr_fun eq t
        _ = _ := by
          rw [LinearMap.add_apply]
          exact congrArg₂ (·+·) (by simpa only [X,extend_apply_self] using (hL X hX).symm)
            (by simpa only [X,extend_apply_self] using (hK X hX).symm)
    rw [hp,htrace,hk,he,map_add]

/-- The native point Ricci derivative is linear in its last tangent
value, as witnessed by the canonical linear extraction of the
tensorial operation. -/
theorem covariantRicci_linear_final (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (p : M) (t u : TangentSpace I₀ p) :
    ∃ L : TangentSpace I₀ p →L[ℝ] ℝ,
      ∀ w, SpacelikeMarking.covariantSecondFormAt D (ricciTensor D hs ht) p t u w = L w := by
  let Y := extend E u
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
  have ten := ricciRate_tensorial_final D hs ht Y hY t
  let L := TensorialAt.mkHom (fun Z => ricciRate D hs ht Y Z p t) p ten
  refine ⟨L,fun w => ?_⟩
  have h := TensorialAt.mkHom_apply ten (mdifferentiableAt_extend I₀ E w)
  have h' := ricciRate_eqAt D hs ht Y (extend E w) hY (mdifferentiableAt_extend I₀ E w) t
  simpa only [Y,L,extend_apply_self] using h'.trans h.symm

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
