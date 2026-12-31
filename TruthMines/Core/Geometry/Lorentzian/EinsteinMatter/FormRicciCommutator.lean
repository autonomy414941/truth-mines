module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.MaxwellStress
public import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
public import TruthMines.Core.Geometry.Lorentzian.SpinThree.DirectionalCalculus
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic.Abel

/-! # The second derivative of real alternating fields

Actual smooth evaluations and scalar derivative commutation in a normal
frame give the covariant curvature commutator for native two-forms.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter IsManifold
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian

open TruthMines.Core.AlgebraicGeometry.Hodge SpacelikeMarking CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable (D : Conn)

/-- Evaluation of the native real smooth form on actual smooth vector
fields is smooth; no additional assumptions on component functions. -/
theorem formField_eval_smoothAt {k : ℕ} (A : CoefficientSmoothForm E M ℝ k)
    (p : M) (Y : Fin k → Fld)
    (hY : ∀ i, ContMDiffAt I₀ ((I₀).tangent) ∞ (T% (Y i)) p) :
    ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ (fun q => A.field q (fun i => Y i q)) p := by
  let c := chartAt E p
  let z := c p
  let B := chartForm A.field p
  let V (i : Fin k) (x : E) := AtlasConnection.coordinateVelocity c (Y i) (c.symm x)
  have hp : p ∈ c.source := mem_chart_source E p
  have hz : z ∈ c.target := c.map_source hp
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  have hB : ContDiffAt ℝ ∞ B z := A.contDiffAt_chartForm p hz
  have hV (i : Fin k) : ContDiffAt ℝ ∞ (V i) z := by
    have h := AtlasConnection.coordinateVelocity_smooth c hc hp (Y i) (hY i)
    have h' : ContMDiffAt I₀ I₀ ∞ (AtlasConnection.coordinateVelocity c (Y i)) (c.symm z) := by
      change ContMDiffAt I₀ I₀ ∞ _ (c.symm (c p))
      rw [c.left_inv hp]
      exact h
    exact contMDiffAt_iff_contDiffAt.mp (h'.comp z (contMDiffAt_symm_of_mem_maximalAtlas hc hz))
  have hBm : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ) ∞ B z :=
    contMDiffAt_iff_contDiffAt.mpr hB
  have hVm (i : Fin k) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (V i) z :=
    contMDiffAt_iff_contDiffAt.mpr (hV i)
  have happly : ContDiffAt ℝ ∞ (fun x => B x (fun i => V i x)) z :=
    (hBm.continuousAlternatingMap_apply hVm).contDiffAt
  have hcomp := (contMDiffAt_iff_contDiffAt.mpr happly).comp p (contMDiffAt_of_mem_maximalAtlas hc hp)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  have eq := chartForm_at A.field p q hq (fun i => Y i q)
  change A.field q (fun i => Y i q) = B (c q) (fun i => V i (c q))
  have hv : (fun i => V i (c q)) = fun i => AtlasConnection.coordinateVelocity c (Y i) q := by
    funext i
    exact congrArg (AtlasConnection.coordinateVelocity c (Y i)) (c.left_inv hq)
  rw [hv]
  exact eq.symm

/-- Smoothness on an open set of the actual scalar two-form evaluation. -/
theorem formTwo_eval_smoothOn (A : CoefficientSmoothForm E M ℝ 2)
    {U : Set M} (o : IsOpen U) (Y Z : Fld)
    (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    CMDiff[U] ∞ (fun p => formTwo A p (Y p) (Z p)) := by
  intro p hp
  let V : Fin 2 → Fld := ![Y,Z]
  have hV (i : Fin 2) : ContMDiffAt I₀ (I₀).tangent ∞ (T% (V i)) p := by
    fin_cases i
    · exact (hY p hp).contMDiffAt (o.mem_nhds hp)
    · exact (hZ p hp).contMDiffAt (o.mem_nhds hp)
  have h := formField_eval_smoothAt A p V hV
  have eq : (fun q => A.field q (fun i => V i q)) = fun q => formTwo A q (Y q) (Z q) := by
    funext q; rw [formTwo_apply]; congr 1; funext i; fin_cases i <;> rfl
  rw [eq] at h
  exact h.contMDiffWithinAt

theorem dir_real_smoothOn {U : Set M} (o : IsOpen U) (Y : Fld) (f : M → ℝ)
    (hY : CMDiff[U] ∞ (T% Y)) (hf : CMDiff[U] ∞ f) :
    CMDiff[U] ∞ (SpinThree.dir Y f) := by
  intro p hp
  let X : TangentBundle I₀ M := TotalSpace.mk' E p (Y p)
  let Iℝ := 𝓘(ℝ,ℝ)
  have ht : ContMDiffAt (I₀).tangent Iℝ.tangent ∞ (tangentMap I₀ Iℝ f) X :=
    ((hf p hp).contMDiffAt (o.mem_nhds hp)).contMDiffAt_tangentMap (by simp)
  have ho := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ Iℝ).contMDiffAt
    (x := tangentMap I₀ Iℝ f X)
  let sec := fun q => TotalSpace.mk' E q (Y q)
  exact (ho.comp (f := (tangentMap I₀ Iℝ f) ∘ sec) p
    (ht.comp (f:=sec) p ((hY p hp).contMDiffAt (o.mem_nhds hp)))).contMDiffWithinAt

/-- Scalar commutation in a normal pair of fields at the chosen point.
It follows directly from the ordinary second derivative symmetry in
the actual chart and the torsion-free Christoffel symmetry. -/
theorem dir_real_commute_normal (D : Conn) (ht : D.torsion = 0) {p : M} (S T : Fld) (f : M → ℝ)
    (hS : MDiffAt (T% S) p) (hT : MDiffAt (T% T) p)
    (hf : ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ f p) (zS : D S p = 0) (zT : D T p = 0) :
    SpinThree.dir S (SpinThree.dir T f) p - SpinThree.dir T (SpinThree.dir S f) p = 0 := by
  let c := chartAt E p
  let y := c p
  let J : TangentSpace I₀ p →L[ℝ] E := mvfderiv I₀ c p
  let P (Y : Fld) (x : E) := AtlasConnection.coordinateVelocity c Y (c.symm x)
  let L := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
  let F := fun x => f (c.symm x)
  have hp : p ∈ c.source := mem_chart_source E p
  have hy : y ∈ c.target := c.map_source hp
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  have hh : ContDiffAt ℝ ∞ F y := by
    have h' : ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ f (c.symm y) := by
      change ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ f (c.symm (c p))
      rwa [c.left_inv hp]
    exact contMDiffAt_iff_contDiffAt.mp (h'.comp y (contMDiffAt_symm_of_mem_maximalAtlas hc hy))
  have pval (Y : Fld) : P Y y = J (Y p) := by
    change mvfderiv I₀ c (c.symm (c p)) _ = _
    rw [c.left_inv hp]
  have hP (Y : Fld) (hY : MDiffAt (T% Y) p) : DifferentiableAt ℝ (P Y) y := by
    have h := AtlasConnection.coordinateVelocity_mdifferentiable c hc hp Y hY
    have h' : MDifferentiableAt I₀ I₀ (AtlasConnection.coordinateVelocity c Y) (c.symm y) := by
      change MDifferentiableAt I₀ I₀ _ (c.symm (c p))
      rwa [c.left_inv hp]
    exact (h'.comp y ((contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp))).differentiableAt
  have inn (Y : Fld) : (fun x => SpinThree.dir Y f (c.symm x)) =ᶠ[𝓝 y]
      (fun x => fderiv ℝ F x (P Y x)) := by
    filter_upwards [c.open_target.mem_nhds hy] with x hx
    let q := c.symm x
    have hq : q ∈ c.source := c.map_target hx
    have e : AtlasChart.field c (P Y x) q = Y q :=
      (AtlasChart.deriv_invertible c hc hq).injective (AtlasChart.push_field c hc (P Y x) hq)
    have hr := AtlasChart.rate c hc hq f (P Y x)
    rw [e,show c q = x from c.right_inv hx] at hr
    change (mfderiv I₀ 𝓘(ℝ,ℝ) f q) (Y q) = fderiv ℝ F x (P Y x)
    exact hr
  have outer (Y Z : Fld) : SpinThree.dir Y (SpinThree.dir Z f) p =
      fderiv ℝ (fun x => fderiv ℝ F x (P Z x)) y (P Y y) := by
    rw [pval]
    have he : AtlasChart.field c (J (Y p)) p = Y p :=
      (AtlasChart.deriv_invertible c hc hp).injective (AtlasChart.push_field c hc (J (Y p)) hp)
    calc
      _ = fderiv ℝ (fun x => SpinThree.dir Z f (c.symm x)) y (J (Y p)) := by
        have hr := AtlasChart.rate c hc hp (SpinThree.dir Z f) (J (Y p))
        rw [he] at hr
        change (mfderiv I₀ 𝓘(ℝ,ℝ) (SpinThree.dir Z f) p) (Y p) = _
        exact hr
      _ = _ := congrArg (fun f : E →L[ℝ] ℝ => f (J (Y p))) (inn Z).fderiv_eq
  have dp (Y Z : Fld) (hY : MDiffAt (T% Y) p) (zY : D Y p = 0) :
      fderiv ℝ (P Y) y (P Z y) = -L (P Y y) (P Z y) := by
    rw [pval,pval]
    have e := AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ E) c hc D hp Y hY (Z p)
    have he : AtlasChart.field c (J (Z p)) p = Z p :=
      (AtlasChart.deriv_invertible c hc hp).injective (AtlasChart.push_field c hc (J (Z p)) hp)
    have dr : mvfderiv I₀ (AtlasConnection.coordinateVelocity c Y) p (Z p) =
        fderiv ℝ (P Y) y (J (Z p)) := by
      have hr := AtlasChart.rate c hc hp (AtlasConnection.coordinateVelocity c Y) (J (Z p))
      rw [he] at hr
      change (mfderiv I₀ I₀ (AtlasConnection.coordinateVelocity c Y) p) (Z p) = _
      exact hr
    rw [dr,zY,ContinuousLinearMap.zero_apply,map_zero] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  have hb : VectorField.lieBracket ℝ (P S) (P T) y = 0 := by
    change fderiv ℝ (P T) y (P S y) - fderiv ℝ (P S) y (P T y) = 0
    rw [dp T S hT zT,dp S T hS zS,pval,pval,AtlasChart.connectionSymbol_symmetric D ht c hc hp]
    abel
  rw [outer,outer,←VectorField.fderiv_apply_lieBracket hh (by simp) (hP T hT) (hP S hS),
    hb,map_zero]


/-- The actual covariant derivative evaluated on three genuine fields. -/
def twoFormFirstOnFields (D : Conn) (A : CoefficientSmoothForm E M ℝ 2) (T X Y : Fld) (q : M) : ℝ :=
  covariantTwoForm D A q (X q) (Y q) (T q)

/-- The connection product rule for the first derivative in real fields. -/
theorem twoFormFirst_eqOn (D : Conn) (A : CoefficientSmoothForm E M ℝ 2) {U : Set M}
    (o : IsOpen U) (T X Y : Fld) (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    Set.EqOn (twoFormFirstOnFields D A T X Y)
      (SpinThree.dir T (fun q => formTwo A q (X q) (Y q)) -
        (fun q => formTwo A q (along D T X q) (Y q)) -
        (fun q => formTwo A q (X q) (along D T Y q))) U := by
  intro q hq
  have dx := ((hX q hq).contMDiffAt (o.mem_nhds hq)).mdifferentiableAt (by simp)
  have dy := ((hY q hq).contMDiffAt (o.mem_nhds hq)).mdifferentiableAt (by simp)
  exact bilinearCovariantDerivative_apply D (formTwo A) q (formTwo_differentiable D A q)
    X Y dx dy (T q)

variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I:=I₀) (V:=(TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)
variable (ht : D.torsion = 0)

/-- The true form first derivative on smooth local fields is smooth. -/
theorem twoFormFirst_smoothOn (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I:=I₀) (V:=(TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (A : CoefficientSmoothForm E M ℝ 2) {U : Set M}
    (o : IsOpen U) (T X Y : Fld) (hT : CMDiff[U] ∞ (T% T))
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    CMDiff[U] ∞ (twoFormFirstOnFields D A T X Y) := by
  have a := dir_real_smoothOn o T _ hT (formTwo_eval_smoothOn A o X Y hX hY)
  have b := formTwo_eval_smoothOn A o (along D T X) Y
    (CurvatureHessian.along_contMDiffOn D hs o T X hT hX) hY
  have c := formTwo_eval_smoothOn A o X (along D T Y) hX
    (CurvatureHessian.along_contMDiffOn D hs o T Y hT hY)
  exact (ContMDiffOn.sub (ContMDiffOn.sub a b) c).congr (twoFormFirst_eqOn D A o T X Y hX hY)

private theorem twoFormFirst_rate (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I:=I₀) (V:=(TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (A : CoefficientSmoothForm E M ℝ 2) {U : Set M}
    (o : IsOpen U) {p : M} (hp : p ∈ U) (S T X Y : Fld)
    (hT : CMDiff[U] ∞ (T% T)) (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    SpinThree.dir S (twoFormFirstOnFields D A T X Y) p =
      SpinThree.dir S (SpinThree.dir T (fun q => formTwo A q (X q) (Y q))) p -
      SpinThree.dir S (fun q => formTwo A q (along D T X q) (Y q)) p -
      SpinThree.dir S (fun q => formTwo A q (X q) (along D T Y q)) p := by
  have a := ((dir_real_smoothOn o T _ hT (formTwo_eval_smoothOn A o X Y hX hY) p hp).contMDiffAt
    (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have b := ((formTwo_eval_smoothOn A o (along D T X) Y
    (CurvatureHessian.along_contMDiffOn D hs o T X hT hX) hY p hp).contMDiffAt
      (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have c := ((formTwo_eval_smoothOn A o X (along D T Y) hX
    (CurvatureHessian.along_contMDiffOn D hs o T Y hT hY) p hp).contMDiffAt
      (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have e := (twoFormFirst_eqOn D A o T X Y hX hY).eventuallyEq_of_mem (o.mem_nhds hp)
  unfold SpinThree.dir
  have hsame := ScalarFirstJet.Same.of_eventually e ((a.sub b).sub c)
  rw [hsame.derivative (S p),mvfderiv_sub (a.sub b) c,mvfderiv_sub a b]
  rfl

/-- Curvature commutation at a point in any genuinely normal frame,
including the actual curvature actions on the covariant form arguments. -/
theorem twoForm_normal_commutation (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I:=I₀) (V:=(TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (ht : D.torsion = 0) (A : CoefficientSmoothForm E M ℝ 2)
    {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U) (S T X Y : Fld)
    (hS : CMDiff[U] ∞ (T% S)) (hT : CMDiff[U] ∞ (T% T))
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y))
    (zS : D S p = 0) (zT : D T p = 0) (zX : D X p = 0) (zY : D Y p = 0) :
    SpinThree.dir S (twoFormFirstOnFields D A T X Y) p -
      SpinThree.dir T (twoFormFirstOnFields D A S X Y) p =
      -formTwo A p (curvatureTensor D hs ht p (S p) (T p) (X p)) (Y p) -
      formTwo A p (X p) (curvatureTensor D hs ht p (S p) (T p) (Y p)) := by
  have dS := ((hS p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have dT := ((hT p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have dX := ((hX p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have dY := ((hY p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have tor := D.torsion_eq_zero_iff.mp ht dS dT
  rw [zS,zT] at tor
  simp only [ContinuousLinearMap.zero_apply,sub_zero] at tor
  have zeroBracket : VectorField.mlieBracket I₀ S T p = 0 := tor.symm
  have normalAlong (V W : Fld) (zW : D W p = 0) : along D V W p = 0 := by
    unfold along
    rw [zW]
    rfl
  have dAlong (V W : Fld) (hV : CMDiff[U] ∞ (T% V)) (hW : CMDiff[U] ∞ (T% W)) :
      MDiffAt (T% (along D V W)) p :=
    (((CurvatureHessian.along_contMDiffOn D hs o V W hV hW) p hp).contMDiffAt
      (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have dr₁ (V W : Fld) (hW : CMDiff[U] ∞ (T% W)) :
      SpinThree.dir V (fun q => formTwo A q (along D W X q) (Y q)) p =
        formTwo A p (D (along D W X) p (V p)) (Y p) := by
    have h := bilinearCovariantDerivative_apply D (formTwo A) p (formTwo_differentiable D A p)
      (along D W X) Y (dAlong W X hW hX) dY (V p)
    rw [normalAlong W X zX] at h
    simp only [map_zero,zero_apply,ContinuousLinearMap.flip_apply,sub_zero] at h
    unfold SpinThree.dir
    linarith only [h]
  have dr₂ (V W : Fld) (hW : CMDiff[U] ∞ (T% W)) :
      SpinThree.dir V (fun q => formTwo A q (X q) (along D W Y q)) p =
        formTwo A p (X p) (D (along D W Y) p (V p)) := by
    have h := bilinearCovariantDerivative_apply D (formTwo A) p (formTwo_differentiable D A p)
      X (along D W Y) dX (dAlong W Y hW hY) (V p)
    rw [normalAlong W Y zY] at h
    simp only [map_zero,zero_apply,ContinuousLinearMap.flip_apply,sub_zero] at h
    unfold SpinThree.dir
    linarith only [h]
  have sc := dir_real_commute_normal D ht S T (fun q => formTwo A q (X q) (Y q))
    dS dT ((formTwo_eval_smoothOn A o X Y hX hY p hp).contMDiffAt (o.mem_nhds hp)) zS zT
  have curv (V : Fld) (hV : CMDiff[U] ∞ (T% V)) :
      curvatureTensor D hs ht p (S p) (T p) (V p) =
        D (along D T V) p (S p) - D (along D S V) p (T p) := by
    rw [curvatureTensor_apply D hs ht o hp S T V hS hT hV]
    unfold curvature along
    simp only [Pi.sub_apply,zeroBracket,map_zero,sub_zero]
  rw [twoFormFirst_rate D hs A o hp S T X Y hT hX hY,
    twoFormFirst_rate D hs A o hp T S X Y hS hX hY,dr₁ S T hT,dr₁ T S hS,
    dr₂ S T hT,dr₂ T S hS,curv X hX,curv Y hY]
  simp only [map_sub,sub_apply]
  linarith only [sc]

end TruthMines.Core.Geometry.Lorentzian
