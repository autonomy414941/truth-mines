module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.LocalPairs
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.CutPaths
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! # The affine geodesic witnesses of the maximizing normal chords

The genuine radial piece agrees on the entire closed unit interval with
the actual affine geodesic supplied by the exponential. Their endpoint
derivatives agree as well by unique one-sided differentiation. This
retains actual smooth geodesic extensions, rather than merely
pointwise images or arbitrary parameterizations.
-/

@[expose] public noncomputable section
open Set MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Native velocities agree on a nondegenerate closed interval on which
two differentiable curves agree, including their endpoint derivatives. -/
theorem curveVelocity_eqOn_Icc {f g : ℝ → M} {a b t : ℝ} (ab : a < b)
    (ht : t ∈ Icc a b) (eq : EqOn f g (Icc a b))
    (df : MDifferentiableAt 𝓘(ℝ,ℝ) I₀ f t)
    (dg : MDifferentiableAt 𝓘(ℝ,ℝ) I₀ g t) :
    (curveVelocity (I := I₀) f t : E) = curveVelocity (I := I₀) g t := by
  have ud : UniqueMDiffWithinAt 𝓘(ℝ,ℝ) (Icc a b) t :=
    (uniqueDiffOn_Icc ab t ht).uniqueMDiffWithinAt
  have h := mfderivWithin_congr_of_mem (I := 𝓘(ℝ,ℝ)) (I' := I₀) eq ht
  rw [mfderivWithin_eq_mfderiv ud df,mfderivWithin_eq_mfderiv ud dg] at h
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h

/-- A genuine piece whose smooth extension is an affine geodesic on an
open interval around both parameter endpoints. -/
def SmoothCurvePiece.IsAffineGeodesic {p q : M} (c : SmoothCurvePiece I₀ p q)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)) : Prop :=
  ∃ a b : ℝ, a < c.start ∧ c.finish < b ∧
    GeodesicExponential.IsGeodesicOn D c.curve (Ioo a b)

namespace TimeOrientation.CausalChainWithin

/-- Every smooth piece of the actual chain is an affine geodesic, with
its own parameter interval. Junction compatibility is not assumed. -/
def IsPiecewiseAffine (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _))
    {U : Set M} : {p q : M} → T.CausalChainWithin U p q → Prop
  | _,_,.nil _ _ => True
  | _,_,.snoc P c _ _ => IsPiecewiseAffine D P ∧ c.IsAffineGeodesic D

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem isPiecewiseAffine_append {U : Set M} {p q r : M}
    (P : T.CausalChainWithin U p q) (Q : T.CausalChainWithin U q r)
    (hp : P.IsPiecewiseAffine D) (hq : Q.IsPiecewiseAffine D) :
    (P.append Q).IsPiecewiseAffine D := by
  induction Q with
  | nil h => simpa only [append] using hp
  | snoc Q c hc hi ih =>
    simp only [IsPiecewiseAffine] at hq
    simp only [append,IsPiecewiseAffine]
    exact ⟨ih hq.1,hq.2⟩

end TimeOrientation.CausalChainWithin

namespace GeodesicExponential.NormalChartAt

variable {p : M} (N : NormalChartAt G p)

/-- For a nonzero future causal initial vector the actual affine
geodesic gives a native causal piece and its exact proper time. -/
theorem affine_radial_piece {v : E} (hv : v ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field p) v) (hn : v ≠ 0) :
    ∃ c : SmoothCurvePiece I₀ p (N.exp v),
      c.IsFutureCausal T ∧ c.IsAffineGeodesic N.connection ∧
      MapsTo c.curve (Icc c.start c.finish) N.exp.target ∧
      c.properTime G = Real.sqrt (-G.form p v v) := by
  obtain ⟨a,b,ha,hb,γ,geo,base,_,last,eq⟩ := N.radial_geodesic v hv
  have sub : Icc (0:ℝ) 1 ⊆ Ioo a b := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  let c : SmoothCurvePiece I₀ p (N.exp v) :=
    ⟨0,1,zero_lt_one,γ,base,last,fun t ht => geo.1.contMDiffAt (isOpen_Ioo.mem_nhds (sub ht))⟩
  let rad := N.radialPiece v hv
  have ec : EqOn c.curve rad.curve (Icc (0:ℝ) 1) := eq
  have ev (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (curveVelocity (I := I₀) c.curve t : E) = curveVelocity (I := I₀) rad.curve t :=
    curveVelocity_eqOn_Icc zero_lt_one ht ec
      ((c.smooth t ht).mdifferentiableAt (by simp)) ((rad.smooth t ht).mdifferentiableAt (by simp))
  refine ⟨c,?_,⟨a,b,ha,hb,geo⟩,?_,?_⟩
  · intro t ht
    have H := N.radialPiece_causal T hv hc hn t ht
    have e := ec ht
    change G.FutureCausalAt (T.field (c.curve t)) (curveVelocity (I := I₀) c.curve t) ∧ _
    rw [e,ev t ht]
    exact H
  · intro t ht
    rw [ec ht]
    exact N.radialPiece_inside hv ht
  · have H := N.radialPiece_properTime hv
    unfold SmoothCurvePiece.properTime at H ⊢
    change (∫ t in (0:ℝ)..1, Real.sqrt (-G.form (c.curve t)
      (curveVelocity (I := I₀) c.curve t) (curveVelocity (I := I₀) c.curve t))) = _
    change (∫ t in (0:ℝ)..1, Real.sqrt (-G.form (rad.curve t)
      (curveVelocity (I := I₀) rad.curve t) (curveVelocity (I := I₀) rad.curve t))) = _ at H
    rw [←H]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    change Real.sqrt (-G.form (c.curve t)
      (curveVelocity (I := I₀) c.curve t) (curveVelocity (I := I₀) c.curve t)) = _
    rw [ec ht,ev t ht]

end GeodesicExponential.NormalChartAt

namespace GeodesicExponential.ConvexNormalRegion

variable (R : ConvexNormalRegion D)

/-- Each true causal normal chord has an attained weight through a
single affine geodesic, or the constant chain if the endpoints coincide. -/
theorem affine_realizer (met : G.toPseudoRiemannianMetric.Compatible D)
    (tor : D.torsion = 0) (x y : R.region) (h : (x,y) ∈ R.causalPairs T) :
    ∃ P : T.CausalChainWithin univ x.1 y.1,
      P.IsPiecewiseAffine D ∧ P.length = R.radialTime (G := G) (x,y) := by
  obtain ⟨N,d,ht,hv⟩ := R.normalChart_vector met tor x
  have qmem : y.1 ∈ N.exp.target := ht.symm ▸ y.2
  let v : E := N.exp.symm y.1
  have vv : v ∈ N.exp.source := N.exp.map_target qmem
  have qeq : N.exp v = y.1 := N.exp.right_inv qmem
  change G.FutureCausalAt (T.field (R.normalVector (x,y)).1) (R.normalVector (x,y)).2 at h
  rw [R.normalVector_base,hv y] at h
  have len : R.radialTime (G := G) (x,y) = Real.sqrt (-G.form x.1 v v) := by
    unfold radialTime
    rw [R.normalVector_base,hv y]
  by_cases z : v = 0
  · have e : x.1 = y.1 := N.exp_zero.symm.trans ((congrArg N.exp.toFun' z).symm.trans qeq)
    obtain e' := Subtype.ext e
    subst y
    refine ⟨.nil x.1 (mem_univ _),by simp [TimeOrientation.CausalChainWithin.IsPiecewiseAffine],?_⟩
    rw [len,z]
    simp [TimeOrientation.CausalChainWithin.length]
  obtain ⟨c,hc,geo,_,lc⟩ := N.affine_radial_piece vv h z
  have geo' : c.IsAffineGeodesic D := Eq.mp (congrArg (fun D' => c.IsAffineGeodesic D') d) geo
  let P : T.CausalChainWithin univ x.1 (N.exp v) :=
    .snoc (.nil x.1 (mem_univ _)) c hc (fun _ _ => mem_univ _)
  have hp : P.IsPiecewiseAffine D := by
    simp only [P,TimeOrientation.CausalChainWithin.IsPiecewiseAffine,true_and]
    exact geo'
  have lP : P.length = R.radialTime (G := G) (x,y) := by
    simp only [P,TimeOrientation.CausalChainWithin.length,zero_add,len,lc]
  have result : ∃ Q : T.CausalChainWithin univ x.1 (N.exp v),
      Q.IsPiecewiseAffine D ∧ Q.length = R.radialTime (G := G) (x,y) := ⟨P,hp,lP⟩
  rwa [qeq] at result

end GeodesicExponential.ConvexNormalRegion
end TruthMines.Core.Geometry.Lorentzian
