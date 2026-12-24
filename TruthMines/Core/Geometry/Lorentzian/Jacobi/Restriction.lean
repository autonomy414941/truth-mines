module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.InitialVariation

/-! # Jacobi fields on arbitrary geodesic intervals

The maximal-flow construction also applies to every given affine
geodesic on any open connected interval containing its initial time.
The equation and its initial data depend only on germs, allowing
restriction to a given curve without identifying its irrelevant values
outside its interval. Uniqueness on the interval then realizes every
Jacobi field by an actual geodesic variation.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.Jacobi
open GeodesicExponential GeodesicFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (htor : D.torsion = 0)
variable {γ η : ℝ → M} {V : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t)}
  {W : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (η t)} {t : ℝ} {J : Set ℝ}

omit [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
theorem curveVelocity_congr_germ (e : γ =ᶠ[𝓝 t] η) :
    (curveVelocity (I := I₀) γ t : E) = curveVelocity (I := I₀) η t := by
  unfold curveVelocity
  rw [e.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := I₀)]
  rfl

omit [CompleteSpace E] in
/-- Covariant time derivatives only depend on the local curve and local
field, with equality measured over the same actual base events. -/
theorem alongRate_congr_germ (e : γ =ᶠ[𝓝 t] η)
    (f : ∀ᶠ s in 𝓝 t, (V s : E) = W s) :
    (alongRate D γ V t : E) = alongRate D η W t := by
  let c := chartAt E (η t)
  have e0 := e.eq_of_nhds
  have ef : chartField c γ V =ᶠ[𝓝 t] chartField c η W := by
    filter_upwards [e,f] with s es fs
    unfold chartField
    rw [es,fs]
  have ev : chartVelocity c γ t = chartVelocity c η t := by
    unfold chartVelocity
    rw [e0,curveVelocity_congr_germ (E := E) e]
  have eqchart : chartAt E (γ t) = c := by rw [e0]
  unfold alongRate
  dsimp only
  rw [eqchart,ef.deriv_eq,ef.eq_of_nhds,ev,e0]

/-- Equality on an open interval transfers the genuine curvature
equation, including both covariant derivatives and all tangent data. -/
theorem isJacobiOn_congr (oJ : IsOpen J) (e : EqOn γ η J)
    (f : ∀ s ∈ J, (V s : E) = W s)
    (hV : IsJacobiOn D hreg htor γ V J) :
    IsJacobiOn D hreg htor η W J := by
  have fieldEq : EqOn (fieldLift γ V) (fieldLift η W) J := by
    intro s hs
    exact TotalSpace.ext (e hs) (heq_of_eq (f s hs))
  have derEq (s : ℝ) (hs : s ∈ J) : (alongRate D γ V s : E) = alongRate D η W s :=
    alongRate_congr_germ D (eventually_of_mem (oJ.mem_nhds hs) (fun r hr => e hr))
      (eventually_of_mem (oJ.mem_nhds hs) (fun r hr => f r hr))
  refine ⟨hV.1.congr (fun s hs => (fieldEq hs).symm),?_⟩
  intro s hs
  have eg : γ =ᶠ[𝓝 s] η := eventually_of_mem (oJ.mem_nhds hs) (fun r hr => e hr)
  have h := hV.2 s hs
  have ed := alongRate_congr_germ D eg
    (eventually_of_mem (oJ.mem_nhds hs) (fun r hr => derEq r hr))
  unfold jacobiForce at h ⊢
  change (alongRate D γ (alongRate D γ V) s : E) +
    CurvatureOperator.curvatureTensor D hreg htor (γ s)
      (V s) (curveVelocity (I := I₀) γ s) (curveVelocity (I := I₀) γ s) = 0 at h
  rw [ed,e hs,f s hs,curveVelocity_congr_germ (E := E) eg] at h
  exact h

variable [T2Space M]

/-- Arbitrary initial data on an arbitrary open affine geodesic interval
are achieved by a native Jacobi field, itself the parameter derivative
of a genuine variation whose central slice agrees with the given curve
throughout the interval. -/
theorem exists_jacobi_on (oJ : IsOpen J) (ord : J.OrdConnected) (hz : 0 ∈ J)
    (geo : IsGeodesicOn D γ J) (a b : E) :
    ∃ (V : (s : ℝ) → TangentSpace I₀ (γ s)), IsJacobiOn D hreg htor γ V J ∧
      (V 0 : E) = a ∧ (alongRate D γ V 0 : E) = b ∧
      ∃ (α : ℝ × ℝ → M) (U : Set (ℝ × ℝ)), IsVariation D α U ∧
        EqOn (centerCurve α) γ J ∧ J ⊆ {s : ℝ | (s,0) ∈ U} ∧
        ∀ s ∈ J, (variationField α s : E) = V s := by
  let u := tangentLift (E := E) γ 0
  have ext := maximalGeodesic_maximal D hreg u oJ ord hz geo rfl
  obtain ⟨α,U,var,cent,dom,ha,hb⟩ := exists_maximal_variation D hreg u a b
  have sub : J ⊆ {s : ℝ | (s,0) ∈ U} := by rw [dom]; exact ext.1
  have eq : EqOn (centerCurve α) γ J := by rw [cent]; exact ext.2
  have full := variation_isJacobi D hreg htor var
  let V : (s : ℝ) → TangentSpace I₀ (γ s) := fun s => variationField α s
  have jr : IsJacobiOn D hreg htor (centerCurve α) (variationField α) J :=
    ⟨full.1.mono sub,fun s hs => full.2 s (sub hs)⟩
  have eqRate : (alongRate D γ V 0 : E) = b := by
    have e : centerCurve α =ᶠ[𝓝 0] γ :=
      eventually_of_mem (oJ.mem_nhds hz) (fun s hs => eq hs)
    exact (alongRate_congr_germ D e (Filter.Eventually.of_forall (fun _ => rfl))).symm.trans hb
  exact ⟨V,isJacobiOn_congr D hreg htor oJ eq (fun _ _ => rfl) jr,ha,eqRate,
    α,U,var,eq,sub,fun s hs => rfl⟩

/-- Every native Jacobi field on an open affine-geodesic interval is
realized by a variation through actual affine geodesics. The initial
value uniqueness is on this same interval, not on arbitrary values
outside it (Landsman, Propositions 5.1 and 5.2). -/
theorem jacobi_is_variation (oJ : IsOpen J) (ord : J.OrdConnected) (hz : 0 ∈ J)
    (geo : IsGeodesicOn D γ J) (jac : IsJacobiOn D hreg htor γ V J) :
    ∃ (α : ℝ × ℝ → M) (U : Set (ℝ × ℝ)), IsVariation D α U ∧
      EqOn (centerCurve α) γ J ∧ J ⊆ {s : ℝ | (s,0) ∈ U} ∧
      ∀ s ∈ J, (variationField α s : E) = V s := by
  obtain ⟨L,jl,la,lb,α,U,var,eq,sub,vl⟩ :=
    exists_jacobi_on D hreg htor oJ ord hz geo (V 0) (alongRate D γ V 0)
  have all := jacobi_unique D hreg htor oJ ord geo jl jac hz ⟨la,lb⟩
  exact ⟨α,U,var,eq,sub,fun s hs => (vl s hs).trans (all s hs).1⟩

end TruthMines.Core.Geometry.Lorentzian.Jacobi
