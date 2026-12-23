module

public import TruthMines.BlackHoleUniqueness.ManifoldCurvature
public import TruthMines.BlackHoleUniqueness.DifferentialBianchi4
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence

/-!
# Components of the actual covariant derivative of the Riemann tensor

A single manifold connection supplies both the curvature tensor and all four
connection corrections. No coordinate curvature-derivative agreement is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
open ManifoldConnection ManifoldCurvature DifferentialBianchi4
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Expand an arbitrary actual tangent vector in the true coordinate frame. -/
theorem chartFrameExpansion (c : OpenPartialHomeomorph M Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source) (v : TangentSpace I₄ p) :
    v = ∑ a : Fin 4, (mvfderiv I₄ c p v) a • AtlasChart.field c (basisVec4 a) p := by
  obtain ⟨B,hB,hcoord⟩ := exists_chartBasis4 c hc hp
  calc
    v = ∑ a : Fin 4, B.repr v a • B a := (B.sum_repr v).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      have ha := hcoord v a
      rw [Module.Basis.equivFun_apply] at ha
      rw [ha,hB]

/-- The genuine curvature on any three differentiable field germs is
differentiable. Expand them in a true frame; its curvature values are smooth
sections by the differential commutator. This regularity, unlike pointwise
multilinearity, justifies the product rule for arbitrary field germs. -/
theorem riemannOnFields_mdifferentiableAt (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) (X Y Z : PseudoRiemannianMetric.TangentField I₄ M)
    (hX : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p) (hY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p) (hZ : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Z q)) p) :
    MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q ((riemannOnFields D (leviCivita_contMDiffOn g D hg ht) ht X Y Z) q)) p := by
  let reg := leviCivita_contMDiffOn g D hg ht
  let s := fun n : Fin 4 => AtlasChart.field c (basisVec4 n)
  let coeff (W : PseudoRiemannianMetric.TangentField I₄ M) (i : Fin 4) (q : M) :=
    AtlasConnection.coordinateVelocity c W q i
  let A (i j k : Fin 4) := riemannOnFields D reg ht (s i) (s j) (s k)
  let U (j k : Fin 4) : PseudoRiemannianMetric.TangentField I₄ M :=
    fun q => ∑ i : Fin 4, coeff X i q • A i j k q
  let V (k : Fin 4) : PseudoRiemannianMetric.TangentField I₄ M :=
    fun q => ∑ j : Fin 4, coeff Y j q • U j k q
  let S : PseudoRiemannianMetric.TangentField I₄ M :=
    fun q => ∑ k : Fin 4, coeff Z k q • V k q
  have hS (i : Fin 4) : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q ((s i) q)) c.source :=
    fun q hq => (AtlasChart.field_smooth c hc _ hq).contMDiffWithinAt
  have ca (W : PseudoRiemannianMetric.TangentField I₄ M) (hW : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (W q)) p) (i : Fin 4) :
      MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (coeff W i) p := by
    let proj : Vec4 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hproj : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) proj (AtlasConnection.coordinateVelocity c W p) :=
      proj.differentiableAt.mdifferentiableAt
    exact hproj.comp p (AtlasConnection.coordinateVelocity_mdifferentiable c hc hp W hW)
  have a (i j k : Fin 4) : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q ((A i j k) q)) p :=
    (((riemannOnFields_contMDiffOn D reg ht c.open_source _ _ _ (hS i) (hS j) (hS k)) p hp).contMDiffAt
      (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have u (j k : Fin 4) : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (U j k q)) p :=
    MDifferentiableAt.sum_section (s := Finset.univ) (t := fun i => coeff X i • A i j k)
      (fun i _ => (ca X hX i).smul_section (a i j k))
  have v (k : Fin 4) : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (V k q)) p :=
    MDifferentiableAt.sum_section (s := Finset.univ) (t := fun j => coeff Y j • U j k)
      (fun j _ => (ca Y hY j).smul_section (u j k))
  have t : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (S q)) p :=
    MDifferentiableAt.sum_section (s := Finset.univ) (t := fun k => coeff Z k • V k)
      (fun k _ => (ca Z hZ k).smul_section (v k))
  apply t.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  have value : riemannOnFields D reg ht X Y Z q = S q := by
    change (curvatureTensor D reg ht q) (X q) (Y q) (Z q) = _
    rw [chartFrameExpansion c hc hq (X q),chartFrameExpansion c hc hq (Y q),chartFrameExpansion c hc hq (Z q)]
    simp only [S,V,U,A,coeff,s,riemannOnFields,AtlasConnection.coordinateVelocity,Finset.sum_apply,
      Pi.smul_apply,map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum]
  exact congrArg (fun v : TangentSpace I₄ q => TotalSpace.mk' Vec4 q v) value

/-- Exact equality of the actual differentiated Riemann tensor in an arbitrary
smooth coordinate frame with the covariant derivative of the native coefficients. -/
theorem covariantCurvatureEndomorphism_chart
    (g : PseudoRiemannianMetric I₄ M) (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (a b i j k : Fin 4) :
    (mvfderiv I₄ c p (covariantCurvatureEndomorphism D (leviCivita_contMDiffOn g D hg ht) ht
      (AtlasChart.field c (basisVec4 j)) (AtlasChart.field c (basisVec4 k)) (AtlasChart.field c (basisVec4 b)) p
      (AtlasChart.field c (basisVec4 i) p))) a =
        curvatureDerivative (metricInChart4 g c) (c p) a b i j k := by
  let reg := leviCivita_contMDiffOn g D hg ht
  let s := fun n : Fin 4 => AtlasChart.field c (basisVec4 n)
  let R := curvatureTensor D reg ht p
  let W := riemannOnFields D reg ht (s j) (s k) (s b)
  let h := metricInChart4 g c
  let G := christoffel4 h (c p)
  let L : TangentSpace I₄ p →L[ℝ] ℝ := (EuclideanSpace.proj a).comp (mvfderiv I₄ c p)
  have hS (n : Fin 4) : ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q ((s n) q)) c.source :=
    fun q hq => (AtlasChart.field_smooth c hc (basisVec4 n) hq).contMDiffWithinAt
  have hW : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (W q)) p :=
    (((riemannOnFields_contMDiffOn D reg ht c.open_source _ _ _ (hS j) (hS k) (hS b)) p hp).contMDiffAt
      (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have compW (q : M) (hq : q ∈ c.source) (n : Fin 4) :
      AtlasConnection.coordinateVelocity c W q n = riemann4 h (c q) n b j k :=
    curvatureTensor4_chart g D hg ht c hc hq n b j k
  let F : M → ℝ := fun q => AtlasConnection.coordinateVelocity c W q a
  have ce : (fun z => F (c.symm z)) =ᶠ[𝓝 (c p)] fun z => riemann4 h z a b j k := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with z hz
    exact (compW (c.symm z) (c.map_target hz) a).trans (by rw [c.right_inv hz])
  have diff : mvfderiv I₄ F p (s i p) = pderiv4 i (fun z => riemann4 h z a b j k) (c p) := by
    calc
      _ = fderiv ℝ (fun z => F (c.symm z)) (c p) (basisVec4 i) := AtlasChart.rate c hc hp F _
      _ = _ := by unfold pderiv4; rw [ce.fderiv_eq]
  have result : L (D W p (s i p)) = pderiv4 i (fun z => riemann4 h z a b j k) (c p) +
      ∑ z : Fin 4, G a i z * riemann4 h (c p) z b j k := by
    have e := covariant_action_chart_component g D hg ht c hc hp W hW i a
    change L (D W p (s i p)) = mvfderiv I₄ F p (s i p) + _ at e
    rw [e,diff]
    congr 1
    exact Finset.sum_congr rfl fun n _ => congrArg (_ * ·) (compW p hp n)
  have conn (m : Fin 4) : D (s m) p (s i p) = ∑ z : Fin 4, G z i m • s z p := by
    apply (chartFrameExpansion c hc hp _).trans
    apply Finset.sum_congr rfl
    intro z _
    have e := connectionComponent4_eq_christoffel4 g D hg ht c hc hp z i m
    exact congrArg (fun t : ℝ => t • s z p) e
  have component (u v w : Fin 4) : L (R (s u p) (s v p) (s w p)) = riemann4 h (c p) a w u v :=
    curvatureTensor4_chart g D hg ht c hc hp a w u v
  have cj : L (R (D (s j) p (s i p)) (s k p) (s b p)) =
      ∑ z : Fin 4, G z i j * riemann4 h (c p) a b z k := by
    rw [conn]
    simp only [map_sum,map_smul,sum_apply,smul_apply]
    exact Finset.sum_congr rfl fun z _ => congrArg (G z i j * ·) (component z k b)
  have ck : L (R (s j p) (D (s k) p (s i p)) (s b p)) =
      ∑ z : Fin 4, G z i k * riemann4 h (c p) a b j z := by
    rw [conn]
    simp only [map_sum,map_smul,sum_apply,smul_apply]
    exact Finset.sum_congr rfl fun z _ => congrArg (G z i k * ·) (component j z b)
  have cb : L (R (s j p) (s k p) (D (s b) p (s i p))) =
      ∑ z : Fin 4, G z i b * riemann4 h (c p) a z j k := by
    rw [conn]
    simp only [map_sum,map_smul]
    exact Finset.sum_congr rfl fun z _ => congrArg (G z i b * ·) (component j k z)
  change L (D W p (s i p) - R (D (s j) p (s i p)) (s k p) (s b p) -
    R (s j p) (D (s k) p (s i p)) (s b p) - R (s j p) (s k p) (D (s b) p (s i p))) = _
  rw [map_sub,map_sub,map_sub,result,cj,ck,cb]
  unfold curvatureDerivative exteriorComponent
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp_rw [mul_comm (riemann4 _ _ _ _ _ _) _]
  dsimp only [G,h]
  ring

/-- Trace of the genuine tangent endomorphism agrees with the native contraction,
with upper and derivative slots paired in precisely this order. -/
theorem curvatureDivergence_chart_frame (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (b j k : Fin 4) :
    curvatureDivergence D (leviCivita_contMDiffOn g D hg ht) ht (AtlasChart.field c (basisVec4 j))
      (AtlasChart.field c (basisVec4 k)) (AtlasChart.field c (basisVec4 b)) p =
      ∑ i : Fin 4, curvatureDerivative (metricInChart4 g c) (c p) i b i j k := by
  classical
  let s := fun n : Fin 4 => AtlasChart.field c (basisVec4 n)
  let Q := covariantCurvatureEndomorphism D (leviCivita_contMDiffOn g D hg ht) ht (s j) (s k) (s b) p
  obtain ⟨B,hB,hrep⟩ := exists_chartBasis4 c hc hp
  change LinearMap.trace ℝ (TangentSpace I₄ p) Q.toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ B]
  apply Finset.sum_congr rfl
  intro i _
  change LinearMap.toMatrix B B Q.toLinearMap i i = _
  rw [LinearMap.toMatrix_apply]
  change B.repr (Q (B i)) i = _
  rw [hB i]
  have e := hrep (Q (s i p)) i
  rw [Module.Basis.equivFun_apply] at e
  exact e.trans (covariantCurvatureEndomorphism_chart g D hg ht c hc hp i b i j k)

end TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
