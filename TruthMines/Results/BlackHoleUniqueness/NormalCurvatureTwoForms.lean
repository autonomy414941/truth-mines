module

public import TruthMines.Results.BlackHoleUniqueness.ManifoldCurvatureCyclic
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver

/-!
# Source-free two-forms of the actual lowered vacuum curvature

In a point-normal signed orthonormal tangent frame, every fixed second pair
of the genuine lowered Riemann tensor gives a closed and co-closed first
two-form. Closure is the full second Bianchi identity; co-closure is the
basis-independent tangent trace equation. The derivative is an actual
manifold derivative of the scalar curvature component.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
namespace TruthMines.BlackHoleUniqueness.NormalCurvature
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- Normal first jets convert the genuine derivative of the actual lowered
curvature into the metric pairing with the covariant derivative of R. -/
theorem lowered_firstJet (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source)
    (X Y Z V : PseudoRiemannianMetric.TangentField I₄ M)
    (hX : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p) (hY : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Y q)) p) (hZ : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (Z q)) p) (hV : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (V q)) p)
    (zX : D X p = 0) (zY : D Y p = 0) (zZ : D Z p = 0) (zV : D V p = 0) (t : TangentSpace I₄ p) :
    mfderiv I₄ 𝓘(ℝ,ℝ) (fun q => (loweredRiemann g D (leviCivita_contMDiffOn g D hg ht) ht q).eval
      (X q) (Y q) (Z q) (V q)) p t =
    g.form p (covariantCurvatureEndomorphism D (leviCivita_contMDiffOn g D hg ht) ht X Y Z p t) (V p) := by
  let R := riemannOnFields D (leviCivita_contMDiffOn g D hg ht) ht X Y Z
  have hR : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (R q)) p := riemannOnFields_mdifferentiableAt g D hg ht c hc hp X Y Z hX hY hZ
  change mfderiv I₄ 𝓘(ℝ,ℝ) (g.pairField R V) p t = _
  rw [hg p R V hR hV t,covariantCurvatureEndomorphism_apply]
  simp [zX,zY,zZ,zV,R]

open TruthMines.BlackHoleUniqueness.ManifoldVacuumBianchi

/-- In a signed orthonormal tangent basis the genuine algebraic tangent trace
is a contraction with the inverse Lorentzian metric. -/
theorem signed_trace (g : LorentzianMetric I₄ M) {p : M}
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (hb : ∀ i j, g.form p (b i) (b j) = if i=j then BelRobinson.weight i else 0)
    (A : TangentSpace I₄ p →L[ℝ] TangentSpace I₄ p) :
    (∑ i : Fin 4, BelRobinson.weight i * g.form p (A (b i)) (b i)) = LinearMap.trace ℝ _ A.toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change _ = ∑ i : Fin 4, LinearMap.toMatrix b b A.toLinearMap i i
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  have H := congrArg (fun l : Module.Dual ℝ (TangentSpace I₄ p) => l (A (b i)))
    ((g.toPseudoRiemannianMetric.musical p).apply_symm_apply (b.coord i))
  rw [BelRobinson.metric_raise_coord g b hb] at H
  change g.form p (BelRobinson.weight i • b i) (A (b i)) = _ at H
  rw [map_smul,smul_apply,smul_eq_mul,g.symmetric p (b i) (A (b i))] at H
  exact H

/-- Each last-pair component of the genuine lowered vacuum curvature is a
source-free two-form at a normal signed frame, for its actual connection. -/
theorem curvature_co_closed (g : LorentzianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hR : ∀ q : M, ricciTensor D (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht) ht q = 0)
    {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (hb : ∀ i j, g.form p (b i) (b j) = if i=j then BelRobinson.weight i else 0)
    (F : Fin 4 → PseudoRiemannianMetric.TangentField I₄ M)
    (hf : ∀ i, ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (F i q)) U)
    (hpF : ∀ i, F i p = b i) (hz : ∀ i, D (F i) p = 0) (i c d : Fin 4) :
    let W := loweredRiemann g.toPseudoRiemannianMetric D (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht) ht
    ∑ a : Fin 4, BelRobinson.weight a * mvfderiv I₄
      (fun q => (W q).eval (F a q) (F i q) (F c q) (F d q)) p (b a) = 0 := by
  classical
  let reg := leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht
  let W := loweredRiemann g.toPseudoRiemannianMetric D reg ht
  let A := covariantCurvatureEndomorphism D reg ht (F c) (F d) (F i) p
  let zchart := chartAt Vec4 p
  have cz : zchart ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have cp : p ∈ zchart.source := mem_chart_source Vec4 p
  have df (a : Fin 4) : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (F a q)) p :=
    ((hf a p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  let L (a b c d : Fin 4) (q : M) := (W q).eval (F a q) (F b q) (F c q) (F d q)
  have perm (a : Fin 4) : L a i c d = -(L c d i a) := by
    funext q
    have sym := loweredRiemann_isWeylAt g D reg ht hg q (hR q)
    exact (sym.alternating_first (F a q) (F i q) (F c q) (F d q)).trans
      (congrArg Neg.neg (sym.exchange_pairs (F i q) (F a q) (F c q) (F d q)))
  have result (a : Fin 4) : mvfderiv I₄ (L a i c d) p (b a) = -(g.form p (A (b a)) (b a)) := by
    rw [perm a,mvfderiv_neg]
    change -(mfderiv I₄ 𝓘(ℝ,ℝ) (L c d i a) p (b a)) = _
    apply congrArg Neg.neg
    have e := lowered_firstJet g.toPseudoRiemannianMetric D hg ht zchart cz cp (F c) (F d) (F i) (F a)
      (df c) (df d) (df i) (df a) (hz c) (hz d) (hz i) (hz a) (b a)
    simpa only [hpF] using e
  have tr : LinearMap.trace ℝ _ A.toLinearMap = 0 :=
    curvatureDivergence_eq_zero_of_ricciFlat g D hg ht reg hR o hp (F c) (F d) (F i) (hf c) (hf d) (hf i)
  change (∑ a : Fin 4, BelRobinson.weight a * mvfderiv I₄ (L a i c d) p (b a)) = 0
  simp_rw [result,mul_neg]
  rw [Finset.sum_neg_distrib,signed_trace g b hb A,tr,neg_zero]


theorem curvature_closed (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) (hg : g.Compatible D) (ht : D.torsion = 0)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source)
    (F : Fin 4 → PseudoRiemannianMetric.TangentField I₄ M)
    (df : ∀ i, MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (F i q)) p)
    (hz : ∀ i, D (F i) p = 0) (i j k b a : Fin 4) :
    let W := loweredRiemann g D (leviCivita_contMDiffOn g D hg ht) ht
    let U (i j k b a : Fin 4) := mvfderiv I₄
      (fun q => (W q).eval (F j q) (F k q) (F b q) (F a q)) p (F i p)
    U i j k b a + U j k i b a + U k i j b a = 0 := by
  let Q := fun j k b => covariantCurvatureEndomorphism D (leviCivita_contMDiffOn g D hg ht) ht (F j) (F k) (F b) p
  let W := loweredRiemann g D (leviCivita_contMDiffOn g D hg ht) ht
  let U (i j k b a : Fin 4) := mvfderiv I₄ (fun q => (W q).eval (F j q) (F k q) (F b q) (F a q)) p (F i p)
  have e (i j k : Fin 4) : U i j k b a = g.form p (Q j k b (F i p)) (F a p) :=
    lowered_firstJet g D hg ht c hc hp (F j) (F k) (F b) (F a) (df j) (df k) (df b) (df a)
      (hz j) (hz k) (hz b) (hz a) (F i p)
  have phys := ManifoldCurvatureDerivative.covariant_second_bianchi g D hg ht c hc hp
    (F i) (F j) (F k) (F b) (df i) (df j) (df k) (df b)
  have z : Q j k b (F i p) + Q k i b (F j p) + Q i j b (F k p) = 0 := phys
  change U i j k b a + U j k i b a + U k i j b a = 0
  rw [e,e,e]
  simpa only [map_add,add_apply,map_zero,zero_apply] using congrArg (fun v : TangentSpace I₄ p => g.form p v (F a p)) z

end TruthMines.BlackHoleUniqueness.NormalCurvature
