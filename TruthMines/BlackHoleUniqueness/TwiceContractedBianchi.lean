module

public import TruthMines.BlackHoleUniqueness.DifferentialBianchi4
public import TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
public import TruthMines.BlackHoleUniqueness.NormalCurvatureTwoForms
public import TruthMines.BlackHoleUniqueness.OpenMetricRealization

/-!
# Twice-contracted Bianchi for a smooth nondegenerate metric

The actual compatible connection and its curvature supply the contraction.
The Ricci-flat hypothesis is neither needed nor assumed.
-/

@[expose] public section
set_option autoImplicit false

open Finset
namespace TruthMines.BlackHoleUniqueness.HarmonicGauge

/-- The second contraction, with the index convention of the chart Ricci tensor.
The inputs are the once-contracted Bianchi identity, trace commutation, and
antisymmetry in the first lowered pair of the covariant curvature derivative. -/
private theorem contract_second_bianchi {ι : Type*} [Fintype ι]
    (k : ι → ι → ℝ) (sym : ∀ a b, k a b = k b a)
    (dR L : ι → ι → ι → ι → ι → ℝ) (dRic : ι → ι → ι → ℝ)
    (raised : ∀ t a b i j, dR t a b i j = ∑ e, k a e * L t e b i j)
    (skew : ∀ t e b i j, L t e b i j = - L t b e i j)
    (trace : ∀ t e j, (∑ i, dR t i e i j) = dRic e t j)
    (once : ∀ b i j, (∑ t, dR t t b i j) = dRic b i j - dRic b j i) (j : ι) :
    2 * (∑ b, ∑ i, k b i * dRic b i j) = ∑ b, ∑ i, k b i * dRic b j i := by
  classical
  have reverse (F : ι → ι → ι → ℝ) :
      (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ b, ∑ a, F a b c := by
    calc
      _ = ∑ a, ∑ c, ∑ b, F a b c := sum_congr rfl (fun _ _ => sum_comm)
      _ = ∑ c, ∑ a, ∑ b, F a b c := sum_comm
      _ = _ := sum_congr rfl (fun _ _ => sum_comm)
  have switch (t i : ι) : (∑ b, k b i * dR t t b i j) = -(∑ e, k t e * dR t i e i j) := by
    simp_rw [raised, mul_sum]
    rw [sum_comm]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro b _
    rw [skew t e b i j, sym b i]
    ring
  have row (t : ι) : (∑ i, ∑ b, k b i * dR t t b i j) = -(∑ e, k t e * dRic e t j) := by
    simp_rw [switch t]
    rw [sum_neg_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← mul_sum, trace]
  have lhs : (∑ b, ∑ i, k b i * ∑ t, dR t t b i j) = -(∑ t, ∑ e, k t e * dRic e t j) := by
    simp_rw [mul_sum]
    rw [reverse]
    simpa only [sum_neg_distrib] using sum_congr (rfl : (univ : Finset ι) = univ) (fun t _ => row t)
  have rhs : (∑ b, ∑ i, k b i * ∑ t, dR t t b i j) =
      (∑ b, ∑ i, k b i * dRic b i j) - ∑ b, ∑ i, k b i * dRic b j i := by
    simp_rw [once, mul_sub,sum_sub_distrib]
  have perm : (∑ t, ∑ e, k t e * dRic e t j) = ∑ b, ∑ i, k b i * dRic b i j := by
    rw [sum_comm]
    exact sum_congr rfl (fun b _ => sum_congr rfl (fun i _ => by rw [sym i b]))
  rw [rhs,perm] at lhs
  linarith

end TruthMines.BlackHoleUniqueness.HarmonicGauge

open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature TruthMines.BlackHoleUniqueness.ManifoldCurvatureDerivative
namespace TruthMines.BlackHoleUniqueness.HarmonicGauge
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M

/-- Without assuming Ricci flatness, the actual covariant derivative of curvature is
skew-adjoint in the last two vector arguments, evaluated in any smooth chart frame. -/
theorem curvature_derivative_metric_skew (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0) (c : OpenPartialHomeomorph M Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source)
    (j k b a : Fin 4) (v : TangentSpace I₄ p) :
    let s := fun n => AtlasChart.field c (basisVec4 n)
    let Q (l : Fin 4) := covariantCurvatureEndomorphism D (leviCivita_contMDiffOn g D hg ht) ht (s j) (s k) (s l) p
    g.form p (Q b v) (s a p) = -g.form p (Q a v) (s b p) := by
  let s := fun n => AtlasChart.field c (basisVec4 n)
  let reg := leviCivita_contMDiffOn g D hg ht
  let Q (X Y Z : Fld) := covariantCurvatureEndomorphism D reg ht X Y Z p
  let W := loweredRiemann g D reg ht
  let diff (X : Fld) := MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (X q)) p
  have ds(n : Fin 4) : diff (s n) := AtlasChart.field_mdifferentiable c hc _ hp
  choose F value normal smooth using (fun n : Fin 4 =>
    ManifoldNormalFrame.exists_normal_extension g D hg ht c hc hp (s n p))
  have df(n : Fin 4) : diff (F n) :=
    ((smooth n p hp).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have rr := riemannOnFields_mdifferentiableAt g D hg ht c hc hp
  have agree(l : Fin 4) : Q (F j) (F k) (F l) = Q (s j) (s k) (s l) := calc
    _ = Q (s j) (F k) (F l) :=
      (covariantCurvatureEndomorphism_tensorial_first D reg ht rr (F k) (F l) (df k) (df l)).pointwise (df j) (ds j) (value j)
    _ = Q (s j) (s k) (F l) :=
      (covariantCurvatureEndomorphism_tensorial_second D reg ht rr (s j) (F l) (ds j) (df l)).pointwise (df k) (ds k) (value k)
    _ = _ := (covariantCurvatureEndomorphism_tensorial_third D reg ht rr (s j) (s k) (ds j) (ds k)).pointwise (df l) (ds l) (value l)
  let L (l m : Fin 4) (q : M) := (W q).eval (F j q) (F k q) (F l q) (F m q)
  have sw : L b a = - L a b := funext fun q =>
    curvatureTensor_metric_skew g D hg reg ht q (F j q) (F k q) (F b q) (F a q)
  have evaluate(l m : Fin 4) : mvfderiv I₄ (L l m) p v = g.form p (Q (s j) (s k) (s l) v) (s m p) := by
    have z := NormalCurvature.lowered_firstJet g D hg ht c hc hp (F j) (F k) (F l) (F m)
      (df j) (df k) (df l) (df m) (normal j) (normal k) (normal l) (normal m) v
    change mvfderiv I₄ (L l m) p v = g.form p (Q (F j) (F k) (F l) v) (F m p) at z
    simpa only [agree,value] using z
  change g.form p (Q (s j) (s k) (s b) v) (s a p) = -g.form p (Q (s j) (s k) (s a) v) (s b p)
  rw [←evaluate,←evaluate,sw,mvfderiv_neg]
  rfl

open DifferentialBianchi4 in
/-- Twice-contracted Bianchi, in the actual chart conventions before imposing
vacuum. Only a compatible torsion-free connection is used; no Ricci equation is assumed. -/
theorem twice_contracted_in_chart (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0) (c : OpenPartialHomeomorph M Vec4)
    (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ c.source) (j : Fin 4) :
    let h := metricInChart4 g c
    2 * (∑ b, ∑ i, ((h (c p))⁻¹) b i * ricciDerivative h (c p) b i j) =
      ∑ b, ∑ i, ((h (c p))⁻¹) b i * ricciDerivative h (c p) b j i := by
  classical
  let h := metricInChart4 g c
  let z := c p
  let s := fun n => AtlasChart.field c (basisVec4 n)
  let reg := leviCivita_contMDiffOn g D hg ht
  let Q (t b i l : Fin 4) := covariantCurvatureEndomorphism D reg ht (s i) (s l) (s b) p (s t p)
  let dR (t a b i l : Fin 4) := curvatureDerivative h z a b t i l
  let L (t e b i l : Fin 4) := g.form p (Q t b i l) (s e p)
  have gram(e a : Fin 4) : h z e a = g.form p (s e p) (s a p) := by
    exact congrArg (fun q : M => g.form q (s e q) (s a q)) (c.left_inv hp)
  have expan(t b i l : Fin 4) : Q t b i l = ∑ a, dR t a b i l • s a p :=
    (chartFrameExpansion c hc hp _).trans (Finset.sum_congr rfl (fun a _ =>
      congrArg (fun v : ℝ => v • s a p) (covariantCurvatureEndomorphism_chart g D hg ht c hc hp a b t i l)))
  have lowered(t e b i l : Fin 4) : L t e b i l = (h z).mulVec (fun a => dR t a b i l) e := by
    let f := (g.form p).flip (s e p)
    change f (Q t b i l) = ∑ a, h z e a * dR t a b i l
    rw [expan,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul,smul_eq_mul]
    change dR t a b i l * g.form p (s a p) (s e p) = h z e a * dR t a b i l
    rw [gram, g.symmetric p (s e p) (s a p),mul_comm]
  have unit := metricInChart4_isUnit_det g c hc (c.map_source hp)
  have raised(t a b i l : Fin 4) : dR t a b i l = ∑ e, (h z)⁻¹ a e * L t e b i l := by
    simp_rw [lowered]
    change dR t a b i l = (((h z)⁻¹).mulVec ((h z).mulVec (fun r => dR t r b i l))) a
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit, Matrix.one_mulVec]
  have skew(t e b i l : Fin 4) : L t e b i l = - L t b e i l := curvature_derivative_metric_skew g D hg ht c hc hp i l b e (s t p)
  have sy (y : Vec4) : (h y).IsSymm := by ext a b; exact metricInChart4_symm g c y b a
  have sm (a b : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h y a b) c.target := fun y hy =>
    (metricInChart4_contDiffAt g c hc a b hy).contDiffWithinAt
  have det (y : Vec4) (hy : y∈c.target) : (h y).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (metricInChart4_isUnit_det g c hc hy)
  let invH : Matrix (Fin 4) (Fin 4) ℝ := (h z)⁻¹
  exact contract_second_bianchi (fun a b => invH a b) (fun a b => (sy z).inv.apply b a) dR L (ricciDerivative h z) raised skew
    (fun t e l => curvatureDerivative_trace c.open_target sm det (c.map_source hp) e t l)
    (fun b i l => contractedBianchi c.open_target sm (fun y _=>sy y) det (c.map_source hp) b i l) j


open DifferentialBianchi4 in
/-- The genuine twice-contracted Bianchi identity on an open Euclidean chart, for
arbitrary smooth symmetric nondegenerate metric coefficients. In particular it
applies to a solution of the reduced Einstein equations before gauge propagation. -/
theorem twice_contracted_native {h : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (sm : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z a b) O)
    (sy : ∀ z ∈ O, (h z).IsSymm) (det : ∀ z ∈ O, (h z).det ≠ 0)
    {x : Vec4} (hx : x ∈ O) (j : Fin 4) :
    2 * (∑ b, ∑ i, ((h x)⁻¹) b i * ricciDerivative h x b i j) =
      ∑ b, ∑ i, ((h x)⁻¹) b i * ricciDerivative h x b j i := by
  let U : TopologicalSpace.Opens Vec4 := ⟨O,op⟩
  let p : U := ⟨x,hx⟩
  let g := ManifoldKilling.OpenModel.metricOfComponents U h sm sy det
  obtain ⟨D,hg,ht,_⟩ := exists_connection_with_chart_coefficients g
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas p
  let m := metricInChart4 g c
  have equal(y : Vec4)(hy : y∈O) : m y = h y :=
    ManifoldKilling.OpenModel.metricOfComponents_chart U h sm sy det p hy
  have dr(b i k : Fin 4) : ricciDerivative m x b i k = ricciDerivative h x b i k := by
    have eq : (fun y => ricci4 m y b k) =ᶠ[𝓝 x] (fun y => ricci4 h y b k) :=
      Filter.mem_of_superset (op.mem_nhds hx) (fun y hy => ricci4_congr_open op equal hy b k)
    unfold ricciDerivative
    rw [pderiv4_eq_of_eventuallyEq eq i]
    simp_rw [christoffel4_congr_open op equal hx,ricci4_congr_open op equal hx]
  have result := twice_contracted_in_chart g D hg ht c hc (mem_chart_source Vec4 p) j
  change 2 * (∑ b, ∑ i, ((m x)⁻¹) b i * ricciDerivative m x b i j) =
      ∑ b, ∑ i, ((m x)⁻¹) b i * ricciDerivative m x b j i at result
  simpa only [equal x hx,dr] using result


private theorem metric_skew_chart (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M→Type _))
    (hg:g.Compatible D) (ht:D.torsion=0) (c:OpenPartialHomeomorph M Vec4)
    (hc:c∈IsManifold.maximalAtlas I₄ ∞ M) {p:M} (hp:p∈c.source)
    (e b i j: Fin 4) :
    let h:=metricInChart4 g c
    (∑s,h (c p) e s * riemann4 h (c p) s b i j)=
      -∑s,h (c p) b s * riemann4 h (c p) s e i j := by
  let h:=metricInChart4 g c
  let E := fun a=>AtlasChart.field c (basisVec4 a) p
  let RG := leviCivita_contMDiffOn g D hg ht
  let R (a:Fin 4) := curvatureTensor D RG ht p (E i) (E j) (E a)
  have gram (a t:Fin 4) : h (c p) a t = g.form p (E a) (E t) := by
    exact congrArg (fun q:M=>g.form q (AtlasChart.field c (basisVec4 a) q)
      (AtlasChart.field c (basisVec4 t) q)) (c.left_inv hp)
  have expan (a :Fin 4) : R a=∑s, riemann4 h (c p) s a i j • E s :=
    (chartFrameExpansion c hc hp _).trans (sum_congr rfl fun s _=>
      congrArg (fun y:ℝ=>y • E s) (curvatureTensor4_chart g D hg ht c hc hp s a i j))
  have pair (a t:Fin 4) : (∑s,h (c p) a s * riemann4 h (c p) s t i j)=g.form p (R t) (E a) := by
    rw [g.symmetric p (R t) (E a),expan,map_sum]
    refine sum_congr rfl fun s _=>?_
    rw [map_smul,smul_eq_mul,gram,mul_comm]
  change (∑s,h (c p) e s * riemann4 h (c p) s b i j)=
    -∑s,h (c p) b s * riemann4 h (c p) s e i j
  rw [pair,pair]
  exact curvatureTensor_metric_skew g D hg RG ht p (E i) (E j) (E b) (E e)

/-- Lowering the output of the four-dimensional coordinate Riemann endomorphism
gives antisymmetry with its input, before imposing any vacuum or field equation. -/
theorem metric_skew_native {h:Sym2Field4} {O:Set Vec4} (op:IsOpen O)
    (sm:∀a b,ContDiffOn ℝ ∞ (fun y=>h y a b) O)
    (sy:∀y∈O,(h y).IsSymm) (det:∀y∈O,(h y).det≠0)
    {x:Vec4} (hx:x∈O) (e b i j:Fin 4) :
    (∑s,h x e s * riemann4 h x s b i j) = -∑s,h x b s * riemann4 h x s e i j := by
  let U : TopologicalSpace.Opens Vec4 := ⟨O,op⟩
  let p : U := ⟨x,hx⟩
  let g := ManifoldKilling.OpenModel.metricOfComponents U h sm sy det
  obtain ⟨D,hg,ht,_⟩:=exists_connection_with_chart_coefficients g
  let c:=chartAt Vec4 p
  have hc:c∈IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas p
  let m:=metricInChart4 g c
  have eq(y)(hy:y∈O):m y=h y:=ManifoldKilling.OpenModel.metricOfComponents_chart U h sm sy det p hy
  have result:=metric_skew_chart g D hg ht c hc (mem_chart_source Vec4 p) e b i j
  change (∑s,m x e s * riemann4 m x s b i j)= -∑s,m x b s * riemann4 m x s e i j at result
  simpa only [eq x hx,riemann4_congr_open op eq hx] using result



end
end TruthMines.BlackHoleUniqueness.HarmonicGauge
