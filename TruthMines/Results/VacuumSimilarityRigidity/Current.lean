module

public import TruthMines.Results.VacuumSimilarityRigidity.RaisedChart
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDivergence
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Expansion
import Mathlib.Tactic.Ring

/-! # The physical vacuum curvature current and its divergence -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-! ## The physical Bel–Robinson tensor has smooth evaluations -/

section

open TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
variable (g : LorentzianMetric I₄ M)
  (D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _))
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht

def belField (X Y Z L : Fld) (p : M) : ℝ :=
  belRobinson g (W p) (X p) (Y p) (Z p) (L p)

private theorem curvature_smooth {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (X Y Z L : Fld) (dx : ContMDiffOn I₄ (I₄).tangent ∞ (T% X) U) (dy : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) U)
    (dz : ContMDiffOn I₄ (I₄).tangent ∞ (T% Z) U) (dl : ContMDiffOn I₄ (I₄).tangent ∞ (T% L) U) :
    ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞
      (fun q => (W q).eval (X q) (Y q) (Z q) (L q)) p := by
  have hR := riemannOnFields_contMDiffOn D hs ht hU X Y Z dx dy dz
  exact smooth_pair g.toPseudoRiemannianMetric (riemannOnFields D hs ht X Y Z) L
    ((hR p hp).contMDiffAt (hU.mem_nhds hp)) ((dl p hp).contMDiffAt (hU.mem_nhds hp))

omit [IsManifold I₄ ∞ M] in
private theorem smooth_sum {p : M} {f : Fin 4 → M → ℝ}
    (df : ∀ i, ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (f i) p) :
    ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (∑ i, f i) p := by
  have he : (∑ i, f i) = fun q => ∑ i, f i q := by ext; simp
  rw [he]
  exact ContMDiffAt.sum (f := f) (fun i _ => df i)

theorem belField_smooth {e : OpenPartialHomeomorph M V}
    (he : e ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : M} (hp : p ∈ e.source)
    (X Y Z L : Fld) (dx : ContMDiffOn I₄ (I₄).tangent ∞ (T% X) e.source) (dy : ContMDiffOn I₄ (I₄).tangent ∞ (T% Y) e.source)
    (dz : ContMDiffOn I₄ (I₄).tangent ∞ (T% Z) e.source) (dl : ContMDiffOn I₄ (I₄).tangent ∞ (T% L) e.source) :
    ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (belField g D hs ht X Y Z L) p := by
  let F := chartFrame e
  let R := raisedFields g.toPseudoRiemannianMetric F
  let w (A B C K : Fld) (q : M) := (W q).eval (A q) (B q) (C q) (K q)
  let m := g.toPseudoRiemannianMetric.pairField
  let A := m X Y * Function.const M (1/2 : ℝ)
  let C := m Z L * Function.const M (1/2 : ℝ)
  let B := m X Y * m Z L * Function.const M (1/8 : ℝ)
  let P (f _ : M → ℝ) := ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ f p
  let T (H _ : Fld) := ContMDiffOn I₄ (I₄).tangent ∞ (T% H) e.source
  have f (i : Fin 4) : T (F i) (F i) :=
    fun _ h => (chartFrame_smooth he i h).contMDiffWithinAt
  have r (i : Fin 4) : T (R i) (R i) :=
    fun _ h => (raised_smooth g.toPseudoRiemannianMetric he i h).contMDiffWithinAt
  have nh := e.open_source.mem_nhds hp
  have ab := smooth_pair g.toPseudoRiemannianMetric X Y
    ((dx p hp).contMDiffAt nh) ((dy p hp).contMDiffAt nh)
  have cd := smooth_pair g.toPseudoRiemannianMetric Z L
    ((dz p hp).contMDiffAt nh) ((dl p hp).contMDiffAt nh)
  have cc (k : ℝ) : ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (Function.const M k : M → ℝ) p :=
    contMDiffAt_const
  have reg : P (BelRobinson.FrameAlgebra.polynomial w F R X Y Z L A C B)
      (BelRobinson.FrameAlgebra.polynomial w F R X Y Z L A C B) :=
    BelRobinson.FrameAlgebra.relation (a' := X) (b' := Y) (c' := Z) (d' := L)
      (gab' := A) (gcd' := C) (both' := B) P T (fun a b => a.add b) (fun a b => a.sub b)
      (fun a b => a.mul b) (fun a => smooth_sum a) w w
      (fun da db dc dd => curvature_smooth g D hs ht e.open_source hp _ _ _ _ da db dc dd)
      F R F R f r dx dy dz dl (ab.mul (cc _)) (cd.mul (cc _)) ((ab.mul cd).mul (cc _))
  apply ContMDiffAt.congr_of_eventuallyEq reg
  filter_upwards [nh] with q hq
  obtain ⟨b,hb,-⟩ := AtlasChart.tangentBasis_of_chart axes e he hq
  have dr : (fun i => (g.toPseudoRiemannianMetric.musical q).symm (b.coord i)) =
      fun i => R i q := funext fun i =>
    (raisedFields_in_basis g.toPseudoRiemannianMetric F b hb i).symm
  have dp : (⇑b : Fin 4 → TangentSpace I₄ q) = fun i => F i q := funext hb
  unfold belField
  rw [BelRobinson.eq_inFrame g (W q) b, dr, dp]
  simp only [BelRobinson.inFrame, BelRobinson.FrameAlgebra.polynomial, w,
    A, C, B, m, Function.const_apply, PseudoRiemannianMetric.pairField,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, div_eq_mul_inv, one_mul]

end

/-! ## The curvature current and its frame-independent regularity -/

section

open TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
variable (g : LorentzianMetric I₄ M)
  (D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _))
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht
variable (T : PseudoRiemannianMetric.TangentField I₄ M)

/-- Current with the first slot raised. With signature (-+++) and a
future observer this choice gives a past-directed current. -/
def current : Fld := fun p =>
  (g.toPseudoRiemannianMetric.musical p).symm
    ((BelRobinson.asFour g (W p)).toLinearMap ![T p, T p, T p, T p] 0)

def energy (p : M) : ℝ := belField g D hs ht T T T T p

theorem current_pair (p : M) (v : TangentSpace I₄ p) :
    g.form p (current g D hs ht T p) v = belRobinson g (W p) v (T p) (T p) (T p) := by
  let A := (BelRobinson.asFour g (W p)).toLinearMap ![T p, T p, T p, T p] 0
  have h := LinearMap.congr_fun
    ((g.toPseudoRiemannianMetric.musical p).apply_symm_apply A) v
  change g.form p (current g D hs ht T p) v = A v at h
  rw [h]
  simp only [A, CovariantFour.eval_slot0, BelRobinson.asFour_eval]

private theorem raise_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis (Fin 4) ℝ E) (α : Module.Dual ℝ E) (f : Module.Dual ℝ E ≃ₗ[ℝ] E) :
    f α = ∑ i, α (b i) • f (b.coord i) := by
  have h : α = ∑ i, α (b i) • b.coord i := by
    apply b.ext
    intro j
    simp
  conv => lhs; rw [h]
  rw [map_sum]
  simp only [map_smul]

theorem current_repr {p : M} (F : Fin 4 → Fld)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (hb : ∀ i, b i = F i p) :
    current g D hs ht T p = ∑ i, belField g D hs ht (F i) T T T p •
      raisedFields g.toPseudoRiemannianMetric F i p := by
  unfold current
  rw [raise_sum b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raisedFields_in_basis _ F b hb, CovariantFour.eval_slot0,
    BelRobinson.asFour_eval, hb]
  rfl

theorem current_smooth (hT : ContMDiff I₄ (I₄).tangent ∞ (T% T)) :
    ContMDiff I₄ (I₄).tangent ∞ (T% (current g D hs ht T)) := by
  intro p
  let e := chartAt V p
  have he : e ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source V p
  let F := chartFrame e
  let R := raisedFields g.toPseudoRiemannianMetric F
  let a (i : Fin 4) := belField g D hs ht (F i) T T T
  have ha (i : Fin 4) : ContMDiffAt I₄ 𝓘(ℝ,ℝ) ∞ (a i) p :=
    belField_smooth g D hs ht he hp (F i) T T T
      (fun _ h => (chartFrame_smooth he i h).contMDiffWithinAt)
      hT.contMDiffOn hT.contMDiffOn hT.contMDiffOn
  have reg : ContMDiffAt I₄ (I₄).tangent ∞
      (fun q => TotalSpace.mk' V q (∑ i, a i q • R i q)) p :=
    ContMDiffAt.sum_section (s := Finset.univ) (t := fun i => a i • R i)
      (fun i _ => (ha i).smul_section (raised_smooth g.toPseudoRiemannianMetric he i hp))
  apply reg.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  obtain ⟨b,hb,-⟩ := AtlasChart.tangentBasis_of_chart axes e he hq
  exact congrArg (fun v : TangentSpace I₄ q => TotalSpace.mk' V q v)
    (current_repr g D hs ht T F b hb)

theorem energy_smooth (hT : ContMDiff I₄ (I₄).tangent ∞ (T% T)) :
    ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ (energy g D hs ht T) := by
  intro p
  exact belField_smooth g D hs ht (IsManifold.chart_mem_maximalAtlas p)
    (mem_chart_source V p) T T T T hT.contMDiffOn hT.contMDiffOn hT.contMDiffOn hT.contMDiffOn

end

/-! ## From vacuum conservation to the actual divergence of the current -/

section

open FiberBundle
open TruthMines.BlackHoleUniqueness.ManifoldVacuumSuperenergy
variable (g : LorentzianMetric I₄ M)
  (D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _))
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  (ht : D.torsion = 0)
local notation "W" => loweredRiemann g.toPseudoRiemannianMetric D hs ht
variable (hc : g.toPseudoRiemannianMetric.Compatible D) (hr : ∀ p, ricciTensor D hs ht p = 0)
variable (T : PseudoRiemannianMetric.TangentField I₄ M)
  (hT : ContMDiff I₄ (I₄).tangent ∞ (T% T))
local notation "J" => current g D hs ht T

theorem signed_trace (Y : Fld) (p : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (hb : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0) :
    NullOptics.expansion D Y p =
      ∑ i, BelRobinson.weight i * g.form p (D Y p (b i)) (b i) := by
  unfold NullOptics.expansion
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  let x := D Y p (b i)
  have h := (g.toPseudoRiemannianMetric.musical p).apply_symm_apply (b.coord i)
  rw [BelRobinson.metric_raise_coord g b hb] at h
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.coord i x = BelRobinson.weight i * g.form p x (b i)
  rw [← h]
  change g.form p (BelRobinson.weight i • b i) x = _
  rw [map_smul, smul_apply, smul_eq_mul, g.symmetric p (b i) x]

include hc hT in
private theorem current_rate (p : M) (A : Fld)
    (dA : MDifferentiableAt I₄ (I₄).tangent (T% A) p) (x : TangentSpace I₄ p) :
    g.form p (D J p x) (A p) =
      BelRobinson.physicalCovariantRate g D hs ht A T T T p x +
        rows (BelRobinson.asFour g (W p)) (T p) (A p) (D T p x) := by
  have dj := (current_smooth g D hs ht T hT p).mdifferentiableAt (by simp)
  have prod := hc p J A dj dA x
  have he : g.toPseudoRiemannianMetric.pairField J A = belField g D hs ht A T T T :=
    funext fun q => current_pair g D hs ht T q (A q)
  rw [he, g.symmetric p (D A p x) (J p), current_pair] at prod
  change mvfderiv I₄ (belField g D hs ht A T T T) p x = _ at prod
  unfold belField at prod
  simp only [BelRobinson.physicalCovariantRate, rows_apply, BelRobinson.asFour_eval, prod]
  ring

include hc hr hT in
theorem divergence_formula (p : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (hb : ∀ i j, g.form p (b i) (b j) = if i = j then BelRobinson.weight i else 0) :
    NullOptics.expansion D J p =
      ∑ i, BelRobinson.weight i *
        rows (BelRobinson.asFour g (W p)) (T p) (b i) (D T p (b i)) := by
  let F (i : Fin 4) : Fld := extend V (b i)
  have hv (i : Fin 4) : F i p = b i := extend_apply_self V _
  have df (i : Fin 4) : MDifferentiableAt I₄ (I₄).tangent (T% (F i)) p :=
    mdifferentiableAt_extend I₄ V _
  have dt := (hT p).mdifferentiableAt (by simp)
  have div := vacuum_belRobinson_conservation g D hc ht hs hr univ isOpen_univ p (mem_univ _)
    T T T hT.contMDiffOn hT.contMDiffOn hT.contMDiffOn
  rw [BelRobinson.physicalDivergence_in_basis g D hs ht b F hv df BelRobinson.weight
    (BelRobinson.metric_raise_coord g b hb) T T T dt dt dt
    (physicalScalar_differentiable g D hc ht)] at div
  rw [signed_trace g D J p b hb]
  conv => rhs; rw [← zero_add (∑ _, _), ← div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := current_rate g D hs ht hc T hT p (F i) (df i) (b i)
  rw [hv] at h
  rw [h, mul_add]

include hc hr hT in
theorem divergence_bound {p : M} {v : TangentSpace I₄ p}
    (unit : g.form p (T p) (T p) = -1) (future : g.FutureCausalAt (T p) (v - T p))
    {h c : ℝ} (slow : SlowVariation g D T h c v) :
    -(12*c * g.form p v (J p)) ≤ h * NullOptics.expansion D J p := by
  obtain ⟨f⟩ := boost_exists unit future
  rw [divergence_formula g D hs ht hc hr T hT p f.b f.signed,
    g.symmetric p v (J p), current_pair]
  exact total_bound D T f slow (W p) (loweredRiemann_isWeylAt g D hs ht hc p (hr p))

end

end TruthMines.Results.VacuumSimilarityRigidity
