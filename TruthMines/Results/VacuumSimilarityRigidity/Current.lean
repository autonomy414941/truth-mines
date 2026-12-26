module

public import TruthMines.Results.VacuumSimilarityRigidity.SmoothSuperenergy

/-! # The curvature current and its frame-independent regularity -/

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

end TruthMines.Results.VacuumSimilarityRigidity
