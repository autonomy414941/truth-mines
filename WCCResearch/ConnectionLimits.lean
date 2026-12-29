module
public import WCCResearch.Christoffel

/-!
# Continuity of the connection coefficients and their rates in fixed coordinates
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]

local notation "I" => 𝓘(ℝ,E)
local notation "TS" => TangentSpace I
local notation "IdChart" => OpenPartialHomeomorph.refl E
local notation "Conn" => CovariantDerivative I E (TangentSpace I : E → Type _)
local notation "Met" => PseudoRiemannianMetric I E
local notation "Pairing" => (fun x : E => TS x →L[ℝ] TS x →L[ℝ] ℝ)

/-- Keep the normed instances on the spaces of iterated linear maps. -/
abbrev dFn {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) : X → LinearNormed X Y :=
  fderiv ℝ f

/-- Value, first derivative and second derivative at one point. -/
structure MetricLimit (g : ℕ → Met) (b : Met) (p : E) : Prop where
  value : Tendsto (fun n => modelField (g n) p) atTop (𝓝 (modelField b p))
  first : Tendsto (fun n => dFn (modelField (g n)) p)
    atTop (𝓝 (dFn (modelField b) p))
  second : Tendsto (fun n => dFn (dFn (modelField (g n))) p)
    atTop (𝓝 (dFn (dFn (modelField b)) p))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem MetricLimit.jet {g : ℕ → Met} {b : Met} {p : E} (h : MetricLimit g b p) :
    Tendsto (fun n => oneJet (modelField (g n)) p) atTop (𝓝 (oneJet (modelField b) p)) :=
  h.value.prodMk_nhds h.first

private theorem pair_rate {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : X → Z} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p w : X) :
    dFn (fun q => (f q,g q)) p w = (dFn f p w,dFn g p w) :=
  DFunLike.congr_fun (((hf.differentiable (by simp) p).hasFDerivAt).prodMk
    (hg.differentiable (by simp) p).hasFDerivAt).fderiv w

private theorem chain_rate {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {g : Y → ℝ} (p w : X)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiffAt ℝ ∞ g (f p)) :
    dFn (g ∘ f) p w = dFn g (f p) (dFn f p w) :=
  DFunLike.congr_fun (fderiv_comp p (hg.differentiableAt (by simp))
    (hf.differentiable (by simp) p)) w

theorem oneJet_smooth (g : Met) : ContDiff ℝ ∞ (oneJet (modelField g)) :=
  (model_smooth g).prodMk ((model_smooth g).fderiv_right (m := ∞) (by simp))

theorem oneJet_rate (g : Met) (p w : E) :
    dFn (oneJet (modelField g)) p w =
      (dFn (modelField g) p w, dFn (dFn (modelField g)) p w) :=
  pair_rate (Y := Bi E) (Z := Grad E) (model_smooth g)
    ((model_smooth g).fderiv_right (m := ∞) (by simp)) p w

theorem MetricLimit.jet_rate {g : ℕ → Met} {b : Met} {p : E} (h : MetricLimit g b p) (w : E) :
    Tendsto (fun n => dFn (oneJet (modelField (g n))) p w)
      atTop (𝓝 (dFn (oneJet (modelField b)) p w)) := by
  simp_rw [oneJet_rate]
  exact (eval_tendsto_const h.first w).prodMk_nhds (eval_tendsto_const h.second w)

theorem MetricLimit.gamma_value {g : ℕ → Met} {b : Met} {p : E} (h : MetricLimit g b p)
    (u v : E) :
    Tendsto (fun n => gamma u v (oneJet (modelField (g n)) p))
      atTop (𝓝 (gamma u v (oneJet (modelField b) p))) :=
  ((gamma_smooth u v (z := oneJet (modelField b) p)
    (b.form_isInvertible p)).continuousAt.tendsto).comp h.jet

variable {ι : Type}

def component (e : Module.Basis ι ℝ E) (k i j : ι) : OneJet E → ℝ :=
  (e.coord k).toContinuousLinearMap ∘ gamma (e i) (e j)

theorem component_smooth (e : Module.Basis ι ℝ E) (k i j : ι)
    (g : Met) (p : E) :
    ContDiffAt ℝ ∞ (component e k i j) (oneJet (modelField g) p) :=
  (e.coord k).toContinuousLinearMap.contDiff.contDiffAt.comp _
    (gamma_smooth (e i) (e j) (g.form_isInvertible p))

theorem coefficient_formula (e : Module.Basis ι ℝ E) (g : Met) (C : Conn)
    (hc : g.Compatible C) (ht : C.torsion = 0) (p : E) (k i j : ι) :
    AtlasChart.connectionCoefficient e IdChart C p k i j =
    component e k i j (oneJet (modelField g) p) := by
  unfold AtlasChart.connectionCoefficient AtlasConnection.coordinateVelocity
  have he (a : E) : mvfderiv I (IdChart) p a = a := by
    change mfderiv I I (@id E) p a = a
    rw [mfderiv_id]
    rfl
  rw [he]
  change e.repr (C (AtlasChart.field IdChart (e j)) p (AtlasChart.field IdChart (e i) p)) k = _
  rw [idChart_field,gamma_actual g C hc ht]
  rfl

theorem coefficient_rate_formula (e : Module.Basis ι ℝ E) (g : Met) (C : Conn)
    (hc : g.Compatible C) (ht : C.torsion = 0) (p : E) (a k i j : ι) :
    AtlasChart.connectionCoefficientRate e IdChart C p a k i j =
    dFn (component e k i j) (oneJet (modelField g) p)
      (dFn (oneJet (modelField g)) p (e a)) := by
  have eq : (fun y => AtlasChart.connectionCoefficient e IdChart C ((IdChart).symm y) k i j) =
      component e k i j ∘ oneJet (modelField g) :=
    funext fun y => coefficient_formula e g C hc ht y k i j
  unfold AtlasChart.connectionCoefficientRate
  rw [eq]
  exact chain_rate (Y := OneJet E) p (e a) (oneJet_smooth g) (component_smooth e k i j g p)

theorem MetricLimit.component_rate {g : ℕ → Met} {b : Met} {p : E}
    (h : MetricLimit g b p) (e : Module.Basis ι ℝ E) (a k i j : ι) :
    Tendsto (fun n => dFn (component e k i j) (oneJet (modelField (g n)) p)
      (dFn (oneJet (modelField (g n))) p (e a))) atTop
      (𝓝 (dFn (component e k i j) (oneJet (modelField b) p)
        (dFn (oneJet (modelField b)) p (e a)))) :=
  eval_tendsto (((component_smooth e k i j b p).continuousAt_fderiv
    (by simp)).tendsto.comp h.jet) (h.jet_rate (e a))

end Weighted
end TruthMines.Results.WeakCosmicCensorship
