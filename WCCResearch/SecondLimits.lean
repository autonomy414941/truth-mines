module
public import WCCResearch.ConnectionLimits

/-!
# Convergence of the genuine covariant derivative of the second form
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

variable (E) in
/-- A smooth metric, its Levi-Civita connection and a smooth covariant two-tensor.
No equation, symmetry of the second form or positivity is imposed in this structure. -/
structure Slice where
  g : Met
  C : Conn
  hc : g.Compatible C
  ht : C.torsion = 0
  K : ∀ p : E, TS p →L[ℝ] TS p →L[ℝ] ℝ
  smooth : ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ,Bi E)) ∞
    (fun p => TotalSpace.mk' (Bi E) (E := Pairing) p (K p))

def Slice.field (s : Slice E) : E → Bi E := fun p => s.K p

def Slice.dk (s : Slice E) (p u v w : E) : ℝ :=
  SpacelikeMarking.covariantSecondFormAt s.C s.K p u v w

theorem Slice.in_chart (s : Slice E) :
    SpacelikeMarking.bilinearInChart IdChart s.K = s.field := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change s.K p (AtlasChart.field IdChart u p) (AtlasChart.field IdChart v p) = _
  rw [idChart_field,idChart_field]
  rfl

def Slice.action (s : Slice E) (p u : E) : E →L[ℝ] E :=
  (AtlasChart.connectionSymbol (Module.finBasis ℝ E) IdChart s.C p).flip u

theorem Slice.action_eq (s : Slice E) (p u v : E) :
    s.action p u v = gamma u v (oneJet (modelField s.g) p) := by
  change AtlasChart.connectionSymbol (Module.finBasis ℝ E) IdChart s.C p v u = _
  rw [AtlasChart.connectionSymbol_apply _ _ idChart_mem _ (Set.mem_univ _),idChart_field]
  have he (a : E) : mvfderiv I (IdChart) p a = a := by
    change mfderiv I I (@id E) p a = a
    rw [mfderiv_id]
    rfl
  rw [he,gamma_actual s.g s.C s.hc s.ht]

theorem Slice.dk_eq (s : Slice E) (p u v w : E) :
    s.dk p u v w = dFn s.field p u v w -
      s.field p (s.action p u v) w - s.field p v (s.action p u w) := by
  have h := SpacelikeMarking.covariantSecondFormAt_chart_field IdChart idChart_mem
    s.K s.C s.smooth p (Set.mem_univ _) u v w
  simp only [idChart_field,s.in_chart] at h
  exact h

/-- The last two slots are bilinear with the first one fixed. -/
def Slice.dkLast (s : Slice E) (p u : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w => s.dk p u v w
      map_add' := by
        intro a b
        simp only [Slice.dk_eq,map_add]
        abel
      map_smul' := by
        intro r a
        simp only [Slice.dk_eq,map_smul,smul_eq_mul,RingHom.id_apply,mul_sub] }
  map_add' := by
    intro a b
    ext w
    change s.dk p u (a+b) w = s.dk p u a w + s.dk p u b w
    simp only [Slice.dk_eq,map_add,add_apply]
    abel
  map_smul' := by
    intro r a
    ext w
    change s.dk p u (r • a) w = r • s.dk p u a w
    simp only [Slice.dk_eq,map_smul,smul_apply,smul_eq_mul,mul_sub]

structure SliceLimit (f : ℕ → Slice E) (s : Slice E) (p : E) : Prop where
  metric : MetricLimit (fun n => (f n).g) s.g p
  val : Tendsto (fun n => (f n).field p) atTop (𝓝 (s.field p))
  grad : Tendsto (fun n => dFn (f n).field p) atTop (𝓝 (dFn s.field p))

theorem SliceLimit.dk {f : ℕ → Slice E} {s : Slice E} {p : E} (h : SliceLimit f s p)
    (u v w : E) :
    Tendsto (fun n => (f n).dk p u v w) atTop (𝓝 (s.dk p u v w)) := by
  simp_rw [Slice.dk_eq,Slice.action_eq]
  exact ((eval_tendsto_const (eval_tendsto_const (eval_tendsto_const h.grad u) v) w).sub
    (eval_tendsto_const (eval_tendsto h.val (h.metric.gamma_value u v)) w)).sub
      (eval_tendsto (eval_tendsto_const h.val v) (h.metric.gamma_value u w))

end Weighted
end TruthMines.Results.WeakCosmicCensorship
