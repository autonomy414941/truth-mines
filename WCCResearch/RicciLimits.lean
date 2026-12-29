module
public import WCCResearch.SecondLimits

/-!
# Convergence of native Ricci and inverse metric in a fixed basis

Using a single basis for the sequence and the limit avoids any topological
choice of orthonormal frames.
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

theorem Slice.reg (s : Slice E) :
    ∀ U : Set E, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ s.C.toFun U :=
  s.g.compatible_torsionFree_smooth s.C s.hc s.ht

def Slice.ricci (s : Slice E) (p : E) : Bi E :=
  CurvatureOperator.ricciTensor s.C s.reg s.ht p

variable {ι : Type}

def Slice.coeff (s : Slice E) (e : Module.Basis ι ℝ E) (p : E) (k i j : ι) : ℝ :=
  AtlasChart.connectionCoefficient e IdChart s.C p k i j

def Slice.rate (s : Slice E) (e : Module.Basis ι ℝ E) (p : E) (a k i j : ι) : ℝ :=
  AtlasChart.connectionCoefficientRate e IdChart s.C p a k i j

variable {f : ℕ → Slice E} {s : Slice E} {p : E}

theorem SliceLimit.coeff (h : SliceLimit f s p) (e : Module.Basis ι ℝ E) (k i j : ι) :
    Tendsto (fun n => (f n).coeff e p k i j) atTop (𝓝 (s.coeff e p k i j)) := by
  have eq (t : Slice E) :
      t.coeff e p k i j = component e k i j (oneJet (modelField t.g) p) :=
    coefficient_formula e _ _ t.hc t.ht _ _ _ _
  simp_rw [eq]
  exact (component_smooth e k i j s.g p).continuousAt.tendsto.comp h.metric.jet

theorem SliceLimit.rate (h : SliceLimit f s p) (e : Module.Basis ι ℝ E) (a k i j : ι) :
    Tendsto (fun n => (f n).rate e p a k i j) atTop (𝓝 (s.rate e p a k i j)) := by
  have eq (t : Slice E) :
      t.rate e p a k i j = dFn (component e k i j) (oneJet (modelField t.g) p)
        (dFn (oneJet (modelField t.g)) p (e a)) :=
    coefficient_rate_formula e _ _ t.hc t.ht _ _ _ _ _
  simp_rw [eq]
  exact h.metric.component_rate e a k i j

variable [Fintype ι]

theorem Slice.ricci_eq (s : Slice E) (e : Module.Basis ι ℝ E) (p : E) (i j : ι) :
    s.ricci p (e i) (e j) =
      ∑ a : ι, (s.rate e p a a j i - s.rate e p j a a i +
        ∑ k : ι, (s.coeff e p k j i * s.coeff e p a a k -
          s.coeff e p k a i * s.coeff e p a j k)) := by
  have r := AtlasChart.ricciTensor_basis e IdChart idChart_mem s.C s.reg s.ht
    (show p ∈ (IdChart).source from Set.mem_univ _) j i
  rw [idChart_field,idChart_field] at r
  exact r

theorem SliceLimit.ricci (h : SliceLimit f s p) (e : Module.Basis ι ℝ E) (i j : ι) :
    Tendsto (fun n => (f n).ricci p (e i) (e j))
      atTop (𝓝 (s.ricci p (e i) (e j))) := by
  simp_rw [Slice.ricci_eq]
  refine tendsto_finsetSum _ fun a _ => ?_
  refine ((h.rate e a a j i).sub (h.rate e j a a i)).add ?_
  refine tendsto_finsetSum _ fun k _ => ?_
  exact ((h.coeff e k j i).mul (h.coeff e a a k)).sub
    ((h.coeff e k a i).mul (h.coeff e a j k))

variable [DecidableEq ι]

def Slice.invGram (s : Slice E) (e : Module.Basis ι ℝ E) (p : E) : Matrix ι ι ℝ :=
  (ChartMetricGram.gram s.g p e)⁻¹

theorem Slice.invGram_eq (s : Slice E) (e : Module.Basis ι ℝ E) (p : E) (i j : ι) :
    s.invGram e p i j =
      (e.coord i).toContinuousLinearMap
        ((modelField s.g p).inverse (e.coord j).toContinuousLinearMap) := by
  let w := (modelField s.g p).inverse (e.coord j).toContinuousLinearMap
  have pair (v : E) : s.g.form p w v = e.repr v j :=
    DFunLike.congr_fun ((s.g.form_isInvertible p).self_apply_inverse
      (e.coord j).toContinuousLinearMap) v
  have r := congrFun (ChartMetricGram.raise_components s.g p e w) i
  change (∑ a, s.invGram e p i a * s.g.form p w (e a)) = e.repr w i at r
  simp_rw [pair] at r
  change _ = e.repr w i
  simpa [Module.Basis.repr_self,Finsupp.single_apply,mul_ite] using r

theorem SliceLimit.invGram (h : SliceLimit f s p) (e : Module.Basis ι ℝ E) (i j : ι) :
    Tendsto (fun n => (f n).invGram e p i j)
      atTop (𝓝 (s.invGram e p i j)) := by
  simp_rw [Slice.invGram_eq]
  have hi : (modelField s.g p).IsInvertible := s.g.form_isInvertible p
  have hh := (hi.contDiffAt_map_inverse (n := ∞)).continuousAt.tendsto.comp h.metric.value
  exact ((e.coord i).toContinuousLinearMap.continuous.tendsto _).comp
    (eval_tendsto_const hh (e.coord j).toContinuousLinearMap)

end Weighted
end TruthMines.Results.WeakCosmicCensorship
