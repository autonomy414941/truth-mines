module
public import WCCResearch.FixedContractions

/-!
# Closure of both intrinsic vacuum constraints at positive limits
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

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {f : ℕ → Slice E} {s : Slice E} {p : E}

theorem SliceLimit.value (h : SliceLimit f s p) (u v : E) :
    Tendsto (fun n => (f n).field p u v) atTop (𝓝 (s.field p u v)) :=
  eval_tendsto_const (eval_tendsto_const h.val u) v

theorem SliceLimit.ham (h : SliceLimit f s p) (e : Module.Basis ι ℝ E) :
    Tendsto (fun n => (f n).ham e p) atTop (𝓝 (s.ham e p)) := by
  unfold Slice.ham
  refine Tendsto.sub (Tendsto.add ?_ (Tendsto.pow ?_ 2)) ?_
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (h.invGram e i j).mul (h.ricci e i j)
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (h.invGram e i j).mul (h.value (e i) (e j))
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun l _ => ?_
    exact (((h.invGram e i a).mul (h.invGram e j l)).mul (h.value (e i) (e j))).mul
      (h.value (e a) (e l))

theorem SliceLimit.mom (h : SliceLimit f s p) (e : Module.Basis ι ℝ E) (v : E) :
    Tendsto (fun n => (f n).mom e p v) atTop (𝓝 (s.mom e p v)) := by
  unfold Slice.mom
  apply Tendsto.sub
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (h.invGram e i j).mul (h.dk (e i) (e j) v)
  · refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (h.invGram e i j).mul (h.dk v (e i) (e j))

theorem equations_limit (h : ∀ p, SliceLimit f s p) (he : ∀ n, (f n).equations)
    (hp : ∀ n, ∀ p : E, ∀ v : TS p, v ≠ 0 → 0 < (f n).g.form p v v) :
    s.equations := by
  intro p e ho
  have hz (n : ℕ) := (f n).zero_of_equations (he n) (hp n) e p
  constructor
  · rw [← s.ham_orth e p e ho]
    exact tendsto_nhds_unique_of_eventuallyEq ((h p).ham e) tendsto_const_nhds
      (Eventually.of_forall (fun n => (hz n).1))
  · intro v
    rw [← s.mom_orth e p v e ho]
    exact tendsto_nhds_unique_of_eventuallyEq ((h p).mom e v) tendsto_const_nhds
      (Eventually.of_forall (fun n => (hz n).2 v))

end Weighted
end TruthMines.Results.WeakCosmicCensorship
