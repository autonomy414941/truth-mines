module
public import WCCResearch.NativeWitness

/-!
# Continuous finite steps exhausting an open time domain

The construction uses only openness of the joint domain and the interval
property of a time fiber. A single step function works for all initial
phases, including those with a finite maximal time.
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

open TruthMines.Core.Geometry.Lorentzian.MGHD
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TopologicalSpace

namespace Rays

variable {X : Type*} [TopologicalSpace X]

structure Exhaustion (U : Set (ℝ × X)) where
  time : ℕ → X → ℝ
  start : ∀ x, time 0 x = 0
  continuous : ∀ n, Continuous (time n)
  strict : ∀ x, StrictMono (fun n => time n x)
  valid : ∀ n x, (time n x,x) ∈ U
  cofinal : ∀ x t, (t,x) ∈ U → ∃ n, t < time n x

variable {U : Set (ℝ × X)}

theorem Exhaustion.nonneg (a : Exhaustion U) (n : ℕ) (x : X) : 0 ≤ a.time n x :=
  (a.start x) ▸ (a.strict x).monotone (Nat.zero_le n)

/-- A positive increment on the open domain. No positive uniform
increment is assumed when the time approaches a finite endpoint. -/
theorem increment [MetrizableSpace X] (ho : IsOpen U) :
    ∃ f : ℝ × X → ℝ, Continuous f ∧
      ∀ p ∈ U, 0 < f p ∧ (p.1 + f p, p.2) ∈ U := by
  let := metrizableSpaceMetric X
  by_cases h : Uᶜ.Nonempty
  · refine ⟨fun p => Metric.infDist p Uᶜ / 2,
      (Metric.continuous_infDist_pt _).div_const _, ?_⟩
    rintro ⟨t,x⟩ hp
    have hd : 0 < Metric.infDist (t,x) Uᶜ :=
      (ho.isClosed_compl.notMem_iff_infDist_pos h).mp (fun hn => hn hp)
    refine ⟨by positivity, ?_⟩
    change (t + Metric.infDist (t,x) Uᶜ / 2,x) ∈ U
    by_contra hn
    have hle : Metric.infDist (t,x) Uᶜ ≤
        dist (t,x) (t + Metric.infDist (t,x) Uᶜ / 2,x) :=
      Metric.infDist_le_dist_of_mem (mem_compl hn)
    simp only [Prod.dist_eq, Real.dist_eq, sub_add_cancel_left, dist_self,
      abs_neg, abs_of_pos (half_pos hd), max_eq_left (half_pos hd).le] at hle
    linarith
  · refine ⟨fun _ => 1, continuous_const, fun p _ => ⟨zero_lt_one,?_⟩⟩
    by_contra hn
    exact h ⟨_,hn⟩

def steps (f : ℝ × X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => steps f n x + f (steps f n x,x)

/-- Existence on every metrizable phase space, without compactness. -/
theorem has_exhaustion [MetrizableSpace X] (ho : IsOpen U)
    (hz : ∀ x, ((0 : ℝ),x) ∈ U)
    (hi : ∀ x, OrdConnected {t : ℝ | (t,x) ∈ U}) :
    Nonempty (Exhaustion U) := by
  obtain ⟨f, hf, hs⟩ := increment ho
  have hv (n : ℕ) (x : X) : (steps f n x,x) ∈ U := by
    induction n with
    | zero => exact hz x
    | succ n ih => exact (hs _ ih).2
  have ha (x : X) : StrictMono (fun n => steps f n x) :=
    strictMono_nat_of_lt_succ fun n =>
      lt_add_of_pos_right _ (hs _ (hv n x)).1
  refine ⟨steps f, fun _ => rfl, ?_, ha, hv, ?_⟩
  · intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.add (hf.comp (ih.prodMk continuous_id))
  · intro x t ht
    by_contra! hb
    have h0 : (0 : ℝ) ≤ t := hb 0
    have hm : Icc (0 : ℝ) t ⊆ {r : ℝ | (r,x) ∈ U} :=
      (hi x).out (hz x) ht
    obtain ⟨v, hvm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h0)
      (hf.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
    have hp := (hs _ (hm hvm)).1
    have hle (n : ℕ) : (n : ℝ) * f (v,x) ≤ steps f n x := by
      induction n with
      | zero => simp [steps]
      | succ n ih =>
        have hmem : steps f n x ∈ Icc (0 : ℝ) t :=
          ⟨(ha x).monotone (Nat.zero_le n), hb n⟩
        rw [Nat.cast_succ, add_mul, one_mul, steps]
        exact add_le_add ih (hmin hmem)
    obtain ⟨n, hn⟩ := exists_nat_gt (t / f (v,x))
    exact (not_lt_of_ge ((hle n).trans (hb n))) ((div_lt_iff₀ hp).mp hn)

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
