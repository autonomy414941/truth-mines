module

public import TruthMines.Results.SphericalCoupling.Semicircle

/-!
# A bound for Haar superpositions of one-variable ridge functions
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.PhaseOverlap.Frame
open scoped TruthMines.PhaseOverlap.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

local notation "S" => sphere (0 : E) 1
local notation "O" => E ≃ₗᵢ[ℝ] E

namespace Chart

variable (J : Chart E d)

open TruthMines.SphericalSlicing

variable (e : Space d)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ ν : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {H : Orth d → ℝ → ℝ} {M : ℝ}

omit [FiniteDimensional ℝ E] in
lemma probe_int (hm : Measurable (Function.uncurry H)) (h : ∀ k, Decay (H k) M) :
    Integrable (fun z : (S) × Orth d => probe J e (H z.2) z.2 z.1) (μ.prod (orthHaar d)) := by
  have hx : Measurable (fun z : (S) × Orth d => (z.1:E)) :=
    measurable_subtype_coe.comp measurable_fst
  have hc : Measurable (fun z : (S) × Orth d => scalar e z.2 (ratio J z.1)) := by
    have he : Continuous (fun z : Space d × Orth d => scalar e z.2 z.1) := by
      unfold scalar
      fun_prop
    have h1 : Measurable (fun z : (S) × Orth d => (ratio J z.1,z.2)) :=
      ((ratio_measurable J).comp hx).prodMk measurable_snd
    have hs := he.measurable.comp h1
    exact hs
  have hd : MeasurableSet {z : (S) × Orth d | 0 < height J z.1} :=
    measurableSet_lt measurable_const ((height_cont J).measurable.comp hx)
  have h2 : Measurable (fun z : (S) × Orth d => (z.2,scalar e z.2 (ratio J z.1))) :=
    measurable_snd.prodMk hc
  have he : Measurable (fun z : (S) × Orth d => H z.2 (scalar e z.2 (ratio J z.1))) :=
    by have Hs := hm.comp h2; exact Hs
  apply int_bounded (K := M)
  · exact Measurable.ite hd he measurable_const
  intro z
  rw [probe]
  split
  · exact (h _).bound _
  · rw [abs_zero]
    exact (h z.2).nn

theorem superposition {f : Test d} (hf : vanishes f 5) (hM : 0 < M)
    (hm : Measurable (Function.uncurry H)) (h : ∀ k, Decay (H k) M)
    (he : ∀ y, f y = ∫ k, H k (scalar e k y) ∂orthHaar d) :
    |difference J μ ν f| ≤ 17 * M * score J e μ ν := by
  have a := probe_int J e μ hm h
  have b := probe_int J e ν hm h
  have hv (x : S) :
      read J f x = ∫ k, probe J e (H k) k x ∂orthHaar d := by
    rw [read_eq J hf]
    by_cases hc : 0 < height J x
    · simp only [probe,hc,ite_true,he]
    · simp [probe,hc]
  rw [difference_apply, gap_congr μ ν hv,
    gap_integral (F := fun x k => probe J e (H k) k x) a b, score, ← integral_const_mul]
  have hi : Integrable (fun k => gap μ ν (probe J e (H k) k)) (orthHaar d) :=
    a.integral_prod_right.sub b.integral_prod_right
  refine (abs_integral_le_integral_abs ..).trans ?_
  exact integral_mono hi.abs ((score_int J e μ ν).const_mul _) fun k =>
    probe_bound J e μ ν hM (h k) k

end Chart

end TruthMines.SphericalCoupling
