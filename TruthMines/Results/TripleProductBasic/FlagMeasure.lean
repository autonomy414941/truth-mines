/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Cyclic
public import TruthMines.Results.TripleProductBasic.OrbitVolume

/-!
# The measure on flag representatives

Project each factor onto the genuine Weil quotient before or after
an arbitrary right translation. Both procedures give the same measure.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

open TruthMines.Core.MeasureTheory.InverseCoset

variable {n : ℕ}

attribute [local instance] orbit_sigma

public lemma countableT : Countable (Multiplicative ℤ) :=
  inferInstanceAs (Countable ℤ)

attribute [local instance] countableT

/-- The measure on representatives gives exactly the Core quotient
measure on functions of the flag. -/
public lemma radial_projection :
    MeasurePreserving (leftUnipotentProjection (n := n) v)
      (radialMeasure v n) (leftUnipotentQuotientMeasure n v) := by
  have hm : Measurable (leftUnipotentProjection (n := n) v) := measurable_inverseCoset _
  refine ⟨hm,?_⟩
  ext s hs
  let f : LeftUnipotentQuotient n v → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_one.indicator hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    lintegral_map hf hm,lintegral_leftUnipotentQuotient_iwasawa_arithmetic v hf,
    radialMeasure,lintegral_sum_measure]
  apply tsum_congr
  intro m
  rw [lintegral_smul_measure,smul_eq_mul]
  exact congrArg (_ * ·) (lintegral_map (hf.comp hm) (measurable_const_mul (iwasawaDiagonal v m)))

public lemma radial_sigmaFinite : SigmaFinite (radialMeasure v n) :=
  (radial_projection v).sigmaFinite

public lemma radial_translate (g : FinitePlaceGL n v) :
    MeasurePreserving (fun a => leftUnipotentProjection v (a*g))
      (radialMeasure v n) (leftUnipotentQuotientMeasure n v) := by
  let : BorelSpace (LeftUnipotentQuotient n v) := leftUnipotentQuotient_borelSpace v
  have ht : MeasurePreserving (fun x => g⁻¹ • x)
      (leftUnipotentQuotientMeasure n v) (leftUnipotentQuotientMeasure n v) :=
    ⟨(continuous_const_smul _).measurable,leftUnipotentQuotient_rightTranslation v g⟩
  simp_rw [leftUnipotentProjection,inverseCoset_mul]
  exact ht.comp (radial_projection v)

public lemma project_three {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {p : B → α → β} (h : ∀ i, MeasurePreserving (p i) μ ν) :
    MeasurePreserving (fun a i => p i (a i))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => ν) := by
  have hs : ∀ i, SigmaFinite (μ.map (p i)) := fun i => by rw [(h i).map_eq]; infer_instance
  refine ⟨Measurable.of_eval fun i => (h i).measurable.comp (measurable_pi_apply (X := fun _ : B => α) i),?_⟩
  rw [Measure.pi_map_pi (f := p) (fun i => (h i).measurable.aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (h i).map_eq)

public abbrev BaseFlags := Flags v × (B → LeftUnipotentQuotient 2 v) × Multiplicative ℤ

@[expose] public def projection (g : Gamma v) : BaseFlags v :=
  (fun i => leftUnipotentProjection v (g.1 i),
    fun i => leftUnipotentProjection v (g.2.1 i),g.2.2)

@[expose] public def projected : Measure (BaseFlags v) :=
  (Measure.pi fun _ => leftUnipotentQuotientMeasure 3 v).prod
    ((Measure.pi fun _ => leftUnipotentQuotientMeasure 2 v).prod Measure.count)

public lemma flag_sigmaFinite : SigmaFinite (flagMeasure v) := by
  let : SigmaFinite (radialMeasure v 2) := radial_sigmaFinite v
  let : SigmaFinite (radialMeasure v 3) := radial_sigmaFinite v
  unfold flagMeasure
  infer_instance

public lemma project_shift (a : Gamma v) :
    MeasurePreserving (fun g => projection v (g*a)) (flagMeasure v) (projected v) := by
  let : SigmaFinite (radialMeasure v 2) := radial_sigmaFinite v
  let : SigmaFinite (radialMeasure v 3) := radial_sigmaFinite v
  exact (project_three (fun i => radial_translate v (a.1 i))).prod
    ((project_three (fun i => radial_translate v (a.2.1 i))).prod
      (measurePreserving_mul_right Measure.count a.2.2))

end Fourier

end TruthMines.Results.TripleProductBasic
