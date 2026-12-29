/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Norm

/-!
# Measures on the complete flags and free coordinates
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Finite volumes of individual Iwasawa orbits

The root exponent in the chart will follow from this mass,
independently of the Whittaker formula.
-/

section

open MeasureTheory Finset

variable {v}

open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil

variable (v)

public lemma orbit_volume {n : ℕ} (m : Fin n → ℤ) :
    leftUnipotentQuotientMeasure n v (iwasawaQuotientOrbit v m) =
      ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum m)) := by
  let a := iwasawaDiagonal v m
  have hP : Measurable (fun k : FinitePlaceGL n v => leftUnipotentProjection v (a * k)) :=
    (measurable_inverseCoset (Gn.N n ((Place.fin v).Completion))).comp (measurable_const_mul a)
  have he := congrArg (fun μ : Measure (LeftUnipotentQuotient n v) => μ Set.univ)
    (leftUnipotentQuotientMeasure_restrict_hyperspecialOrbit_map_mul v a)
  rw [Measure.restrict_apply_univ,Measure.smul_apply,Measure.map_apply hP MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,finitePlaceSphericalHaar_unitMass,
    smul_eq_mul,mul_one,finitePlaceUnipotentHaar_diagonalStabilizer_inv_eq_zpow] at he
  exact he

public lemma orbit_sigma {n : ℕ} : SigmaFinite (leftUnipotentQuotientMeasure n v) := by
  apply Measure.sigmaFinite_of_countable
    (Set.countable_range (iwasawaQuotientOrbit (n := n) v))
  · rintro _ ⟨m,rfl⟩
    rw [orbit_volume]
    exact ENNReal.ofReal_lt_top
  · rw [Set.sUnion_range]
    exact (iwasawaQuotientOrbit_partition v).2

end

/-!
## The measure on flag representatives

Project each factor onto the genuine Weil quotient before or after
an arbitrary right translation. Both procedures give the same measure.
-/

section

open MeasureTheory Finset
open Geometry
open scoped ENNReal

namespace Fourier

open TruthMines.Core.MeasureTheory.InverseCoset

variable {n : ℕ}

attribute [local instance] orbit_sigma

public scoped instance : BorelSpace (Multiplicative ℤ) := ⟨rfl⟩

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

end

/-!
## Positive measure factors in powers of the residue cardinality
-/

section

open MeasureTheory Finset
open Geometry
open scoped ENNReal

namespace Fourier

variable {n : ℕ}

@[expose] public def Q (e : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ e)

public lemma residue_gt : 1 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

public lemma residue_pos : 0 < (v.asIdeal.absNorm : ℝ) :=
  zero_lt_one.trans (residue_gt v)

public lemma Q_zero : Q v 0 = 1 := by rw [Q,zpow_zero,ENNReal.ofReal_one]

public lemma Q_pos (e : ℤ) : 0 < Q v e :=
  ENNReal.ofReal_pos.mpr (zpow_pos (residue_pos v) _)

public lemma Q_add (a b : ℤ) : Q v (a+b) = Q v a * Q v b := by
  rw [Q,Q,Q,zpow_add₀ (residue_pos v).ne',ENNReal.ofReal_mul (zpow_pos (residue_pos v) _).le]

end Fourier

end

/-!
## Jacobian on the four free unipotent coordinates

The additive variables have unit lattice volume. Multiplication
by πʳ contributes qʳ to the pushforward of each measure.
-/

section

open MeasureTheory Finset
open Geometry
open scoped ENNReal

namespace Fourier

variable (a : B → ℤ) (r : ℤ)

@[expose] public def change (z : Free v) : Free v :=
  (fun i => power v (a i) * z.1 i,power v r * z.2)

public lemma free_sigma : SigmaFinite (freeMeasure v) := by
  unfold freeMeasure tensorHaar
  infer_instance

public lemma free_add (z : Free v) :
    MeasurePreserving (fun w => w + z) (freeMeasure v) (freeMeasure v) := by
  unfold freeMeasure tensorHaar
  exact measurePreserving_add_right _ _

private lemma scale_one (e : ℤ) :
    MeasurePreserving (fun z => power v e * z) (unitAdditiveHaar v)
      (Q v e • unitAdditiveHaar v) := by
  refine ⟨measurable_const_mul _,?_⟩
  rw [power,unitAdditiveHaar_map_mul,moduleCharacter_uniformizer_zpow,zpow_neg,inv_inv]
  rfl

public lemma Q_sum (u : B → ℤ) : (∏ i, Q v (u i)) = Q v (∑ i, u i) := by
  rw [Fin.prod_univ_three,Fin.sum_univ_three,← Q_add,← Q_add]

private lemma scale_three :
    MeasurePreserving (fun z : Triple v => fun i => power v (a i) * z i) (tensorHaar v)
      (Q v (∑ i, a i) • tensorHaar v) := by
  let p (i : B) (z : LocalField v) := power v (a i) * z
  have hp (i) := scale_one v (a i)
  have hs (i) : SigmaFinite (Q v (a i) • unitAdditiveHaar v) := by
    rw [← ENNReal.coe_toNNReal (show Q v (a i) ≠ ⊤ from ENNReal.ofReal_ne_top)]
    exact inferInstanceAs (SigmaFinite ((Q v (a i)).toNNReal • unitAdditiveHaar v))
  have ht (i) : SigmaFinite ((unitAdditiveHaar v).map (p i)) := by
    unfold p
    rw [(hp i).map_eq]
    exact hs i
  refine ⟨Measurable.of_eval fun i => (hp i).measurable.comp
    (measurable_pi_apply (X := fun _ : B => LocalField v) i),?_⟩
  rw [tensorHaar,Measure.pi_map_pi (f := p) (fun i => (hp i).measurable.aemeasurable)]
  have he : (fun i => (unitAdditiveHaar v).map (p i)) =
      (fun i => Q v (a i) • unitAdditiveHaar v) := funext fun i => (hp i).map_eq
  rw [he]
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply,Measure.pi_pi,smul_eq_mul,prod_mul_distrib,Q_sum]

public lemma change_measure : MeasurePreserving (change v a r) (freeMeasure v)
    (Q v ((∑ i, a i) + r) • freeMeasure v) := by
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  have h := (scale_three v a).prod (scale_one v r)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← Q_add] at h
  exact h

end Fourier

end

end TruthMines.Results.TripleProductBasic
