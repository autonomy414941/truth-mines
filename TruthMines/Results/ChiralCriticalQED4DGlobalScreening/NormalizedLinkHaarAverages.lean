/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicBoxTranslation
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NormalizedBoxMass

/-!
# Haar averaging of actual periodic link angles

A normalized product of the Lebesgue fundamental intervals is
invariant under every translated continuous bounded periodic
integrand. This connects the strong-coupling compact link average
to the actual external-field inequality.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Set
open scoped ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

theorem normalizedBox_restrict_mass_pos_finite {ι : Type*} [Fintype ι]
    (T : ι→ℝ) (hT : ∀ i, 0<T i) :
    0<volume (Set.pi Set.univ (fun i ↦ Ico 0 (T i))) ∧
      volume (Set.pi Set.univ (fun i ↦ Ico 0 (T i)))<∞ := by
  rw [volume_pi_pi]
  simp only [Real.volume_Ico,sub_zero,← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hT i).le)]
  exact ⟨ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ hT i),ENNReal.ofReal_lt_top⟩

theorem normalizedBox_integral_real {ι : Type*} [Fintype ι] (T : ι→ℝ) (hT : ∀ i, 0<T i)
    (f : (ι→ℝ)→ℝ) :
    (∫ x, f x ∂Measure.pi (fun i ↦ normalizedInterval (T i))) =
      (volume (Set.pi Set.univ (fun i ↦ Ico 0 (T i)))).toReal⁻¹ *
        ∫ x in Set.pi Set.univ (fun i ↦ Ico 0 (T i)),f x := by
  have h := congrArg (fun μ : Measure (ι→ℝ) ↦ ∫ x,f x ∂μ) (normalizedBox_mass T hT)
  rw [integral_smul_measure] at h
  change (∫ x in Set.pi Set.univ (fun i ↦ Ico 0 (T i)),f x)=_ at h
  rw [h]
  have hmass := normalizedBox_restrict_mass_pos_finite T hT
  have hpos := ENNReal.toReal_pos hmass.1.ne' hmass.2.ne
  exact (inv_mul_cancel_left₀ hpos.ne' _).symm

theorem normalizedBox_integral_shift {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (T : ι→ℝ) (hT : ∀ i, 0<T i) (f : (ι→ℝ)→ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, |f x|≤C)
    (hp : ∀ i x, f (x+(fun j ↦ if j=i then T i else 0))=f x)
    (d : ι→ℝ) :
    (∫ x, f (x+d) ∂Measure.pi (fun i ↦ normalizedInterval (T i))) =
      ∫ x, f x ∂Measure.pi (fun i ↦ normalizedInterval (T i)) := by
  classical
  let n := Fintype.card ι-1
  let e : Fin (n+1)≃ι := (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  have he (x : Fin (n+1)→ℝ) (i : Fin (n+1)) : E x (e i)=x i := by
    simp [E,MeasurableEquiv.piCongrLeft]
  have (i : ι) : IsProbabilityMeasure (normalizedInterval (T i)) := normalizedInterval_probability _ (hT i)
  have hP := measurePreserving_piCongrLeft (μ := fun i ↦ normalizedInterval (T i)) (α := fun _ ↦ ℝ) e
  rw [← hP.integral_comp' (fun x ↦ f (x+d)),← hP.integral_comp' f]
  let g (x : Fin (n+1)→ℝ) := f (E x)
  have hE : Continuous (fun x : Fin (n+1)→ℝ ↦ E x) := by
    apply continuous_pi
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp_rw [he]
    exact continuous_apply j
  have hadd (x : Fin (n+1)→ℝ) : E (x+d∘e)=E x+d := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Pi.add_apply,he,he]
    rfl
  have hg (i : Fin (n+1)) (x : Fin (n+1)→ℝ) :
      g (x+harmonicCoordShift i (T (e i)))=g x := by
    unfold g
    have hx : E (x+harmonicCoordShift i (T (e i))) =
        E x + (fun j ↦ if j=e i then T (e i) else 0) := by
      funext j
      obtain ⟨k,rfl⟩ := e.surjective j
      rw [Pi.add_apply,he,he]
      simp [harmonicCoordShift]
    rw [hx,hp]
  change (∫ x, f (E x+d) ∂Measure.pi (fun i ↦ normalizedInterval (T (e i)))) =
    ∫ x, g x ∂Measure.pi (fun i ↦ normalizedInterval (T (e i)))
  simp_rw [← hadd]
  change (∫ x,g (x+d∘e) ∂Measure.pi (fun i ↦ normalizedInterval (T (e i))))=_
  change (∫ x,g (x+d∘e) ∂Measure.pi (fun i ↦ normalizedInterval ((T∘e) i))) =
    ∫ x,g x ∂Measure.pi (fun i ↦ normalizedInterval ((T∘e) i))
  rw [normalizedBox_integral_real (T∘e) (fun i ↦ hT _) (fun x ↦ g (x+d∘e)),
    normalizedBox_integral_real (T∘e) (fun i ↦ hT _) g]
  congr 1
  exact harmonicBox_integral_shift (T∘e) (fun i ↦ hT _) g (hf.comp hE) C
    (fun x ↦ by simpa [g,Real.norm_eq_abs] using hC (E x)) hg (d∘e)

theorem normalizedFullAngle_uniformAverage {ι : Type*} [Fintype ι] (f : (ι→ℝ)→ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ : ι ↦ normalizedInterval (2*Real.pi))) =
      ((2*Real.pi)^Fintype.card ι)⁻¹*
        ∫ x in Set.pi Set.univ (fun _ : ι ↦ Ico (0:ℝ) (2*Real.pi)),f x := by
  rw [normalizedBox_integral_real _ (fun _ ↦ mul_pos two_pos Real.pi_pos)]
  congr 1
  rw [volume_pi_pi]
  simp [Real.volume_Ico,ENNReal.toReal_ofReal Real.pi_pos.le]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
