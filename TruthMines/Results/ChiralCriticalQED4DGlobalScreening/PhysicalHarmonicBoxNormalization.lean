/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualHarmonicPeriods
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Exact normalized physical and angular harmonic boxes

Dilation by the bare coupling transforms each physical mean box
to its actual smaller angular period. The ordinary finite product
of these periods can then be replaced by the full link-angle
periods, using precisely the determinant's large-gauge periods.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory Set
open scoped ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem normalizedInterval_dilate (T e : ℝ) (hT : 0<T) (he : 0<e) :
    (normalizedInterval T).map (fun x ↦ e*x) = normalizedInterval (e*T) := by
  ext s hs
  have hm : Measurable (fun x : ℝ ↦ e*x) := measurable_const.mul measurable_id
  rw [Measure.map_apply hm hs, normalizedInterval,Measure.smul_apply,
    Measure.restrict_apply (hm hs)]
  rw [normalizedInterval,Measure.smul_apply,Measure.restrict_apply hs]
  have heq : (fun x : ℝ ↦ e*x) ⁻¹' s ∩ Ico 0 T =
      (fun x : ℝ ↦ e*x) ⁻¹' (s ∩ Ico 0 (e*T)) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ico]
    constructor
    · rintro ⟨hx,hx0,hxT⟩
      exact ⟨hx,mul_nonneg he.le hx0,mul_lt_mul_of_pos_left hxT he⟩
    · rintro ⟨hx,hx0,hxT⟩
      refine ⟨hx,?_,?_⟩
      · by_contra! hn
        exact (not_le_of_gt (mul_neg_of_pos_of_neg he hn)) hx0
      · by_contra! hn
        exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hn he.le)) hxT
  simp only [smul_eq_mul]
  rw [heq,Real.volume_preimage_mul_left he.ne',abs_of_nonneg (inv_nonneg.mpr he.le),
    ← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le)]
  have hi : T⁻¹*e⁻¹=(e*T)⁻¹ := by
    field_simp [he.ne',hT.ne']
  rw [hi]

theorem normalizedBox_dilate {ι : Type*} [Fintype ι] (T : ι→ℝ)
    (hT : ∀ i, 0<T i) (e : ℝ) (he : 0<e) :
    (Measure.pi (fun i ↦ normalizedInterval (T i))).map (fun x i ↦ e*x i) =
      Measure.pi (fun i ↦ normalizedInterval (e*T i)) := by
  have (i : ι) : IsProbabilityMeasure (normalizedInterval (T i)) :=
    normalizedInterval_probability _ (hT i)
  have (i : ι) : SigmaFinite ((normalizedInterval (T i)).map (fun x : ℝ ↦ e*x)) := by
    rw [normalizedInterval_dilate (T i) e (hT i) he]
    have := normalizedInterval_probability _ (mul_pos he (hT i))
    infer_instance
  rw [Measure.pi_map_pi (f := fun (_ : ι) (x : ℝ) ↦ e*x)
    (fun i ↦ (show Measurable (fun x : ℝ ↦ e*x) from measurable_const.mul measurable_id).aemeasurable)]
  simp_rw [normalizedInterval_dilate _ e (hT _) he]

theorem normalizedBox_eq_of_periodMultiples {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (T : ι→ℝ) (hT : ∀ i, 0<T i) (m : ι→ℕ) (hm : ∀ i, 0<m i)
    (f : (ι→ℝ)→ℂ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖≤C)
    (hp : ∀ i x, f (x+(fun j ↦ if j=i then T i else 0))=f x) :
    (∫ x, f x ∂Measure.pi (fun i ↦ normalizedInterval ((m i:ℝ)*T i))) =
      ∫ x, f x ∂Measure.pi (fun i ↦ normalizedInterval (T i)) := by
  classical
  let n := Fintype.card ι-1
  let e : Fin (n+1)≃ι := (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  have hE (x : Fin (n+1)→ℝ) (i : Fin (n+1)) : E x (e i)=x i := by simp [E,MeasurableEquiv.piCongrLeft]
  have (i : ι) : IsProbabilityMeasure (normalizedInterval (T i)) := normalizedInterval_probability _ (hT i)
  have (i : ι) : IsProbabilityMeasure (normalizedInterval ((m i:ℝ)*T i)) :=
    normalizedInterval_probability _ (mul_pos (Nat.cast_pos.mpr (hm i)) (hT i))
  have hL := measurePreserving_piCongrLeft (μ := fun i ↦ normalizedInterval ((m i:ℝ)*T i)) (α := fun _ ↦ ℝ) e
  have hR := measurePreserving_piCongrLeft (μ := fun i ↦ normalizedInterval (T i)) (α := fun _ ↦ ℝ) e
  rw [← hL.integral_comp' f,← hR.integral_comp' f]
  have hcont : Continuous (fun x : Fin (n+1)→ℝ ↦ E x) := by
    apply continuous_pi
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp_rw [hE]
    exact continuous_apply j
  refine normalizedBox_all_multiple (T ∘ e) (fun i ↦ hT _) (m ∘ e) (fun i ↦ hm _)
    (f ∘ E) (hf.comp hcont) C (fun x ↦ hC _) ?_
  intro i b a
  change f (E (i.insertNth (a+T (e i)) b))=f (E (i.insertNth a b))
  have heq : E (i.insertNth (a+T (e i)) b) =
      E (i.insertNth a b)+(fun j ↦ if j=e i then T (e i) else 0) := by
    funext j
    obtain ⟨k,rfl⟩ := e.surjective j
    rw [Pi.add_apply,hE,hE]
    refine Fin.succAboveCases i ?_ (fun l ↦ ?_) k
    · simp
    · simp [Fin.succAbove_ne]
  rw [heq,hp]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
