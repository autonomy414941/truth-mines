module

public import TruthMines.Results.ReciprocalIsotropy.Strong
public import Mathlib.Analysis.Convex.Continuous

/-!
# One integrability test for spherical polarization

On the sphere the potential lies between a positive constant and
the maximum of finitely many copies of the model. The range bound for
concave functions gives automatic integrability from the model alone.
-/

@[expose] public section

open MeasureTheory Set Real Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Arrangement ι E)

private lemma potential_range {x : E} (hx : A.Regular x) (hu : ‖x‖ = 1) :
    (∑ i, A.w i ^ 2) ≤ A.potential x ∧ ∃ j, A.potential x ≤ (⟪A.v j,x⟫ ^ 2)⁻¹ := by
  obtain ⟨j, -, hj⟩ := univ.exists_max_image (fun i => (⟪A.v i,x⟫ ^ 2)⁻¹) univ_nonempty
  unfold potential
  refine ⟨sum_le_sum fun i _ => ?_, j, ?_⟩
  · have hb := abs_real_inner_le_norm (A.v i) x
    rw [A.unit, hu, one_mul] at hb
    have hh := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    rw [one_pow] at hh
    exact le_div_self (sq_nonneg _) (sq_pos_of_ne_zero (hx i)) hh
  calc
    _ ≤ ∑ i, A.w i * (⟪A.v j,x⟫ ^ 2)⁻¹ := by
      refine sum_le_sum fun i _ => ?_
      have hw : A.w i ≤ 1 := A.mass ▸
        single_le_sum (f := A.w) (fun k _ => (A.pos k).le) (mem_univ i)
      rw [div_eq_mul_inv]
      exact mul_le_mul (sq_le (A.pos i).le hw) (hj i (mem_univ i))
        (by positivity) (A.pos i).le
    _ = _ := by rw [← sum_mul, A.mass, one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "σ" => surface E

private lemma potential_test {u : E} (hu : ‖u‖ = 1) {φ : ℝ → ℝ} (hf : Measurable φ)
    (hc : ConcaveOn ℝ (Ioi 0) φ)
    (hi : Integrable (fun x => φ (⟪u,x⟫ ^ 2)⁻¹) σ) :
    Integrable (fun x => φ (A.potential x)) σ := by
  have hm : Measurable (fun t : ℝ => φ t⁻¹) := by fun_prop
  have ht (i : ι) : Integrable (fun x => |φ (⟪A.v i,x⟫ ^ 2)⁻¹|) σ := by
    apply Integrable.abs
    change Integrable ((fun t : ℝ => φ t⁻¹) ∘ fun x => ⟪A.v i,x⟫ ^ 2) σ
    rw [← integrable_map_measure hm.aestronglyMeasurable (by fun_prop),
      ← A.surface_height_law (A.unit i), A.surface_height_law hu,
      integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
    exact hi
  have ha : 0 < ∑ i, A.w i ^ 2 := sum_pos (fun i _ => sq_pos_of_pos (A.pos i)) univ_nonempty
  obtain ⟨K, hK⟩ := concave_range hc ha
  have hs : Integrable (fun x => ∑ i, |φ (⟪A.v i,x⟫ ^ 2)⁻¹|) σ :=
    integrable_finsetSum _ fun i _ => ht i
  refine ((integrable_const K).add hs).mono'
    (hf.comp A.measurable_potential).aestronglyMeasurable ?_
  filter_upwards [A.ae_surface_regular, ae_surface_norm] with x hx hn
  obtain ⟨hl, j, hj⟩ := A.potential_range hx hn
  rw [Real.norm_eq_abs]
  exact (hK _ _ hl hj).trans (add_le_add_right
    (single_le_sum (f := fun i => |φ (⟪A.v i,x⟫ ^ 2)⁻¹|) (fun _ _ => abs_nonneg _)
      (mem_univ j)) K)

/-- Every concave spherical average is bounded by the one-direction model.
For any strictly concave test, equality amounts to vanishing of every
planar force, the same condition as in the minimum problem. -/
theorem angular_polarization {u : E} (hu : ‖u‖ = 1) {φ : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ioi 0) φ)
    (hi : Integrable (fun x => φ (⟪u,x⟫ ^ 2)⁻¹) σ) :
    Integrable (fun x => φ (A.potential x)) σ ∧
    (∫ x, φ (A.potential x) ∂σ) ≤ (∫ x, φ (⟪u,x⟫ ^ 2)⁻¹ ∂σ) ∧
    (StrictConcaveOn ℝ (Ioi 0) φ →
      ((∫ x, φ (A.potential x) ∂σ) = (∫ x, φ (⟪u,x⟫ ^ 2)⁻¹ ∂σ) ↔
        ∀ B ∈ A.flats, ∀ i ∈ B, A.force A.gramOff B i = 0)) := by
  classical
  let ψ := (Ioi (0 : ℝ)).piecewise φ (fun _ => φ 0)
  have hm : Measurable ψ := (hc.continuousOn isOpen_Ioi).measurable_piecewise
    continuousOn_const measurableSet_Ioi
  have he {t : ℝ} (ht : 0 ≤ t) : φ t = ψ t := by
    rcases ht.eq_or_lt with rfl | h
    · simp [ψ]
    · simp [ψ, h]
  have he' : EqOn φ ψ (Ioi 0) := fun _ h => he (le_of_lt h)
  have hP (x : E) : φ (A.potential x) = ψ (A.potential x) :=
    he (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hU (x : E) : φ (⟪u,x⟫ ^ 2)⁻¹ = ψ (⟪u,x⟫ ^ 2)⁻¹ := he (by positivity)
  simp_rw [hU] at hi
  simp_rw [hU, hP]
  have h₁ := A.potential_test hu hm (hc.congr he') hi
  obtain ⟨hb, hiff⟩ := A.polarization (.inr rfl) hu hm (hc.congr he') h₁ hi
  refine ⟨h₁, hb, fun h => ?_⟩
  rw [hiff (h.congr he'), ← A.imbalance_zero_iff, imbalance, A.defect_zero_iff]

end TruthMines.ReciprocalIsotropy.Arrangement
