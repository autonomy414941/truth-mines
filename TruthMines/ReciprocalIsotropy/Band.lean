module

public import TruthMines.ReciprocalIsotropy.Stability

/-!
# Height superlevel sets and logarithmic critical points

Positive superlevel sets on the sphere stay uniformly away from the
exceptional hyperplanes. The height distribution has support up to one.
At height one, the logarithmic gradient equals the input direction.
-/

@[expose] public section

open MeasureTheory Set Real Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy.Arrangement

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Arrangement ι E)

def band (a : ℝ) := {x : E | ‖x‖ = 1 ∧ A.Regular x ∧ a ≤ A.height x}

def Critical (x : E) := ‖x‖ = 1 ∧ A.Regular x ∧ A.field x = x

lemma critical_of_top {x : E} (hx : x ∈ A.band 1) : A.Critical x := by
  obtain ⟨hu, hr, hh⟩ := hx
  have he := (A.height_bound hr).trans_eq (by rw [hu, one_pow])
  have ht := le_antisymm he hh
  rw [height, inv_eq_one] at ht
  refine ⟨hu, hr, sub_eq_zero.mp ?_⟩
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, ht, A.euler hr, hu]
  norm_num

lemma continuousOn_height : ContinuousOn A.height {x | A.Regular x} :=
  (A.continuousOn_field.norm.pow 2).inv₀ (fun _ hx =>
    pow_ne_zero _ (norm_ne_zero_iff.mpr (A.field_ne hx)))

lemma continuousOn_interaction (Q : ι → ι → ℝ) :
    ContinuousOn (A.interaction Q) {x | A.Regular x} := by
  have hn : ∀ i, ∀ x ∈ {x | A.Regular x}, ⟪A.v i, x⟫ ≠ 0 := fun i _ hx => hx i
  have ht : ∀ x ∈ {x | A.Regular x}, ‖A.field x‖ ≠ 0 :=
    fun _ hx => norm_ne_zero_iff.mpr (A.field_ne hx)
  have hm := A.continuousOn_field
  unfold interaction eta
  fun_prop (disch := first | exact hn _ | exact ht)

variable [FiniteDimensional ℝ E]

lemma compact_band {a : ℝ} (ha : 0 < a) : IsCompact (A.band a) := by
  obtain ⟨K, -, hK⟩ := A.eta_bound
  let S := {x : E | ‖x‖ = 1 ∧ ∀ i, a ≤ K ^ 2 * ⟪A.v i,x⟫ ^ 2}
  have hs : IsClosed S := by
    change IsClosed ({x : E | ‖x‖ = 1} ∩ {x : E | ∀ i, a ≤ K ^ 2 * ⟪A.v i,x⟫ ^ 2})
    refine (isClosed_eq continuous_norm continuous_const).inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have hr : S ⊆ {x | A.Regular x} := by
    intro x h i hi
    have := h.2 i
    rw [hi, zero_pow (by decide : 2 ≠ 0), mul_zero] at this
    exact ha.not_ge this
  have he : A.band a = {x | x ∈ S ∧ a ≤ A.height x} := by
    ext x
    refine ⟨fun h => ⟨⟨h.1, fun i => h.2.2.trans ?_⟩, h.2.2⟩,
      fun h => ⟨h.1.1, hr h.1, h.2⟩⟩
    have hb := sq_le_sq' (abs_le.mp (hK x h.2.1 i)).1 (abs_le.mp (hK x h.2.1 i)).2
    have hi := h.2.1 i
    calc
      _ = A.eta i x ^ 2 * ⟪A.v i,x⟫ ^ 2 := by
        unfold eta height
        rw [div_pow, inv_pow, div_mul_eq_mul_div, inv_mul_cancel₀ (pow_ne_zero _ hi), one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  rw [he]
  refine (isCompact_sphere (0 : E) 1).of_isClosed_subset
    (hs.isClosed_le continuousOn_const (A.continuousOn_height.mono hr)) ?_
  exact fun x hx => by simpa using hx.1.1

variable [Nonempty ι] [MeasurableSpace E] [BorelSpace E]

local notation "σ" => surface E

/-- Every strict threshold below one leaves a positive surface measure. -/
lemma upper_height_mass {a : ℝ} (ha : a < 1) :
    0 < (surface E).real {x | a < A.height x} := by
  by_contra! h
  have hz : (surface E) {x | a < A.height x} = 0 :=
    measureReal_eq_zero_iff (measure_ne_top _ _) |>.mp (le_antisymm h measureReal_nonneg)
  obtain ⟨i⟩ := ‹Nonempty ι›
  let u := A.v i
  have he := congrArg (fun m : Measure ℝ => m (Ioi a)) (A.surface_height_law (A.unit i))
  rw [Measure.map_apply A.measurable_height measurableSet_Ioi,
    Measure.map_apply (by fun_prop) measurableSet_Ioi] at he
  have hσ : ∀ᵐ x ∂σ, ⟪u,x⟫ ^ 2 ≤ a * ‖x‖ ^ 2 := by
    have h₀ : ∀ᵐ x ∂σ, ¬ a < ⟪u,x⟫ ^ 2 := ae_iff.mpr (by simp only [not_not]; exact he.symm.trans hz)
    filter_upwards [h₀, ae_surface_norm] with x hx hn
    rw [hn, one_pow, mul_one]
    exact le_of_not_gt hx
  have hv : ∀ᵐ x ∂(volume : Measure E), ⟪u,x⟫ ^ 2 ≤ a * ‖x‖ ^ 2 := by
    refine volume_ae_of_conical (A.ne_zero i) (μ := σ) (.inr rfl)
      (measurableSet_le (by fun_prop) (by fun_prop)) ?_ hσ
    intro x r hr
    rw [real_inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
      mul_left_comm a, mul_le_mul_iff_right₀ (sq_pos_of_pos hr)]
  have heq : (fun x : E => max (⟪u,x⟫ ^ 2) (a * ‖x‖ ^ 2)) =
      (fun x => a * ‖x‖ ^ 2) :=
    Measure.eq_of_ae_eq (hv.mono fun _ hx => max_eq_right hx) (by fun_prop) (by fun_prop)
  have hd := congrFun heq u
  simp [u, A.unit, ha.not_ge] at hd

end TruthMines.ReciprocalIsotropy.Arrangement
