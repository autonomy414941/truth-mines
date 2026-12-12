import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TruthMines.UnitDistanceDensity2D.Defs

/-!
# Compact Distance-Gap Thickening and Periodic 2-Torus Embedding

Given a compact unit-distance-avoiding set `K ⊆ centeredSquare L` (`L > 0`) in `ℝ²`:

1. Compactness of `K × K` and continuity of `(x, y) ↦ |dist x y - 1|` yield a positive thickened
   distance gap `η ∈ (0, 1 / 2)` such that `dist x y ∉ (1 - η, 1 + η)` for all `x, y ∈ K`.
2. Scaling `K` by `(L + 2)⁻¹` embeds it strictly inside `(-1 / 2, 1 / 2)²`, and projecting to
   `UnitAddTorus (Fin 2) = (ℝ / ℤ)²` produces a closed measurable subset `scaledTorusSet L K` of
   Haar probability measure `(volume K).toReal / (L + 2)²` that avoids every displacement
   `torusProj ((L + 2)⁻¹ • h)` with `‖h‖ ∈ (1 - η, 1 + η)`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity2D

noncomputable section

open MeasureTheory Set Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Quotient projection `ℝ² → (ℝ / ℤ)²` from `Space2` to `UnitAddTorus (Fin 2)`. -/
def torusProj (x : Space2) : UnitAddTorus (Fin 2) :=
  fun i => ((x i : ℝ) : UnitAddCircle)

@[simp]
theorem torusProj_apply (x : Space2) (i : Fin 2) :
    torusProj x i = ((x i : ℝ) : UnitAddCircle) := rfl

@[simp]
theorem torusProj_zero : torusProj 0 = 0 := by
  ext i
  simp [torusProj]

theorem torusProj_add (x y : Space2) : torusProj (x + y) = torusProj x + torusProj y := by
  ext i
  simp [torusProj, QuotientAddGroup.mk_add]

theorem torusProj_sub (x y : Space2) : torusProj (x - y) = torusProj x - torusProj y := by
  ext i
  simp [torusProj, QuotientAddGroup.mk_sub]

theorem continuous_torusProj : Continuous torusProj := by
  unfold torusProj
  refine continuous_pi fun i => ?_
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)

/-- Compactness of `K ⊆ ℝ²` upgrades `IsUnitDistanceAvoiding K` to avoidance of a thickened open
interval `(1 - η, 1 + η)` around distance `1`, with `0 < η < 1 / 2`. -/
theorem exists_thickened_unit_distance_gap {K : Set Space2}
    (hK_comp : IsCompact K) (hK_avoid : IsUnitDistanceAvoiding K) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ ⦃x : Space2⦄, x ∈ K → ∀ ⦃y : Space2⦄, y ∈ K →
        dist x y ∉ Set.Ioo (1 - η) (1 + η) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    intro x hx
    exact False.elim hx
  · have hKK_comp : IsCompact (K ×ˢ K) := hK_comp.prod hK_comp
    have hKK_ne : (K ×ˢ K).Nonempty := hKne.prod hKne
    let g : Space2 × Space2 → ℝ := fun p => |dist p.1 p.2 - 1|
    have hg_cont : Continuous g := by
      have hd : Continuous (fun p : Space2 × Space2 => dist p.1 p.2 - 1) :=
        (continuous_fst.dist continuous_snd).sub continuous_const
      exact continuous_abs.comp hd
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hKK_comp.exists_isMinOn hKK_ne hg_cont.continuousOn
    have hp₀_pos : 0 < g p₀ := by
      have hne1 : dist p₀.1 p₀.2 ≠ 1 := hK_avoid hp₀_mem.1 hp₀_mem.2
      exact abs_pos.mpr (sub_ne_zero.mpr hne1)
    let η : ℝ := min (1 / 4) (g p₀ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hp₀_pos)
    have hη_lt : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨η, hη_pos, hη_lt, ?_⟩
    intro x hx y hy hmem
    have hle : g p₀ ≤ g (x, y) := isMinOn_iff.mp hp₀_min (x, y) ⟨hx, hy⟩
    have hη_le : η ≤ g p₀ / 2 := min_le_right _ _
    have habs : |dist x y - 1| < η :=
      abs_sub_lt_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    dsimp only [g] at hle
    linarith

/-- Image of `(L + 2)⁻¹ • K` inside the 2D unit torus `(ℝ / ℤ)²`. -/
def scaledTorusSet (L : ℝ) (K : Set Space2) : Set (UnitAddTorus (Fin 2)) :=
  (fun x : Space2 => torusProj ((L + 2)⁻¹ • x)) '' K

theorem isCompact_scaledTorusSet (L : ℝ) {K : Set Space2} (hK : IsCompact K) :
    IsCompact (scaledTorusSet L K) := by
  have hc : Continuous (fun x : Space2 => torusProj ((L + 2)⁻¹ • x)) :=
    continuous_torusProj.comp (continuous_const_smul ((L + 2)⁻¹))
  exact hK.image hc

theorem measurableSet_scaledTorusSet (L : ℝ) {K : Set Space2} (hK : IsCompact K) :
    MeasurableSet (scaledTorusSet L K) :=
  (isCompact_scaledTorusSet L hK).isClosed.measurableSet

/-- Characterization of `scaledTorusSet L K` on the fundamental square `(-1 / 2, 1 / 2]²`. -/
theorem mem_scaledTorusSet_iff_on_Ioc {L : ℝ} (hL : 0 < L) {K : Set Space2}
    (hK_sq : K ⊆ centeredSquare L) {y : Fin 2 → ℝ}
    (hy : ∀ i : Fin 2, y i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    ((fun i : Fin 2 => (y i : UnitAddCircle)) ∈ scaledTorusSet L K) ↔
      WithLp.toLp 2 ((L + 2) • y) ∈ K := by
  have hP_pos : 0 < L + 2 := by linarith
  constructor
  · rintro ⟨x, hxK, hxeq⟩
    have hx_sq := hK_sq hxK
    have hcoord : WithLp.toLp 2 ((L + 2) • y) = x := by
      ext i
      have hi : ((L + 2)⁻¹ * x i : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
        have hxi : |x i| ≤ L / 2 := hx_sq i
        rw [abs_le] at hxi
        refine ⟨?_, ?_⟩
        · have hdiv := (lt_div_iff₀ hP_pos).mpr (by linarith : (-(1 / 2 : ℝ)) * (L + 2) < x i)
          simpa [div_eq_inv_mul] using hdiv
        · have hdiv := (div_le_iff₀ hP_pos).mpr
            (by linarith : x i ≤ (-(1 / 2 : ℝ) + 1) * (L + 2))
          simpa [div_eq_inv_mul] using hdiv
      have heq_circle : (((L + 2)⁻¹ * x i : ℝ) : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) := by
        have := congr_fun hxeq i
        simpa [torusProj] using this
      have heq_real : (L + 2)⁻¹ * x i = y i :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ioc hi (hy i)).mp heq_circle
      change (L + 2) * y i = x i
      rw [← heq_real]
      field_simp [hP_pos.ne']
    rwa [hcoord]
  · intro hyK
    refine ⟨WithLp.toLp 2 ((L + 2) • y), hyK, ?_⟩
    ext i
    change (((L + 2)⁻¹ * ((L + 2) * y i) : ℝ) : UnitAddCircle) = (y i : UnitAddCircle)
    congr 1
    field_simp [hP_pos.ne']

/-- The Haar probability measure of `scaledTorusSet L K` on `UnitAddTorus (Fin 2)` equals
`(volume K).toReal / (L + 2)²`. -/
theorem integral_indicator_scaledTorusSet {L : ℝ} (hL : 0 < L) {K : Set Space2}
    (hK_comp : IsCompact K) (hK_sq : K ⊆ centeredSquare L) :
    (∫ u : UnitAddTorus (Fin 2), (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) u) =
      (volume K).toReal / (L + 2) ^ 2 := by
  have hP_pos : 0 < L + 2 := by linarith
  let a : Fin 2 → ℝ := fun _ => -(1 / 2 : ℝ)
  rw [UnitAddTorus.integral_preimage _ a]
  let S_fund : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | ∀ i : Fin 2, y i ∈ Set.Ioc (a i) (a i + 1)}
  let g : (Fin 2 → ℝ) → ℝ := fun y =>
    K.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 ((L + 2) • y))
  have hcongr :
      EqOn (fun y : Fin 2 → ℝ =>
        (scaledTorusSet L K).indicator (fun _ => (1 : ℝ)) (fun i => (y i : UnitAddCircle)))
        g S_fund := by
    intro y hy
    have hiff := mem_scaledTorusSet_iff_on_Ioc hL hK_sq hy
    dsimp only [g]
    by_cases hmem : WithLp.toLp 2 ((L + 2) • y) ∈ K
    · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
  have hS_meas : MeasurableSet S_fund :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  rw [MeasureTheory.setIntegral_congr_fun hS_meas hcongr]
  have hout : ∀ y : Fin 2 → ℝ, y ∉ S_fund → g y = 0 := by
    intro y hy
    dsimp only [g]
    refine Set.indicator_of_notMem (fun hmem => hy fun i => ?_) _
    have hsq : |(L + 2) * y i| ≤ L / 2 := hK_sq hmem i
    rw [abs_le] at hsq
    refine ⟨?_, ?_⟩
    · exact lt_of_mul_lt_mul_left (by linarith : (L + 2) * (-(1 / 2 : ℝ)) < (L + 2) * y i) hP_pos.le
    · exact le_of_mul_le_mul_left (by linarith : (L + 2) * y i ≤ (L + 2) * (-(1 / 2 : ℝ) + 1)) hP_pos
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have hsmul :=
    Measure.integral_comp_smul (volume : Measure (Fin 2 → ℝ))
      (fun z : Fin 2 → ℝ => K.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 z)) (L + 2)
  change (∫ y : Fin 2 → ℝ, K.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 ((L + 2) • y))) = _
  rw [hsmul]
  have hrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hrank, smul_eq_mul]
  let K_pi : Set (Fin 2 → ℝ) := (WithLp.toLp 2) ⁻¹' K
  have hK_pi_meas : MeasurableSet K_pi :=
    hK_comp.isClosed.measurableSet.preimage (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable
  have hfn_eq : (fun z : Fin 2 → ℝ => K.indicator (fun _ => (1 : ℝ)) (WithLp.toLp 2 z)) =
      K_pi.indicator (fun _ => (1 : ℝ)) := rfl
  rw [hfn_eq, MeasureTheory.integral_indicator hK_pi_meas,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hvol_eq : volume K_pi = volume K :=
    (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      hK_comp.isClosed.measurableSet.nullMeasurableSet
  rw [hvol_eq]
  have hP2 : 0 < (L + 2) ^ 2 := pow_pos hP_pos 2
  rw [abs_of_pos (inv_pos.mpr hP2)]
  ring

theorem abs_coord_le_norm (h : Space2) (i : Fin 2) : |h i| ≤ ‖h‖ := by
  have hsq : ‖h‖ ^ 2 = h 0 ^ 2 + h 1 ^ 2 := norm_sq_eq_two h
  have hn : 0 ≤ ‖h‖ := norm_nonneg h
  fin_cases i
  · change |h 0| ≤ ‖h‖
    nlinarith [sq_abs (h 0), sq_nonneg (h 1), abs_nonneg (h 0)]
  · change |h 1| ≤ ‖h‖
    nlinarith [sq_nonneg (h 0), sq_abs (h 1), abs_nonneg (h 1)]

/-- **Periodic 2-Torus Distance-Avoidance Lemma**:
If `K ⊆ centeredSquare L` (`L > 0`) avoids distances in `(1 - η, 1 + η)` with `η < 1 / 2`, then for
every vector `h ∈ ℝ²` with `‖h‖ ∈ (1 - η, 1 + η)` and every `u ∈ scaledTorusSet L K`, the shifted
point `u + torusProj ((L + 2)⁻¹ • h)` does not belong to `scaledTorusSet L K`. -/
theorem scaledTorusSet_disjoint_shift {L η : ℝ} (hL : 0 < L) (hη : η < 1 / 2)
    {K : Set Space2} (hK_sq : K ⊆ centeredSquare L)
    (hK_gap : ∀ ⦃x : Space2⦄, x ∈ K → ∀ ⦃y : Space2⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {h : Space2} (hh : ‖h‖ ∈ Set.Ioo (1 - η) (1 + η))
    {u : UnitAddTorus (Fin 2)} (hu : u ∈ scaledTorusSet L K) :
    u + torusProj ((L + 2)⁻¹ • h) ∉ scaledTorusSet L K := by
  have hP_pos : 0 < L + 2 := by linarith
  rcases hu with ⟨x, hxK, rfl⟩
  rintro ⟨y, hyK, hyeq⟩
  have hxy : y = x + h := by
    ext i
    have hhi_le : |h i| ≤ ‖h‖ := abs_coord_le_norm h i
    have hnorm_lt : ‖h‖ < 3 / 2 := lt_trans hh.2 (by linarith)
    have hxi : |x i| ≤ L / 2 := hK_sq hxK i
    have hyi : |y i| ≤ L / 2 := hK_sq hyK i
    have hdiff_lt : |x i + h i - y i| < L + 2 := by
      rw [abs_le] at hxi hyi hhi_le
      rw [abs_lt]
      constructor <;> linarith
    have hzero_circle : (((x i + h i - y i) / (L + 2) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have h1 : torusProj ((L + 2)⁻¹ • y) i =
          torusProj ((L + 2)⁻¹ • x) i + torusProj ((L + 2)⁻¹ • h) i :=
        congr_fun hyeq i
      have h2 :
          torusProj ((L + 2)⁻¹ • x) i + torusProj ((L + 2)⁻¹ • h) i -
            torusProj ((L + 2)⁻¹ • y) i = 0 := by
        rw [h1]
        abel
      have h3 :
          (((x i + h i - y i) / (L + 2) : ℝ) : UnitAddCircle) =
            torusProj ((L + 2)⁻¹ • x) i + torusProj ((L + 2)⁻¹ • h) i -
              torusProj ((L + 2)⁻¹ • y) i := by
        simp only [torusProj_apply, PiLp.smul_apply, smul_eq_mul,
          ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
        congr 1
        field_simp [hP_pos.ne']
      exact h3.trans h2
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero_circle
    have hm' : (m : ℝ) = (x i + h i - y i) / (L + 2) := by
      simpa [zsmul_eq_mul] using hm
    have hm_abs : |(m : ℝ)| < 1 := by
      rw [hm', abs_div, abs_of_pos hP_pos]
      exact (div_lt_one hP_pos).mpr hdiff_lt
    have hm_zero : m = 0 := by
      have hlt : (-1 : ℤ) < m ∧ m < 1 := by
        rw [abs_lt] at hm_abs
        exact ⟨by exact_mod_cast hm_abs.1, by exact_mod_cast hm_abs.2⟩
      omega
    have hdiv_zero : (x i + h i - y i) / (L + 2) = 0 := by
      rw [← hm', hm_zero]
      simp
    have hnum_zero : x i + h i - y i = 0 :=
      (div_eq_zero_iff.mp hdiv_zero).resolve_right hP_pos.ne'
    change y i = x i + h i
    linarith
  have hdist : dist y x = ‖h‖ := by
    rw [dist_eq_norm, hxy, add_sub_cancel_left]
  exact hK_gap hyK hxK (hdist.symm ▸ hh)

/-- Convenient specialization of `scaledTorusSet_disjoint_shift` at exact unit norm `‖h‖ = 1`. -/
theorem scaledTorusSet_disjoint_unit_shift {L η : ℝ} (hL : 0 < L) (hη_pos : 0 < η)
    (hη_lt : η < 1 / 2) {K : Set Space2} (hK_sq : K ⊆ centeredSquare L)
    (hK_gap : ∀ ⦃x : Space2⦄, x ∈ K → ∀ ⦃y : Space2⦄, y ∈ K →
      dist x y ∉ Set.Ioo (1 - η) (1 + η))
    {h : Space2} (hh : ‖h‖ = 1)
    {u : UnitAddTorus (Fin 2)} (hu : u ∈ scaledTorusSet L K) :
    u + torusProj ((L + 2)⁻¹ • h) ∉ scaledTorusSet L K := by
  refine scaledTorusSet_disjoint_shift hL hη_lt hK_sq hK_gap ?_ hu
  rw [hh]
  exact ⟨by linarith, by linarith⟩

end

end TruthMines.UnitDistanceDensity2D
