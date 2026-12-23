module

public import TruthMines.Core.Probability.StatMech.Loewner.ConformalMap

/-!
# Loewner hulls and their half-plane capacity

Let `U` be a continuous driving function, with the Loewner maps `g_t` and the hulls `K_t`.

1. `g_t z = z + 2 t / z + O(1 / |z| ^ 2)` at infinity (`loewnerMap_sub_sub_isBigO`), with an explicit
   constant in `norm_loewnerMap_sub_sub_le`.
2. `g_t` is the mapping-out function of `K_t` (`isMappingOut_loewnerMap`). It is unique by
   `IsMappingOut.eqOn`.
3. `K_t` is bounded and relatively closed, and its complement in the upper half-plane is simply
   connected (`isHalfPlaneHull_loewnerHull`).
4. `K_t` has half-plane capacity `2 t` (`hasHalfPlaneCapacity_loewnerHull`).

References: G. F. Lawler, *Conformally Invariant Processes in the Plane*, AMS, 2005, Theorem 4.6,
for the measures `2 δ_{U_t}`; N. Berestycki, J. R. Norris, *Lectures on Schramm–Loewner Evolution*,
2016, Proposition 8.2.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology Bornology Asymptotics
open UpperHalfPlane (upperHalfPlaneSet)

variable {U : ℝ → ℝ} {t r M : ℝ} {z : ℂ}

/-- A point of the hull `K_t` is within distance `2 r` of the range of the driving function if
`2 t ≤ r ^ 2`. -/
theorem exists_norm_sub_lt_of_mem_loewnerHull (hU : Continuous U) (ht : 0 ≤ t) (hr : 0 < r)
    (htr : 2 * t ≤ r ^ 2) (hz : z ∈ loewnerHull U t) : ∃ s ∈ Icc 0 t, ‖z - U s‖ < 2 * r := by
  by_contra! h
  obtain ⟨u, hu, -⟩ := exists_isLoewnerTrajectory_of_le hU ht hr htr h
  exact hz.2 ⟨hz.1, u, hu⟩

/-- An explicit form of the expansion `g_t z = z + 2 t / z + O(1 / |z| ^ 2)` at infinity. -/
theorem norm_loewnerMap_sub_sub_le (hU : Continuous U) (ht : 0 ≤ t)
    (hM : ∀ s ∈ Icc 0 t, |U s| ≤ M) (hr : 0 < r) (htr : 2 * t ≤ r ^ 2) (hz : 0 < z.im)
    (hzM : 2 * (M + r) ≤ ‖z‖) :
    z ∈ loewnerDomain U t ∧
      ‖loewnerMap U t z - z - 2 * t / z‖ ≤ 4 * (M + r) * t / ‖z‖ ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  have hz0 : 0 < ‖z‖ := by linarith
  have hz0' : z ≠ 0 := norm_pos_iff.1 hz0
  have hUM {s : ℝ} (hs : s ∈ Icc 0 t) : ‖(U s : ℂ)‖ ≤ M := by simpa using hM s hs
  obtain ⟨u, hu, hur⟩ := exists_isLoewnerTrajectory_of_le (z := z) hU ht hr htr fun s hs ↦ by
    have := norm_sub_norm_le z (U s)
    linarith [hUM hs]
  refine ⟨⟨hz, u, hu⟩, ?_⟩
  rw [hu.loewnerMap_eq hU ht]
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun s : ℝ ↦ u s - 2 * s / z) (2 / (u s - U s) - 2 / z) (Icc 0 t) s := by
    refine (hu.hasDerivWithinAt s hs).sub ?_
    have := (((hasDerivAt_id s).ofReal_comp.const_mul (2 : ℂ)).div_const z).hasDerivWithinAt
      (s := Icc 0 t)
    simpa using this
  have hbound (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖2 / (u s - U s) - 2 / z‖ ≤ 4 * (M + r) / ‖z‖ ^ 2 := by
    have h1 : ‖z - (u s - U s)‖ ≤ M + r := by
      have := norm_add_le (z - u s) (U s : ℂ)
      rw [show z - (u s - U s) = z - u s + U s by ring]
      rw [norm_sub_rev z] at this
      linarith [hUM hs, hur s]
    have h2 : ‖z‖ / 2 ≤ ‖u s - U s‖ := by
      have := norm_sub_norm_le z (z - (u s - U s))
      rw [sub_sub_cancel] at this
      linarith
    have h3 : 2 / (u s - U s) - 2 / z = 2 * (z - (u s - U s)) / ((u s - U s) * z) := by
      have := hu.sub_ne_zero hs
      field_simp
    rw [h3, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      show 4 * (M + r) / ‖z‖ ^ 2 = 2 * (M + r) / (‖z‖ / 2 * ‖z‖) by field_simp; norm_num]
    gcongr
  have key := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  simp only [hu.apply_zero, Complex.ofReal_zero, mul_zero, zero_div, sub_zero,
    Real.norm_of_nonneg ht] at key
  rw [sub_right_comm]
  exact key.trans_eq (by ring)

private theorem exists_abs_le (hU : Continuous U) (t : ℝ) : ∃ M, ∀ s ∈ Icc 0 t, |U s| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hU.continuousOn
  exact ⟨M, hM⟩

theorem isBounded_loewnerHull (hU : Continuous U) (ht : 0 ≤ t) : IsBounded (loewnerHull U t) := by
  obtain ⟨M, hM⟩ := exists_abs_le hU t
  have hr : 0 < 2 * t + 1 := by linarith
  refine isBounded_iff_forall_norm_le.2 ⟨2 * (M + (2 * t + 1)), fun z hz ↦ ?_⟩
  by_contra! h
  exact hz.2 (norm_loewnerMap_sub_sub_le hU ht hM hr (by nlinarith) hz.1 h.le).1

/-- **Expansion at infinity**: `g_t z = z + 2 t / z + O(1 / |z| ^ 2)`. -/
theorem loewnerMap_sub_sub_isBigO (hU : Continuous U) (ht : 0 ≤ t) :
    (fun z ↦ loewnerMap U t z - z - 2 * t / z) =O[cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet]
      fun z ↦ (‖z‖ ^ 2)⁻¹ := by
  obtain ⟨M, hM⟩ := exists_abs_le hU t
  have hr : 0 < 2 * t + 1 := by linarith
  refine IsBigO.of_bound (4 * (M + (2 * t + 1)) * t) ?_
  rw [eventually_inf_principal]
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (2 * (M + (2 * t + 1)))]
    with z hz hz'
  have := (norm_loewnerMap_sub_sub_le hU ht hM hr (by nlinarith) hz' hz).2
  rwa [norm_inv, norm_pow, norm_norm, ← div_eq_mul_inv]

private theorem tendsto_mul_loewnerMap_sub (hU : Continuous U) (ht : 0 ≤ t) :
    Tendsto (fun z ↦ z * (loewnerMap U t z - z)) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet)
      (𝓝 ((2 * t : ℝ) : ℂ)) := by
  have hinv : Tendsto (fun z : ℂ ↦ ‖z‖⁻¹) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).mono_left inf_le_left
  have hne : ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet, z ≠ 0 :=
    ((tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono fun z hz ↦
      norm_pos_iff.1 hz).filter_mono inf_le_left
  have h1 : Tendsto (fun z ↦ z * (loewnerMap U t z - z - 2 * t / z))
      (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) := by
    refine ((isBigO_refl (fun z : ℂ ↦ z) _).norm_right.mul
      (loewnerMap_sub_sub_isBigO hU ht)).trans_tendsto (hinv.congr' ?_)
    filter_upwards [hne] with z hz
    have := norm_pos_iff.2 hz
    field_simp
  have h2 := h1.add_const ((2 * t : ℝ) : ℂ)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [hne] with z hz
  push_cast
  field_simp
  ring

/-- **The chordal Loewner equation gives conformal maps.** For a continuous driving function, `g_t`
maps the complement of the hull `K_t` in the upper half-plane conformally onto the upper
half-plane, and `g_t z - z → 0` at infinity. By `IsMappingOut.eqOn` it is the only such map. -/
theorem isMappingOut_loewnerMap (hU : Continuous U) (ht : 0 ≤ t) :
    IsMappingOut (loewnerHull U t) (loewnerMap U t) where
  differentiableOn := by
    rw [upperHalfPlaneSet_diff_loewnerHull]
    exact fun z hz ↦ (hasDerivAt_loewnerMap hU ht hz).differentiableAt.differentiableWithinAt
  bijOn := by
    rw [upperHalfPlaneSet_diff_loewnerHull]
    exact bijOn_loewnerMap hU ht
  tendsto_sub := by
    have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left inf_le_left
    have h1 := hinv.mul (tendsto_mul_loewnerMap_sub hU ht)
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0).filter_mono
      inf_le_left] with z hz
    rw [inv_mul_cancel_left₀ (norm_pos_iff.1 hz)]

theorem isOpen_upperHalfPlaneSet_diff_loewnerHull (hU : Continuous U) (ht : 0 ≤ t) :
    IsOpen (upperHalfPlaneSet \ loewnerHull U t) := by
  rw [upperHalfPlaneSet_diff_loewnerHull]
  exact isOpen_loewnerDomain hU ht

/-- The Loewner hulls are hulls: bounded and relatively closed in the upper half-plane, with simply
connected complement. -/
theorem isHalfPlaneHull_loewnerHull (hU : Continuous U) (ht : 0 ≤ t) :
    IsHalfPlaneHull (loewnerHull U t) where
  subset := sdiff_subset
  isBounded := isBounded_loewnerHull hU ht
  isOpen_diff := isOpen_upperHalfPlaneSet_diff_loewnerHull hU ht
  isSimplyConnected_diff := (isMappingOut_loewnerMap hU ht).isSimplyConnected_diff
    (isOpen_upperHalfPlaneSet_diff_loewnerHull hU ht)

/-- The hull `K_t` has half-plane capacity `2 t`. -/
theorem hasHalfPlaneCapacity_loewnerHull (hU : Continuous U) (ht : 0 ≤ t) :
    HasHalfPlaneCapacity (loewnerHull U t) (2 * t) :=
  ⟨_, isMappingOut_loewnerMap hU ht, tendsto_mul_loewnerMap_sub hU ht⟩

end TruthMines.Core.Probability.StatMech
