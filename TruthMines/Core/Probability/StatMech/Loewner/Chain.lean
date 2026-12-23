module

public import TruthMines.Core.Probability.StatMech.Loewner.Hull

/-!
# Loewner chains: Markov property, scaling, and the driving function
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology Bornology
open UpperHalfPlane (upperHalfPlaneSet)

variable {U V : ℝ → ℝ} {s t : ℝ} {z : ℂ} {u : ℝ → ℂ}

/-! ## The Markov property -/

/-- After time `s`, a trajectory solves the equation for the driving function `U (s + ·)`. -/
theorem IsLoewnerTrajectory.shift (hu : IsLoewnerTrajectory U (s + t) z u) (hs : 0 ≤ s) :
    IsLoewnerTrajectory (fun r ↦ U (s + r)) t (u s) (fun r ↦ u (s + r)) := by
  have h (r : ℝ) (hr : r ∈ Icc 0 t) : s + r ∈ Icc 0 (s + t) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨by simp, fun r hr ↦ hu.ne _ (h r hr), fun r hr ↦ ?_⟩
  have := (hu.hasDerivWithinAt _ (h r hr)).scomp r (h := fun r ↦ s + r) (h' := 1) (s := Icc 0 t)
    ((hasDerivAt_id r).const_add s).hasDerivWithinAt h
  exact this.congr_deriv (one_smul ℝ _)

/-- **Markov property** of the Loewner chain: `H_{s+t}` consists of the points of `H_s` which `g_s`
maps to the domain at time `t` for the driving function `U (s + ·)`. -/
theorem mem_loewnerDomain_add_iff (hU : Continuous U) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    z ∈ loewnerDomain U (s + t) ↔
      z ∈ loewnerDomain U s ∧ loewnerMap U s z ∈ loewnerDomain (fun r ↦ U (s + r)) t := by
  have hst : 0 ≤ s + t := add_nonneg hs ht
  have hV : Continuous fun r ↦ U (s + r) := by fun_prop
  have h1 {z : ℂ} (hz : z ∈ loewnerDomain U (s + t)) : z ∈ loewnerDomain U s ∧
      IsLoewnerTrajectory (fun r ↦ U (s + r)) t (loewnerMap U s z)
        fun r ↦ loewnerMap U (s + r) z :=
    ⟨loewnerDomain_anti (by linarith) hz, (isLoewnerTrajectory_loewnerMap hU hst hz).shift hs⟩
  refine ⟨fun hz ↦ ⟨(h1 hz).1, (bijOn_loewnerMap hU hs).mapsTo (h1 hz).1, _, (h1 hz).2⟩,
    fun ⟨hz, hz'⟩ ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := (bijOn_loewnerMap hU hst).surjOn ((bijOn_loewnerMap hV ht).mapsTo hz')
  have h2 := (bijOn_loewnerMap hV ht).injOn
    ⟨(bijOn_loewnerMap hU hs).mapsTo (h1 hx).1, _, (h1 hx).2⟩ hz'
    (((h1 hx).2.loewnerMap_eq hV ht).trans hxz)
  rwa [← (bijOn_loewnerMap hU hs).injOn (h1 hx).1 hz h2]

/-- **Markov property** of the Loewner chain: `g_{s+t} = g̃_t ∘ g_s`, where `g̃` is the chain for the
driving function `U (s + ·)`. -/
theorem loewnerMap_add (hU : Continuous U) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hz : z ∈ loewnerDomain U (s + t)) :
    loewnerMap U (s + t) z = loewnerMap (fun r ↦ U (s + r)) t (loewnerMap U s z) :=
  (((isLoewnerTrajectory_loewnerMap hU (add_nonneg hs ht) hz).shift hs).loewnerMap_eq
    (by fun_prop) ht).symm

theorem loewnerHull_mono (hst : s ≤ t) : loewnerHull U s ⊆ loewnerHull U t :=
  sdiff_subset_sdiff_right (loewnerDomain_anti hst)

/-- The hull which grows after time `s`, seen through `g_s`, is the hull for the driving function
`U (s + ·)`. -/
theorem image_loewnerHull_diff (hU : Continuous U) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    loewnerMap U s '' (loewnerHull U (s + t) \ loewnerHull U s) =
      loewnerHull (fun r ↦ U (s + r)) t := by
  have hb := bijOn_loewnerMap hU hs
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    have hzs : z ∈ loewnerDomain U s := by
      by_contra h
      exact hz' ⟨hz.1, h⟩
    exact ⟨hb.mapsTo hzs, fun h ↦ hz.2 ((mem_loewnerDomain_add_iff hU hs ht).2 ⟨hzs, h⟩)⟩
  · rintro ⟨hw, hw'⟩
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
    exact ⟨z, ⟨⟨hz.1, fun h ↦ hw' ((mem_loewnerDomain_add_iff hU hs ht).1 h).2⟩,
      fun h ↦ h.2 hz⟩, rfl⟩

/-! ## Scaling and translation -/

section Affine

variable {a b : ℝ}

/-- An affine map takes trajectories to trajectories, with Brownian scaling of time. -/
theorem IsLoewnerTrajectory.affine (hu : IsLoewnerTrajectory U t z u) (ha : 0 < a) (b : ℝ) :
    IsLoewnerTrajectory (fun r ↦ a * U (r / a ^ 2) + b) (a ^ 2 * t) (a * z + b)
      (fun r ↦ a * u (r / a ^ 2) + b) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h (r : ℝ) (hr : r ∈ Icc 0 (a ^ 2 * t)) : r / a ^ 2 ∈ Icc 0 t :=
    ⟨div_nonneg hr.1 (by positivity), (div_le_iff₀' (by positivity)).2 hr.2⟩
  refine ⟨by simp [hu.apply_zero], fun r hr he ↦ hu.ne _ (h r hr) ?_, fun r hr ↦ ?_⟩
  · push_cast at he
    exact mul_left_cancel₀ ha' (add_right_cancel he)
  · have h1 := (hu.hasDerivWithinAt _ (h r hr)).scomp r (h := fun r ↦ r / a ^ 2)
      (h' := 1 / a ^ 2) (s := Icc 0 (a ^ 2 * t))
      ((hasDerivAt_id r).div_const (a ^ 2)).hasDerivWithinAt h
    refine ((h1.const_mul (a : ℂ)).add_const (b : ℂ)).congr_deriv ?_
    have h2 := hu.sub_ne_zero (h r hr)
    have h3 : (a * u (r / a ^ 2) + b - ((a * U (r / a ^ 2) + b : ℝ) : ℂ)) =
        a * (u (r / a ^ 2) - U (r / a ^ 2)) := by push_cast; ring
    rw [h3, Complex.real_smul]
    push_cast
    field_simp

/-- **Scaling**: the domain for the driving function `a U (· / a ^ 2) + b` at time `a ^ 2 t` is the
image of `H_t` under `z ↦ a z + b`. -/
theorem mem_loewnerDomain_affine_iff (ha : 0 < a) :
    a * z + b ∈ loewnerDomain (fun r ↦ a * U (r / a ^ 2) + b) (a ^ 2 * t) ↔
      z ∈ loewnerDomain U t := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have him : (a * z + b).im = a * z.im := by simp
  constructor
  · rintro ⟨hz, u, hu⟩
    rw [him] at hz
    have := hu.affine (a := a⁻¹) (by positivity) (-(a⁻¹ * b))
    refine ⟨(mul_pos_iff_of_pos_left ha).1 hz, _, ?_⟩
    convert this using 1
    · ext r
      field_simp
      ring_nf
    · field_simp
    · push_cast
      field_simp
      ring
  · rintro ⟨hz, u, hu⟩
    exact ⟨by rw [him]; positivity, _, hu.affine ha b⟩

/-- **Scaling** of the Loewner maps. -/
theorem loewnerMap_affine (hU : Continuous U) (ht : 0 ≤ t) (ha : 0 < a) (b : ℝ)
    (hz : z ∈ loewnerDomain U t) :
    loewnerMap (fun r ↦ a * U (r / a ^ 2) + b) (a ^ 2 * t) (a * z + b) =
      a * loewnerMap U t z + b := by
  rw [((isLoewnerTrajectory_loewnerMap hU ht hz).affine ha b).loewnerMap_eq (by fun_prop)
    (by positivity)]
  rw [mul_div_cancel_left₀ _ (by positivity)]

/-- **Scaling** of the Loewner hulls. -/
theorem loewnerHull_affine (ha : 0 < a) (b : ℝ) :
    loewnerHull (fun r ↦ a * U (r / a ^ 2) + b) (a ^ 2 * t) =
      (fun z : ℂ ↦ a * z + b) '' loewnerHull U t := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have him (z : ℂ) : (a * z + b).im = a * z.im := by simp
  ext w
  constructor
  · rintro ⟨hw, hw'⟩
    have h : (a : ℂ) * ((w - b) / a) + b = w := by field_simp; ring
    refine ⟨(w - b) / a, ⟨?_, fun h1 ↦ hw' ?_⟩, h⟩
    · rw [← h] at hw
      exact (mul_pos_iff_of_pos_left ha).1 ((him _).symm ▸ hw)
    · rw [← h]
      exact (mem_loewnerDomain_affine_iff ha).2 h1
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    refine ⟨?_, fun h ↦ hz' ((mem_loewnerDomain_affine_iff ha).1 h)⟩
    change 0 < (a * z + b).im
    rw [him]
    exact mul_pos ha hz

end Affine

/-! ## The driving function is determined by the hulls -/

/-- The hull is not empty after a positive time, because it has positive half-plane capacity. -/
theorem loewnerHull_nonempty (hU : Continuous U) (ht : 0 < t) : (loewnerHull U t).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have h1 := hasHalfPlaneCapacity_loewnerHull hU ht.le
  have ho := isOpen_upperHalfPlaneSet_diff_loewnerHull hU ht.le
  rw [h] at h1 ho
  have h2 : HasHalfPlaneCapacity ∅ 0 := by
    refine ⟨id, ⟨differentiableOn_id, ?_, by simp⟩, by simp⟩
    rw [sdiff_empty]
    exact bijOn_id _
  have := h1.unique h2 isBounded_empty ho
  linarith

/-- For small times the hull is close to the initial point of the driving function. -/
theorem eventually_loewnerHull_subset_ball (hU : Continuous U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), loewnerHull U t ⊆ Metric.ball (U 0 : ℂ) δ := by
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 hU.continuousAt (δ / 2) (half_pos hδ)
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min ε (δ ^ 2 / 32) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0 z hz
  obtain ⟨s, hs, hzs⟩ := exists_norm_sub_lt_of_mem_loewnerHull hU (le_of_lt ht0)
    (r := δ / 4) (by positivity) (by nlinarith [ht.trans_le (min_le_right _ _)]) hz
  have h2 : ‖(U s : ℂ) - U 0‖ < δ / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (ht.trans_le (min_le_left _ _))
  rw [mem_ball_iff_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub z (U s : ℂ) (U 0)]

/-- **The driving function is read off from the hulls**: `U_s` is the only point in the closure of
`g_s (K_{s+t} \ K_s)` for all `t > 0`. -/
theorem iInter_closure_image_loewnerHull (hU : Continuous U) (hs : 0 ≤ s) :
    ⋂ t > 0, closure (loewnerMap U s '' (loewnerHull U (s + t) \ loewnerHull U s)) =
      {(U s : ℂ)} := by
  set V : ℝ → ℝ := fun r ↦ U (s + r) with hVdef
  have hV : Continuous V := by fun_prop
  have hV0 : V 0 = U s := by simp [V]
  have hset : ⋂ t > 0, closure (loewnerMap U s '' (loewnerHull U (s + t) \ loewnerHull U s)) =
      ⋂ t > 0, closure (loewnerHull V t) :=
    iInter₂_congr fun t ht ↦ by rw [image_loewnerHull_diff hU hs (le_of_lt ht)]
  rw [hset, ← hV0]
  refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 (mem_iInter₂.2 fun t ht ↦ ?_))
  · rw [mem_singleton_iff, ← dist_le_zero]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨t, ht, ht0⟩ :=
      ((eventually_loewnerHull_subset_ball hV hδ).and self_mem_nhdsWithin).exists
    rw [zero_add]
    exact closure_minimal (ht.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
      (mem_iInter₂.1 hw t ht0)
  · refine Metric.mem_closure_iff.2 fun δ hδ ↦ ?_
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)
    obtain ⟨r, ⟨hr, hr0⟩, hrt⟩ :=
      (((eventually_loewnerHull_subset_ball hV hδ).and self_mem_nhdsWithin).and h1).exists
    obtain ⟨w, hw⟩ := loewnerHull_nonempty hV hr0
    exact ⟨w, loewnerHull_mono hrt.le hw, Metric.mem_ball'.1 (hr hw)⟩

/-- **The Loewner transform is injective**: two continuous driving functions with the same hulls are
equal. -/
theorem eqOn_of_loewnerHull_eq (hU : Continuous U) (hV : Continuous V)
    (h : ∀ t, 0 ≤ t → loewnerHull U t = loewnerHull V t) : EqOn U V (Ici 0) := by
  intro s hs
  have hs : 0 ≤ s := hs
  have h1 := iInter_closure_image_loewnerHull hU hs
  have h2 : ∀ t > 0, loewnerMap U s '' (loewnerHull U (s + t) \ loewnerHull U s) =
      loewnerMap V s '' (loewnerHull V (s + t) \ loewnerHull V s) := fun t ht ↦ by
    have hUs := isMappingOut_loewnerMap hU hs
    have hVs := isMappingOut_loewnerMap hV hs
    rw [← h s hs] at hVs
    rw [← h s hs, ← h (s + t) (by linarith [show 0 < t from ht])]
    refine image_congr fun z hz ↦ hUs.eqOn hVs (isBounded_loewnerHull hU hs)
      (isOpen_upperHalfPlaneSet_diff_loewnerHull hU hs) ⟨hz.1.1, hz.2⟩
  rw [iInter₂_congr fun t ht ↦ congrArg closure (h2 t ht),
    iInter_closure_image_loewnerHull hV hs, singleton_eq_singleton_iff] at h1
  exact (Complex.ofReal_injective h1).symm

end TruthMines.Core.Probability.StatMech
