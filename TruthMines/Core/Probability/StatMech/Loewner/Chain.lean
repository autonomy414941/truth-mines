module

public import TruthMines.Core.Probability.StatMech.Loewner.Hull

/-!
# Loewner chains: Markov property, scaling, and the driving function

Let `U` be a continuous driving function, with the Loewner maps `g_t`, their domains `H_t` and the
hulls `K_t`.

1. **Markov property**: `g_{s+t} = g̃_t ∘ g_s`, where `g̃` is the chain for the driving function
   `U (s + ·)` (`mem_loewnerDomain_add_iff`, `loewnerMap_add`), and `g_s (K_{s+t} \ K_s)` is the
   hull of this chain at time `t` (`image_loewnerHull_diff`).
2. **Scaling and translation**: for `a > 0`, the driving function `a U (· / a ^ 2) + b` has the hull
   `a K_t + b` at time `a ^ 2 t` (`loewnerHull_affine`, `loewnerMap_affine`).
3. The hulls are strictly increasing (`loewnerHull_ssubset`).
4. `H_t` is the union of `H_s` for `s > t` (`loewnerDomain_eq_iUnion`). So `H_t` is the set of
   points whose lifetime is greater than `t`, as in the usual definition.
5. **Local growth property**: `g_s (K_{s+t} \ K_s)` is contained in a small ball around `U_s` for
   small `t`, uniformly for `s` in a bounded interval (`exists_loewnerHull_subset_ball`).
6. **The driving function is the Loewner transform of the hulls**: `U_s` is the only point in the
   closure of `g_s (K_{s+t} \ K_s)` for all `t > 0` (`iInter_closure_image_loewnerHull`). So the
   hulls determine the driving function (`eqOn_of_loewnerHull_eq`), and the hulls up to time `T`
   determine it on `[0, T)` (`eqOn_Ico_of_loewnerHull_eq`).

Properties 1 and 2 are the deterministic form of the domain Markov property and the scale invariance
of Schramm–Loewner evolutions, for which `U` is a multiple of Brownian motion.

References: N. Berestycki, J. R. Norris, *Lectures on Schramm–Loewner Evolution*, 2016, Section 7.1,
Proposition 8.2 and Section 9.1; G. F. Lawler, *Conformally Invariant Processes in the Plane*, AMS,
2005, Section 4.1.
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

/-- **Markov property** of the Loewner chain: `g_{s+t} = g̃_t ∘ g_s`, where `g̃` is the chain for
the driving function `U (s + ·)`. -/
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
    have e1 : (fun r ↦ a⁻¹ * (a * U (r / a⁻¹ ^ 2 / a ^ 2) + b) + -(a⁻¹ * b)) = U := by
      ext r
      rw [show r / a⁻¹ ^ 2 / a ^ 2 = r by field_simp, mul_add, inv_mul_cancel_left₀ ha.ne']
      ring
    have e2 : a⁻¹ ^ 2 * (a ^ 2 * t) = t := by field_simp
    have e3 : ((a⁻¹ : ℝ) : ℂ) * (a * z + b) + ((-(a⁻¹ * b) : ℝ) : ℂ) = z := by
      push_cast
      field_simp
      ring
    rw [e1, e2, e3] at this
    exact ⟨(mul_pos_iff_of_pos_left ha).1 hz, _, this⟩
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

/-- The hulls are strictly increasing, because their half-plane capacities are. -/
theorem loewnerHull_ssubset (hU : Continuous U) (hs : 0 ≤ s) (hst : s < t) :
    loewnerHull U s ⊂ loewnerHull U t := by
  refine (loewnerHull_mono hst.le).ssubset_of_ne fun h ↦ ?_
  have ht := hs.trans hst.le
  have h1 := hasHalfPlaneCapacity_loewnerHull hU hs
  rw [h] at h1
  have := h1.unique (hasHalfPlaneCapacity_loewnerHull hU ht) (isBounded_loewnerHull hU ht)
    (isOpen_upperHalfPlaneSet_diff_loewnerHull hU ht)
  linarith

theorem loewnerHull_nonempty (hU : Continuous U) (ht : 0 < t) : (loewnerHull U t).Nonempty :=
  (nonempty_of_ssubset (loewnerHull_ssubset hU le_rfl ht)).mono sdiff_subset

/-- **Local growth property**: the hull which grows between the times `s` and `s + t`, seen through
`g_s`, is close to `U_s` for small `t`, uniformly for `s` in a bounded interval. By
`image_loewnerHull_diff` this is the hull at time `t` for the driving function `U (s + ·)`. -/
theorem exists_loewnerHull_subset_ball (hU : Continuous U) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 ε,
      loewnerHull (fun r ↦ U (s + r)) t ⊆ Metric.ball (U s : ℂ) δ := by
  obtain ⟨η, hη, hUη⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hU.continuousOn (s := Icc 0 (T + 1))))
    (δ / 2) (half_pos hδ)
  refine ⟨min (η / 2) (min 1 (δ ^ 2 / 32)), by positivity, fun s hs t ht z hz ↦ ?_⟩
  have ht1 : t ≤ η / 2 := ht.2.trans (min_le_left _ _)
  have ht2 : t ≤ 1 := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : t ≤ δ ^ 2 / 32 := ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r, hr, hzr⟩ := exists_norm_sub_lt_of_mem_loewnerHull (by fun_prop) ht.1
    (r := δ / 4) (by positivity) (by nlinarith) hz
  have h2 : ‖(U (s + r) : ℂ) - U s‖ < δ / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
    refine hUη _ ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩ _
      ⟨hs.1, by linarith [hs.2]⟩ ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.1]
    linarith [hr.2]
  rw [mem_ball_iff_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub z (U (s + r) : ℂ) (U s)]

private theorem eventually_loewnerHull_subset_ball (hU : Continuous U) (hs : 0 ≤ s) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), loewnerHull (fun r ↦ U (s + r)) t ⊆ Metric.ball (U s : ℂ) δ := by
  obtain ⟨ε, hε, h⟩ := exists_loewnerHull_subset_ball hU s hδ
  filter_upwards [Ioc_mem_nhdsGT hε] with t ht using h s ⟨hs, le_rfl⟩ t ⟨ht.1.le, ht.2⟩

/-- A trajectory which exists up to time `t` exists a little longer. So `H_t` is the set of points
with lifetime greater than `t`. -/
theorem loewnerDomain_eq_iUnion (hU : Continuous U) (ht : 0 ≤ t) :
    loewnerDomain U t = ⋃ s > t, loewnerDomain U s := by
  refine Subset.antisymm (fun z hz ↦ ?_) (iUnion₂_subset fun s hs ↦
    loewnerDomain_anti (le_of_lt hs))
  have hw : 0 < (loewnerMap U t z).im := (bijOn_loewnerMap hU ht).mapsTo hz
  obtain ⟨r, hr, hr0⟩ :=
    ((eventually_loewnerHull_subset_ball hU ht hw).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  refine mem_iUnion₂.2 ⟨t + r, by change t < t + r; linarith,
    (mem_loewnerDomain_add_iff hU ht hr0.le).2 ⟨hz, ?_⟩⟩
  by_contra h
  have h1 := mem_ball_iff_norm.1 (hr ⟨hw, h⟩)
  have h2 := Complex.abs_im_le_norm (loewnerMap U t z - U t)
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hw] at h2
  linarith

/-- **The driving function is read off from the hulls**: `U_s` is the only point in the closure of
`g_s (K_{s+t} \ K_s)` for all `t > 0`. -/
theorem iInter_closure_image_loewnerHull (hU : Continuous U) (hs : 0 ≤ s) :
    ⋂ t > 0, closure (loewnerMap U s '' (loewnerHull U (s + t) \ loewnerHull U s)) =
      {(U s : ℂ)} := by
  have hV : Continuous fun r ↦ U (s + r) := by fun_prop
  have hset : ⋂ t > 0, closure (loewnerMap U s '' (loewnerHull U (s + t) \ loewnerHull U s)) =
      ⋂ t > 0, closure (loewnerHull (fun r ↦ U (s + r)) t) :=
    iInter₂_congr fun t ht ↦ by rw [image_loewnerHull_diff hU hs (le_of_lt ht)]
  rw [hset]
  refine Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.2 (mem_iInter₂.2 fun t ht ↦ ?_))
  · rw [mem_singleton_iff, ← dist_le_zero]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨t, ht, ht0⟩ :=
      ((eventually_loewnerHull_subset_ball hU hs hδ).and self_mem_nhdsWithin).exists
    rw [zero_add]
    exact closure_minimal (ht.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
      (mem_iInter₂.1 hw t ht0)
  · refine Metric.mem_closure_iff.2 fun δ hδ ↦ ?_
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)
    obtain ⟨r, ⟨hr, hr0⟩, hrt⟩ :=
      (((eventually_loewnerHull_subset_ball hU hs hδ).and self_mem_nhdsWithin).and h1).exists
    obtain ⟨w, hw⟩ := loewnerHull_nonempty hV hr0
    exact ⟨w, loewnerHull_mono hrt.le hw, Metric.mem_ball'.1 (hr hw)⟩

/-- **The Loewner transform is injective**, localized in time: two continuous driving functions with
the same hulls up to time `T` are equal on `[0, T)`. -/
theorem eqOn_Ico_of_loewnerHull_eq {T : ℝ} (hU : Continuous U) (hV : Continuous V)
    (h : ∀ t ∈ Icc 0 T, loewnerHull U t = loewnerHull V t) : EqOn U V (Ico 0 T) := by
  rintro s ⟨hs, hsT⟩
  have hsub {W : ℝ → ℝ} {t t' : ℝ} (htt' : t ≤ t') :
      loewnerMap W s '' (loewnerHull W (s + t) \ loewnerHull W s) ⊆
        loewnerMap W s '' (loewnerHull W (s + t') \ loewnerHull W s) :=
    image_mono (sdiff_subset_sdiff_left (loewnerHull_mono (by linarith)))
  have h2 : ∀ t ∈ Ioc 0 (T - s), loewnerMap U s '' (loewnerHull U (s + t) \ loewnerHull U s) =
      loewnerMap V s '' (loewnerHull V (s + t) \ loewnerHull V s) := fun t ht ↦ by
    have hUs := isMappingOut_loewnerMap hU hs
    have hVs := isMappingOut_loewnerMap hV hs
    rw [← h s ⟨hs, hsT.le⟩] at hVs
    rw [← h s ⟨hs, hsT.le⟩, ← h (s + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    refine image_congr fun z hz ↦ hUs.eqOn hVs (isBounded_loewnerHull hU hs)
      (isOpen_upperHalfPlaneSet_diff_loewnerHull hU hs) ⟨hz.1.1, hz.2⟩
  have h3 : (U s : ℂ) ∈
      ⋂ t > 0, closure (loewnerMap V s '' (loewnerHull V (s + t) \ loewnerHull V s)) := by
    refine mem_iInter₂.2 fun t ht ↦ ?_
    have ht : 0 < t := ht
    have hm : min t (T - s) ∈ Ioc 0 (T - s) := ⟨lt_min ht (by linarith), min_le_right _ _⟩
    refine closure_mono (hsub (min_le_left t (T - s))) ?_
    rw [← h2 _ hm]
    have h4 : (U s : ℂ) ∈ ({(U s : ℂ)} : Set ℂ) := rfl
    rw [← iInter_closure_image_loewnerHull hU hs] at h4
    exact mem_iInter₂.1 h4 _ hm.1
  rw [iInter_closure_image_loewnerHull hV hs] at h3
  exact Complex.ofReal_injective h3

/-- **The Loewner transform is injective**: two continuous driving functions with the same hulls are
equal. -/
theorem eqOn_of_loewnerHull_eq (hU : Continuous U) (hV : Continuous V)
    (h : ∀ t, 0 ≤ t → loewnerHull U t = loewnerHull V t) : EqOn U V (Ici 0) := fun s hs ↦
  eqOn_Ico_of_loewnerHull_eq hU hV (fun t ht ↦ h t ht.1) (T := s + 1) ⟨hs, by linarith⟩

end TruthMines.Core.Probability.StatMech
