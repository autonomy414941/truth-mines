module

public import TruthMines.Results.TetrahedronPackingDensity.LocalUncoveredBound
public import TruthMines.Results.TetrahedronPackingDensity.TetrahedronGeometry


/-!
# Global Packing Density Upper Bound (`≤ 1 - 3 × 10⁻¹²`) for Congruent Regular Tetrahedra in `ℝ³`

This module combines the universal local void lower bound
`LocalConfig.localVoidFraction_le_uncoveredFraction` (`LocalUncoveredBound.lean`),
the Euclidean geometry and exact volume of unit regular tetrahedra (`TetrahedronGeometry.lean`),
and the global rational certificates (`TrigAndNumericBounds.lean`) to establish the unconditional
upper bound `packingDensityUpperBound = 1 - 3 / 1_000_000_000_000` on all four asymptotic upper
packing densities (`upperBallPackingDensity`, `uniformUpperBallPackingDensity`,
`upperCubePackingDensity`, and `uniformUpperCubePackingDensity`) for arbitrary packings of
congruent regular tetrahedra of any edge length `a > 0` in `ℝ³`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped BigOperators Pointwise

namespace TruthMines.Results.TetrahedronPackingDensity

/-! ## Basic 1D Diameter Bound and Elementary Positivity Helpers -/

/-- Any bounded subset `A ⊆ Icc 0 1` of diameter at most `D ≥ 0` has 1D Lebesgue measure at most
`ENNReal.ofReal D`. -/
private lemma volume_real_le_of_diam_le {A : Set ℝ} (_hA_sub : A ⊆ Icc 0 1)
    {D : ℝ} (_hD : 0 ≤ D) (hdiam : ∀ t₁ ∈ A, ∀ t₂ ∈ A, |t₁ - t₂| ≤ D) :
    volume A ≤ ENNReal.ofReal D := by
  by_cases hne : A.Nonempty
  · have hbdd : BddBelow A := ⟨0, fun t ht => (_hA_sub ht).1⟩
    let a := sInf A
    have hsub : A ⊆ Icc a (a + D) := by
      intro t ht
      refine ⟨csInf_le hbdd ht, ?_⟩
      have hlb : t - D ≤ a := by
        refine le_csInf hne fun s hs => ?_
        have hts := (abs_le.mp (hdiam t ht s hs)).2
        linarith
      linarith
    calc volume A ≤ volume (Icc a (a + D)) := measure_mono hsub
      _ = ENNReal.ofReal ((a + D) - a) := Real.volume_Icc
      _ = ENNReal.ofReal D := by ring_nf
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty]
    exact bot_le

private lemma globalVertexExclusion_pos : 0 < globalVertexExclusion := by
  unfold globalVertexExclusion globalBallRadius
  positivity

private lemma globalVertexExclusion_lt_one : globalVertexExclusion < 1 := by
  have := globalVertexExclusion_le_rat
  linarith

private lemma globalBallRadius_pos : 0 < globalBallRadius := by
  unfold globalBallRadius; norm_num

private lemma globalBallRadius_lt_one : globalBallRadius < 1 := by
  unfold globalBallRadius; norm_num

private lemma vertexSolidFraction_lt_one : vertexSolidFraction < 1 := by
  unfold vertexSolidFraction
  have hθ := dihedralTheta_le_rat
  have hpi := Real.pi_gt_three
  rw [div_lt_one (by positivity)]
  linarith

private lemma dihedralAlpha_lt_one : dihedralAlpha < 1 := by
  have := dihedralAlpha_le_rat
  linarith

/-! ## Finiteness and Volume Bounds for Unit Tetrahedron Packings (`a = 1`) -/

private noncomputable def packVertices {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) (i : ι) : Fin 4 → E3 :=
  (hpack.1 i).2.choose

private lemma packVertices_dist {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) (i : ι) :
    ∀ a b : Fin 4, a ≠ b → dist (packVertices hpack i a) (packVertices hpack i b) = 1 :=
  (hpack.1 i).2.choose_spec.1

private lemma packVertices_eq {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) (i : ι) :
    T i = convexHull ℝ (Set.range (packVertices hpack i)) :=
  (hpack.1 i).2.choose_spec.2

private lemma measurableSet_packTet {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) (i : ι) :
    MeasurableSet (T i) := by
  rw [packVertices_eq hpack i]
  exact measurableSet_unitTet _

private lemma dist_le_one_of_mem_packTet {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) (i : ι) {x y : E3} (hx : x ∈ T i) (hy : y ∈ T i) :
    dist x y ≤ 1 := by
  rw [packVertices_eq hpack i] at hx hy
  exact dist_le_one_of_mem_unitTet (packVertices_dist hpack i) hx hy

private lemma volume_boundary_packTet_zero {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) (i : ι) :
    volume (T i \ interior (T i)) = 0 := by
  rw [packVertices_eq hpack i]
  let v := packVertices hpack i
  have hv := packVertices_dist hpack i
  have hdiff_sub : convexHull ℝ (Set.range v) \ interior (convexHull ℝ (Set.range v)) ⊆
      ⋃ k : Fin 4, {x : E3 | @inner ℝ E3 _ x (tetNormal v k) = tetFaceOffset v k} := by
    intro x ⟨hxT, hxInt⟩
    rw [unitTet_eq_halfSpaces hv, mem_ofPred_eq] at hxT
    rw [interior_unitTet_eq_openHalfSpaces hv, mem_ofPred_eq] at hxInt
    push Not at hxInt
    obtain ⟨k, hk⟩ := hxInt
    exact mem_iUnion.mpr ⟨k, le_antisymm (hxT k) hk⟩
  refine measure_mono_null hdiff_sub ?_
  exact measure_iUnion_null fun k =>
    volume_hyperplane_eq_zero (tetNormal v k) (norm_tetNormal hv k) (tetFaceOffset v k)

/-- If a finite family `F : Finset ι` of unit tetrahedra in a packing is contained in a measurable
set `U` of finite measure, then `(F.card : ℝ) * (1 / (6 * √2)) ≤ (volume U).toReal`. -/
private lemma card_mul_tetVol_le_volume {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) (F : Finset ι) {U : Set E3}
    (hU_fin : volume U ≠ ⊤) (hsub : ∀ i ∈ F, T i ⊆ U) :
    (F.card : ℝ) * (1 / (6 * √2)) ≤ (volume U).toReal := by
  have hpd : (F : Set ι).PairwiseDisjoint (fun i => interior (T i)) :=
    fun i _ j _ hij => hpack.2 hij
  have hunion_sub : (⋃ i ∈ F, interior (T i)) ⊆ U := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact hsub i hi (interior_subset hxi)
  have hvol_le : (∑ i ∈ F, volume (interior (T i))) ≤ volume U := by
    rw [← measure_biUnion_finset hpd (fun i _ => isOpen_interior.measurableSet)]
    exact measure_mono hunion_sub
  have hper : ∀ i ∈ F, volume (interior (T i)) = ENNReal.ofReal (1 / (6 * √2)) :=
    fun i _ => (hpack.1 i).volume_interior_unit
  rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hpos : (0 : ℝ) ≤ 1 / (6 * √2) := by positivity
  have hlhs : (F.card : ENNReal) * ENNReal.ofReal (1 / (6 * √2)) =
      ENNReal.ofReal ((F.card : ℝ) * (1 / (6 * √2))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hlhs] at hvol_le
  exact (ENNReal.ofReal_le_iff_le_toReal hU_fin).mp hvol_le

/-- The set of packing indices whose tetrahedra meet any subset `W ⊆ Metric.closedBall c₀ R₀`
(`0 ≤ R₀`) is finite, regardless of the cardinality of the index type `ι`. -/
private lemma finite_indices_meeting_bounded {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) {W : Set E3} {c₀ : E3} {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hW : W ⊆ Metric.closedBall c₀ R₀) :
    {i : ι | (T i ∩ W).Nonempty}.Finite := by
  let S := {i : ι | (T i ∩ W).Nonempty}
  have hB_vol : volume (Metric.closedBall c₀ (R₀ + 1)) =
      ENNReal.ofReal (4 * Real.pi / 3 * (R₀ + 1) ^ 3) :=
    volume_closedBall_3 c₀ (by linarith)
  have hB_fin : volume (Metric.closedBall c₀ (R₀ + 1)) ≠ ⊤ := by
    rw [hB_vol]; exact ENNReal.ofReal_ne_top
  let B_real := (volume (Metric.closedBall c₀ (R₀ + 1))).toReal
  let Nmax : ℕ := Nat.floor (B_real * (6 * √2))
  by_contra hinf
  have hinf' : S.Infinite := hinf
  obtain ⟨F, hFS, hFcard⟩ := hinf'.exists_subset_card_eq (Nmax + 1)
  have hsub_ball : ∀ i ∈ F, T i ⊆ Metric.closedBall c₀ (R₀ + 1) := by
    intro i hi y hy
    obtain ⟨x, hxT, hxW⟩ := hFS hi
    have hxc : dist x c₀ ≤ R₀ := Metric.mem_closedBall.mp (hW hxW)
    have hyx : dist y x ≤ 1 := dist_le_one_of_mem_packTet hpack i hy hxT
    rw [Metric.mem_closedBall]
    linarith [dist_triangle y x c₀]
  have hcard_le := card_mul_tetVol_le_volume hpack F hB_fin hsub_ball
  have hsqrt_pos : (0 : ℝ) < 6 * √2 := by positivity
  have hF_bound : (F.card : ℝ) ≤ B_real * (6 * √2) := by
    have := mul_le_mul_of_nonneg_right hcard_le hsqrt_pos.le
    have hcancel : (F.card : ℝ) * (1 / (6 * √2)) * (6 * √2) = (F.card : ℝ) := by
      field_simp [hsqrt_pos.ne']
    rwa [hcancel] at this
  have hlt : B_real * (6 * √2) < (Nmax : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hFcard] at hF_bound
  push_cast at hF_bound
  linarith

/-! ## Per-Vertex Bad-Tetrahedron Count (`≤ 6`) and Pointwise Overlap Count (`≤ 6`) -/

/-- For any vertex `q = v_j l` of a tetrahedron `T j` in a unit packing, at most `6` tetrahedra
`i ∈ F` can have a trimmed edge point within distance `globalVertexExclusion` of `q`. -/
private lemma card_near_vertex_le_6 {ι : Type*} [DecidableEq ι] {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) (j : ι) (l : Fin 4) (F : Finset ι)
    (hnear : ∀ i ∈ F, ∃ e : Fin 6, ∃ t ∈ Icc globalEdgeTrim (1 - globalEdgeTrim),
      dist (packVertices hpack j l) (tetEdgePoint (packVertices hpack i) e t) <
        globalVertexExclusion) :
    F.card ≤ 6 := by
  let q := packVertices hpack j l
  have hsep := cert_global_separations
  have hr₀ : 0 < globalVertexExclusion := globalVertexExclusion_pos
  have h2r₀ : 2 * globalVertexExclusion < globalWedgeRadius := hsep.2.2.2.2.1
  let R := globalWedgeRadius - globalVertexExclusion
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_le_sqrt : R ≤ √(2 / 3) := by
    dsimp [R]; unfold globalWedgeRadius globalEdgeTrim
    have : (0 : ℝ) < √(2 / 3) := by positivity
    nlinarith [hr₀]
  have hj_notMem : ∀ i ∈ F, i ≠ j := by
    intro i hi hij
    subst hij
    obtain ⟨e, t, ht, hlt⟩ := hnear i hi
    have hge := dist_vertex_tetEdgePoint (packVertices_dist hpack i) l e ht
    linarith [hsep.2.2.1, hr₀]
  choose e_of t_of ht_of hdist_of using fun (x : F) => hnear x.1 x.2
  have hW_ex : ∀ x : F, ∃ W : Set E3,
      IsOpen W ∧
      W ∩ Metric.ball (0 : E3) 1 =
        ((fun y : E3 => q + R • y) ⁻¹' interior (T x.1)) ∩ Metric.ball (0 : E3) 1 ∧
      wedgeSurfaceLower (globalVertexExclusion / R) ≤ coneFraction W := by
    intro x
    rw [packVertices_eq hpack x.1]
    exact exists_shifted_trimmedEdge_wedge (packVertices_dist hpack x.1) (e_of x) (ht_of x)
      q hr₀ h2r₀ (hdist_of x)
  choose W_of hW_open hW_inter hW_cone using hW_ex
  let vj := packVertices hpack j
  have hvj := packVertices_dist hpack j
  let V₀ : Set E3 :=
    openVertexCone
      (tetNormal vj (tetVertexOthers l 0))
      (tetNormal vj (tetVertexOthers l 1))
      (tetNormal vj (tetVertexOthers l 2))
  have hV₀_inter : V₀ ∩ Metric.ball (0 : E3) 1 =
      ((fun y : E3 => q + R • y) ⁻¹' interior (T j)) ∩ Metric.ball (0 : E3) 1 := by
    rw [packVertices_eq hpack j]
    exact (preimage_vertex_interior_unitTet hvj l hR_pos hR_le_sqrt).symm
  let U : Option F → Set E3
    | none => V₀
    | some x => W_of x
  let idxTet : Option F → ι
    | none => j
    | some x => x.1
  have hidx_inj : Function.Injective idxTet := by
    intro a b hab
    cases a with
    | none =>
        cases b with
        | none => rfl
        | some y => exact absurd hab.symm (hj_notMem y.1 y.2)
    | some x =>
        cases b with
        | none => exact absurd hab (hj_notMem x.1 x.2)
        | some y => exact congrArg some (Subtype.ext hab)
  have hU_inter : ∀ a : Option F,
      U a ∩ Metric.ball (0 : E3) 1 =
        ((fun y : E3 => q + R • y) ⁻¹' interior (T (idxTet a))) ∩ Metric.ball (0 : E3) 1 := by
    intro a
    cases a with
    | none => exact hV₀_inter
    | some x => exact hW_inter x
  have hU_open : ∀ a ∈ (Finset.univ : Finset (Option F)), IsOpen (U a) := by
    intro a _
    cases a with
    | none => exact isOpen_openVertexCone _ _ _
    | some x => exact hW_open x
  have hU_pd : ((Finset.univ : Finset (Option F)) : Set (Option F)).PairwiseDisjoint
      (fun a => U a ∩ Metric.ball (0 : E3) 1) := by
    intro a _ b _ hab
    change Disjoint (U a ∩ Metric.ball (0 : E3) 1) (U b ∩ Metric.ball (0 : E3) 1)
    rw [hU_inter a, hU_inter b]
    refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
    exact Set.disjoint_left.mp (hpack.2 (hidx_inj.ne hab)) hy1.1 hy2.1
  have hsum_le1 := sum_coneFraction_le_one (Finset.univ : Finset (Option F)) U hU_open hU_pd
  rw [Fintype.sum_option] at hsum_le1
  have hV₀_cone : coneFraction V₀ = vertexSolidFraction :=
    coneFraction_openVertexCone (isTetrahedralTriple_tetVertexOthers hvj l)
  have hW_sum : (F.card : ℝ) * wedgeSurfaceLower (globalVertexExclusion / R) ≤
      ∑ x : F, coneFraction (W_of x) := by
    calc (F.card : ℝ) * wedgeSurfaceLower (globalVertexExclusion / R)
        = ∑ _x : F, wedgeSurfaceLower (globalVertexExclusion / R) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x : F, coneFraction (W_of x) :=
            Finset.sum_le_sum fun x _ => hW_cone x
  have htot : vertexSolidFraction +
      (F.card : ℝ) * wedgeSurfaceLower (globalVertexExclusion / R) ≤ 1 := by
    dsimp [U] at hsum_le1
    change coneFraction V₀ + ∑ x : F, coneFraction (W_of x) ≤ 1 at hsum_le1
    linarith
  have hcert := cert_global_vertex_count
  change 1 < vertexSolidFraction + 7 * wedgeSurfaceLower (globalVertexExclusion / R) at hcert
  have hw_pos : 0 < wedgeSurfaceLower (globalVertexExclusion / R) := by
    linarith [vertexSolidFraction_lt_one]
  by_contra hgt
  push Not at hgt
  have h7 : (7 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hgt
  nlinarith

/-- For any point `x ∈ E3`, at most `6` tetrahedra `i ∈ F` can have a trimmed edge point within
distance `globalBallRadius` of `x`. -/
private lemma card_overlap_at_point_le_6 {ι : Type*} [DecidableEq ι] {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) (x : E3) (F : Finset ι)
    (hhit : ∀ i ∈ F, ∃ e : Fin 6, ∃ t ∈ Icc globalEdgeTrim (1 - globalEdgeTrim),
      dist x (tetEdgePoint (packVertices hpack i) e t) < globalBallRadius) :
    F.card ≤ 6 := by
  by_cases hne : F.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨e₀, t₀, ht₀, hdist₀⟩ := hhit i₀ hi₀
    let p₀ := tetEdgePoint (packVertices hpack i₀) e₀ t₀
    let r₀ : ℝ := 2 * globalBallRadius
    have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith [globalBallRadius_pos]
    have h2r₀ : 2 * r₀ < globalWedgeRadius := by
      dsimp [r₀]; linarith [cert_global_separations.2.2.2.2.2.1]
    let R := globalWedgeRadius - r₀
    have hR_pos : 0 < R := by dsimp [R]; linarith
    have hR_le : R ≤ globalWedgeRadius := by dsimp [R]; linarith
    let F' := F.erase i₀
    choose e_of t_of ht_of hdist_of using fun (z : F') =>
      hhit z.1 (Finset.mem_of_mem_erase z.2)
    have hW_ex : ∀ z : F', ∃ W : Set E3,
        IsOpen W ∧
        W ∩ Metric.ball (0 : E3) 1 =
          ((fun y : E3 => p₀ + R • y) ⁻¹' interior (T z.1)) ∩ Metric.ball (0 : E3) 1 ∧
        wedgeSurfaceLower (r₀ / R) ≤ coneFraction W := by
      intro z
      rw [packVertices_eq hpack z.1]
      have hd : dist p₀ (tetEdgePoint (packVertices hpack z.1) (e_of z) (t_of z)) < r₀ := by
        have htri := dist_triangle p₀ x (tetEdgePoint (packVertices hpack z.1) (e_of z) (t_of z))
        rw [dist_comm p₀ x] at htri
        dsimp [r₀, p₀] at hdist₀ ⊢
        linarith [hdist_of z]
      exact exists_shifted_trimmedEdge_wedge (packVertices_dist hpack z.1) (e_of z) (ht_of z)
        p₀ hr₀ h2r₀ hd
    choose W_of hW_open hW_inter hW_cone using hW_ex
    let v₀ := packVertices hpack i₀
    have hv₀ := packVertices_dist hpack i₀
    let W₀ : Set E3 :=
      openWedge (tetNormal v₀ (tetEdgeDual e₀).1) (tetNormal v₀ (tetEdgeDual e₀).2) 0 0
    have hW₀_inter : W₀ ∩ Metric.ball (0 : E3) 1 =
        ((fun y : E3 => p₀ + R • y) ⁻¹' interior (T i₀)) ∩ Metric.ball (0 : E3) 1 := by
      rw [packVertices_eq hpack i₀]
      exact (preimage_trimmedEdge_interior_unitTet hv₀ e₀ ht₀ hR_pos hR_le).symm
    let U : Option F' → Set E3
      | none => W₀
      | some z => W_of z
    let idxTet : Option F' → ι
      | none => i₀
      | some z => z.1
    have hidx_inj : Function.Injective idxTet := by
      intro a b hab
      cases a with
      | none =>
          cases b with
          | none => rfl
          | some z => exact absurd hab.symm (Finset.ne_of_mem_erase z.2)
      | some y =>
          cases b with
          | none => exact absurd hab (Finset.ne_of_mem_erase y.2)
          | some z => exact congrArg some (Subtype.ext hab)
    have hU_inter : ∀ a : Option F',
        U a ∩ Metric.ball (0 : E3) 1 =
          ((fun y : E3 => p₀ + R • y) ⁻¹' interior (T (idxTet a))) ∩ Metric.ball (0 : E3) 1 := by
      intro a
      cases a with
      | none => exact hW₀_inter
      | some z => exact hW_inter z
    have hU_open : ∀ a ∈ (Finset.univ : Finset (Option F')), IsOpen (U a) := by
      intro a _
      cases a with
      | none => exact isOpen_openWedge _ _ _ _
      | some z => exact hW_open z
    have hU_pd : ((Finset.univ : Finset (Option F')) : Set (Option F')).PairwiseDisjoint
        (fun a => U a ∩ Metric.ball (0 : E3) 1) := by
      intro a _ b _ hab
      change Disjoint (U a ∩ Metric.ball (0 : E3) 1) (U b ∩ Metric.ball (0 : E3) 1)
      rw [hU_inter a, hU_inter b]
      refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
      exact Set.disjoint_left.mp (hpack.2 (hidx_inj.ne hab)) hy1.1 hy2.1
    have hsum_le1 := sum_coneFraction_le_one (Finset.univ : Finset (Option F')) U hU_open hU_pd
    rw [Fintype.sum_option] at hsum_le1
    have hW₀_cone : coneFraction W₀ = dihedralAlpha :=
      coneFraction_openWedge_zero (isTetrahedralPair_tetEdgeDual hv₀ e₀)
    have hW_sum : (F'.card : ℝ) * wedgeSurfaceLower (r₀ / R) ≤
        ∑ z : F', coneFraction (W_of z) := by
      calc (F'.card : ℝ) * wedgeSurfaceLower (r₀ / R)
          = ∑ _z : F', wedgeSurfaceLower (r₀ / R) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z : F', coneFraction (W_of z) :=
              Finset.sum_le_sum fun z _ => hW_cone z
    have htot : dihedralAlpha + (F'.card : ℝ) * wedgeSurfaceLower (r₀ / R) ≤ 1 := by
      dsimp [U] at hsum_le1
      change coneFraction W₀ + ∑ z : F', coneFraction (W_of z) ≤ 1 at hsum_le1
      linarith
    have hcert := cert_global_overlap_count
    change 1 < dihedralAlpha + 6 * wedgeSurfaceLower (r₀ / R) at hcert
    have hw_pos : 0 < wedgeSurfaceLower (r₀ / R) := by
      linarith [dihedralAlpha_lt_one]
    have hF'_le5 : F'.card ≤ 5 := by
      by_contra hgt
      push Not at hgt
      have h6 : (6 : ℝ) ≤ (F'.card : ℝ) := by exact_mod_cast hgt
      nlinarith
    have hcard_eq : F'.card + 1 = F.card := Finset.card_erase_add_one hi₀
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

/-! ## Abstract Finite-Window Void-Transfer Inequality for Unit Packings -/

/-- Nonnegative boundary-shell constant in the finite-window void-transfer inequality. -/
private noncomputable def globalShellCoeff : ℝ :=
  6 * √2 * (localVoidFraction * (4 * Real.pi / 3) * globalBallRadius ^ 3) *
    (globalGoodLength + 48 * globalVertexExclusion) / (12 * globalBallRadius)

private lemma globalShellCoeff_nonneg : 0 ≤ globalShellCoeff := by
  unfold globalShellCoeff localVoidFraction globalBallRadius
  have hg := cert_global_good_length_ge
  have hv := globalVertexExclusion_pos
  have hpi := Real.pi_pos
  positivity

/-- **Universal Finite-Window Void-Transfer Lemma (`a = 1`)**: For any measurable window `W` with
inner core `W_in` (`1`-neighborhood inside `W`) and boundary shell `W_shell` covering all unit
tetrahedra meeting `W` that are not contained in `W_in`,
`(1 + b) * volume(packingUnion T ∩ W) ≤ volume(W) + globalShellCoeff * volume(W_shell)`. -/
private theorem unitPacking_window_bound {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T)
    {W W_in W_shell : Set E3}
    (hWm : MeasurableSet W) (hW_fin : volume W ≠ ⊤)
    (hW_bdd : ∃ c₀ R₀, 0 ≤ R₀ ∧ W ⊆ Metric.closedBall c₀ R₀)
    (hWshell_fin : volume W_shell ≠ ⊤)
    (hWin_ball : ∀ x ∈ W_in, Metric.ball x 1 ⊆ W)
    (hW_shell_cover : ∀ i : ι, (T i ∩ W).Nonempty → ¬ (T i ⊆ W_in) → T i ⊆ W_shell) :
    let b := localVoidFraction * globalGoodLength * (4 * Real.pi / 3) * globalBallRadius ^ 3 /
      (12 * globalBallRadius * (1 / (6 * √2)))
    (1 + b) * (volume (packingUnion T ∩ W)).toReal ≤
      (volume W).toReal + globalShellCoeff * (volume W_shell).toReal := by
  classical
  intro b
  rcases hW_bdd with ⟨c₀, R₀, hR₀, hW_sub_B⟩
  have hS_fin : {i : ι | (T i ∩ W).Nonempty}.Finite :=
    finite_indices_meeting_bounded hpack hR₀ hW_sub_B
  let F_meet : Finset ι := hS_fin.toFinset
  have hmem_Fmeet : ∀ i : ι, i ∈ F_meet ↔ (T i ∩ W).Nonempty :=
    fun i => hS_fin.mem_toFinset
  let F_in : Finset ι := F_meet.filter fun i => T i ⊆ W_in
  let F_bd : Finset ι := F_meet \ F_in
  have hF_card_split : (F_meet.card : ℝ) = (F_in.card : ℝ) + (F_bd.card : ℝ) := by
    have hsub : F_in ⊆ F_meet := Finset.filter_subset _ _
    have hnat : F_in.card + F_bd.card = F_meet.card := by
      dsimp [F_bd]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      have := Finset.card_le_card hsub
      omega
    exact_mod_cast hnat.symm
  -- Shell cardinality bound
  have hFbd_sub_shell : ∀ i ∈ F_bd, T i ⊆ W_shell := by
    intro i hi
    have hi_m : i ∈ F_meet := (Finset.mem_sdiff.mp hi).1
    have hi_notin : i ∉ F_in := (Finset.mem_sdiff.mp hi).2
    have hnot_sub : ¬ (T i ⊆ W_in) := by
      intro hsub
      exact hi_notin (Finset.mem_filter.mpr ⟨hi_m, hsub⟩)
    exact hW_shell_cover i ((hmem_Fmeet i).mp hi_m) hnot_sub
  have hFbd_card_le : (F_bd.card : ℝ) ≤ 6 * √2 * (volume W_shell).toReal := by
    have hvol := card_mul_tetVol_le_volume hpack F_bd hWshell_fin hFbd_sub_shell
    have hs_pos : (0 : ℝ) < 6 * √2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hvol hs_pos.le
    have hlhs : 6 * √2 * ((F_bd.card : ℝ) * (1 / (6 * √2))) = (F_bd.card : ℝ) := by
      field_simp [hs_pos.ne']
    rwa [hlhs] at hmul
  -- Finite representation of packingUnion T ∩ W
  let U_fin : Set E3 := ⋃ i ∈ F_meet, T i
  have hUfin_m : MeasurableSet U_fin :=
    Finset.measurableSet_biUnion F_meet fun i _ => measurableSet_packTet hpack i
  have hpack_inter_eq : packingUnion T ∩ W = U_fin ∩ W := by
    ext x
    simp only [packingUnion, U_fin, mem_inter_iff, mem_iUnion]
    refine and_congr_left fun hxW => ?_
    constructor
    · rintro ⟨i, hxi⟩
      exact ⟨i, (hmem_Fmeet i).mpr ⟨x, hxi, hxW⟩, hxi⟩
    · rintro ⟨i, _, hxi⟩
      exact ⟨i, hxi⟩
  let V_void : Set E3 := W \ U_fin
  have hVvoid_m : MeasurableSet V_void := hWm.diff hUfin_m
  have hVvoid_fin : volume V_void ≠ ⊤ :=
    ne_top_of_le_ne_top hW_fin (measure_mono sdiff_subset)
  have hpack_fin : volume (packingUnion T ∩ W) ≠ ⊤ :=
    ne_top_of_le_ne_top hW_fin (measure_mono inter_subset_right)
  have hVvoid_add : (volume (packingUnion T ∩ W)).toReal + (volume V_void).toReal =
      (volume W).toReal := by
    rw [hpack_inter_eq]
    have heq := measure_inter_add_sdiff (μ := volume) W hUfin_m
    have h1 : volume (W ∩ U_fin) = volume (U_fin ∩ W) := by rw [inter_comm]
    rw [h1] at heq
    have h1_fin : volume (U_fin ∩ W) ≠ ⊤ := by rwa [← hpack_inter_eq]
    rw [← ENNReal.toReal_add h1_fin hVvoid_fin, heq]
  have hVpack_le_card :
      6 * √2 * (volume (packingUnion T ∩ W)).toReal - (F_bd.card : ℝ) ≤ (F_in.card : ℝ) := by
    have hle_U : volume (packingUnion T ∩ W) ≤ ∑ i ∈ F_meet, volume (T i) := by
      rw [hpack_inter_eq]
      exact (measure_mono inter_subset_left).trans (measure_biUnion_finset_le F_meet T)
    have hper : ∀ i ∈ F_meet, volume (T i) = ENNReal.ofReal (1 / (6 * √2)) :=
      fun i _ => (hpack.1 i).volume_unit
    rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul] at hle_U
    have hrhs_eq : (F_meet.card : ENNReal) * ENNReal.ofReal (1 / (6 * √2)) =
        ENNReal.ofReal ((F_meet.card : ℝ) * (1 / (6 * √2))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [hrhs_eq] at hle_U
    have hreal : (volume (packingUnion T ∩ W)).toReal ≤ (F_meet.card : ℝ) * (1 / (6 * √2)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_U
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hs_pos : (0 : ℝ) < 6 * √2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hreal hs_pos.le
    have hrhs_c : 6 * √2 * ((F_meet.card : ℝ) * (1 / (6 * √2))) = (F_meet.card : ℝ) := by
      field_simp [hs_pos.ne']
    rw [hrhs_c, hF_card_split] at hmul
    linarith
  -- Good parameter sets along trimmed edges of i ∈ F_in
  let I_trim : Set ℝ := Icc globalEdgeTrim (1 - globalEdgeTrim)
  have htrim_len : 0 < 1 - 2 * globalEdgeTrim := by
    have := cert_global_separations; linarith
  have hvol_Itrim : (volume I_trim).toReal = 1 - 2 * globalEdgeTrim := by
    dsimp [I_trim]
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  let badParam (i : ι) (e : Fin 6) (j : ι) (l : Fin 4) : Set ℝ :=
    I_trim ∩ {t : ℝ | dist (packVertices hpack j l)
      (tetEdgePoint (packVertices hpack i) e t) < globalVertexExclusion}
  have hbad_m : ∀ i e j l, MeasurableSet (badParam i e j l) := by
    intro i e j l
    refine measurableSet_Icc.inter (IsOpen.measurableSet ?_)
    have hcont : Continuous fun t : ℝ =>
        dist (packVertices hpack j l) (tetEdgePoint (packVertices hpack i) e t) := by
      unfold tetEdgePoint
      exact continuous_const.dist
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    exact isOpen_lt hcont continuous_const
  let goodParam (i : ι) (e : Fin 6) : Set ℝ :=
    I_trim \ (⋃ j ∈ F_meet, ⋃ l : Fin 4, badParam i e j l)
  have hgood_m : ∀ i e, MeasurableSet (goodParam i e) := by
    intro i e
    refine measurableSet_Icc.diff ?_
    exact Finset.measurableSet_biUnion F_meet fun j _ =>
      MeasurableSet.iUnion fun l => hbad_m i e j l
  -- Every t ∈ goodParam i e (for i ∈ F_in) is good against ALL k : ι in the packing
  have hgood_all : ∀ {i : ι}, i ∈ F_in → ∀ (e : Fin 6) {t : ℝ}, t ∈ goodParam i e →
      ∀ (k : ι) (l : Fin 4),
        globalVertexExclusion ≤ dist (tetEdgePoint (packVertices hpack i) e t)
          (packVertices hpack k l) := by
    intro i hi e t ht k l
    rcases ht with ⟨ht_trim, ht_notbad⟩
    by_contra hlt
    push Not at hlt
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      have := cert_global_separations
      exact ⟨by linarith [ht_trim.1], by linarith [ht_trim.2]⟩
    have hp_in_Ti : tetEdgePoint (packVertices hpack i) e t ∈ T i := by
      rw [packVertices_eq hpack i]
      exact tetEdgePoint_mem_unitTet _ e ht01
    have hp_in_Win : tetEdgePoint (packVertices hpack i) e t ∈ W_in :=
      (Finset.mem_filter.mp hi).2 hp_in_Ti
    have hvk_in_W : packVertices hpack k l ∈ W := by
      apply hWin_ball _ hp_in_Win
      rw [Metric.mem_ball]
      exact lt_trans (by rwa [dist_comm]) globalVertexExclusion_lt_one
    have hvk_in_Tk : packVertices hpack k l ∈ T k := by
      rw [packVertices_eq hpack k]
      exact subset_convexHull ℝ _ (Set.mem_range_self l)
    have hk_meet : k ∈ F_meet := (hmem_Fmeet k).mpr ⟨_, hvk_in_Tk, hvk_in_W⟩
    apply ht_notbad
    refine mem_iUnion₂.mpr ⟨k, hk_meet, mem_iUnion.mpr ⟨l, ht_trim, ?_⟩⟩
    show dist (packVertices hpack k l) (tetEdgePoint (packVertices hpack i) e t) <
      globalVertexExclusion
    rwa [dist_comm]
  -- Bound on total bad parameter length for fixed (j, l) across all i ∈ F_in, e : Fin 6
  have hbad_per_vertex : ∀ (j : ι) (l : Fin 4),
      (∑ i ∈ F_in, ∑ e : Fin 6, (volume (badParam i e j l)).toReal) ≤
        12 * globalVertexExclusion := by
    intro j l
    have hper_i_edge : ∀ i ∈ F_in,
        (∑ e : Fin 6, (volume (badParam i e j l)).toReal) ≤
          if (∃ e : Fin 6, (badParam i e j l).Nonempty) then 2 * globalVertexExclusion else 0 := by
      intro i _
      split_ifs with hex
      · obtain ⟨e₀, he₀⟩ := hex
        have hother_zero : ∀ e : Fin 6, e ≠ e₀ → (volume (badParam i e j l)).toReal = 0 := by
          intro e he_ne
          have hemp : badParam i e j l = ∅ := by
            by_contra hne_e
            rw [← Ne.eq_def, ← Set.nonempty_iff_ne_empty] at hne_e
            obtain ⟨t₁, ht₁_tr, ht₁_d⟩ := he₀
            obtain ⟨t₂, ht₂_tr, ht₂_d⟩ := hne_e
            have h1d : dist (packVertices hpack j l)
                (tetEdgePoint (packVertices hpack i) e₀ t₁) < globalVertexExclusion := ht₁_d
            have h2d : dist (packVertices hpack j l)
                (tetEdgePoint (packVertices hpack i) e t₂) < globalVertexExclusion := ht₂_d
            have hge := dist_tetEdgePoint_distinct (packVertices_dist hpack i) he_ne.symm ht₁_tr ht₂_tr
            have htri := dist_triangle (tetEdgePoint (packVertices hpack i) e₀ t₁)
              (packVertices hpack j l) (tetEdgePoint (packVertices hpack i) e t₂)
            rw [dist_comm _ (packVertices hpack j l)] at htri
            linarith [cert_global_separations.2.2.1]
          rw [hemp, measure_empty, ENNReal.toReal_zero]
        rw [Finset.sum_eq_single e₀ (fun e _ he => hother_zero e he)
          (fun h => absurd (Finset.mem_univ e₀) h)]
        have hvol_le : volume (badParam i e₀ j l) ≤ ENNReal.ofReal (2 * globalVertexExclusion) := by
          refine volume_real_le_of_diam_le ?_ (by linarith [globalVertexExclusion_pos]) ?_
          · intro t ht
            have := cert_global_separations
            exact ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
          · intro t₁ ht₁ t₂ ht₂
            have h1d : dist (packVertices hpack j l)
                (tetEdgePoint (packVertices hpack i) e₀ t₁) < globalVertexExclusion := ht₁.2
            have h2d : dist (packVertices hpack j l)
                (tetEdgePoint (packVertices hpack i) e₀ t₂) < globalVertexExclusion := ht₂.2
            rw [← dist_tetEdgePoint_same (packVertices_dist hpack i) e₀ t₁ t₂]
            have htri := dist_triangle (tetEdgePoint (packVertices hpack i) e₀ t₁)
              (packVertices hpack j l) (tetEdgePoint (packVertices hpack i) e₀ t₂)
            rw [dist_comm _ (packVertices hpack j l)] at htri
            linarith
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
        rwa [ENNReal.toReal_ofReal (by linarith [globalVertexExclusion_pos])] at this
      ·
        refine le_of_eq (Finset.sum_eq_zero fun e _ => ?_)
        have hemp : badParam i e j l = ∅ := by
          by_contra hne_e
          rw [← Ne.eq_def, ← Set.nonempty_iff_ne_empty] at hne_e
          exact hex ⟨e, hne_e⟩
        rw [hemp, measure_empty, ENNReal.toReal_zero]
    let F_hit_v := F_in.filter fun i => ∃ e : Fin 6, (badParam i e j l).Nonempty
    have hcard6 : F_hit_v.card ≤ 6 := by
      refine card_near_vertex_le_6 hpack j l F_hit_v fun i hi => ?_
      obtain ⟨_, e, t, ht_tr, htd⟩ := Finset.mem_filter.mp hi
      exact ⟨e, t, ht_tr, htd⟩
    calc (∑ i ∈ F_in, ∑ e : Fin 6, (volume (badParam i e j l)).toReal)
        ≤ ∑ i ∈ F_in,
            (if (∃ e : Fin 6, (badParam i e j l).Nonempty)
             then 2 * globalVertexExclusion else 0) :=
          Finset.sum_le_sum hper_i_edge
      _ = (F_hit_v.card : ℝ) * (2 * globalVertexExclusion) := by
          rw [← Finset.sum_filter]
          simp [F_hit_v, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * (2 * globalVertexExclusion) := by
          have h6 : (F_hit_v.card : ℝ) ≤ 6 := by exact_mod_cast hcard6
          nlinarith [globalVertexExclusion_pos]
      _ = 12 * globalVertexExclusion := by ring
  -- Total good parameter length lower bound
  have hgood_len_ge :
      globalGoodLength * (F_in.card : ℝ) - 48 * globalVertexExclusion * (F_bd.card : ℝ) ≤
        ∑ i ∈ F_in, ∑ e : Fin 6, (volume (goodParam i e)).toReal := by
    have hper_ie : ∀ i ∈ F_in, ∀ e : Fin 6,
        (1 - 2 * globalEdgeTrim) -
          (∑ j ∈ F_meet, ∑ l : Fin 4, (volume (badParam i e j l)).toReal) ≤
          (volume (goodParam i e)).toReal := by
      intro i _ e
      let B_ie := ⋃ j ∈ F_meet, ⋃ l : Fin 4, badParam i e j l
      have hB_sub : B_ie ⊆ I_trim := by
        intro t ht
        rcases mem_iUnion₂.mp ht with ⟨j, _, htl⟩
        rcases mem_iUnion.mp htl with ⟨l, htb⟩
        exact htb.1
      have hI_fin : volume I_trim ≠ ⊤ := by
        dsimp [I_trim]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hB_fin : volume B_ie ≠ ⊤ := ne_top_of_le_ne_top hI_fin (measure_mono hB_sub)
      have hgood_fin : volume (goodParam i e) ≠ ⊤ :=
        ne_top_of_le_ne_top hI_fin (measure_mono sdiff_subset)
      have hB_m : MeasurableSet B_ie :=
        Finset.measurableSet_biUnion F_meet fun j _ =>
          MeasurableSet.iUnion fun l => hbad_m i e j l
      have hadd : (volume B_ie).toReal + (volume (goodParam i e)).toReal =
          1 - 2 * globalEdgeTrim := by
        have hu := measure_inter_add_sdiff (μ := volume) I_trim hB_m
        rw [inter_eq_right.mpr hB_sub] at hu
        change volume B_ie + volume (goodParam i e) = volume I_trim at hu
        rw [← ENNReal.toReal_add hB_fin hgood_fin, hu, hvol_Itrim]
      have hB_le : (volume B_ie).toReal ≤
          ∑ j ∈ F_meet, ∑ l : Fin 4, (volume (badParam i e j l)).toReal := by
        have h1 : volume B_ie ≤ ∑ j ∈ F_meet, ∑ l : Fin 4, volume (badParam i e j l) := by
          refine (measure_biUnion_finset_le F_meet _).trans ?_
          exact Finset.sum_le_sum fun j _ => measure_iUnion_fintype_le volume _
        have hbad_fin : ∀ j l, volume (badParam i e j l) ≠ ⊤ :=
          fun j l => ne_top_of_le_ne_top hI_fin (measure_mono inter_subset_left)
        have hsum_fin : (∑ j ∈ F_meet, ∑ l : Fin 4, volume (badParam i e j l)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun j _ => ENNReal.sum_ne_top.mpr fun l _ => hbad_fin j l
        have h2 := ENNReal.toReal_mono hsum_fin h1
        rw [ENNReal.toReal_sum (fun j _ => ENNReal.sum_ne_top.mpr fun l _ => hbad_fin j l)] at h2
        refine h2.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        exact ENNReal.toReal_sum (fun l _ => hbad_fin j l)
      linarith
    have hsum1 :
        ∑ i ∈ F_in, ∑ e : Fin 6,
          ((1 - 2 * globalEdgeTrim) -
            (∑ j ∈ F_meet, ∑ l : Fin 4, (volume (badParam i e j l)).toReal)) ≤
        ∑ i ∈ F_in, ∑ e : Fin 6, (volume (goodParam i e)).toReal :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun e _ => hper_ie i hi e
    have hbad_tot :
        (∑ i ∈ F_in, ∑ e : Fin 6, ∑ j ∈ F_meet, ∑ l : Fin 4,
          (volume (badParam i e j l)).toReal) ≤
        48 * globalVertexExclusion * (F_meet.card : ℝ) := by
      have hswap4 :
          (∑ i ∈ F_in, ∑ e : Fin 6, ∑ j ∈ F_meet, ∑ l : Fin 4,
            (volume (badParam i e j l)).toReal) =
          ∑ j ∈ F_meet, ∑ l : Fin 4, ∑ i ∈ F_in, ∑ e : Fin 6,
            (volume (badParam i e j l)).toReal := by
        calc (∑ i ∈ F_in, ∑ e : Fin 6, ∑ j ∈ F_meet, ∑ l : Fin 4,
                (volume (badParam i e j l)).toReal)
            = ∑ i ∈ F_in, ∑ j ∈ F_meet, ∑ e : Fin 6, ∑ l : Fin 4,
                (volume (badParam i e j l)).toReal :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ j ∈ F_meet, ∑ i ∈ F_in, ∑ l : Fin 4, ∑ e : Fin 6,
                (volume (badParam i e j l)).toReal := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ j ∈ F_meet, ∑ l : Fin 4, ∑ i ∈ F_in, ∑ e : Fin 6,
                (volume (badParam i e j l)).toReal :=
              Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [hswap4]
      calc (∑ j ∈ F_meet, ∑ l : Fin 4, ∑ i ∈ F_in, ∑ e : Fin 6,
              (volume (badParam i e j l)).toReal)
          ≤ ∑ _j ∈ F_meet, ∑ _l : Fin 4, (12 * globalVertexExclusion) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hbad_per_vertex j l
        _ = 48 * globalVertexExclusion * (F_meet.card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hlhs_expand :
        (∑ i ∈ F_in, ∑ e : Fin 6,
          ((1 - 2 * globalEdgeTrim) -
            (∑ j ∈ F_meet, ∑ l : Fin 4, (volume (badParam i e j l)).toReal))) =
        6 * (1 - 2 * globalEdgeTrim) * (F_in.card : ℝ) -
          (∑ i ∈ F_in, ∑ e : Fin 6, ∑ j ∈ F_meet, ∑ l : Fin 4,
            (volume (badParam i e j l)).toReal) := by
      simp_rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hlhs_expand] at hsum1
    unfold globalGoodLength
    rw [hF_card_split] at hbad_tot
    linarith
  -- Local uncovered ball volume at every good point (i ∈ F_in, e : Fin 6, t ∈ goodParam i e)
  let c_loc : ℝ := localVoidFraction * (4 * Real.pi / 3) * globalBallRadius ^ 3
  have hc_loc_pos : 0 < c_loc := by
    dsimp [c_loc]; unfold localVoidFraction globalBallRadius
    have := Real.pi_pos; positivity
  have hlocal_ball : ∀ {i : ι}, i ∈ F_in → ∀ (e : Fin 6) {t : ℝ}, t ∈ goodParam i e →
      ENNReal.ofReal c_loc ≤
        volume (V_void ∩ Metric.ball (tetEdgePoint (packVertices hpack i) e t) globalBallRadius) := by
    intro i hi e t ht
    let p := tetEdgePoint (packVertices hpack i) e t
    let u := globalBallRadius
    have hu_pos : 0 < u := globalBallRadius_pos
    have hu_le_R : u ≤ globalWedgeRadius := by
      dsimp [u]; linarith [cert_global_separations.2.2.2.2.2.1, hu_pos]
    have hu3 : 3 * u ≤ √(2 / 3) := (cert_global_separations.2.2.2.2.2.2).le
    have ht_trim : t ∈ I_trim := ht.1
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      have := cert_global_separations
      exact ⟨by linarith [ht_trim.1], by linarith [ht_trim.2]⟩
    have hp_in_Win : p ∈ W_in := by
      apply (Finset.mem_filter.mp hi).2
      rw [packVertices_eq hpack i]
      exact tetEdgePoint_mem_unitTet _ e ht01
    have hball_sub_W : Metric.ball p u ⊆ W :=
      (Metric.ball_subset_ball globalBallRadius_lt_one.le).trans (hWin_ball p hp_in_Win)
    have hi_meet : i ∈ F_meet := (Finset.mem_filter.mp hi).1
    let F_other := F_meet.erase i
    let M := F_other.card
    let idx_other : Fin M ≃ F_other := F_other.equivFin.symm
    -- Central wedge from i
    let vi := packVertices hpack i
    have hvi := packVertices_dist hpack i
    let n₀₁ := tetNormal vi (tetEdgeDual e).1
    let n₀₂ := tetNormal vi (tetEdgeDual e).2
    have h₀_pair : IsTetrahedralPair n₀₁ n₀₂ := isTetrahedralPair_tetEdgeDual hvi e
    have hcentral_eq :
        ((fun y : E3 => p + u • y) ⁻¹' interior (T i)) ∩ Metric.ball (0 : E3) 1 =
          openWedge n₀₁ n₀₂ 0 0 ∩ Metric.ball (0 : E3) 1 := by
      rw [packVertices_eq hpack i]
      exact preimage_trimmedEdge_interior_unitTet hvi e ht_trim hu_pos hu_le_R
    -- Neighbor LocalSlots for m : Fin M
    have hslot_ex : ∀ m : Fin M, ∃ S : LocalSlot,
        S.toSet ∩ Metric.ball (0 : E3) 1 =
          ((fun y : E3 => p + u • y) ⁻¹' interior (T (idx_other m).1)) ∩ Metric.ball (0 : E3) 1 := by
      intro m
      let k := (idx_other m).1
      have hki : k ≠ i := Finset.ne_of_mem_erase (idx_other m).2
      have hp_out : p ∉ interior (T k) := by
        have hdisj : Disjoint (interior (T i)) (interior (T k)) := hpack.2 hki.symm
        rw [packVertices_eq hpack i] at hdisj
        exact notMem_open_of_disjoint_interior_trimmedEdge hvi e ht_trim isOpen_interior hdisj
      have hgood_k : ∀ l : Fin 4, 3 * u / √2 ≤ dist p (packVertices hpack k l) :=
        fun l => hgood_all hi e ht k l
      rw [packVertices_eq hpack k] at hp_out ⊢
      exact exists_localSlot_of_not_near_vertices (packVertices_dist hpack k) hu_pos hu3
        hp_out hgood_k
    choose S_of hS_eq using hslot_ex
    let K_loc : LocalConfig 0 M :=
      { n₀₁ := n₀₁
        n₀₂ := n₀₂
        h₀ := h₀_pair
        caps := fun x => x.elim0
        hcaps := fun x => x.elim0
        wedges := S_of
        disj_caps_central := fun x => x.elim0
        disj_wedges_central := by
          intro m
          rw [hS_eq m, ← hcentral_eq]
          refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
          have hne_ki : (idx_other m).1 ≠ i := Finset.ne_of_mem_erase (idx_other m).2
          exact Set.disjoint_left.mp (hpack.2 hne_ki) hy1.1 hy2.1
        disj_caps := fun x => x.elim0
        disj_wedges := by
          intro m₁ m₂ hm
          rw [hS_eq m₁, hS_eq m₂]
          refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
          have hne_k : (idx_other m₁).1 ≠ (idx_other m₂).1 :=
            fun heq => hm (idx_other.injective (Subtype.ext heq))
          exact Set.disjoint_left.mp (hpack.2 hne_k) hy1.1 hy2.1
        disj_cap_wedge := fun x => x.elim0 }
    have hvoid_frac : localVoidFraction ≤ K_loc.uncoveredFraction :=
      K_loc.localVoidFraction_le_uncoveredFraction
    -- Relate volume (V_void ∩ Metric.ball p u) to K_loc.uncoveredFraction
    have hVvoid_ball : V_void ∩ Metric.ball p u = Metric.ball p u \ U_fin := by
      ext x
      simp only [V_void, mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨_, hx2⟩, hxB⟩ => ⟨hxB, hx2⟩,
        fun ⟨hxB, hx2⟩ => ⟨⟨hball_sub_W hxB, hx2⟩, hxB⟩⟩
    have hball_vol : (volume (Metric.ball p u)).toReal = 4 * Real.pi / 3 * u ^ 3 := by
      rw [volume_ball_3 p hu_pos.le, ENNReal.toReal_ofReal (by positivity)]
    have hball_fin : volume (Metric.ball p u) ≠ ⊤ := by
      rw [volume_ball_3 p hu_pos.le]; exact ENNReal.ofReal_ne_top
    have hU_inter_ball_add :
        (volume (U_fin ∩ Metric.ball p u)).toReal +
          (volume (V_void ∩ Metric.ball p u)).toReal = 4 * Real.pi / 3 * u ^ 3 := by
      rw [hVvoid_ball]
      have hu_add := measure_inter_add_sdiff (μ := volume) (Metric.ball p u) hUfin_m
      rw [inter_comm] at hu_add
      have h1_fin : volume (U_fin ∩ Metric.ball p u) ≠ ⊤ :=
        ne_top_of_le_ne_top hball_fin (measure_mono inter_subset_right)
      have h2_fin : volume (Metric.ball p u \ U_fin) ≠ ⊤ :=
        ne_top_of_le_ne_top hball_fin (measure_mono sdiff_subset)
      rw [← ENNReal.toReal_add h1_fin h2_fin, hu_add, hball_vol]
    -- Bound volume (U_fin ∩ Metric.ball p u) by interior sum
    have hU_le_int :
        volume (U_fin ∩ Metric.ball p u) ≤
          ∑ k ∈ F_meet, volume (interior (T k) ∩ Metric.ball p u) := by
      have hsub_union : U_fin ∩ Metric.ball p u ⊆
          (⋃ k ∈ F_meet, interior (T k) ∩ Metric.ball p u) ∪
            (⋃ k ∈ F_meet, T k \ interior (T k)) := by
        intro x ⟨hxU, hxB⟩
        rcases mem_iUnion₂.mp hxU with ⟨k, hk, hxk⟩
        by_cases hx_int : x ∈ interior (T k)
        · exact mem_union_left _ (mem_iUnion₂.mpr ⟨k, hk, hx_int, hxB⟩)
        · exact mem_union_right _ (mem_iUnion₂.mpr ⟨k, hk, hxk, hx_int⟩)
      have hbd_null : volume (⋃ k ∈ F_meet, T k \ interior (T k)) = 0 :=
        (measure_biUnion_finset_le F_meet _).trans_eq
          (Finset.sum_eq_zero fun k _ => volume_boundary_packTet_zero hpack k) |>.antisymm
          bot_le
      calc volume (U_fin ∩ Metric.ball p u)
          ≤ volume ((⋃ k ∈ F_meet, interior (T k) ∩ Metric.ball p u) ∪
              (⋃ k ∈ F_meet, T k \ interior (T k))) := measure_mono hsub_union
        _ ≤ volume (⋃ k ∈ F_meet, interior (T k) ∩ Metric.ball p u) +
              volume (⋃ k ∈ F_meet, T k \ interior (T k)) := measure_union_le _ _
        _ = volume (⋃ k ∈ F_meet, interior (T k) ∩ Metric.ball p u) := by
              rw [hbd_null, add_zero]
        _ ≤ ∑ k ∈ F_meet, volume (interior (T k) ∩ Metric.ball p u) :=
              measure_biUnion_finset_le F_meet _
    have hint_fin : ∀ k : ι, volume (interior (T k) ∩ Metric.ball p u) ≠ ⊤ :=
      fun _ => ne_top_of_le_ne_top hball_fin (measure_mono inter_subset_right)
    have hU_real_le :
        (volume (U_fin ∩ Metric.ball p u)).toReal ≤
          ∑ k ∈ F_meet, (volume (interior (T k) ∩ Metric.ball p u)).toReal := by
      have hsum_fin : (∑ k ∈ F_meet, volume (interior (T k) ∩ Metric.ball p u)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun k _ => hint_fin k
      have h1 := ENNReal.toReal_mono hsum_fin hU_le_int
      rwa [ENNReal.toReal_sum (fun k _ => hint_fin k)] at h1
    have hbf_congr : ∀ {A B : Set E3},
        A ∩ Metric.ball (0 : E3) 1 = B ∩ Metric.ball (0 : E3) 1 →
        ballFraction A = ballFraction B := by
      intro A B hAB
      unfold ballFraction
      rw [hAB]
    have hsum_eq_K :
        (∑ k ∈ F_meet, (volume (interior (T k) ∩ Metric.ball p u)).toReal) =
          (4 * Real.pi / 3 * u ^ 3) *
            (dihedralAlpha + ∑ m : Fin M, ballFraction (S_of m).toSet) := by
      rw [← Finset.add_sum_erase F_meet _ hi_meet]
      have hi_term :
          (volume (interior (T i) ∩ Metric.ball p u)).toReal =
            (4 * Real.pi / 3 * u ^ 3) * dihedralAlpha := by
        rw [volume_inter_ball_eq_ballFraction (interior (T i)) p hu_pos,
          hbf_congr hcentral_eq, ballFraction_openWedge_zero h₀_pair]
      have hother_sum :
          (∑ k ∈ F_other, (volume (interior (T k) ∩ Metric.ball p u)).toReal) =
            (4 * Real.pi / 3 * u ^ 3) * ∑ m : Fin M, ballFraction (S_of m).toSet := by
        have hattach : (∑ k ∈ F_other, (volume (interior (T k) ∩ Metric.ball p u)).toReal) =
            ∑ k : F_other, (volume (interior (T k.1) ∩ Metric.ball p u)).toReal :=
          (Finset.sum_coe_sort F_other _).symm
        rw [hattach, ← Equiv.sum_comp idx_other, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [volume_inter_ball_eq_ballFraction (interior (T (idx_other m).1)) p hu_pos,
          hbf_congr (hS_eq m).symm]
      change (volume (interior (T i) ∩ Metric.ball p u)).toReal +
        (∑ k ∈ F_other, (volume (interior (T k) ∩ Metric.ball p u)).toReal) = _
      rw [hi_term, hother_sum]; ring
    have huncov_real :
        c_loc ≤ (volume (V_void ∩ Metric.ball p u)).toReal := by
      have hK_def : K_loc.uncoveredFraction =
          1 - (dihedralAlpha + ∑ m : Fin M, ballFraction (S_of m).toSet) := by
        unfold LocalConfig.uncoveredFraction
        dsimp [K_loc]; simp
      have hBpos : 0 < 4 * Real.pi / 3 * u ^ 3 := by
        have := Real.pi_pos; positivity
      have h1 : (4 * Real.pi / 3 * u ^ 3) * K_loc.uncoveredFraction ≤
          (volume (V_void ∩ Metric.ball p u)).toReal := by
        rw [hK_def]
        nlinarith [hU_inter_ball_add, hU_real_le, hsum_eq_K]
      have h2 : c_loc ≤ (4 * Real.pi / 3 * u ^ 3) * K_loc.uncoveredFraction := by
        dsimp [c_loc, u]
        have := mul_le_mul_of_nonneg_left hvoid_frac hBpos.le
        linarith
      exact h2.trans h1
    have hv_fin : volume (V_void ∩ Metric.ball p u) ≠ ⊤ :=
      ne_top_of_le_ne_top hball_fin (measure_mono inter_subset_right)
    exact (ENNReal.ofReal_le_iff_le_toReal hv_fin).mpr huncov_real
  -- Fubini / Tonelli double integration over ℝ × E3
  let E_set (i : ι) (e : Fin 6) : Set (ℝ × E3) :=
    (goodParam i e ×ˢ V_void) ∩
      {q : ℝ × E3 | dist q.2 (tetEdgePoint (packVertices hpack i) e q.1) < globalBallRadius}
  have hE_m : ∀ i e, MeasurableSet (E_set i e) := by
    intro i e
    refine ((hgood_m i e).prod hVvoid_m).inter (IsOpen.measurableSet ?_)
    have hcont : Continuous fun q : ℝ × E3 =>
        dist q.2 (tetEdgePoint (packVertices hpack i) e q.1) := by
      unfold tetEdgePoint
      exact continuous_snd.dist
        (((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_fst.smul continuous_const))
    exact isOpen_lt hcont continuous_const
  -- Lower bound on (volume.prod volume) (E_set i e) for i ∈ F_in
  have hE_lower : ∀ i ∈ F_in, ∀ e : Fin 6,
      ENNReal.ofReal c_loc * volume (goodParam i e) ≤
        (volume.prod volume) (E_set i e) := by
    intro i hi e
    rw [Measure.prod_apply (hE_m i e)]
    have hfib_ge : ∀ t : ℝ,
        (goodParam i e).indicator (fun _ => ENNReal.ofReal c_loc) t ≤
          volume (Prod.mk t ⁻¹' E_set i e) := by
      intro t
      by_cases ht : t ∈ goodParam i e
      · rw [Set.indicator_of_mem ht]
        have hslice : Prod.mk t ⁻¹' E_set i e =
            V_void ∩ Metric.ball (tetEdgePoint (packVertices hpack i) e t) globalBallRadius := by
          ext x
          simp [E_set, ht, Metric.mem_ball]
        rw [hslice]
        exact hlocal_ball hi e ht
      · rw [Set.indicator_of_notMem ht]; exact bot_le
    calc ENNReal.ofReal c_loc * volume (goodParam i e)
        = ∫⁻ t : ℝ, (goodParam i e).indicator (fun _ => ENNReal.ofReal c_loc) t ∂volume := by
            rw [lintegral_indicator (hgood_m i e), setLIntegral_const]
      _ ≤ ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' E_set i e) ∂volume :=
            lintegral_mono hfib_ge
  -- Pointwise overlap upper bound for fixed x ∈ E3
  have hoverlap_x : ∀ x : E3,
      (∑ i ∈ F_in, ∑ e : Fin 6, volume ((fun t : ℝ => (t, x)) ⁻¹' E_set i e)) ≤
        V_void.indicator (fun _ => ENNReal.ofReal (12 * globalBallRadius)) x := by
    intro x
    by_cases hxV : x ∈ V_void
    · rw [Set.indicator_of_mem hxV]
      let sliceT (i : ι) (e : Fin 6) : Set ℝ := (fun t : ℝ => (t, x)) ⁻¹' E_set i e
      have hslice_sub : ∀ i e,
          sliceT i e ⊆ I_trim ∩ {t : ℝ | dist x (tetEdgePoint (packVertices hpack i) e t) <
            globalBallRadius} := by
        intro i e t ht
        exact ⟨ht.1.1.1, ht.2⟩
      have hper_i : ∀ i ∈ F_in,
          (∑ e : Fin 6, volume (sliceT i e)) ≤
            if (∃ e : Fin 6, ∃ t ∈ I_trim,
              dist x (tetEdgePoint (packVertices hpack i) e t) < globalBallRadius)
            then ENNReal.ofReal (2 * globalBallRadius) else 0 := by
        intro i _
        split_ifs with hex
        · obtain ⟨e₀, t₀, ht₀_tr, ht₀_d⟩ := hex
          have hother0 : ∀ e : Fin 6, e ≠ e₀ → volume (sliceT i e) = 0 := by
            intro e he_ne
            have hemp : sliceT i e = ∅ := by
              by_contra hne_e
              rw [← Ne.eq_def, ← Set.nonempty_iff_ne_empty] at hne_e
              obtain ⟨t₂, ht₂⟩ := hne_e
              have ht₂' := hslice_sub i e ht₂
              have ht2d : dist x (tetEdgePoint (packVertices hpack i) e t₂) <
                  globalBallRadius := ht₂'.2
              have hge := dist_tetEdgePoint_distinct (packVertices_dist hpack i) he_ne.symm
                ht₀_tr ht₂'.1
              have htri := dist_triangle (tetEdgePoint (packVertices hpack i) e₀ t₀) x
                (tetEdgePoint (packVertices hpack i) e t₂)
              rw [dist_comm _ x] at htri
              have : 2 * globalBallRadius < globalEdgeTrim := by
                unfold globalBallRadius globalEdgeTrim; norm_num
              linarith
            rw [hemp, measure_empty]
          rw [Finset.sum_eq_single e₀ (fun e _ he => hother0 e he)
            (fun h => absurd (Finset.mem_univ e₀) h)]
          refine volume_real_le_of_diam_le ?_ (by linarith [globalBallRadius_pos]) ?_
          · intro t ht
            have ht_tr := (hslice_sub i e₀ ht).1
            have := cert_global_separations
            exact ⟨by linarith [ht_tr.1], by linarith [ht_tr.2]⟩
          · intro t₁ ht₁ t₂ ht₂
            have h1 := hslice_sub i e₀ ht₁
            have h2 := hslice_sub i e₀ ht₂
            have h1d : dist x (tetEdgePoint (packVertices hpack i) e₀ t₁) <
                globalBallRadius := h1.2
            have h2d : dist x (tetEdgePoint (packVertices hpack i) e₀ t₂) <
                globalBallRadius := h2.2
            rw [← dist_tetEdgePoint_same (packVertices_dist hpack i) e₀ t₁ t₂]
            have htri := dist_triangle (tetEdgePoint (packVertices hpack i) e₀ t₁) x
              (tetEdgePoint (packVertices hpack i) e₀ t₂)
            rw [dist_comm _ x] at htri
            linarith
        ·
          refine le_of_eq (Finset.sum_eq_zero fun e _ => ?_)
          have hemp : sliceT i e = ∅ := by
            by_contra hne_e
            rw [← Ne.eq_def, ← Set.nonempty_iff_ne_empty] at hne_e
            obtain ⟨t, ht⟩ := hne_e
            have ht' := hslice_sub i e ht
            exact hex ⟨e, t, ht'.1, ht'.2⟩
          rw [hemp, measure_empty]
      let F_hit_x := F_in.filter fun i =>
        ∃ e : Fin 6, ∃ t ∈ I_trim,
          dist x (tetEdgePoint (packVertices hpack i) e t) < globalBallRadius
      have hcard_x : F_hit_x.card ≤ 6 :=
        card_overlap_at_point_le_6 hpack x F_hit_x
          (fun i hi => (Finset.mem_filter.mp hi).2)
      calc (∑ i ∈ F_in, ∑ e : Fin 6, volume (sliceT i e))
          ≤ ∑ i ∈ F_in,
              (if (∃ e : Fin 6, ∃ t ∈ I_trim,
                dist x (tetEdgePoint (packVertices hpack i) e t) < globalBallRadius)
               then ENNReal.ofReal (2 * globalBallRadius) else 0) :=
            Finset.sum_le_sum hper_i
        _ = (F_hit_x.card : ENNReal) * ENNReal.ofReal (2 * globalBallRadius) := by
            rw [← Finset.sum_filter]
            simp [F_hit_x, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 : ENNReal) * ENNReal.ofReal (2 * globalBallRadius) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_x) bot_le
        _ = ENNReal.ofReal (12 * globalBallRadius) := by
            have h6 : (6 : ENNReal) = ENNReal.ofReal 6 := by norm_num
            rw [h6, ← ENNReal.ofReal_mul (by norm_num)]
            ring_nf
    · rw [Set.indicator_of_notMem hxV]
      refine le_of_eq (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun e _ => ?_)
      have hemp : (fun t : ℝ => (t, x)) ⁻¹' E_set i e = ∅ := by
        ext t
        simp only [mem_preimage, E_set, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
        exact fun h => hxV h.1.2
      rw [hemp, measure_empty]
  -- Combine lower and upper Fubini bounds
  have hE_sum_le :
      (∑ i ∈ F_in, ∑ e : Fin 6, ENNReal.ofReal c_loc * volume (goodParam i e)) ≤
        ENNReal.ofReal (12 * globalBallRadius) * volume V_void := by
    calc (∑ i ∈ F_in, ∑ e : Fin 6, ENNReal.ofReal c_loc * volume (goodParam i e))
        ≤ ∑ i ∈ F_in, ∑ e : Fin 6, (volume.prod volume) (E_set i e) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun e _ => hE_lower i hi e
      _ = ∑ i ∈ F_in, ∑ e : Fin 6,
            ∫⁻ x : E3, volume ((fun t : ℝ => (t, x)) ⁻¹' E_set i e) ∂volume :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ =>
            Measure.prod_apply_symm (hE_m i e)
      _ = ∫⁻ x : E3,
            (∑ i ∈ F_in, ∑ e : Fin 6,
              volume ((fun t : ℝ => (t, x)) ⁻¹' E_set i e)) ∂volume := by
          have hmeas_ie : ∀ i e,
              Measurable fun x : E3 => volume ((fun t : ℝ => (t, x)) ⁻¹' E_set i e) :=
            fun i e => measurable_measure_prodMk_right (hE_m i e)
          calc (∑ i ∈ F_in, ∑ e : Fin 6,
                  ∫⁻ x : E3, volume ((fun t : ℝ => (t, x)) ⁻¹' E_set i e) ∂volume)
              = ∑ i ∈ F_in, ∫⁻ x : E3,
                  (∑ e : Fin 6, volume ((fun t : ℝ => (t, x)) ⁻¹' E_set i e)) ∂volume :=
                Finset.sum_congr rfl fun i _ =>
                  (lintegral_finsetSum Finset.univ fun e _ => hmeas_ie i e).symm
            _ = ∫⁻ x : E3,
                  (∑ i ∈ F_in, ∑ e : Fin 6,
                    volume ((fun t : ℝ => (t, x)) ⁻¹' E_set i e)) ∂volume :=
                (lintegral_finsetSum F_in fun i _ =>
                  Finset.measurable_sum Finset.univ fun e _ => hmeas_ie i e).symm
      _ ≤ ∫⁻ x : E3,
            V_void.indicator (fun _ => ENNReal.ofReal (12 * globalBallRadius)) x ∂volume :=
          lintegral_mono hoverlap_x
      _ = ENNReal.ofReal (12 * globalBallRadius) * volume V_void := by
          rw [lintegral_indicator hVvoid_m, setLIntegral_const]
  -- Wait: check step 3 above cleanly via lintegral_finset_sum! Let's convert hE_sum_le to ℝ:
  have hreal_fubini :
      c_loc * (∑ i ∈ F_in, ∑ e : Fin 6, (volume (goodParam i e)).toReal) ≤
        12 * globalBallRadius * (volume V_void).toReal := by
    have hgood_fin : ∀ i e, volume (goodParam i e) ≠ ⊤ := by
      intro i e
      have hI_fin : volume I_trim ≠ ⊤ := by
        dsimp [I_trim]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hI_fin (measure_mono sdiff_subset)
    have hrhs_fin : ENNReal.ofReal (12 * globalBallRadius) * volume V_void ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVvoid_fin
    have hmono := ENNReal.toReal_mono hrhs_fin hE_sum_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [globalBallRadius_pos])] at hmono
    have hlhs_eq :
        (∑ i ∈ F_in, ∑ e : Fin 6, ENNReal.ofReal c_loc * volume (goodParam i e)).toReal =
          c_loc * (∑ i ∈ F_in, ∑ e : Fin 6, (volume (goodParam i e)).toReal) := by
      simp_rw [← Finset.mul_sum]
      have hsum_good_fin : (∑ i ∈ F_in, ∑ e : Fin 6, volume (goodParam i e)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun e _ => hgood_fin i e
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_loc_pos.le,
        ENNReal.toReal_sum (fun i _ => ENNReal.sum_ne_top.mpr fun e _ => hgood_fin i e)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact ENNReal.toReal_sum (fun e _ => hgood_fin i e)
    rwa [hlhs_eq] at hmono
  -- Final algebraic assembly
  have hg_pos : 0 < globalGoodLength := by linarith [cert_global_good_length_ge]
  have hu_pos : 0 < globalBallRadius := globalBallRadius_pos
  have hv_pos : 0 < globalVertexExclusion := globalVertexExclusion_pos
  have hstep1 :
      c_loc * (globalGoodLength * (6 * √2 * (volume (packingUnion T ∩ W)).toReal - (F_bd.card : ℝ)) -
        48 * globalVertexExclusion * (F_bd.card : ℝ)) ≤
      12 * globalBallRadius * ((volume W).toReal - (volume (packingUnion T ∩ W)).toReal) := by
    have h1 :
        globalGoodLength * (6 * √2 * (volume (packingUnion T ∩ W)).toReal - (F_bd.card : ℝ)) -
          48 * globalVertexExclusion * (F_bd.card : ℝ) ≤
        ∑ i ∈ F_in, ∑ e : Fin 6, (volume (goodParam i e)).toReal := by
      nlinarith [hVpack_le_card, hgood_len_ge]
    have h2 := mul_le_mul_of_nonneg_left h1 hc_loc_pos.le
    have hvv : (volume V_void).toReal =
        (volume W).toReal - (volume (packingUnion T ∩ W)).toReal := by linarith [hVvoid_add]
    rw [hvv] at hreal_fubini
    linarith [h2, hreal_fubini]
  have hb_eq :
      c_loc * globalGoodLength * (6 * √2) / (12 * globalBallRadius) = b := by
    dsimp [b, c_loc]
    have hs2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hu_pos.ne', hs2]
  have hdiv := div_le_div_of_nonneg_right hstep1 (by positivity : (0 : ℝ) ≤ 12 * globalBallRadius)
  have hrhs_div :
      12 * globalBallRadius * ((volume W).toReal - (volume (packingUnion T ∩ W)).toReal) /
        (12 * globalBallRadius) =
      (volume W).toReal - (volume (packingUnion T ∩ W)).toReal :=
    mul_div_cancel_left₀ _ (by positivity)
  rw [hrhs_div] at hdiv
  have hlhs_div :
      c_loc * (globalGoodLength * (6 * √2 * (volume (packingUnion T ∩ W)).toReal - (F_bd.card : ℝ)) -
        48 * globalVertexExclusion * (F_bd.card : ℝ)) / (12 * globalBallRadius) =
      b * (volume (packingUnion T ∩ W)).toReal -
        (c_loc * (globalGoodLength + 48 * globalVertexExclusion) / (12 * globalBallRadius)) *
          (F_bd.card : ℝ) := by
    rw [← hb_eq]
    field_simp [hu_pos.ne']
    ring
  rw [hlhs_div] at hdiv
  have hshell_term :
      (c_loc * (globalGoodLength + 48 * globalVertexExclusion) / (12 * globalBallRadius)) *
        (F_bd.card : ℝ) ≤
      globalShellCoeff * (volume W_shell).toReal := by
    unfold globalShellCoeff
    have hcoeff_nn :
        0 ≤ c_loc * (globalGoodLength + 48 * globalVertexExclusion) / (12 * globalBallRadius) := by
      positivity
    have := mul_le_mul_of_nonneg_left hFbd_card_le hcoeff_nn
    dsimp [c_loc] at this
    linarith [show (localVoidFraction * (4 * Real.pi / 3) * globalBallRadius ^ 3 *
        (globalGoodLength + 48 * globalVertexExclusion) / (12 * globalBallRadius)) *
        (6 * √2 * (volume W_shell).toReal) =
      (6 * √2 * (localVoidFraction * (4 * Real.pi / 3) * globalBallRadius ^ 3) *
        (globalGoodLength + 48 * globalVertexExclusion) / (12 * globalBallRadius)) *
        (volume W_shell).toReal by ring]
  linarith

/-! ## Uniform Finite-Window Thresholds for Cubes and Balls (`a = 1`) -/

private theorem exists_uniform_cube_threshold_unit {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (c : E3) {L : ℝ}, L₀ ≤ L →
      cubePackingDensity T c L ≤ packingDensityUpperBound := by
  let b := localVoidFraction * globalGoodLength * (4 * Real.pi / 3) * globalBallRadius ^ 3 /
    (12 * globalBallRadius * (1 / (6 * √2)))
  have hdef := cert_global_density_deficit
  change 0 < b ∧ 1 / (1 + b) < packingDensityUpperBound ∧
    packingDensityUpperBound < 1 - 1 / 1000000000000 at hdef
  have hb_pos : 0 < b := hdef.1
  let gap := packingDensityUpperBound - 1 / (1 + b)
  have hgap_pos : 0 < gap := sub_pos.mpr hdef.2.1
  let K_err := 90 * globalShellCoeff / (1 + b)
  have hK_nn : 0 ≤ K_err := by
    dsimp [K_err]; exact div_nonneg (mul_nonneg (by norm_num) globalShellCoeff_nonneg) (by linarith)
  let L₀ : ℝ := max 6 (K_err / gap + 1)
  refine ⟨L₀, by positivity, fun c L hL => ?_⟩
  have hL6 : 6 ≤ L := le_trans (le_max_left _ _) hL
  have hL_err : K_err / gap < L :=
    lt_of_lt_of_le (by linarith : K_err / gap < K_err / gap + 1) (le_trans (le_max_right _ _) hL)
  let W := closedCube c L
  let W_in := closedCube c (L - 2)
  let W_shell := closedCube c (L + 2) \ closedCube c (L - 4)
  have hW_vol : volume W = ENNReal.ofReal (L ^ 3) := volume_closedCube c (by linarith)
  have hW_fin : volume W ≠ ⊤ := by rw [hW_vol]; exact ENNReal.ofReal_ne_top
  have hW_bdd : ∃ c₀ R₀, 0 ≤ R₀ ∧ W ⊆ Metric.closedBall c₀ R₀ := by
    refine ⟨c, L, by linarith, fun x hx => ?_⟩
    rw [Metric.mem_closedBall]
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    have hsq : dist x c ^ 2 ≤ L ^ 2 := by
      rw [dist_sq_eq]
      have s0 : (x 0 - c 0) ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have s1 : (x 1 - c 1) ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have s2 : (x 2 - c 2) ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
  have hWp2_vol : volume (closedCube c (L + 2)) = ENNReal.ofReal ((L + 2) ^ 3) :=
    volume_closedCube c (by linarith)
  have hWm4_vol : volume (closedCube c (L - 4)) = ENNReal.ofReal ((L - 4) ^ 3) :=
    volume_closedCube c (by linarith)
  have hWshell_fin : volume W_shell ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hWp2_vol]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  have hcoord_le_dist : ∀ (u v : E3) (k : Fin 3), |u k - v k| ≤ dist u v := by
    intro u v k
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) k

  have hWin_ball : ∀ x ∈ W_in, Metric.ball x 1 ⊆ W := by
    intro x hx y hy k
    rw [Metric.mem_ball] at hy
    have h1 := hx k
    have h2 := (hcoord_le_dist y x k).trans hy.le
    have htri := abs_add_le (y k - x k) (x k - c k)
    have hsum : (y k - x k) + (x k - c k) = y k - c k := by ring
    rw [hsum] at htri
    linarith
  have hW_shell_cover : ∀ i : ι, (T i ∩ W).Nonempty → ¬ (T i ⊆ W_in) → T i ⊆ W_shell := by
    intro i ⟨x, hxT, hxW⟩ hnot_in z hzT
    have hzx : dist z x ≤ 1 := dist_le_one_of_mem_packTet hpack i hzT hxT
    refine ⟨?_, ?_⟩
    · intro k
      have h1 := hxW k
      have h2 := (hcoord_le_dist z x k).trans hzx
      have htri := abs_add_le (z k - x k) (x k - c k)
      have hsum : (z k - x k) + (x k - c k) = z k - c k := by ring
      rw [hsum] at htri
      linarith
    · intro hz_m4
      apply hnot_in
      rw [Set.not_subset] at hnot_in
      obtain ⟨y, hyT, hy_notin⟩ := hnot_in
      exfalso
      apply hy_notin
      intro k
      have hyz : dist y z ≤ 1 := dist_le_one_of_mem_packTet hpack i hyT hzT
      have h1 := hz_m4 k
      have h2 := (hcoord_le_dist y z k).trans hyz
      have htri := abs_add_le (y k - z k) (z k - c k)
      have hsum : (y k - z k) + (z k - c k) = y k - c k := by ring
      rw [hsum] at htri
      linarith
  have hwin := unitPacking_window_bound hpack (measurableSet_closedCube c L) hW_fin hW_bdd
    hWshell_fin hWin_ball hW_shell_cover
  -- Shell volume <= 90 * L ^ 2
  have hsub_cubes : closedCube c (L - 4) ⊆ closedCube c (L + 2) :=
    fun x hx k => by linarith [hx k]
  have hshell_real : (volume W_shell).toReal ≤ 90 * L ^ 2 := by
    have hadd := measure_inter_add_sdiff (μ := volume) (closedCube c (L + 2))
      (measurableSet_closedCube c (L - 4))
    rw [inter_eq_right.mpr hsub_cubes] at hadd
    have hm4_fin : volume (closedCube c (L - 4)) ≠ ⊤ := by
      rw [hWm4_vol]; exact ENNReal.ofReal_ne_top
    have hreal_add : (volume (closedCube c (L - 4))).toReal + (volume W_shell).toReal =
        (volume (closedCube c (L + 2))).toReal := by
      dsimp [W_shell]
      rw [← ENNReal.toReal_add hm4_fin hWshell_fin, hadd]
    rw [hWm4_vol, hWp2_vol,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) 3),
      ENNReal.toReal_ofReal (pow_nonneg (by linarith) 3)] at hreal_add
    nlinarith [hL6]
  have hW_real : (volume W).toReal = L ^ 3 := by
    rw [hW_vol, ENNReal.toReal_ofReal (by positivity)]
  unfold cubePackingDensity
  change (volume (packingUnion T ∩ W)).toReal / (volume W).toReal ≤ packingDensityUpperBound
  rw [hW_real]
  have hL3_pos : 0 < L ^ 3 := by positivity
  rw [div_le_iff₀ hL3_pos]
  have h1 : (1 + b) * (volume (packingUnion T ∩ W)).toReal ≤
      L ^ 3 + globalShellCoeff * (90 * L ^ 2) := by
    have := mul_le_mul_of_nonneg_left hshell_real globalShellCoeff_nonneg
    linarith [hwin, hW_real]
  have h2 : (volume (packingUnion T ∩ W)).toReal ≤
      (1 / (1 + b)) * L ^ 3 + K_err * L ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right h1 (by linarith : 0 ≤ 1 + b)
    have hlhs : (1 + b) * (volume (packingUnion T ∩ W)).toReal / (1 + b) =
        (volume (packingUnion T ∩ W)).toReal :=
      mul_div_cancel_left₀ _ (by linarith)
    have hrhs : (L ^ 3 + globalShellCoeff * (90 * L ^ 2)) / (1 + b) =
        (1 / (1 + b)) * L ^ 3 + K_err * L ^ 2 := by
      dsimp [K_err]; field_simp [show (1 + b) ≠ 0 by linarith]
    rwa [hlhs, hrhs] at hdiv
  have h3 : K_err * L ^ 2 ≤ gap * L ^ 3 := by
    have hKL : K_err < L * gap := (div_lt_iff₀ hgap_pos).mp hL_err
    nlinarith [sq_nonneg L]
  dsimp [gap] at h3
  linarith

private theorem exists_uniform_ball_threshold_unit {ι : Type*} {T : ι → Set E3}
    (hpack : IsTetrahedronPacking 1 T) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (c : E3) {R : ℝ}, R₀ ≤ R →
      ballPackingDensity T c R ≤ packingDensityUpperBound := by
  let b := localVoidFraction * globalGoodLength * (4 * Real.pi / 3) * globalBallRadius ^ 3 /
    (12 * globalBallRadius * (1 / (6 * √2)))
  have hdef := cert_global_density_deficit
  change 0 < b ∧ 1 / (1 + b) < packingDensityUpperBound ∧
    packingDensityUpperBound < 1 - 1 / 1000000000000 at hdef
  have hb_pos : 0 < b := hdef.1
  let gap := packingDensityUpperBound - 1 / (1 + b)
  have hgap_pos : 0 < gap := sub_pos.mpr hdef.2.1
  let K_err := 18 * globalShellCoeff / (1 + b)
  have hK_nn : 0 ≤ K_err := by
    dsimp [K_err]; exact div_nonneg (mul_nonneg (by norm_num) globalShellCoeff_nonneg) (by linarith)
  let R₀ : ℝ := max 4 (K_err / gap + 1)
  refine ⟨R₀, by positivity, fun c R hR => ?_⟩
  have hR4 : 4 ≤ R := le_trans (le_max_left _ _) hR
  have hR_err : K_err / gap < R :=
    lt_of_lt_of_le (by linarith : K_err / gap < K_err / gap + 1) (le_trans (le_max_right _ _) hR)
  let W := Metric.closedBall c R
  let W_in := Metric.closedBall c (R - 1)
  let W_shell := Metric.closedBall c (R + 1) \ Metric.closedBall c (R - 2)
  have hW_vol : volume W = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) :=
    volume_closedBall_3 c (by linarith)
  have hW_fin : volume W ≠ ⊤ := by rw [hW_vol]; exact ENNReal.ofReal_ne_top
  have hW_bdd : ∃ c₀ R₁, 0 ≤ R₁ ∧ W ⊆ Metric.closedBall c₀ R₁ :=
    ⟨c, R, by linarith, Subset.rfl⟩
  have hWp1_vol : volume (Metric.closedBall c (R + 1)) =
      ENNReal.ofReal (4 * Real.pi / 3 * (R + 1) ^ 3) :=
    volume_closedBall_3 c (by linarith)
  have hWm2_vol : volume (Metric.closedBall c (R - 2)) =
      ENNReal.ofReal (4 * Real.pi / 3 * (R - 2) ^ 3) :=
    volume_closedBall_3 c (by linarith)
  have hWshell_fin : volume W_shell ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hWp1_vol]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
  have hWin_ball : ∀ x ∈ W_in, Metric.ball x 1 ⊆ W := by
    intro x hx y hy
    rw [Metric.mem_closedBall] at hx ⊢
    rw [Metric.mem_ball] at hy
    linarith [dist_triangle y x c]
  have hW_shell_cover : ∀ i : ι, (T i ∩ W).Nonempty → ¬ (T i ⊆ W_in) → T i ⊆ W_shell := by
    intro i ⟨x, hxT, hxW⟩ hnot_in z hzT
    have hzx : dist z x ≤ 1 := dist_le_one_of_mem_packTet hpack i hzT hxT
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall] at hxW ⊢
      linarith [dist_triangle z x c]
    · intro hz_m2
      rw [Set.not_subset] at hnot_in
      obtain ⟨y, hyT, hy_notin⟩ := hnot_in
      apply hy_notin
      have hyz : dist y z ≤ 1 := dist_le_one_of_mem_packTet hpack i hyT hzT
      rw [Metric.mem_closedBall] at hz_m2 ⊢
      linarith [dist_triangle y z c]
  have hwin := unitPacking_window_bound hpack Metric.isClosed_closedBall.measurableSet
    hW_fin hW_bdd hWshell_fin hWin_ball hW_shell_cover
  have hsub_balls : Metric.closedBall c (R - 2) ⊆ Metric.closedBall c (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hpi_pos : 0 < 4 * Real.pi / 3 := by have := Real.pi_pos; positivity
  have hshell_real : (volume W_shell).toReal ≤ (4 * Real.pi / 3) * (18 * R ^ 2) := by
    have hadd := measure_inter_add_sdiff (μ := volume) (Metric.closedBall c (R + 1))
      (t := Metric.closedBall c (R - 2)) Metric.isClosed_closedBall.measurableSet
    rw [inter_eq_right.mpr hsub_balls] at hadd
    have hm2_fin : volume (Metric.closedBall c (R - 2)) ≠ ⊤ := by
      rw [hWm2_vol]; exact ENNReal.ofReal_ne_top
    have hreal_add : (volume (Metric.closedBall c (R - 2))).toReal + (volume W_shell).toReal =
        (volume (Metric.closedBall c (R + 1))).toReal := by
      dsimp [W_shell]
      rw [← ENNReal.toReal_add hm2_fin hWshell_fin, hadd]
    rw [hWm2_vol, hWp1_vol,
      ENNReal.toReal_ofReal (mul_nonneg hpi_pos.le (pow_nonneg (by linarith) 3)),
      ENNReal.toReal_ofReal (mul_nonneg hpi_pos.le (pow_nonneg (by linarith) 3))] at hreal_add
    have hdiff_eq : (volume W_shell).toReal =
        (4 * Real.pi / 3) * ((R + 1) ^ 3 - (R - 2) ^ 3) := by linarith
    rw [hdiff_eq]
    refine mul_le_mul_of_nonneg_left ?_ hpi_pos.le
    nlinarith [hR4]
  have hW_real : (volume W).toReal = 4 * Real.pi / 3 * R ^ 3 := by
    rw [hW_vol, ENNReal.toReal_ofReal (by positivity)]
  unfold ballPackingDensity
  change (volume (packingUnion T ∩ W)).toReal / (volume W).toReal ≤ packingDensityUpperBound
  rw [hW_real]
  have hW_pos : 0 < 4 * Real.pi / 3 * R ^ 3 := by positivity
  rw [div_le_iff₀ hW_pos]
  have h1 : (1 + b) * (volume (packingUnion T ∩ W)).toReal ≤
      (4 * Real.pi / 3) * (R ^ 3 + globalShellCoeff * (18 * R ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hshell_real globalShellCoeff_nonneg
    linarith [hwin, hW_real]
  have h2 : (volume (packingUnion T ∩ W)).toReal ≤
      (4 * Real.pi / 3) * ((1 / (1 + b)) * R ^ 3 + K_err * R ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right h1 (by linarith : 0 ≤ 1 + b)
    have hlhs : (1 + b) * (volume (packingUnion T ∩ W)).toReal / (1 + b) =
        (volume (packingUnion T ∩ W)).toReal :=
      mul_div_cancel_left₀ _ (by linarith)
    have hrhs : (4 * Real.pi / 3) * (R ^ 3 + globalShellCoeff * (18 * R ^ 2)) / (1 + b) =
        (4 * Real.pi / 3) * ((1 / (1 + b)) * R ^ 3 + K_err * R ^ 2) := by
      dsimp [K_err]; field_simp [show (1 + b) ≠ 0 by linarith]
    rwa [hlhs, hrhs] at hdiv
  have h3 : K_err * R ^ 2 ≤ gap * R ^ 3 := by
    have hKR : K_err < R * gap := (div_lt_iff₀ hgap_pos).mp hR_err
    nlinarith [sq_nonneg R]
  dsimp [gap] at h3
  nlinarith [hpi_pos]

/-! ## Scaling Invariance (`a > 0`) and Unconditional Upper Packing Density Theorems -/

private lemma isTetrahedronPacking_unit_of_smul {ι : Type*} {a : ℝ} {T : ι → Set E3}
    (ha : 0 < a) (hpack : IsTetrahedronPacking a T) :
    IsTetrahedronPacking 1 (fun i => (fun x : E3 => a⁻¹ • x) '' T i) := by
  let φ : E3 ≃ₜ E3 := Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hsm := (hpack.1 i).smul (inv_pos.mpr ha)
    rwa [inv_mul_cancel₀ ha.ne'] at hsm
  · change Disjoint (interior (⇑φ '' T i)) (interior (⇑φ '' T j))
    rw [← φ.image_interior, ← φ.image_interior]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : x = y := φ.injective hyx.symm
    subst hxy
    exact Set.disjoint_left.mp (hpack.2 hij) hx hy

private lemma volume_smul_E3 {a : ℝ} (ha : 0 < a) (S : Set E3) :
    volume ((fun y : E3 => a • y) '' S) = ENNReal.ofReal (a ^ 3) * volume S := by
  have himg : (fun y : E3 => a • y) '' S = a • S := rfl
  rw [himg, Measure.addHaar_smul]
  have hfin : Module.finrank ℝ E3 = 3 := by
    simp [E3]
  rw [hfin, abs_of_pos (pow_pos ha 3)]

private lemma ballPackingDensity_eq_unit {ι : Type*} {a : ℝ} (ha : 0 < a)
    (T : ι → Set E3) (c : E3) {R : ℝ} (_hR : 0 < R) :
    ballPackingDensity T c R =
      ballPackingDensity (fun i => (fun x : E3 => a⁻¹ • x) '' T i) (a⁻¹ • c) (R / a) := by
  let T₁ : ι → Set E3 := fun i => (fun x : E3 => a⁻¹ • x) '' T i
  have hball_img : Metric.closedBall c R =
      (fun y : E3 => a • y) '' Metric.closedBall (a⁻¹ • c) (R / a) := by
    ext x
    simp only [Metric.mem_closedBall, mem_image]
    constructor
    · intro hx
      refine ⟨a⁻¹ • x, ?_, smul_inv_smul₀ ha.ne' x⟩
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
        ← dist_eq_norm, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hx ha.le
    · rintro ⟨y, hy, rfl⟩
      rw [dist_eq_norm] at hy ⊢
      have hdiff : a • y - c = a • (y - a⁻¹ • c) := by
        rw [smul_sub, smul_inv_smul₀ ha.ne']
      rw [hdiff, norm_smul, Real.norm_of_nonneg ha.le]
      exact (le_div_iff₀' ha).mp hy
  have hinter_img : packingUnion T ∩ Metric.closedBall c R =
      (fun y : E3 => a • y) '' (packingUnion T₁ ∩ Metric.closedBall (a⁻¹ • c) (R / a)) := by
    ext x
    rw [hball_img]
    simp only [packingUnion, T₁, mem_inter_iff, mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨i, hxi⟩, ⟨y, hyB, rfl⟩⟩
      exact ⟨y, ⟨⟨i, a • y, hxi, inv_smul_smul₀ ha.ne' y⟩, hyB⟩, rfl⟩
    · rintro ⟨y, ⟨⟨i, z, hzi, hzy⟩, hyB⟩, rfl⟩
      have hzy' : a • y = z := by rw [← hzy, smul_inv_smul₀ ha.ne']
      rw [hzy']
      exact ⟨⟨i, hzi⟩, ⟨y, hyB, hzy'⟩⟩
  unfold ballPackingDensity
  rw [hinter_img, hball_img, volume_smul_E3 ha, volume_smul_E3 ha,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  exact mul_div_mul_left _ _ ha3

private lemma cubePackingDensity_eq_unit {ι : Type*} {a : ℝ} (ha : 0 < a)
    (T : ι → Set E3) (c : E3) {L : ℝ} (_hL : 0 < L) :
    cubePackingDensity T c L =
      cubePackingDensity (fun i => (fun x : E3 => a⁻¹ • x) '' T i) (a⁻¹ • c) (L / a) := by
  let T₁ : ι → Set E3 := fun i => (fun x : E3 => a⁻¹ • x) '' T i
  have hcube_img : closedCube c L =
      (fun y : E3 => a • y) '' closedCube (a⁻¹ • c) (L / a) := by
    ext x
    simp only [closedCube, mem_ofPred_eq, mem_image]
    constructor
    · intro hx
      refine ⟨a⁻¹ • x, fun k => ?_, smul_inv_smul₀ ha.ne' x⟩
      have hsub : (a⁻¹ • x) k - (a⁻¹ • c) k = a⁻¹ * (x k - c k) := by
        simp [mul_sub]
      rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div, div_div, mul_comm a 2, ← div_div]
      exact div_le_div_of_nonneg_right (hx k) ha.le
    · rintro ⟨y, hy, rfl⟩ k
      have hk := hy k
      have hsub : (a • y) k - c k = a * (y k - (a⁻¹ • c) k) := by
        have : a * (a⁻¹ * c k) = c k := mul_inv_cancel_left₀ ha.ne' (c k)
        simp [mul_sub, this]
      rw [hsub, abs_mul, abs_of_pos ha]
      have hdiv : L / a / 2 = (L / 2) / a := by rw [div_div, div_div, mul_comm a 2]
      rw [hdiv] at hk
      exact (le_div_iff₀' ha).mp hk
  have hinter_img : packingUnion T ∩ closedCube c L =
      (fun y : E3 => a • y) '' (packingUnion T₁ ∩ closedCube (a⁻¹ • c) (L / a)) := by
    ext x
    rw [hcube_img]
    simp only [packingUnion, T₁, mem_inter_iff, mem_iUnion, mem_image]
    constructor
    · rintro ⟨⟨i, hxi⟩, ⟨y, hyC, rfl⟩⟩
      exact ⟨y, ⟨⟨i, a • y, hxi, inv_smul_smul₀ ha.ne' y⟩, hyC⟩, rfl⟩
    · rintro ⟨y, ⟨⟨i, z, hzi, hzy⟩, hyC⟩, rfl⟩
      have hzy' : a • y = z := by rw [← hzy, smul_inv_smul₀ ha.ne']
      rw [hzy']
      exact ⟨⟨i, hzi⟩, ⟨y, hyC, hzy'⟩⟩
  unfold cubePackingDensity
  rw [hinter_img, hcube_img, volume_smul_E3 ha, volume_smul_E3 ha,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
  exact mul_div_mul_left _ _ ha3

private lemma ballPackingDensity_bounds {ι : Type*} (T : ι → Set E3) (c : E3) (R : ℝ) :
    0 ≤ ballPackingDensity T c R ∧ ballPackingDensity T c R ≤ 1 := by
  unfold ballPackingDensity
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  by_cases h0 : (volume (Metric.closedBall c R)).toReal = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < (volume (Metric.closedBall c R)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos]
    have hfin : volume (Metric.closedBall c R) ≠ ⊤ := by
      intro htop; rw [htop, ENNReal.toReal_top] at h0; exact h0 rfl
    exact ENNReal.toReal_mono hfin (measure_mono inter_subset_right)

private lemma cubePackingDensity_bounds {ι : Type*} (T : ι → Set E3) (c : E3) (L : ℝ) :
    0 ≤ cubePackingDensity T c L ∧ cubePackingDensity T c L ≤ 1 := by
  unfold cubePackingDensity
  refine ⟨div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  by_cases h0 : (volume (closedCube c L)).toReal = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < (volume (closedCube c L)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos]
    have hfin : volume (closedCube c L) ≠ ⊤ := by
      intro htop; rw [htop, ENNReal.toReal_top] at h0; exact h0 rfl
    exact ENNReal.toReal_mono hfin (measure_mono inter_subset_right)

/-- **Main Theorem (Translation-Uniform Euclidean Ball Upper Packing Density)**:
Every packing of congruent regular tetrahedra of edge length `a > 0` in `ℝ³` (arbitrary 3D
rotations, reflections, and translations allowed) has translation-uniform upper ball packing
density at most `packingDensityUpperBound = 1 - 3 / 1_000_000_000_000`. -/
theorem uniformUpperBallPackingDensity_le {ι : Type*} {a : ℝ} {T : ι → Set E3}
    (ha : 0 < a) (hpack : IsTetrahedronPacking a T) :
    uniformUpperBallPackingDensity T ≤ packingDensityUpperBound := by
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    exists_uniform_ball_threshold_unit (isTetrahedronPacking_unit_of_smul ha hpack)
  unfold uniformUpperBallPackingDensity
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun R : ℝ => ⨆ c : E3, ballPackingDensity T c R) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ)) ?_
    refine Filter.Eventually.of_forall fun R => ?_
    have hbdd : BddAbove (Set.range fun c : E3 => ballPackingDensity T c R) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨c, rfl⟩
      exact (ballPackingDensity_bounds T c R).2
    exact le_ciSup_of_le hbdd (0 : E3) (ballPackingDensity_bounds T 0 R).1
  refine Filter.limsup_le_of_le hcob ?_
  rw [Filter.eventually_atTop]
  refine ⟨a * R₀, fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (mul_pos ha hR₀_pos) hR
  refine ciSup_le fun c => ?_
  rw [ballPackingDensity_eq_unit ha T c hR_pos]
  exact hR₀ (a⁻¹ • c) ((le_div_iff₀' ha).mpr hR)

/-- **Main Theorem (Fixed-Center Euclidean Ball Upper Packing Density)**:
Every packing of congruent regular tetrahedra of edge length `a > 0` in `ℝ³` has upper ball
packing density centered at `c` at most `packingDensityUpperBound = 1 - 3 / 1_000_000_000_000`. -/
theorem upperBallPackingDensity_le {ι : Type*} {a : ℝ} {T : ι → Set E3}
    (ha : 0 < a) (hpack : IsTetrahedronPacking a T) (c : E3) :
    upperBallPackingDensity T c ≤ packingDensityUpperBound := by
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    exists_uniform_ball_threshold_unit (isTetrahedronPacking_unit_of_smul ha hpack)
  unfold upperBallPackingDensity
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (ballPackingDensity T c) :=
    isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Filter.Eventually.of_forall fun R => (ballPackingDensity_bounds T c R).1)
  refine Filter.limsup_le_of_le hcob ?_
  rw [Filter.eventually_atTop]
  refine ⟨a * R₀, fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (mul_pos ha hR₀_pos) hR
  rw [ballPackingDensity_eq_unit ha T c hR_pos]
  exact hR₀ (a⁻¹ • c) ((le_div_iff₀' ha).mpr hR)

/-- **Main Theorem (Translation-Uniform Axis-Aligned Cube Upper Packing Density)**:
Every packing of congruent regular tetrahedra of edge length `a > 0` in `ℝ³` has
translation-uniform upper cube packing density at most
`packingDensityUpperBound = 1 - 3 / 1_000_000_000_000`. -/
theorem uniformUpperCubePackingDensity_le {ι : Type*} {a : ℝ} {T : ι → Set E3}
    (ha : 0 < a) (hpack : IsTetrahedronPacking a T) :
    uniformUpperCubePackingDensity T ≤ packingDensityUpperBound := by
  obtain ⟨L₀, hL₀_pos, hL₀⟩ :=
    exists_uniform_cube_threshold_unit (isTetrahedronPacking_unit_of_smul ha hpack)
  unfold uniformUpperCubePackingDensity
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun L : ℝ => ⨆ c : E3, cubePackingDensity T c L) := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ)) ?_
    refine Filter.Eventually.of_forall fun L => ?_
    have hbdd : BddAbove (Set.range fun c : E3 => cubePackingDensity T c L) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨c, rfl⟩
      exact (cubePackingDensity_bounds T c L).2
    exact le_ciSup_of_le hbdd (0 : E3) (cubePackingDensity_bounds T 0 L).1
  refine Filter.limsup_le_of_le hcob ?_
  rw [Filter.eventually_atTop]
  refine ⟨a * L₀, fun L hL => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos ha hL₀_pos) hL
  refine ciSup_le fun c => ?_
  rw [cubePackingDensity_eq_unit ha T c hL_pos]
  exact hL₀ (a⁻¹ • c) ((le_div_iff₀' ha).mpr hL)

/-- **Main Theorem (Fixed-Center Axis-Aligned Cube Upper Packing Density)**:
Every packing of congruent regular tetrahedra of edge length `a > 0` in `ℝ³` has upper cube
packing density centered at `c` at most `packingDensityUpperBound = 1 - 3 / 1_000_000_000_000`. -/
theorem upperCubePackingDensity_le {ι : Type*} {a : ℝ} {T : ι → Set E3}
    (ha : 0 < a) (hpack : IsTetrahedronPacking a T) (c : E3) :
    upperCubePackingDensity T c ≤ packingDensityUpperBound := by
  obtain ⟨L₀, hL₀_pos, hL₀⟩ :=
    exists_uniform_cube_threshold_unit (isTetrahedronPacking_unit_of_smul ha hpack)
  unfold upperCubePackingDensity
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (cubePackingDensity T c) :=
    isCoboundedUnder_le_of_eventually_le atTop (x := (0 : ℝ))
      (Filter.Eventually.of_forall fun L => (cubePackingDensity_bounds T c L).1)
  refine Filter.limsup_le_of_le hcob ?_
  rw [Filter.eventually_atTop]
  refine ⟨a * L₀, fun L hL => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos ha hL₀_pos) hL
  rw [cubePackingDensity_eq_unit ha T c hL_pos]
  exact hL₀ (a⁻¹ • c) ((le_div_iff₀' ha).mpr hL)

/-- Strict comparison confirming `packingDensityUpperBound < 1 - 10⁻¹² < 1 - 2.6 × 10⁻²⁵`. -/
theorem packingDensityUpperBound_lt_1_sub_10_pow_neg_12 :
    packingDensityUpperBound < 1 - (1 : ℝ) / 10 ^ 12 ∧
      1 - (1 : ℝ) / 10 ^ 12 < 1 - (26 : ℝ) / 10 ^ 26 := by
  unfold packingDensityUpperBound
  norm_num

end TruthMines.Results.TetrahedronPackingDensity
