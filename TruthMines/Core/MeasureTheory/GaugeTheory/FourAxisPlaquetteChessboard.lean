module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2GeodesicMidpointMeasure

/-!
# Four-Axis Periodic Plaquette Chessboard Inequalities and Volume-Independent `SU(2)` Peierls Tail Bounds

Iterates the periodic site-hyperplane and link-hyperplane reflection-positivity chessboard
inequalities of `WilsonChessboard.lean` (background reflection-positivity chessboard method:
J. Fröhlich and E. H. Lieb, *Phase transitions in anisotropic lattice spin systems*, Commun. Math.
Phys. **60** (1978), 233–267, Section II.B, Theorem 2.2(1); J. Fröhlich, R. Israel, E. H. Lieb,
and B. Simon, *Phase transitions and reflection positivity. I. General theory and long range
lattice models*, Commun. Math. Phys. **62** (1978), 1–34, Section 4, Theorem 4.1, Eq. (4.3);
M. Biskup, *Reflection positivity and phase transitions in lattice spin models*, Lecture Notes in
Mathematics **1970**, Springer, 2009 (`arXiv:math-ph/0610025`), Section 5;
K. Osterwalder and E. Seiler, *Gauge field theories on the lattice*, Ann. Phys. **110** (1978),
440–471, Section III; E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory
and Statistical Mechanics*, Lecture Notes in Physics **159**, Springer, 1982, Part I, Section 2)
across all four Euclidean torus axes via internal `S₄` coordinate-axis permutations, and combines
the resulting `|Site4D L|`-power bounds with
`SU2GeodesicMidpointMeasure.su2_partitionFunction_ge_of_defectBall` to derive volume-independent
quantitative `SU(2)` single-plaquette and multi-plaquette contour large-field probability bounds:

1. **Full `|Site4D L|`-Power Four-Axis Plaquette & Contour Chessboard Bounds (`wilsonExpectation_prod_exp_orientedPlaquetteDefect_pow_le`, `wilsonMeasure_forall_orientedPlaquetteDefect_ge_pow_le`, `wilsonMeasure_forall_plaquetteDefect_ge_pow_le`)**:
   - Derived from `WilsonChessboard` by transporting any plaquette plane `(μ, ν)` (`μ < ν`) onto
     `(2, 3)` via an `S₄` coordinate permutation (`re_trace_sun_inv` for reversed plaquettes) and
     composing two perpendicular spatial-slice reflections (`abs_wilsonExpectation_spatialSliceChessboard_pow_le`,
     even perpendicular extents `≥ 4`) with two in-plane temporal-slab reflections
     (`abs_wilsonExpectation_slabChessboard_symmetric_pow_le`, even in-plane extents `≥ 2`): for
     `1 ≤ N`, `0 ≤ β`, and any site subset `S : Finset (Site4D L)`,
     `⟨∏ x ∈ S, exp (β * (1 - Re Tr U_{x,(μ,ν)} / N))⟩ ^ |Site4D L| ≤ (partitionFunction N L β)⁻¹ ^ S.card`.
   - Partitioning any arbitrary multi-orientation plaquette contour `P : Finset (Plaquette4D L)`
     across the six coordinate planes by pigeonhole (`6 * k ≤ P.card + 5`, i.e. `k ≤ ⌈P.card / 6⌉`)
     yields the `|Site4D L|`-power multi-plaquette large-field probability bound with exponent `k`.
2. **Volume-Independent Quantitative 4D `SU(2)` Single-Plaquette & Contour Peierls Tail Bounds (`su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le`, `su2_wilsonMeasure_singlePlaquetteDefect_ge_le`, `su2_wilsonMeasure_forall_plaquetteDefect_ge_le`)**:
   - Combining the `|Site4D L|`-power four-axis chessboard bound with
     `su2_partitionFunction_ge_of_defectBall` (`3 |Site4D L| + 1 ≤ 4 |Site4D L|` and
     `(16 / (3 π)) √(1 - r²) r³ ≤ 1`) cancels the `|Site4D L|` power algebraically without
     fractional powers and eliminates the 3D spatial-volume growth of one-axis slab bounds, giving
     for `0 ≤ β`, `0 < r < 1`, and every `δ : ℝ`:
     `(wilsonMeasure 2 L β).real { U | ∀ x ∈ S, δ ≤ 1 - Re Tr U_{x,(μ,ν)} / 2 } ≤
       (exp (-β * (δ - 192 * r²)) * (((16 / (3 * π)) * √(1 - r²) * r³)⁻¹) ^ 4) ^ S.card`,
     with immediate specializations to a single plaquette (`|S| = 1`) and arbitrary multi-orientation
     contours `P` (`6 * k ≤ P.card + 5`). These are finite-volume periodic large-field estimates
     rather than multiscale renormalization, cluster-expansion, or continuum-limit theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Internal Four-Dimensional Coordinate-Permutation Transport -/

private abbrev spacetimePermDim (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun μ => L (σ.symm μ)

private instance instNeZeroSpacetimePermDim (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    [h : ∀ μ, NeZero (L μ)] (μ : Fin 4) : NeZero (spacetimePermDim σ L μ) :=
  h (σ.symm μ)

private def spacetimePermSiteEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Site4D L ≃ Site4D (spacetimePermDim σ L) :=
  Equiv.piCongrLeft' (fun μ : Fin 4 => ZMod (L μ)) σ

private theorem spacetimePermSiteEquiv_shiftSite (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) :
    spacetimePermSiteEquiv σ L (shiftSite x μ) =
      shiftSite (spacetimePermSiteEquiv σ L x) (σ μ) := by
  ext ρ
  change shiftSite x μ (σ.symm ρ) = shiftSite (spacetimePermSiteEquiv σ L x) (σ μ) ρ
  unfold shiftSite
  by_cases h : σ.symm ρ = μ
  · subst h
    rw [Equiv.apply_symm_apply, Function.update_self, Function.update_self]
    rfl
  · have h' : ρ ≠ σ μ := fun heq => h ((Equiv.symm_apply_eq σ).mpr heq)
    rw [Function.update_of_ne h, Function.update_of_ne h']
    rfl

private def spacetimePermLinkEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Link4D L ≃ Link4D (spacetimePermDim σ L) :=
  Equiv.prodCongr (spacetimePermSiteEquiv σ L) σ

private noncomputable def pullSpacetimePerm (N : ℕ) (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    GaugeConfig N (spacetimePermDim σ L) ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (spacetimePermLinkEquiv σ L).symm

private theorem pullSpacetimePerm_apply {N : ℕ} (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    (U' : GaugeConfig N (spacetimePermDim σ L)) (x : Site4D L) (μ : Fin 4) :
    pullSpacetimePerm N σ L U' (x, μ) =
      U' (spacetimePermSiteEquiv σ L x, σ μ) := by
  simp only [pullSpacetimePerm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, spacetimePermLinkEquiv, Equiv.prodCongr_apply, Prod.map_apply, eqRec_eq_cast,
    cast_eq]

private def permOrientedPair4D (σ : Equiv.Perm (Fin 4)) :
    { q : Fin 4 × Fin 4 // q.1 < q.2 } ≃ { q : Fin 4 × Fin 4 // q.1 < q.2 } where
  toFun q :=
    ⟨(min (σ q.1.1) (σ q.1.2), max (σ q.1.1) (σ q.1.2)),
      min_lt_max.mpr (σ.injective.ne (ne_of_lt q.2))⟩
  invFun q' :=
    ⟨(min (σ.symm q'.1.1) (σ.symm q'.1.2), max (σ.symm q'.1.1) (σ.symm q'.1.2)),
      min_lt_max.mpr (σ.symm.injective.ne (ne_of_lt q'.2))⟩
  left_inv q := by
    rcases q with ⟨⟨a, b⟩, hab⟩
    ext1; dsimp only
    rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]
  right_inv q' := by
    rcases q' with ⟨⟨a, b⟩, hab⟩
    ext1; dsimp only
    rcases lt_trichotomy (σ.symm a) (σ.symm b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.symm.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]

private def spacetimePlaquetteEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Plaquette4D L ≃ Plaquette4D (spacetimePermDim σ L) where
  toFun p :=
    let q' := permOrientedPair4D σ ⟨p.1.2, p.2⟩
    ⟨(spacetimePermSiteEquiv σ L p.1.1, q'.1), q'.2⟩
  invFun p' :=
    let q := (permOrientedPair4D σ).symm ⟨p'.1.2, p'.2⟩
    ⟨((spacetimePermSiteEquiv σ L).symm p'.1.1, q.1), q.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, pair⟩, h⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.symm_apply_apply, true_and]
    exact congrArg Subtype.val ((permOrientedPair4D σ).left_inv ⟨pair, h⟩)
  right_inv p' := by
    rcases p' with ⟨⟨x', pair'⟩, h'⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.apply_symm_apply, true_and]
    exact congrArg Subtype.val ((permOrientedPair4D σ).right_inv ⟨pair', h'⟩)

private theorem plaquetteHolonomy_pullSpacetimePerm_re_trace {N : ℕ} (σ : Equiv.Perm (Fin 4))
    {L : Fin 4 → ℕ} (U' : GaugeConfig N (spacetimePermDim σ L)) (p : Plaquette4D L) :
    (plaquetteHolonomy (pullSpacetimePerm N σ L U') p).1.trace.re =
      (plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L p)).1.trace.re := by
  rcases p with ⟨⟨x, ⟨μ, ν⟩⟩, hμν⟩
  rcases lt_trichotomy (σ μ) (σ ν) with hlt | heq | hgt
  · have hhol : plaquetteHolonomy (pullSpacetimePerm N σ L U') ⟨(x, (μ, ν)), hμν⟩ =
        plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩) := by
      unfold plaquetteHolonomy
      rw [pullSpacetimePerm_apply, pullSpacetimePerm_apply,
        pullSpacetimePerm_apply, pullSpacetimePerm_apply,
        spacetimePermSiteEquiv_shiftSite, spacetimePermSiteEquiv_shiftSite]
      have hp1 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.1 =
          spacetimePermSiteEquiv σ L x := rfl
      have hp2 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.1 = σ μ :=
        min_eq_left (le_of_lt hlt)
      have hp3 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.2 = σ ν :=
        max_eq_right (le_of_lt hlt)
      rw [hp1, hp2, hp3]
    rw [hhol]
  · exact absurd (σ.injective heq) (ne_of_lt hμν)
  · have hhol : plaquetteHolonomy (pullSpacetimePerm N σ L U') ⟨(x, (μ, ν)), hμν⟩ =
        (plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩))⁻¹ := by
      unfold plaquetteHolonomy
      rw [pullSpacetimePerm_apply, pullSpacetimePerm_apply,
        pullSpacetimePerm_apply, pullSpacetimePerm_apply,
        spacetimePermSiteEquiv_shiftSite, spacetimePermSiteEquiv_shiftSite]
      have hp1 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.1 =
          spacetimePermSiteEquiv σ L x := rfl
      have hp2 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.1 = σ ν :=
        min_eq_right (le_of_lt hgt)
      have hp3 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.2 = σ μ :=
        max_eq_left (le_of_lt hgt)
      rw [hp1, hp2, hp3]
      group
    rw [hhol, re_trace_sun_inv]

private theorem wilsonAction_pullSpacetimePerm {N : ℕ} (σ : Equiv.Perm (Fin 4))
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (U' : GaugeConfig N (spacetimePermDim σ L)) :
    wilsonAction β (pullSpacetimePerm N σ L U') = wilsonAction β U' := by
  unfold wilsonAction
  apply congrArg (β * ·)
  simp_rw [plaquetteHolonomy_pullSpacetimePerm_re_trace]
  exact Fintype.sum_equiv (spacetimePlaquetteEquiv σ L) _ _ (fun _ => rfl)

private theorem partitionFunction_spacetimePerm (N : ℕ) (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    partitionFunction N L β = partitionFunction N (spacetimePermDim σ L) β := by
  have hmp : MeasurePreserving (pullSpacetimePerm N σ L)
      (configHaar N (spacetimePermDim σ L)) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
      (spacetimePermLinkEquiv σ L).symm
  unfold partitionFunction
  rw [← hmp.integral_comp' (boltzmannWeight β)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
  dsimp only
  unfold boltzmannWeight
  rw [wilsonAction_pullSpacetimePerm]

private theorem wilsonExpectation_pullSpacetimePerm (N : ℕ) (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (F : GaugeConfig N L → ℝ) :
    wilsonExpectation N (spacetimePermDim σ L) β (fun U' => F (pullSpacetimePerm N σ L U')) =
      wilsonExpectation N L β F := by
  have hmp : MeasurePreserving (pullSpacetimePerm N σ L)
      (configHaar N (spacetimePermDim σ L)) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
      (spacetimePermLinkEquiv σ L).symm
  unfold wilsonExpectation
  rw [partitionFunction_spacetimePerm N σ L β]
  congr 1
  rw [← hmp.integral_comp' (fun U => F U * boltzmannWeight β U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
  dsimp only
  unfold boltzmannWeight
  rw [wilsonAction_pullSpacetimePerm]

/-! ## Section 2: Four-Axis `|Site4D L|`-Power Plaquette & Multi-Orientation Contour Chessboard Bounds -/

private noncomputable def orientedPlaqExpProd {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (β : ℝ) (μ ν : Fin 4) (hμν : μ < ν) (w : Site4D L → Bool) (U : GaugeConfig N L) : ℝ :=
  ∏ x : Site4D L,
    if w x then
      Real.exp (β * (1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / (N : ℝ)))
    else 1

private theorem continuous_orientedPlaqDefect {N : ℕ} {L : Fin 4 → ℕ}
    (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L =>
      1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
  have htr : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace.re) :=
    Complex.continuous_re.comp ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)
  exact continuous_const.sub (htr.div_const _)

private theorem continuous_orientedPlaqExpProd {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (β : ℝ) (μ ν : Fin 4) (hμν : μ < ν) (w : Site4D L → Bool) :
    Continuous (orientedPlaqExpProd (N := N) β μ ν hμν w) := by
  unfold orientedPlaqExpProd
  refine continuous_finsetProd Finset.univ fun x _ => ?_
  split_ifs
  · exact Real.continuous_exp.comp
      (continuous_const.mul (continuous_orientedPlaqDefect ⟨(x, (μ, ν)), hμν⟩))
  · exact continuous_const

private theorem orientedPlaqExpProd_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (β : ℝ) (μ ν : Fin 4) (hμν : μ < ν) (w : Site4D L → Bool) (U : GaugeConfig N L) :
    0 ≤ orientedPlaqExpProd β μ ν hμν w U := by
  unfold orientedPlaqExpProd
  refine Finset.prod_nonneg fun x _ => ?_
  split_ifs
  · exact (Real.exp_pos _).le
  · norm_num

private theorem wilsonExpectation_orientedPlaqExpProd_nonneg {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (β : ℝ) (μ ν : Fin 4) (hμν : μ < ν) (w : Site4D L → Bool) :
    0 ≤ wilsonExpectation N L β (orientedPlaqExpProd β μ ν hμν w) := by
  rw [← integral_wilsonMeasure]
  exact integral_nonneg (orientedPlaqExpProd_nonneg β μ ν hμν w)

private theorem wilsonExpectation_orientedPlaqExpProd_perm {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (σ : Equiv.Perm (Fin 4))
    (β : ℝ) (μ ν : Fin 4) (hμν : μ < ν) (w : Site4D L → Bool) :
    wilsonExpectation N L β (orientedPlaqExpProd β μ ν hμν w) =
      wilsonExpectation N (spacetimePermDim σ L) β
        (orientedPlaqExpProd β (min (σ μ) (σ ν)) (max (σ μ) (σ ν))
          (min_lt_max.mpr (σ.injective.ne (ne_of_lt hμν)))
          (fun x' => w ((spacetimePermSiteEquiv σ L).symm x'))) := by
  rw [← wilsonExpectation_pullSpacetimePerm N σ L β (orientedPlaqExpProd β μ ν hμν w)]
  congr 1
  funext U'
  unfold orientedPlaqExpProd
  have htr : ∀ x : Site4D L,
      (plaquetteHolonomy (pullSpacetimePerm N σ L U') ⟨(x, (μ, ν)), hμν⟩).1.trace.re =
        (plaquetteHolonomy U'
          ⟨(spacetimePermSiteEquiv σ L x, (min (σ μ) (σ ν), max (σ μ) (σ ν))),
            min_lt_max.mpr (σ.injective.ne (ne_of_lt hμν))⟩).1.trace.re :=
    fun x => plaquetteHolonomy_pullSpacetimePerm_re_trace σ U' ⟨(x, (μ, ν)), hμν⟩
  simp_rw [htr]
  refine Fintype.prod_equiv (spacetimePermSiteEquiv σ L) _ _ fun x => ?_
  simp only [Equiv.symm_apply_apply]

private def axis0SliceEquiv (L : Fin 4 → ℕ) :
    (ZMod (L 0) × { y : Site4D L // y 0 = 0 }) ≃ Site4D L where
  toFun p := timeShiftSite p.1 p.2.1
  invFun x := (x 0, ⟨Function.update x 0 0, Function.update_self 0 0 x⟩)
  left_inv p := by
    rcases p with ⟨t, ⟨y, hy0⟩⟩
    ext1
    · dsimp only
      simp [timeShiftSite, hy0]
    · ext1; ext ρ
      dsimp only
      by_cases hρ : ρ = 0
      · subst hρ; simp [hy0]
      · simp [timeShiftSite, Function.update_of_ne hρ]
  right_inv x := by
    ext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [timeShiftSite]
    · simp [timeShiftSite, Function.update_of_ne hρ]

private theorem plaquetteHolonomy_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ}
    (t : ZMod (L 0)) (U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) (hμν : μ < ν) :
    plaquetteHolonomy (timeShiftConfig t U) ⟨(x, (μ, ν)), hμν⟩ =
      plaquetteHolonomy U ⟨(timeShiftSite t x, (μ, ν)), hμν⟩ := by
  unfold plaquetteHolonomy
  simp only [timeShiftConfig_apply, timeShiftSite_shiftSite]

private theorem timeShiftSite_update_zero {L : Fin 4 → ℕ}
    (t s : ZMod (L 0)) {y : Site4D L} (hy0 : y 0 = 0) :
    timeShiftSite t y = Function.update (timeShiftSite s y) 0 t := by
  ext ρ
  by_cases hρ : ρ = 0
  · subst hρ; simp [timeShiftSite, hy0]
  · simp [timeShiftSite, Function.update_of_ne hρ]

private theorem orientedPlaqExpProd_spatialSlice_axis0_pow_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    (w : Site4D L → Bool) :
    (wilsonExpectation N L β
        (orientedPlaqExpProd β 2 3 (by decide) w)) ^ (L 0) ≤
      ∏ t : ZMod (L 0),
        wilsonExpectation N L β
          (orientedPlaqExpProd β 2 3 (by decide) (fun x => w (Function.update x 0 t))) := by
  let h23 : (2 : Fin 4) < 3 := by decide
  let g : ZMod (L 0) → GaugeConfig N L → ℝ := fun t U =>
    ∏ y : { y : Site4D L // y 0 = 0 },
      if w (timeShiftSite t y.1) then
        Real.exp (β * (1 - ((plaquetteHolonomy U ⟨(y.1, (2, 3)), h23⟩).1.trace.re) / (N : ℝ)))
      else 1
  have hg_cont : ∀ t, Continuous (g t) := by
    intro t; refine continuous_finsetProd Finset.univ fun y _ => ?_
    split_ifs
    · exact Real.continuous_exp.comp
        (continuous_const.mul (continuous_orientedPlaqDefect ⟨(y.1, (2, 3)), h23⟩))
    · exact continuous_const
  have hg_gauge : ∀ t (γ : Site4D L → SUN N) (U : GaugeConfig N L),
      g t (gaugeTransform γ U) = g t U := by
    intro t γ U; refine Finset.prod_congr rfl fun y _ => ?_
    split_ifs
    · simp only [trace_plaquetteHolonomy_gaugeTransform]
    · rfl
  have hg_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsSpatialSliceZeroLink e → U₁ e = U₂ e) → g t U₁ = g t U₂ := by
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    intro t U₁ U₂ hEq; refine Finset.prod_congr rfl fun y _ => ?_
    split_ifs
    · have hy0 : y.1 0 = 0 := y.2
      have he1 : IsSpatialSliceZeroLink (y.1, (2 : Fin 4)) := ⟨h20, hy0⟩
      have he2 : IsSpatialSliceZeroLink (shiftSite y.1 2, (3 : Fin 4)) := by
        refine ⟨h30, ?_⟩
        simp [shiftSite, hy0]
      have he3 : IsSpatialSliceZeroLink (shiftSite y.1 3, (2 : Fin 4)) := by
        refine ⟨h20, ?_⟩
        simp [shiftSite, hy0]
      have he4 : IsSpatialSliceZeroLink (y.1, (3 : Fin 4)) := ⟨h30, hy0⟩
      have hhol : plaquetteHolonomy U₁ ⟨(y.1, (2, 3)), h23⟩ =
          plaquetteHolonomy U₂ ⟨(y.1, (2, 3)), h23⟩ := by
        unfold plaquetteHolonomy; dsimp only
        rw [hEq _ he1, hEq _ he2, hEq _ he3, hEq _ he4]
      rw [hhol]
    · rfl
  have hcb := abs_wilsonExpectation_spatialSliceChessboard_pow_le N L heven hM2 hβ g
    hg_cont hg_gauge hg_supp
  have hLHS : (fun U : GaugeConfig N L => ∏ t : ZMod (L 0), g t (timeShiftConfig t U)) =
      orientedPlaqExpProd β 2 3 h23 w := by
    funext U
    dsimp only [g]
    simp_rw [plaquetteHolonomy_timeShiftConfig]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv (axis0SliceEquiv L) _ _ fun _ => rfl
  have hRHS : ∀ t : ZMod (L 0),
      (fun U : GaugeConfig N L => ∏ s : ZMod (L 0), g t (timeShiftConfig s U)) =
        orientedPlaqExpProd β 2 3 h23 (fun x => w (Function.update x 0 t)) := by
    intro t; funext U
    dsimp only [g]
    simp_rw [plaquetteHolonomy_timeShiftConfig]
    rw [← Fintype.prod_prod_type']
    refine Fintype.prod_equiv (axis0SliceEquiv L) _ _ fun p => ?_
    dsimp only [axis0SliceEquiv, Equiv.coe_fn_mk]
    simp only [← timeShiftSite_update_zero t p.1 p.2.2]
  rw [hLHS, abs_of_nonneg (wilsonExpectation_orientedPlaqExpProd_nonneg β 2 3 h23 w), ← heven] at hcb
  simpa only [hRHS] using hcb

private theorem orientedPlaqExpProd_temporalSlab_axis0_pow_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} [NeZero M] (heven : L 0 = 2 * M) (β : ℝ)
    (ν : Fin 4) (h0ν : (0 : Fin 4) < ν) (w : Site4D L → Bool) :
    (wilsonExpectation N L β
        (orientedPlaqExpProd β 0 ν h0ν w)) ^ (L 0) ≤
      ∏ t : ZMod (L 0),
        wilsonExpectation N L β
          (orientedPlaqExpProd β 0 ν h0ν (fun x => w (Function.update x 0 t))) := by
  have hM_pos : 0 < M := NeZero.pos M
  have hν_ne : ν ≠ 0 := ne_of_gt h0ν
  let f : ZMod (L 0) → GaugeConfig N L → ℝ := fun t U =>
    ∏ y : { y : Site4D L // y 0 = 0 },
      if w (timeShiftSite t y.1) then
        Real.exp (β * (1 - ((plaquetteHolonomy U ⟨(y.1, (0, ν)), h0ν⟩).1.trace.re) / (N : ℝ)))
      else 1
  have hf_cont : ∀ t, Continuous (f t) := by
    intro t; refine continuous_finsetProd Finset.univ fun y _ => ?_
    split_ifs
    · exact Real.continuous_exp.comp
        (continuous_const.mul (continuous_orientedPlaqDefect ⟨(y.1, (0, ν)), h0ν⟩))
    · exact continuous_const
  have hf_supp : ∀ t U₁ U₂,
      (∀ e : Link4D L, IsTemporalSlabZeroLink e → U₁ e = U₂ e) → f t U₁ = f t U₂ := by
    intro t U₁ U₂ hEq; refine Finset.prod_congr rfl fun y _ => ?_
    split_ifs
    · have hy0 : y.1 0 = 0 := y.2
      have hval0 : (y.1 0).val = 0 := by rw [hy0, ZMod.val_zero]
      have he1 : IsTemporalSlabZeroLink (y.1, (0 : Fin 4)) := by
        simp [IsTemporalSlabZeroLink, hval0]
      have he2 : IsTemporalSlabZeroLink (shiftSite y.1 0, ν) := by
        simp only [IsTemporalSlabZeroLink, hν_ne, ↓reduceIte]
        right
        have hs1 : (shiftSite y.1 0) 0 = ((1 : ℕ) : ZMod (L 0)) := by simp [shiftSite, hy0]
        rw [hs1, ZMod.val_natCast_of_lt (by omega)]
      have he3 : IsTemporalSlabZeroLink (shiftSite y.1 ν, (0 : Fin 4)) := by
        simp [IsTemporalSlabZeroLink, shiftSite, Function.update_of_ne (Ne.symm hν_ne), hval0]
      have he4 : IsTemporalSlabZeroLink (y.1, ν) := by
        simp [IsTemporalSlabZeroLink, hν_ne, hval0]
      have hhol : plaquetteHolonomy U₁ ⟨(y.1, (0, ν)), h0ν⟩ =
          plaquetteHolonomy U₂ ⟨(y.1, (0, ν)), h0ν⟩ := by
        unfold plaquetteHolonomy; dsimp only
        rw [hEq _ he1, hEq _ he2, hEq _ he3, hEq _ he4]
      rw [hhol]
    · rfl
  have hf_symm : ∀ t, slabReflectObs (f t) = f t := by
    intro t; funext U
    unfold slabReflectObs
    dsimp only [f]
    refine Finset.prod_congr rfl fun y _ => ?_
    split_ifs
    · have hy0 : y.1 0 = 0 := y.2
      let q : Plaquette4D L := ⟨(timeShiftSite (-1 : ZMod (L 0)) y.1, (0, ν)), h0ν⟩
      have hshift : plaquetteHolonomy (timeShiftConfig (-1 : ZMod (L 0)) (siteReflectConfig U))
          ⟨(y.1, (0, ν)), h0ν⟩ = plaquetteHolonomy (siteReflectConfig U) q :=
        plaquetteHolonomy_timeShiftConfig (-1) (siteReflectConfig U) y.1 0 ν h0ν
      have href : reflectPlaquette q = ⟨(y.1, (0, ν)), h0ν⟩ := by
        ext1
        simp only [reflectPlaquette, q, ↓reduceIte, Prod.mk.injEq, and_true]
        ext τ
        by_cases hτ : τ = 0
        · subst hτ
          simp only [siteReflectShift, timeShiftSite, Function.update_self, hy0]
          ring
        · simp [siteReflectShift, timeShiftSite, Function.update_of_ne hτ]
      rw [hshift, plaquetteHolonomy_siteReflectConfig_re_trace, href]
    · rfl
  have hcb := abs_wilsonExpectation_slabChessboard_symmetric_pow_le N L heven β f
    hf_cont hf_supp hf_symm
  have hLHS : (fun U : GaugeConfig N L => ∏ t : ZMod (L 0), f t (timeShiftConfig t U)) =
      orientedPlaqExpProd β 0 ν h0ν w := by
    funext U
    dsimp only [f]
    simp_rw [plaquetteHolonomy_timeShiftConfig]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv (axis0SliceEquiv L) _ _ fun _ => rfl
  have hRHS : ∀ t : ZMod (L 0),
      (fun U : GaugeConfig N L => ∏ s : ZMod (L 0), f t (timeShiftConfig s U)) =
        orientedPlaqExpProd β 0 ν h0ν (fun x => w (Function.update x 0 t)) := by
    intro t; funext U
    dsimp only [f]
    simp_rw [plaquetteHolonomy_timeShiftConfig]
    rw [← Fintype.prod_prod_type']
    refine Fintype.prod_equiv (axis0SliceEquiv L) _ _ fun p => ?_
    dsimp only [axis0SliceEquiv, Equiv.coe_fn_mk]
    simp only [← timeShiftSite_update_zero t p.1 p.2.2]
  rw [hLHS, abs_of_nonneg (wilsonExpectation_orientedPlaqExpProd_nonneg β 0 ν h0ν w), ← heven] at hcb
  simpa only [hRHS] using hcb

private theorem symm_update_zero_spacetimePermSiteEquiv
    (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ} (x : Site4D L) (t : ZMod (L (σ.symm 0))) :
    (spacetimePermSiteEquiv σ L).symm (Function.update (spacetimePermSiteEquiv σ L x) 0 t) =
      Function.update x (σ.symm 0) t := by
  apply (spacetimePermSiteEquiv σ L).injective
  rw [Equiv.apply_symm_apply]
  ext ρ
  by_cases hρ : ρ = 0
  · subst hρ
    change Function.update (spacetimePermSiteEquiv σ L x) 0 t 0 =
      Function.update x (σ.symm 0) t (σ.symm 0)
    simp
  · have hne : σ.symm ρ ≠ σ.symm 0 := σ.symm.injective.ne hρ
    change Function.update (spacetimePermSiteEquiv σ L x) 0 t ρ =
      Function.update x (σ.symm 0) t (σ.symm ρ)
    rw [Function.update_of_ne hρ, Function.update_of_ne hne]
    rfl

private theorem orientedPlaqExpProd_spatialSlice_axis1_pow_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} (heven : L 1 = 2 * M) (hM2 : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    (w : Site4D L → Bool) :
    (wilsonExpectation N L β
        (orientedPlaqExpProd β 2 3 (by decide) w)) ^ (L 1) ≤
      ∏ t : ZMod (L 1),
        wilsonExpectation N L β
          (orientedPlaqExpProd β 2 3 (by decide) (fun x => w (Function.update x 1 t))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hperm := wilsonExpectation_orientedPlaqExpProd_perm (N := N) σ β 2 3 (by decide) w
  rw [hperm]
  have heven' : spacetimePermDim σ L 0 = 2 * M := heven
  have hstep := orientedPlaqExpProd_spatialSlice_axis0_pow_le (N := N)
    (L := spacetimePermDim σ L) heven' hM2 hβ
    (fun x' => w ((spacetimePermSiteEquiv σ L).symm x'))
  refine hstep.trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun t _ => ?_
  have hback := wilsonExpectation_orientedPlaqExpProd_perm (N := N) σ β 2 3 (by decide)
    (fun x => w (Function.update x 1 t))
  rw [hback]
  congr 1; funext U'; congr 1; funext x'
  obtain ⟨x, rfl⟩ := (spacetimePermSiteEquiv σ L).surjective x'
  rw [Equiv.symm_apply_apply, symm_update_zero_spacetimePermSiteEquiv σ x t]
  rfl

private theorem orientedPlaqExpProd_temporalSlab_axis2_pow_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} [NeZero M] (heven : L 2 = 2 * M) (β : ℝ)
    (w : Site4D L → Bool) :
    (wilsonExpectation N L β
        (orientedPlaqExpProd β 2 3 (by decide) w)) ^ (L 2) ≤
      ∏ t : ZMod (L 2),
        wilsonExpectation N L β
          (orientedPlaqExpProd β 2 3 (by decide) (fun x => w (Function.update x 2 t))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  have hperm := wilsonExpectation_orientedPlaqExpProd_perm (N := N) σ β 2 3 (by decide) w
  rw [hperm]
  have heven' : spacetimePermDim σ L 0 = 2 * M := heven
  have hstep := orientedPlaqExpProd_temporalSlab_axis0_pow_le (N := N)
    (L := spacetimePermDim σ L) heven' β 3 (by decide)
    (fun x' => w ((spacetimePermSiteEquiv σ L).symm x'))
  refine hstep.trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun t _ => ?_
  have hback := wilsonExpectation_orientedPlaqExpProd_perm (N := N) σ β 2 3 (by decide)
    (fun x => w (Function.update x 2 t))
  rw [hback]
  congr 1; funext U'; congr 1; funext x'
  obtain ⟨x, rfl⟩ := (spacetimePermSiteEquiv σ L).surjective x'
  rw [Equiv.symm_apply_apply, symm_update_zero_spacetimePermSiteEquiv σ x t]
  rfl

private theorem orientedPlaqExpProd_temporalSlab_axis3_pow_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} [NeZero M] (heven : L 3 = 2 * M) (β : ℝ)
    (w : Site4D L → Bool) :
    (wilsonExpectation N L β
        (orientedPlaqExpProd β 2 3 (by decide) w)) ^ (L 3) ≤
      ∏ t : ZMod (L 3),
        wilsonExpectation N L β
          (orientedPlaqExpProd β 2 3 (by decide) (fun x => w (Function.update x 3 t))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  have hperm := wilsonExpectation_orientedPlaqExpProd_perm (N := N) σ β 2 3 (by decide) w
  rw [hperm]
  have heven' : spacetimePermDim σ L 0 = 2 * M := heven
  have hstep := orientedPlaqExpProd_temporalSlab_axis0_pow_le (N := N)
    (L := spacetimePermDim σ L) heven' β 2 (by decide)
    (fun x' => w ((spacetimePermSiteEquiv σ L).symm x'))
  refine hstep.trans (le_of_eq ?_)
  refine Finset.prod_congr rfl fun t _ => ?_
  have hback := wilsonExpectation_orientedPlaqExpProd_perm (N := N) σ β 2 3 (by decide)
    (fun x => w (Function.update x 3 t))
  rw [hback]
  congr 1; funext U'; congr 1; funext x'
  obtain ⟨x, rfl⟩ := (spacetimePermSiteEquiv σ L).surjective x'
  rw [Equiv.symm_apply_apply, symm_update_zero_spacetimePermSiteEquiv σ x t]
  rfl

private theorem prod_pow_le_of_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (m : ℕ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, (f i) ^ m ≤ g i) :
    (∏ i ∈ s, f i) ^ m ≤ ∏ i ∈ s, g i := by
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun i hi => pow_nonneg (hf i hi) m) hle

private theorem card_site4D_eq_prod4 (L : Fin 4 → ℕ) [∀ α, NeZero (L α)] :
    Fintype.card (Site4D L) = L 0 * L 1 * L 2 * L 3 := by
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [ZMod.card]

private def site4DTupleEquiv (L : Fin 4 → ℕ) :
    (((ZMod (L 0) × ZMod (L 1)) × ZMod (L 2)) × ZMod (L 3)) ≃ Site4D L where
  toFun q := fun
    | 0 => q.1.1.1
    | 1 => q.1.1.2
    | 2 => q.1.2
    | 3 => q.2
  invFun z := (((z 0, z 1), z 2), z 3)
  left_inv q := by rcases q with ⟨⟨⟨a, b⟩, c⟩, d⟩; rfl
  right_inv z := by ext α; fin_cases α <;> rfl

private theorem orientedPlaqExpProd_23_fourAxis_pow_le
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M₀ M₁ M₂ M₃ : ℕ} [NeZero M₂] [NeZero M₃]
    (h0 : L 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    (h1 : L 1 = 2 * M₁) (hM₁ : 2 ≤ M₁)
    (h2 : L 2 = 2 * M₂) (h3 : L 3 = 2 * M₃)
    {β : ℝ} (hβ : 0 ≤ β) (S : Finset (Site4D L)) :
    (wilsonExpectation N L β
        (orientedPlaqExpProd β 2 3 (by decide) (fun x => decide (x ∈ S)))) ^
        (Fintype.card (Site4D L)) ≤
      (partitionFunction N L β)⁻¹ ^ S.card := by
  let h23 : (2 : Fin 4) < 3 := by decide
  let w₀ : Site4D L → Bool := fun x => decide (x ∈ S)
  let E (w : Site4D L → Bool) : ℝ :=
    wilsonExpectation N L β (orientedPlaqExpProd β 2 3 h23 w)
  have hE_nn : ∀ w, 0 ≤ E w := wilsonExpectation_orientedPlaqExpProd_nonneg β 2 3 h23
  let w₁ (t₀ : ZMod (L 0)) : Site4D L → Bool := fun x => w₀ (Function.update x 0 t₀)
  let w₂ (t₀ : ZMod (L 0)) (t₁ : ZMod (L 1)) : Site4D L → Bool :=
    fun x => w₁ t₀ (Function.update x 1 t₁)
  let w₃ (t₀ : ZMod (L 0)) (t₁ : ZMod (L 1)) (t₂ : ZMod (L 2)) : Site4D L → Bool :=
    fun x => w₂ t₀ t₁ (Function.update x 2 t₂)
  let w₄ (t₀ : ZMod (L 0)) (t₁ : ZMod (L 1)) (t₂ : ZMod (L 2)) (t₃ : ZMod (L 3)) :
      Site4D L → Bool :=
    fun x => w₃ t₀ t₁ t₂ (Function.update x 3 t₃)
  have hs0 : (E w₀) ^ (L 0) ≤ ∏ t₀ : ZMod (L 0), E (w₁ t₀) :=
    orientedPlaqExpProd_spatialSlice_axis0_pow_le h0 hM₀ hβ w₀
  have hs1 : (E w₀) ^ (L 0 * L 1) ≤
      ∏ t₀ : ZMod (L 0), ∏ t₁ : ZMod (L 1), E (w₂ t₀ t₁) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (hE_nn w₀) _) hs0 (L 1)).trans
      (prod_pow_le_of_le Finset.univ (L 1) (fun t₀ _ => hE_nn _)
        (fun t₀ _ => orientedPlaqExpProd_spatialSlice_axis1_pow_le h1 hM₁ hβ (w₁ t₀)))
  have hs2 : (E w₀) ^ (L 0 * L 1 * L 2) ≤
      ∏ t₀ : ZMod (L 0), ∏ t₁ : ZMod (L 1), ∏ t₂ : ZMod (L 2), E (w₃ t₀ t₁ t₂) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (hE_nn w₀) _) hs1 (L 2)).trans ?_
    refine prod_pow_le_of_le Finset.univ (L 2)
      (fun t₀ _ => Finset.prod_nonneg fun t₁ _ => hE_nn _) fun t₀ _ => ?_
    exact prod_pow_le_of_le Finset.univ (L 2) (fun t₁ _ => hE_nn _)
      (fun t₁ _ => orientedPlaqExpProd_temporalSlab_axis2_pow_le h2 β (w₂ t₀ t₁))
  have hs3 : (E w₀) ^ (L 0 * L 1 * L 2 * L 3) ≤
      ∏ t₀ : ZMod (L 0), ∏ t₁ : ZMod (L 1), ∏ t₂ : ZMod (L 2), ∏ t₃ : ZMod (L 3),
        E (w₄ t₀ t₁ t₂ t₃) := by
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (hE_nn w₀) _) hs2 (L 3)).trans ?_
    refine prod_pow_le_of_le Finset.univ (L 3)
      (fun t₀ _ => Finset.prod_nonneg fun t₁ _ => Finset.prod_nonneg fun t₂ _ => hE_nn _)
      fun t₀ _ => ?_
    refine prod_pow_le_of_le Finset.univ (L 3)
      (fun t₁ _ => Finset.prod_nonneg fun t₂ _ => hE_nn _) fun t₁ _ => ?_
    exact prod_pow_le_of_le Finset.univ (L 3) (fun t₂ _ => hE_nn _)
      (fun t₂ _ => orientedPlaqExpProd_temporalSlab_axis3_pow_le h3 β (w₃ t₀ t₁ t₂))
  rw [card_site4D_eq_prod4 L]
  refine hs3.trans ?_
  have hw₄_eq : ∀ (t₀ : ZMod (L 0)) (t₁ : ZMod (L 1)) (t₂ : ZMod (L 2)) (t₃ : ZMod (L 3)),
      w₄ t₀ t₁ t₂ t₃ = fun _ => w₀ (site4DTupleEquiv L (((t₀, t₁), t₂), t₃)) := by
    intro t₀ t₁ t₂ t₃; funext x
    dsimp only [w₄, w₃, w₂, w₁]
    apply congrArg w₀; ext α; fin_cases α <;> rfl
  have hhom_true : E (fun _ => true) ≤ (partitionFunction N L β)⁻¹ := by
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    have hpt : ∀ U : GaugeConfig N L,
        orientedPlaqExpProd β 2 3 h23 (fun _ => true) U * boltzmannWeight β U ≤ 1 := by
      intro U
      unfold orientedPlaqExpProd boltzmannWeight
      simp only [↓reduceIte, ← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      have hsub : (∑ x : Site4D L,
          (1 - ((plaquetteHolonomy U ⟨(x, (2, 3)), h23⟩).1.trace.re) / (N : ℝ))) ≤
          ∑ p : Plaquette4D L,
            (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
        let emb : Site4D L ↪ Plaquette4D L :=
          ⟨fun x => ⟨(x, (2, 3)), h23⟩, fun x₁ x₂ h => by
            have h1 := congrArg Subtype.val h
            exact congrArg Prod.fst h1⟩
        have hmap : (∑ x : Site4D L,
            (1 - ((plaquetteHolonomy U ⟨(x, (2, 3)), h23⟩).1.trace.re) / (N : ℝ))) =
            ∑ p ∈ Finset.univ.map emb,
              (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) :=
          (Finset.sum_map Finset.univ emb
            (fun p : Plaquette4D L => 1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))).symm
        rw [hmap]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun p _ _ => plaquetteDefect_nonneg hN U p)
      unfold wilsonAction
      have hmul := mul_le_mul_of_nonneg_left hsub hβ
      linarith
    unfold E wilsonExpectation
    refine (div_le_div_of_nonneg_right ?_ hZ_pos.le).trans (by rw [one_div])
    have hint : Integrable
        (fun U : GaugeConfig N L =>
          orientedPlaqExpProd β 2 3 h23 (fun _ => true) U * boltzmannWeight β U)
        (configHaar N L) :=
      ((continuous_orientedPlaqExpProd β 2 3 h23 _).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ _U : GaugeConfig N L, (1 : ℝ) ∂(configHaar N L)) = 1 := by
      simp [Measure.real, measure_univ]
    rw [← h1]
    exact integral_mono hint (integrable_const 1) hpt
  have hhom_false : E (fun _ => false) = 1 := by
    unfold E orientedPlaqExpProd
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one,
      ← integral_wilsonMeasure, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hprod_flat :
      (∏ t₀ : ZMod (L 0), ∏ t₁ : ZMod (L 1), ∏ t₂ : ZMod (L 2), ∏ t₃ : ZMod (L 3),
        E (w₄ t₀ t₁ t₂ t₃)) =
      ∏ z : Site4D L, E (fun _ => w₀ z) := by
    simp_rw [hw₄_eq]
    rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    exact Fintype.prod_equiv (site4DTupleEquiv L)
      (fun q => E (fun _ => w₀ (site4DTupleEquiv L (((q.1.1.1, q.1.1.2), q.1.2), q.2))))
      (fun z => E (fun _ => w₀ z))
      (fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl)
  rw [hprod_flat]
  have hbound : (∏ z : Site4D L, E (fun _ => w₀ z)) ≤
      ∏ z : Site4D L, (if z ∈ S then (partitionFunction N L β)⁻¹ else 1) := by
    refine Finset.prod_le_prod₀ (fun z _ => hE_nn _) fun z _ => ?_
    by_cases hz : z ∈ S
    · simp only [w₀, hz, decide_true, ↓reduceIte]; exact hhom_true
    · simp only [w₀, hz, decide_false, ↓reduceIte]; rw [hhom_false]
  refine hbound.trans (le_of_eq ?_)
  rw [← Finset.prod_filter]
  have hfilt : Finset.univ.filter (fun z : Site4D L => z ∈ S) = S := by ext z; simp
  rw [hfilt, Finset.prod_const]


private def orientTo23Perm (μ ν : Fin 4) : Equiv.Perm (Fin 4) :=
  match μ, ν with
  | 0, 1 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 0, 2 => Equiv.swap 0 3
  | 0, 3 => Equiv.swap 0 2
  | 1, 2 => Equiv.swap 1 3
  | 1, 3 => Equiv.swap 1 2
  | _, _ => Equiv.refl (Fin 4)

private theorem orientTo23Perm_min_max {μ ν : Fin 4} (hμν : μ < ν) :
    min (orientTo23Perm μ ν μ) (orientTo23Perm μ ν ν) = 2 ∧
      max (orientTo23Perm μ ν μ) (orientTo23Perm μ ν ν) = 3 := by
  fin_cases μ <;> fin_cases ν <;> simp_all <;> decide

private theorem orientTo23Perm_symm_perp {μ ν : Fin 4} (hμν : μ < ν) :
    ((orientTo23Perm μ ν).symm 0 ≠ μ ∧ (orientTo23Perm μ ν).symm 0 ≠ ν) ∧
      ((orientTo23Perm μ ν).symm 1 ≠ μ ∧ (orientTo23Perm μ ν).symm 1 ≠ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp_all <;> decide

/-- **Full `|Site4D L|`-Power Four-Axis Oriented Plaquette Exponential-Moment Chessboard Bound**:
For `1 ≤ N`, `0 ≤ β`, any plaquette orientation `(μ, ν)` (`μ < ν`) on a periodic 4D torus `L`
whose side lengths are all even (`∀ α, Even (L α)`) with length at least `4` on the two axes
perpendicular to the `(μ, ν)` plane (`∀ ρ, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ`), and any subset
`S : Finset (Site4D L)` of anchor sites,
`⟨∏ x ∈ S, exp (β * (1 - Re Tr U_{x,(μ,ν)} / N))⟩ ^ |Site4D L| ≤ (partitionFunction N L β)⁻¹ ^ S.card`. -/
theorem wilsonExpectation_prod_exp_orientedPlaquetteDefect_pow_le
    {N : ℕ} (hN : 1 ≤ N) (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (μ ν : Fin 4) (hμν : μ < ν)
    (heven : ∀ α : Fin 4, Even (L α))
    (hperp : ∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ)
    {β : ℝ} (hβ : 0 ≤ β) (S : Finset (Site4D L)) :
    (wilsonExpectation N L β
        (fun U => ∏ x ∈ S,
          Real.exp (β * (1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / (N : ℝ))))) ^
        (Fintype.card (Site4D L)) ≤
      (partitionFunction N L β)⁻¹ ^ S.card := by
  have hobs : (fun U : GaugeConfig N L => ∏ x ∈ S,
        Real.exp (β * (1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / (N : ℝ)))) =
      orientedPlaqExpProd β μ ν hμν (fun x => decide (x ∈ S)) := by
    funext U
    unfold orientedPlaqExpProd
    rw [← Finset.prod_filter]
    have hfilt : Finset.univ.filter (fun x : Site4D L => decide (x ∈ S) = true) = S := by
      ext x; simp
    rw [hfilt]
  rw [hobs]
  let σ := orientTo23Perm μ ν
  let L' := spacetimePermDim σ L
  have hperm := wilsonExpectation_orientedPlaqExpProd_perm (N := N) σ β μ ν hμν
    (fun x => decide (x ∈ S))
  obtain ⟨hmin, hmax⟩ := orientTo23Perm_min_max hμν
  obtain ⟨⟨h0μ, h0ν⟩, ⟨h1μ, h1ν⟩⟩ := orientTo23Perm_symm_perp hμν
  let S' : Finset (Site4D L') := S.map (spacetimePermSiteEquiv σ L).toEmbedding
  have hS'_card : S'.card = S.card := Finset.card_map _
  have hw' : (fun x' : Site4D L' => decide ((spacetimePermSiteEquiv σ L).symm x' ∈ S)) =
      (fun x' : Site4D L' => decide (x' ∈ S')) := by
    funext x'
    simp only [S', Finset.mem_map_equiv]
  have hexp_eq :
      wilsonExpectation N L β (orientedPlaqExpProd β μ ν hμν (fun x => decide (x ∈ S))) =
        wilsonExpectation N L' β (orientedPlaqExpProd β 2 3 (by decide)
          (fun x' => decide (x' ∈ S'))) := by
    let h23 : (2 : Fin 4) < 3 := by decide
    rw [hperm, hw']
    congr 1; funext U'
    unfold orientedPlaqExpProd
    refine Finset.prod_congr rfl fun x' _ => ?_
    split_ifs
    · have hp : (⟨(x', (min (σ μ) (σ ν), max (σ μ) (σ ν))),
          min_lt_max.mpr (σ.injective.ne (ne_of_lt hμν))⟩ : Plaquette4D L') =
        ⟨(x', (2, 3)), h23⟩ := by
        ext1
        exact Prod.ext rfl (Prod.ext hmin hmax)
      rw [hp]
    · rfl
  have hcard_site : Fintype.card (Site4D L) = Fintype.card (Site4D L') :=
    Fintype.card_congr (spacetimePermSiteEquiv σ L)
  rcases heven (σ.symm 0) with ⟨M₀, hM₀_eq⟩
  rcases heven (σ.symm 1) with ⟨M₁, hM₁_eq⟩
  rcases heven (σ.symm 2) with ⟨M₂, hM₂_eq⟩
  rcases heven (σ.symm 3) with ⟨M₃, hM₃_eq⟩
  have h0' : L' 0 = 2 * M₀ := by change L (σ.symm 0) = 2 * M₀; omega
  have h1' : L' 1 = 2 * M₁ := by change L (σ.symm 1) = 2 * M₁; omega
  have h2' : L' 2 = 2 * M₂ := by change L (σ.symm 2) = 2 * M₂; omega
  have h3' : L' 3 = 2 * M₃ := by change L (σ.symm 3) = 2 * M₃; omega
  have hL0_4 : 4 ≤ L' 0 := hperp (σ.symm 0) h0μ h0ν
  have hL1_4 : 4 ≤ L' 1 := hperp (σ.symm 1) h1μ h1ν
  have hM₀_2 : 2 ≤ M₀ := by omega
  have hM₁_2 : 2 ≤ M₁ := by omega
  have : NeZero M₂ := ⟨by have := NeZero.ne (L' 2); omega⟩
  have : NeZero M₃ := ⟨by have := NeZero.ne (L' 3); omega⟩
  rw [hexp_eq, hcard_site, partitionFunction_spacetimePerm N σ L β, ← hS'_card]
  exact orientedPlaqExpProd_23_fourAxis_pow_le hN h0' hM₀_2 h1' hM₁_2 h2' h3' hβ S'

/-- **Full `|Site4D L|`-Power Four-Axis Oriented Plaquette Large-Field Probability Bound**:
For `1 ≤ N`, `0 ≤ β`, any plaquette orientation `(μ, ν)` (`μ < ν`) on a periodic 4D torus `L`
with `∀ α, Even (L α)` and `∀ ρ, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ`, any threshold `δ : ℝ`, and any subset
`S : Finset (Site4D L)`,
`((wilsonMeasure N L β).real { U | ∀ x ∈ S, δ ≤ 1 - Re Tr U_{x,(μ,ν)} / N }) ^ |Site4D L| ≤
  (exp (- (β * δ))) ^ (|Site4D L| * S.card) * (partitionFunction N L β)⁻¹ ^ S.card`. -/
theorem wilsonMeasure_forall_orientedPlaquetteDefect_ge_pow_le
    {N : ℕ} (hN : 1 ≤ N) (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (μ ν : Fin 4) (hμν : μ < ν)
    (heven : ∀ α : Fin 4, Even (L α))
    (hperp : ∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ)
    {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ) (S : Finset (Site4D L)) :
    ((wilsonMeasure N L β).real
        { U : GaugeConfig N L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / (N : ℝ) }) ^
        (Fintype.card (Site4D L)) ≤
      (Real.exp (- (β * δ))) ^ (Fintype.card (Site4D L) * S.card) *
        (partitionFunction N L β)⁻¹ ^ S.card := by
  let Ev : Set (GaugeConfig N L) :=
    { U : GaugeConfig N L | ∀ x ∈ S,
      δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / (N : ℝ) }
  let c : ℝ := Real.exp ((S.card : ℝ) * (β * δ))
  have hc_pos : 0 < c := Real.exp_pos _
  let G : GaugeConfig N L → ℝ := fun U =>
    ∏ x ∈ S, Real.exp (β * (1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / (N : ℝ)))
  have hG_int : Integrable G (wilsonMeasure N L β) :=
    (continuous_finsetProd S fun x _ =>
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_orientedPlaqDefect ⟨(x, (μ, ν)), hμν⟩))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hEv_meas : MeasurableSet Ev := by
    have heq : Ev = ⋂ x ∈ S,
        { U : GaugeConfig N L |
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / (N : ℝ) } := by
      ext U; simp [Ev]
    rw [heq]
    exact Finset.measurableSet_biInter S fun x _ =>
      (isClosed_le continuous_const (continuous_orientedPlaqDefect ⟨(x, (μ, ν)), hμν⟩)).measurableSet
  have hmarkov_pt : ∀ U : GaugeConfig N L, Ev.indicator (fun _ => c) U ≤ G U := by
    intro U
    by_cases hU : U ∈ Ev
    · rw [Set.indicator_of_mem hU]
      dsimp only [c, G]
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hsum : (S.card : ℝ) * (β * δ) = ∑ _x ∈ S, (β * δ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hU x hx) hβ
    · rw [Set.indicator_of_notMem hU]
      exact Finset.prod_nonneg fun x _ => (Real.exp_pos _).le
  have hind_int : Integrable (Ev.indicator fun _ => c) (wilsonMeasure N L β) :=
    (integrable_const c).indicator hEv_meas
  have hint_le : c * (wilsonMeasure N L β).real Ev ≤ wilsonExpectation N L β G := by
    have hind_eq : (∫ U, Ev.indicator (fun _ => c) U ∂(wilsonMeasure N L β)) =
        c * (wilsonMeasure N L β).real Ev := by
      rw [integral_indicator_const _ hEv_meas, smul_eq_mul, mul_comm]
    rw [← hind_eq, ← integral_wilsonMeasure]
    exact integral_mono hind_int hG_int hmarkov_pt
  have hprob_le : (wilsonMeasure N L β).real Ev ≤
      (Real.exp (- (β * δ))) ^ S.card * wilsonExpectation N L β G := by
    have hcinv : c⁻¹ = (Real.exp (- (β * δ))) ^ S.card := by
      dsimp only [c]
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; ring
    rw [← hcinv]
    exact (le_inv_mul_iff₀ hc_pos).mpr hint_le
  have hpow := pow_le_pow_left₀ measureReal_nonneg hprob_le (Fintype.card (Site4D L))
  refine hpow.trans ?_
  rw [mul_pow, ← pow_mul, mul_comm S.card (Fintype.card (Site4D L))]
  exact mul_le_mul_of_nonneg_left
    (wilsonExpectation_prod_exp_orientedPlaquetteDefect_pow_le hN L μ ν hμν heven hperp hβ S)
    (pow_nonneg (Real.exp_pos _).le _)

private theorem exists_oriented_subcontour_of_card
    {L : Fin 4 → ℕ} (P : Finset (Plaquette4D L)) {k : ℕ} (hk : 6 * k ≤ P.card + 5) :
    ∃ (μ ν : Fin 4) (hμν : μ < ν) (S : Finset (Site4D L)),
      S.card = k ∧ ∀ x ∈ S, (⟨(x, (μ, ν)), hμν⟩ : Plaquette4D L) ∈ P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨0, 1, by decide, ∅, rfl, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
  · let Ori := { q : Fin 4 × Fin 4 // q.1 < q.2 }
    have hcard_ori : Fintype.card Ori = 6 := by decide
    have hex_ori : ∃ q : Ori,
        k ≤ (P.filter (fun p : Plaquette4D L => (⟨p.1.2, p.2⟩ : Ori) = q)).card := by
      by_contra hnot
      simp only [not_exists, not_le] at hnot
      have hpart : P.card = ∑ q : Ori,
          (P.filter (fun p : Plaquette4D L => (⟨p.1.2, p.2⟩ : Ori) = q)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise
          (f := fun p : Plaquette4D L => (⟨p.1.2, p.2⟩ : Ori))
          (fun _ _ => Finset.mem_univ _)]
      have hsum_le : (∑ q : Ori,
          (P.filter (fun p : Plaquette4D L => (⟨p.1.2, p.2⟩ : Ori) = q)).card) ≤
          ∑ _q : Ori, (k - 1) :=
        Finset.sum_le_sum fun q _ => Nat.le_sub_one_of_lt (hnot q)
      rw [Finset.sum_const, Finset.card_univ, hcard_ori, smul_eq_mul] at hsum_le
      omega
    rcases hex_ori with ⟨⟨⟨μ, ν⟩, hμν⟩, hfib_ge⟩
    let Pf := P.filter (fun p : Plaquette4D L =>
      (⟨p.1.2, p.2⟩ : Ori) = ⟨(μ, ν), hμν⟩)
    let S₀ : Finset (Site4D L) := Pf.image (fun p => p.1.1)
    have hinj : Set.InjOn (fun p : Plaquette4D L => p.1.1) (Pf : Set (Plaquette4D L)) := by
      intro p₁ hp₁ p₂ hp₂ hx
      have h1 : p₁.1.2 = (μ, ν) :=
        congrArg Subtype.val (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1.2 = (μ, ν) :=
        congrArg Subtype.val (Finset.mem_filter.mp hp₂).2
      ext1
      exact Prod.ext hx (h1.trans h2.symm)
    have hS₀_card : k ≤ S₀.card := by
      rwa [Finset.card_image_of_injOn hinj]
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hS₀_card
    refine ⟨μ, ν, hμν, S, hS_card, fun x hx => ?_⟩
    obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_image.mp (hS_sub hx)
    obtain ⟨hpP, hp_ori⟩ := Finset.mem_filter.mp hp_mem
    have hp_eq : (⟨(p.1.1, (μ, ν)), hμν⟩ : Plaquette4D L) = p := by
      ext1
      exact Prod.ext rfl (congrArg Subtype.val hp_ori).symm
    rwa [hp_eq]

/-- **Full `|Site4D L|`-Power Four-Axis Multi-Orientation Contour Chessboard Bound**:
On any periodic 4D torus `L` whose four side lengths are all even and at least `4`
(`∀ α, Even (L α)` and `∀ α, 4 ≤ L α`), for `1 ≤ N`, `0 ≤ β`, any threshold `δ : ℝ`, any arbitrary
multi-orientation plaquette set `P : Finset (Plaquette4D L)`, and any `k : ℕ` with
`6 * k ≤ P.card + 5` (i.e. `k ≤ ⌈P.card / 6⌉`),
`((wilsonMeasure N L β).real { U | ∀ p ∈ P, δ ≤ 1 - Re Tr U_p / N }) ^ |Site4D L| ≤
  (exp (- (β * δ))) ^ (|Site4D L| * k) * (partitionFunction N L β)⁻¹ ^ k`. -/
theorem wilsonMeasure_forall_plaquetteDefect_ge_pow_le
    {N : ℕ} (hN : 1 ≤ N) (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, Even (L α))
    (hL4 : ∀ α : Fin 4, 4 ≤ L α)
    {β : ℝ} (hβ : 0 ≤ β) (δ : ℝ)
    (P : Finset (Plaquette4D L)) {k : ℕ} (hk : 6 * k ≤ P.card + 5) :
    ((wilsonMeasure N L β).real
        { U : GaugeConfig N L | ∀ p ∈ P,
          δ ≤ 1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) }) ^
        (Fintype.card (Site4D L)) ≤
      (Real.exp (- (β * δ))) ^ (Fintype.card (Site4D L) * k) *
        (partitionFunction N L β)⁻¹ ^ k := by
  obtain ⟨μ, ν, hμν, S, hS_card, hS_mem⟩ := exists_oriented_subcontour_of_card P hk
  have hsub :
      { U : GaugeConfig N L | ∀ p ∈ P,
          δ ≤ 1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) } ⊆
      { U : GaugeConfig N L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / (N : ℝ) } :=
    fun U hU x hx => hU ⟨(x, (μ, ν)), hμν⟩ (hS_mem x hx)
  have hmeas_le :
      (wilsonMeasure N L β).real
        { U : GaugeConfig N L | ∀ p ∈ P,
          δ ≤ 1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) } ≤
      (wilsonMeasure N L β).real
        { U : GaugeConfig N L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / (N : ℝ) } :=
    measureReal_mono hsub
  have hmono := pow_le_pow_left₀ measureReal_nonneg hmeas_le (Fintype.card (Site4D L))
  rw [← hS_card]
  exact hmono.trans
    (wilsonMeasure_forall_orientedPlaquetteDefect_ge_pow_le hN L μ ν hμν heven
      (fun ρ _ _ => hL4 ρ) hβ δ S)

/-! ## Section 3: Volume-Independent Quantitative 4D `SU(2)` Single-Plaquette & Contour Peierls Tail Bounds -/

private theorem su2_partitionFunction_inv_le_pow_card_site4D
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)] {β : ℝ} (hβ : 0 ≤ β)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    (partitionFunction 2 L β)⁻¹ ≤
      (Real.exp (192 * β * r ^ 2) *
        (((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) ^ 4) ^
        (Fintype.card (Site4D L)) := by
  let c : ℝ := (16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3
  have h1m_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hc_pos : 0 < c := by
    have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1m_pos
    dsimp only [c]; positivity
  have hc_le_one : c ≤ 1 := by
    have hlow := (sunHaar_two_defectBall_bounds hr₀.le hr₁.le).1
    have huniv : (sunHaar 2).real { Ξ : SUN 2 | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 } ≤ 1 := by
      calc (sunHaar 2).real { Ξ : SUN 2 | 1 - (Ξ.1.trace.re) / 2 ≤ 2 * r ^ 2 }
          ≤ (sunHaar 2).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [Measure.real, measure_univ]
    exact hlow.trans huniv
  have h1_le_cinv : 1 ≤ c⁻¹ := one_le_inv₀ hc_pos |>.mpr hc_le_one
  have hZ_ge := su2_partitionFunction_ge_of_defectBall L hβ hr₀.le hr₁.le
  have hlow_pos :
      0 < Real.exp (- (192 * β * (Fintype.card (Site4D L) : ℝ) * r ^ 2)) *
        c ^ (3 * Fintype.card (Site4D L) + 1) :=
    mul_pos (Real.exp_pos _) (pow_pos hc_pos _)
  have hinv_le : (partitionFunction 2 L β)⁻¹ ≤
      Real.exp (192 * β * (Fintype.card (Site4D L) : ℝ) * r ^ 2) *
        (c⁻¹) ^ (3 * Fintype.card (Site4D L) + 1) := by
    refine (inv_anti₀ hlow_pos hZ_ge).trans (le_of_eq ?_)
    rw [mul_inv, Real.exp_neg, inv_inv, inv_pow]
  have hsite_pos : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨0⟩
  have hexp_pow : Real.exp (192 * β * (Fintype.card (Site4D L) : ℝ) * r ^ 2) =
      (Real.exp (192 * β * r ^ 2)) ^ (Fintype.card (Site4D L)) := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hcinv_pow : (c⁻¹) ^ (3 * Fintype.card (Site4D L) + 1) ≤
      ((c⁻¹) ^ 4) ^ (Fintype.card (Site4D L)) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1_le_cinv (by omega)
  refine hinv_le.trans ?_
  refine (mul_le_mul_of_nonneg_left hcinv_pow (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [hexp_pow, ← mul_pow]

/-- **Volume-Independent Quantitative 4D `SU(2)` Oriented Plaquette Peierls Tail Bound**:
On any periodic 4D torus `L` with `∀ α, Even (L α)` and `∀ ρ, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ`, for every
`β ≥ 0`, every radius `r ∈ (0, 1)`, every threshold `δ : ℝ`, and every site subset
`S : Finset (Site4D L)`, combining the full `|Site4D L|`-power four-axis chessboard bound with
`su2_partitionFunction_ge_of_defectBall` cancels `|Site4D L|` algebraically without fractional
powers and eliminates all finite-volume growth:
`(wilsonMeasure 2 L β).real { U | ∀ x ∈ S, δ ≤ 1 - Re Tr U_{x,(μ,ν)} / 2 } ≤
  (exp (- (β * (δ - 192 * r ^ 2))) * (((16 / (3 * π)) * √(1 - r ^ 2) * r ^ 3)⁻¹) ^ 4) ^ S.card`. -/
theorem su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (μ ν : Fin 4) (hμν : μ < ν)
    (heven : ∀ α : Fin 4, Even (L α))
    (hperp : ∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (δ : ℝ) (S : Finset (Site4D L)) :
    (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 } ≤
      (Real.exp (- (β * (δ - 192 * r ^ 2))) *
        (((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) ^ 4) ^ S.card := by
  let V := Fintype.card (Site4D L)
  have hV_ne : V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  let B₀ : ℝ := Real.exp (192 * β * r ^ 2) *
    (((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) ^ 4
  let q : ℝ := Real.exp (- (β * (δ - 192 * r ^ 2))) *
    (((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) ^ 4
  have h1m_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hq_nn : 0 ≤ q := by
    have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1m_pos
    dsimp only [q]; positivity
  refine le_of_pow_le_pow_left₀ hV_ne (pow_nonneg hq_nn S.card) ?_
  have hchess :
      ((wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 }) ^ V ≤
        (Real.exp (- (β * δ))) ^ (V * S.card) * (partitionFunction 2 L β)⁻¹ ^ S.card := by
    have hraw := wilsonMeasure_forall_orientedPlaquetteDefect_ge_pow_le
      (by decide : 1 ≤ 2) L μ ν hμν heven hperp hβ δ S
    simpa only [Nat.cast_ofNat] using hraw
  refine hchess.trans ?_
  have hZ : (partitionFunction 2 L β)⁻¹ ^ S.card ≤ (B₀ ^ V) ^ S.card :=
    pow_le_pow_left₀ (inv_nonneg.mpr (partitionFunction_pos 2 L β).le)
      (su2_partitionFunction_inv_le_pow_card_site4D L hβ hr₀ hr₁) S.card
  refine (mul_le_mul_of_nonneg_left hZ (pow_nonneg (Real.exp_pos _).le _)).trans (le_of_eq ?_)
  have hf1 : (Real.exp (- (β * δ))) ^ (V * S.card) = ((Real.exp (- (β * δ))) ^ S.card) ^ V := by
    rw [mul_comm V S.card, pow_mul]
  have hf2 : (B₀ ^ V) ^ S.card = (B₀ ^ S.card) ^ V := by
    rw [← pow_mul, mul_comm V S.card, pow_mul]
  have hbase : Real.exp (- (β * δ)) * B₀ = q := by
    dsimp only [B₀, q]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hf1, hf2, ← mul_pow, ← mul_pow, hbase]

/-- **Volume-Independent Quantitative 4D `SU(2)` Single-Plaquette Peierls Tail Bound**:
Specialization of `su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le` to any single plaquette
`p : Plaquette4D L`. -/
theorem su2_wilsonMeasure_singlePlaquetteDefect_ge_le
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (p : Plaquette4D L)
    (heven : ∀ α : Fin 4, Even (L α))
    (hperp : ∀ ρ : Fin 4, ρ ≠ p.1.2.1 → ρ ≠ p.1.2.2 → 4 ≤ L ρ)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (δ : ℝ) :
    (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L |
          δ ≤ 1 - ((plaquetteHolonomy U p).1.trace.re) / 2 } ≤
      Real.exp (- (β * (δ - 192 * r ^ 2))) *
        (((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) ^ 4 := by
  rcases p with ⟨⟨x₀, ⟨μ, ν⟩⟩, hμν⟩
  have hset :
      { U : GaugeConfig 2 L |
        δ ≤ 1 - ((plaquetteHolonomy U ⟨(x₀, (μ, ν)), hμν⟩).1.trace.re) / 2 } =
      { U : GaugeConfig 2 L | ∀ x ∈ ({x₀} : Finset (Site4D L)),
        δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 } := by
    ext U; simp
  rw [hset]
  simpa using su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le
    L μ ν hμν heven hperp hβ hr₀ hr₁ δ {x₀}

/-- **Volume-Independent Quantitative 4D `SU(2)` Multi-Orientation Contour Peierls Tail Bound**:
On any periodic 4D torus `L` whose four side lengths are all even and at least `4`, for every
`β ≥ 0`, every radius `r ∈ (0, 1)`, every threshold `δ : ℝ`, every arbitrary multi-orientation
plaquette set `P : Finset (Plaquette4D L)`, and every `k : ℕ` with `6 * k ≤ P.card + 5`
(i.e. `k ≤ ⌈P.card / 6⌉`),
`(wilsonMeasure 2 L β).real { U | ∀ p ∈ P, δ ≤ 1 - Re Tr U_p / 2 } ≤
  (exp (- (β * (δ - 192 * r ^ 2))) * (((16 / (3 * π)) * √(1 - r ^ 2) * r ^ 3)⁻¹) ^ 4) ^ k`. -/
theorem su2_wilsonMeasure_forall_plaquetteDefect_ge_le
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, Even (L α))
    (hL4 : ∀ α : Fin 4, 4 ≤ L α)
    {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (δ : ℝ) (P : Finset (Plaquette4D L)) {k : ℕ} (hk : 6 * k ≤ P.card + 5) :
    (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ p ∈ P,
          δ ≤ 1 - ((plaquetteHolonomy U p).1.trace.re) / 2 } ≤
      (Real.exp (- (β * (δ - 192 * r ^ 2))) *
        (((16 / (3 * Real.pi)) * Real.sqrt (1 - r ^ 2) * r ^ 3)⁻¹) ^ 4) ^ k := by
  obtain ⟨μ, ν, hμν, S, hS_card, hS_mem⟩ := exists_oriented_subcontour_of_card P hk
  have hsub :
      { U : GaugeConfig 2 L | ∀ p ∈ P,
          δ ≤ 1 - ((plaquetteHolonomy U p).1.trace.re) / 2 } ⊆
      { U : GaugeConfig 2 L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 } :=
    fun U hU x hx => hU ⟨(x, (μ, ν)), hμν⟩ (hS_mem x hx)
  have hmeas_le :
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ p ∈ P,
          δ ≤ 1 - ((plaquetteHolonomy U p).1.trace.re) / 2 } ≤
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 } :=
    measureReal_mono hsub
  rw [← hS_card]
  exact hmeas_le.trans
    (su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le L μ ν hμν heven
      (fun ρ _ _ => hL4 ρ) hβ hr₀ hr₁ δ S)

end TruthMines.Core.MeasureTheory.GaugeTheory
