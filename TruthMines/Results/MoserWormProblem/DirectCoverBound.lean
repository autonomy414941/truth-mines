module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.MoserWormProblem.Defs
public import TruthMines.Results.MoserWormProblem.KellerQuadChirality
public import TruthMines.Results.MoserWormProblem.SymmetricKiteEvaluator
public import TruthMines.Results.MoserWormProblem.SymmetricKiteUpperWestCerts
public import TruthMines.Results.MoserWormProblem.SymmetricKiteUpperCentralCerts
public import TruthMines.Results.MoserWormProblem.SymmetricKiteUpperEastCerts
public import TruthMines.Results.MoserWormProblem.SymmetricKiteLowerFarWestSouthCerts
public import TruthMines.Results.MoserWormProblem.SymmetricKiteLowerFarWestNorthCerts
public import TruthMines.Results.MoserWormProblem.SymmetricKiteLowerCentralCerts
public import TruthMines.Results.MoserWormProblem.SymmetricKiteLowerEastCerts

/-!
# Mirror-Symmetric Kite Universal Cover and `SE(2)` Area Upper Bounds

Assembles the seven pure-kernel certificate regions for the mirror-symmetric 4-sided convex kite
`symKite`, discharges the geometric compactness, convexity, unit-segment, and `reflectX` symmetry
hypotheses, computes its exact planar Lebesgue area
`6586486847528767067 / 25548294529600000000 ≈ 0.257805343519`, and establishes new upper bounds
for both convex (`convexDirectCoverConstant`) and general (`directCoverConstant`) direct
rigid-motion (`SE(2)`) universal worm covers, alongside the failure of reflection transfer for
chiral convex `E(2)` covers.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.MoserWormProblem

/-! ## Certificate Tree Assembly and Universal Coverage -/

/-- Combined upper-cap certificate tree covering `[21, 62] × [0, 58]`. -/
def upperMidEastCertTree : CertTree :=
  .splitR 55 upperCentralCertTree upperEastCertTree

theorem upperMidEastCertTree_valid :
    checkTree symKiteSpecTrie symKiteRowTrie upperMidEastCertTree [(214, 0)] 21 62 0 58 = true :=
  splitR_ok rfl upperCentralCertTree_valid upperEastCertTree_valid

/-- Full upper-cap certificate tree covering `[0, 62] × [0, 58]` under `(214, 0)`. -/
def upperFullCertTree : CertTree :=
  .splitR 20 upperWestCertTree upperMidEastCertTree

theorem upperFullCertTree_valid :
    checkTree symKiteSpecTrie symKiteRowTrie upperFullCertTree [(214, 0)] 0 62 0 58 = true :=
  splitR_ok rfl upperWestCertTree_valid upperMidEastCertTree_valid

/-- Combined lower far-west certificate tree covering `[0, 19] × [0, 58]`. -/
def lowerFarWestCertTree : CertTree :=
  .splitQ 5 lowerFarWestSouthCertTree lowerFarWestNorthCertTree

theorem lowerFarWestCertTree_valid :
    checkTree symKiteSpecTrie symKiteRowTrie lowerFarWestCertTree [(214, 1)] 0 19 0 58 = true :=
  splitQ_ok rfl lowerFarWestSouthCertTree_valid lowerFarWestNorthCertTree_valid

/-- Combined lower-west certificate tree covering `[0, 20] × [0, 58]`. -/
def lowerWestCertTree : CertTree :=
  .splitR 19 lowerFarWestCertTree lowerCentralCertTree

theorem lowerWestCertTree_valid :
    checkTree symKiteSpecTrie symKiteRowTrie lowerWestCertTree [(214, 1)] 0 20 0 58 = true :=
  splitR_ok rfl lowerFarWestCertTree_valid lowerCentralCertTree_valid

/-- Full lower-cap certificate tree covering `[0, 62] × [0, 58]` under `(214, 1)`. -/
def lowerFullCertTree : CertTree :=
  .splitR 20 lowerWestCertTree lowerEastCertTree

theorem lowerFullCertTree_valid :
    checkTree symKiteSpecTrie symKiteRowTrie lowerFullCertTree [(214, 1)] 0 62 0 58 = true :=
  splitR_ok rfl lowerWestCertTree_valid lowerEastCertTree_valid

/-! ## Geometric Properties of `symKite` -/

/-- Abscissa of the top and bottom vertices of `symKite`. -/
def symKiteMidX : ℝ := 70429669903 / 159770040000

/-- Rightmost abscissa of `symKite`. -/
def symKiteMaxX : ℝ := 180127033 / 359790000

/-- Maximum ordinate of `symKite`, attained at `x = symKiteMidX`. -/
def symKiteMaxY : ℝ := 109697363097 / 213026720000

/-- Exact rational Lebesgue area of `symKite`. -/
def symKiteArea : ℝ := 6586486847528767067 / 25548294529600000000

/-- West upper boundary line of `symKite`. -/
def symKiteWestSlope (x : ℝ) : ℝ := (1827 / 1564) * x

/-- East upper boundary line of `symKite`. -/
def symKiteEastSlope (x : ℝ) : ℝ := (180127033 - 359790000 * x) / 41800000

/-- Upper boundary profile of `symKite`. -/
def symKiteProfile (x : ℝ) : ℝ := min (symKiteWestSlope x) (symKiteEastSlope x)

/-- Vertical cross-sectional width of `symKite` at abscissa `x`. -/
def symKiteWidth (x : ℝ) : ℝ := max 0 (2 * symKiteProfile x)

theorem symKite_convex : Convex ℝ symKite :=
  halfplanePolygon_convex symKiteNormals symKiteOffsets

theorem symKite_measurable : MeasurableSet symKite :=
  halfplanePolygon_measurable symKiteNormals symKiteOffsets

theorem symKite_isClosed : IsClosed symKite := by
  have hEq : symKite =
      ⋂ i : Fin 4, {x : Plane | inner ℝ (symKiteNormals i) x ≤ symKiteOffsets i} := by
    ext x; simp [symKite, halfplanePolygon]
  rw [hEq]
  exact isClosed_iInter fun i =>
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Explicit coordinate characterization of membership in `symKite`. -/
theorem mem_symKite_iff (p : Plane) :
    p ∈ symKite ↔ -symKiteProfile (p 0) ≤ p 1 ∧ p 1 ≤ symKiteProfile (p 0) := by
  change (∀ i : Fin 4, inner ℝ (symKiteNormals i) p ≤ symKiteOffsets i) ↔ _
  simp only [symKiteProfile, symKiteWestSlope, symKiteEastSlope]
  constructor
  · intro h
    have hA := h 0
    have hB := h 1
    have hC := h 2
    have hD := h 3
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial,
      symKiteNormals, symKiteOffsets, pt_apply_zero, pt_apply_one] at hA hB hC hD
    have hwLo : -((1827 / 1564 : ℝ) * p 0) ≤ p 1 := by linarith
    have hwHi : p 1 ≤ (1827 / 1564 : ℝ) * p 0 := by linarith
    have heLo : -((180127033 - 359790000 * p 0) / 41800000) ≤ p 1 := by linarith
    have heHi : p 1 ≤ (180127033 - 359790000 * p 0) / 41800000 := by linarith
    refine ⟨?_, le_min hwHi heHi⟩
    rw [neg_le]
    exact le_min (by linarith) (by linarith)
  · rintro ⟨hlo, hhi⟩ i
    have hhi' := le_min_iff.mp hhi
    have hlo' := le_min_iff.mp (neg_le.mp hlo)
    fin_cases i <;>
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial,
        symKiteNormals, symKiteOffsets, pt_apply_zero, pt_apply_one]
    · linarith [hlo'.1]
    · linarith [hhi'.1]
    · linarith [hlo'.2]
    · linarith [hhi'.2]

theorem symKite_coord_bounds {p : Plane} (hp : p ∈ symKite) :
    0 ≤ p 0 ∧ p 0 ≤ symKiteMaxX ∧ |p 1| ≤ symKiteMaxY := by
  obtain ⟨hlo, hhi⟩ := (mem_symKite_iff p).mp hp
  have hw := le_trans hhi (min_le_left _ _)
  have he := le_trans hhi (min_le_right _ _)
  have hwn := le_trans (neg_le_neg (min_le_left _ _)) hlo
  have hen := le_trans (neg_le_neg (min_le_right _ _)) hlo
  dsimp [symKiteWestSlope, symKiteEastSlope, symKiteMaxX, symKiteMaxY] at hw he hwn hen ⊢
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
  · by_cases hx : p 0 ≤ 70429669903 / 159770040000 <;> linarith
  · by_cases hx : p 0 ≤ 70429669903 / 159770040000 <;> linarith

theorem symKite_bounded : ∃ R : ℝ, ∀ x ∈ symKite, ‖x‖ ≤ R := by
  refine ⟨2, fun x hx => ?_⟩
  obtain ⟨hxLo, hxHi, hy⟩ := symKite_coord_bounds hx
  have hxAbs : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith, by dsimp [symKiteMaxX] at hxHi; linarith⟩
  have hyAbs : |x 1| ≤ 1 := le_trans hy (by norm_num [symKiteMaxY])
  rw [← sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hsqX : ‖x 0‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 0)]
  have hsqY : ‖x 1‖ ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 1)]
  linarith

theorem symKite_contains_unit_segment :
    ∃ a b : Plane, a ∈ symKite ∧ b ∈ symKite ∧ ‖b - a‖ = 1 := by
  refine ⟨pt symKiteMidX (-1 / 2), pt symKiteMidX (1 / 2), ?_, ?_, ?_⟩
  · rw [mem_symKite_iff]
    norm_num [pt_apply_zero, pt_apply_one, symKiteProfile, symKiteWestSlope,
      symKiteEastSlope, symKiteMidX]
  · rw [mem_symKite_iff]
    norm_num [pt_apply_zero, pt_apply_one, symKiteProfile, symKiteWestSlope,
      symKiteEastSlope, symKiteMidX]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pt, symKiteMidX]
    norm_num

/-- `symKite` is a universal congruent (`E(2)`) worm cover. -/
theorem symKite_mem_congruentCovers : symKite ∈ CongruentCovers :=
  symKite_congruentCovers_of_root_branches
    symKite_isClosed symKite_bounded symKite_convex symKite_contains_unit_segment
    upperFullCertTree lowerFullCertTree upperFullCertTree_valid lowerFullCertTree_valid

/-- `symKite` is invariant under reflection across the horizontal axis. -/
theorem symKite_reflectX {x : Plane} (hx : x ∈ symKite) : reflectX x ∈ symKite := by
  rw [mem_symKite_iff] at hx ⊢
  simp only [reflectX_apply_zero, reflectX_apply_one]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- By `reflectX` symmetry, `symKite` is a universal direct rigid-motion (`SE(2)`) worm cover. -/
theorem symKite_mem_directCovers : symKite ∈ DirectCovers :=
  mirrorSymmetric_directCovers_of_congruentCovers (fun _ hx => symKite_reflectX hx)
    symKite_mem_congruentCovers

/-! ## Exact Planar Lebesgue Area of `symKite` -/

/-- Continuous linear equivalence between `Plane` (`EuclideanSpace ℝ (Fin 2)`) and `ℝ × ℝ`. -/
def planeEquivProd : Plane ≃L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    { toFun := fun f => (f 0, f 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun f => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp
      map_add' := fun f g => by ext <;> simp
      map_smul' := fun c f => by ext <;> simp
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd }

theorem measurePreserving_planeEquivProd :
    MeasurePreserving planeEquivProd volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

theorem volume_image_planeEquivProd (S : Set Plane) :
    volume (planeEquivProd '' S) = volume S := by
  let me : Plane ≃ᵐ (ℝ × ℝ) := planeEquivProd.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving me volume volume := measurePreserving_planeEquivProd
  have hpre : me ⁻¹' (planeEquivProd '' S) = S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rwa [← planeEquivProd.injective hxy]
    · exact fun hx => ⟨x, hx, rfl⟩
  rw [← hmp.measure_preimage_emb me.measurableEmbedding, hpre]

private lemma mem_image_planeEquivProd_symKite (x y : ℝ) :
    (x, y) ∈ planeEquivProd '' symKite ↔ y ∈ Set.Icc (-symKiteProfile x) (symKiteProfile x) := by
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨p, hp, hEq⟩
    have hx : p 0 = x := by
      have := congrArg Prod.fst hEq; simpa [planeEquivProd] using this
    have hy : p 1 = y := by
      have := congrArg Prod.snd hEq; simpa [planeEquivProd] using this
    rw [← hx, ← hy]
    exact (mem_symKite_iff p).mp hp
  · intro hy
    refine ⟨pt x y, ?_, ?_⟩
    · rw [mem_symKite_iff]; simpa [pt_apply_zero, pt_apply_one] using hy
    · simp [planeEquivProd, pt]

private lemma continuous_symKiteWidth : Continuous symKiteWidth := by
  unfold symKiteWidth symKiteProfile symKiteWestSlope symKiteEastSlope
  fun_prop

private lemma ofReal_two_profile_eq_indicator (x : ℝ) :
    ENNReal.ofReal (symKiteProfile x - -symKiteProfile x) =
      (Set.Ioc 0 symKiteMaxX).indicator (fun t => ENNReal.ofReal (symKiteWidth t)) x := by
  have hsub : symKiteProfile x - -symKiteProfile x = 2 * symKiteProfile x := by ring
  rw [hsub]
  have hmax : ENNReal.ofReal (2 * symKiteProfile x) = ENNReal.ofReal (symKiteWidth x) := by
    unfold symKiteWidth
    by_cases h : 0 ≤ 2 * symKiteProfile x
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h),
        ENNReal.ofReal_zero]
  rw [hmax]
  by_cases hx : x ∈ Set.Ioc 0 symKiteMaxX
  · exact (Set.indicator_of_mem hx (fun t => ENNReal.ofReal (symKiteWidth t))).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hle : 2 * symKiteProfile x ≤ 0 := by
      dsimp [symKiteProfile]
      rcases hx with hxLo | hxMax
      · have hw : symKiteWestSlope x ≤ 0 := by
          unfold symKiteWestSlope; linarith
        linarith [min_le_left (symKiteWestSlope x) (symKiteEastSlope x)]
      · have he : symKiteEastSlope x ≤ 0 := by
          unfold symKiteEastSlope; dsimp [symKiteMaxX] at hxMax; linarith
        linarith [min_le_right (symKiteWestSlope x) (symKiteEastSlope x)]
    have hwZero : symKiteWidth x = 0 := max_eq_left hle
    rw [hwZero, ENNReal.ofReal_zero]

/-- Exact planar Lebesgue area of `symKite`:
`volume symKite = ENNReal.ofReal (6586486847528767067 / 25548294529600000000)`. -/
theorem volume_symKite :
    volume symKite = ENNReal.ofReal (6586486847528767067 / 25548294529600000000) := by
  rw [← volume_image_planeEquivProd]
  have hS_meas : MeasurableSet (planeEquivProd '' symKite) :=
    planeEquivProd.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      symKite_measurable
  rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
  have hslice : (fun x : ℝ => volume (Prod.mk x ⁻¹' (planeEquivProd '' symKite))) =
      (Set.Ioc 0 symKiteMaxX).indicator (fun t => ENNReal.ofReal (symKiteWidth t)) := by
    ext x
    have hset : Prod.mk x ⁻¹' (planeEquivProd '' symKite) =
        Set.Icc (-symKiteProfile x) (symKiteProfile x) := by
      ext y; exact mem_image_planeEquivProd_symKite x y
    rw [hset, Real.volume_Icc, ofReal_two_profile_eq_indicator]
  rw [lintegral_congr (congrFun hslice), lintegral_indicator measurableSet_Ioc]
  have hint_on : IntegrableOn symKiteWidth (Set.Ioc 0 symKiteMaxX) volume :=
    continuous_symKiteWidth.integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 symKiteMaxX)] symKiteWidth :=
    Filter.Eventually.of_forall fun _ => le_max_left 0 _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn]
  have hxmax_nn : (0 : ℝ) ≤ symKiteMaxX := by norm_num [symKiteMaxX]
  rw [← intervalIntegral.integral_of_le hxmax_nn]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := symKiteMidX) (c := symKiteMaxX)
    (continuous_symKiteWidth.intervalIntegrable 0 symKiteMidX)
    (continuous_symKiteWidth.intervalIntegrable symKiteMidX symKiteMaxX)
  rw [← hsplit]
  have hI_west : ∫ x in (0 : ℝ)..symKiteMidX, symKiteWidth x =
      ∫ x in (0 : ℝ)..symKiteMidX, 2 * symKiteWestSlope x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num [symKiteMidX] : (0 : ℝ) ≤ symKiteMidX)] at hx
    rcases hx with ⟨hxLo, hxHi⟩
    unfold symKiteWidth symKiteProfile symKiteWestSlope symKiteEastSlope
    dsimp [symKiteMidX] at hxHi
    have hmin : min ((1827 / 1564 : ℝ) * x) ((180127033 - 359790000 * x) / 41800000) =
        (1827 / 1564 : ℝ) * x := min_eq_left (by linarith)
    rw [hmin]
    exact max_eq_right (by linarith)
  have hI_east : ∫ x in symKiteMidX..symKiteMaxX, symKiteWidth x =
      ∫ x in symKiteMidX..symKiteMaxX, 2 * symKiteEastSlope x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num [symKiteMidX, symKiteMaxX] : symKiteMidX ≤ symKiteMaxX)] at hx
    rcases hx with ⟨hxLo, hxHi⟩
    unfold symKiteWidth symKiteProfile symKiteWestSlope symKiteEastSlope
    dsimp [symKiteMidX] at hxLo
    dsimp [symKiteMaxX] at hxHi
    have hmin : min ((1827 / 1564 : ℝ) * x) ((180127033 - 359790000 * x) / 41800000) =
        (180127033 - 359790000 * x) / 41800000 := min_eq_right (by linarith)
    rw [hmin]
    exact max_eq_right (by linarith)
  have hFTC_west : ∫ x in (0 : ℝ)..symKiteMidX, 2 * symKiteWestSlope x =
      (1827 / 1564 : ℝ) * symKiteMidX ^ 2 - (1827 / 1564 : ℝ) * 0 ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (1827 / 1564 : ℝ) * t ^ 2)
    · intro x _
      have hd : HasDerivAt (fun t : ℝ => (1827 / 1564 : ℝ) * t ^ 2)
          ((1827 / 1564 : ℝ) * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (1827 / 1564 : ℝ)
      convert hd using 1
      unfold symKiteWestSlope; ring
    · exact (by unfold symKiteWestSlope; fun_prop : Continuous fun x => 2 * symKiteWestSlope x).intervalIntegrable _ _
  have hFTC_east : ∫ x in symKiteMidX..symKiteMaxX, 2 * symKiteEastSlope x =
      (2 * 180127033 * symKiteMaxX - 359790000 * symKiteMaxX ^ 2) / 41800000 -
        (2 * 180127033 * symKiteMidX - 359790000 * symKiteMidX ^ 2) / 41800000 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (2 * 180127033 * t - 359790000 * t ^ 2) / 41800000)
    · intro x _
      have hLin : HasDerivAt (fun t : ℝ => (2 * 180127033 : ℝ) * t) (2 * 180127033) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * 180127033 : ℝ)
      have hQuad : HasDerivAt (fun t : ℝ => (359790000 : ℝ) * t ^ 2)
          ((359790000 : ℝ) * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (359790000 : ℝ)
      have hSub := (hLin.sub hQuad).div_const (41800000 : ℝ)
      convert hSub using 1
      unfold symKiteEastSlope; ring
    · exact (by unfold symKiteEastSlope; fun_prop : Continuous fun x => 2 * symKiteEastSlope x).intervalIntegrable _ _
  rw [hI_west, hI_east, hFTC_west, hFTC_east]
  congr 1
  norm_num [symKiteMidX, symKiteMaxX]

/-! ## Improved Upper Bounds on `SE(2)` Worm Cover Constants and Chirality Separation -/

/-- Upper bound on the convex direct rigid-motion (`SE(2)`) worm cover constant (`C13a`):
`convexDirectCoverConstant ≤ 6586486847528767067 / 25548294529600000000 ≈ 0.257805343519`. -/
theorem convexDirectCoverConstant_le_symKite :
    convexDirectCoverConstant ≤
      ENNReal.ofReal (6586486847528767067 / 25548294529600000000) := by
  unfold convexDirectCoverConstant
  exact sInf_le ⟨symKite, symKite_mem_directCovers, symKite_convex, volume_symKite⟩

/-- General (not necessarily convex) direct cover constant is bounded above by the convex constant. -/
theorem directCoverConstant_le_convexDirectCoverConstant :
    directCoverConstant ≤ convexDirectCoverConstant := by
  unfold directCoverConstant convexDirectCoverConstant
  apply sInf_le_sInf
  rintro v ⟨X, hX, _, hvol⟩
  exact ⟨X, hX, hvol⟩

/-- Convex full-isometry (`E(2)`) cover constant is bounded above by the convex direct (`SE(2)`)
cover constant. -/
theorem convexCongruentCoverConstant_le_convexDirectCoverConstant :
    convexCongruentCoverConstant ≤ convexDirectCoverConstant := by
  unfold convexCongruentCoverConstant convexDirectCoverConstant
  apply sInf_le_sInf
  rintro v ⟨X, hX, hconv, hvol⟩
  exact ⟨X, directCovers_subset_congruentCovers hX, hconv, hvol⟩

/-- Upper bound on the general (not necessarily convex) direct rigid-motion (`SE(2)`) worm cover
constant: `directCoverConstant ≤ 6586486847528767067 / 25548294529600000000`. -/
theorem directCoverConstant_le_symKite :
    directCoverConstant ≤
      ENNReal.ofReal (6586486847528767067 / 25548294529600000000) :=
  le_trans directCoverConstant_le_convexDirectCoverConstant convexDirectCoverConstant_le_symKite

/-- Strict improvement over Deng's 2026 `SE(2)` convex universal cover upper bound
`11511821678274125 / 44639604443512928 ≈ 0.257883595112` (`arXiv:2609.04591`). -/
theorem convexDirectCoverConstant_lt_deng_bound :
    convexDirectCoverConstant <
      ENNReal.ofReal (11511821678274125 / 44639604443512928) := by
  refine lt_of_le_of_lt convexDirectCoverConstant_le_symKite ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- Strict improvement over the `SE(2)` convex sector bound
`π / 12 ≈ 0.2617993878` (Panraksa and Wichiramala 2021). -/
theorem convexDirectCoverConstant_lt_pi_div_12 :
    convexDirectCoverConstant < ENNReal.ofReal (Real.pi / 12) := by
  refine lt_of_le_of_lt convexDirectCoverConstant_le_symKite ?_
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  linarith

/-- Comparison with the nonconvex cover of area `0.26007` constructed by
Ploymaklam and Wichiramala (2018). -/
theorem directCoverConstant_lt_general_record :
    directCoverConstant < ENNReal.ofReal (26007 / 100000) := by
  refine lt_of_le_of_lt directCoverConstant_le_symKite ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- Failure of reflection transfer from `E(2)` to `SE(2)`: Keller's chiral convex quadrilateral
`kellerQuad` fails to belong to `DirectCovers` (`SE(2)`), witnessed by an explicit unit curve
`chiralWorm ∈ Worms` covered by `kellerQuad` under `E(2)` (via `reflectX`) that admits no direct
rigid-motion placement into `kellerQuad`. -/
theorem reflection_transfer_fails_for_kellerQuad :
    Convex ℝ kellerQuad ∧ MeasurableSet kellerQuad ∧ kellerQuad ∉ DirectCovers ∧
      ∃ w ∈ Worms,
        (∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane), w ⊆ (fun x => e x + v) '' kellerQuad) ∧
        ¬∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
          e.toLinearEquiv.det = 1 ∧ w ⊆ (fun x => e x + v) '' kellerQuad :=
  ⟨kellerQuad_convex, kellerQuad_measurable, kellerQuad_not_mem_directCovers,
    chiralWorm, chiralWorm_mem_worms, chiralWorm_covered_under_E2,
    chiralWorm_not_covered_under_SE2⟩

end TruthMines.Results.MoserWormProblem
end
