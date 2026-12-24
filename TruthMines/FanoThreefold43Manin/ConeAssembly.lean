import TruthMines.FanoThreefold43Manin.Torsor
import TruthMines.FanoThreefold43Manin.PeyreConstant
import TruthMines.FanoThreefold43Manin.XZLatticeCount

/-!
# Effective-Cone Asymptotic Evaluation and Quantitative Thin-Set Manin–Peyre Assembly

This module evaluates the continuous shaved cone integral `shavedConeIntegral B` from
`XZSublattice.lean` / `XZLatticeCount.lean` to `(alphaPeyre / 6) * omegaInfty * B * (log B)³` up to
`O(B (log B)² log(log B))`, combines it with `abs_openTriples_sub_eulerProduct_cone_le` and the
universal torsor bijection `ncard_thinComplementBoundedHeight_eq`, and extends the quantitative
bound down to all `B ≥ 3` (`fano43_thin_manin_peyre_error_impl`).
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ### Section 1: 1D Scaling, Half-Plane Polar Coordinates, and `7D` Tonelli Identity -/

/-- 1D Lebesgue `lintegral` change of variables `y = a * x` (`a ≠ 0`). -/
private lemma lintegral_mul_left_eq {a : ℝ} (ha : a ≠ 0) {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ y : ℝ, f y) = ENNReal.ofReal |a| * ∫⁻ x : ℝ, f (a * x) := by
  have hmap := lintegral_map hf (measurable_const_mul a) (μ := (volume : Measure ℝ))
  rw [Real.map_volume_mul_left ha, lintegral_smul_measure, smul_eq_mul] at hmap
  have h1 : ENNReal.ofReal |a| * (ENNReal.ofReal |a⁻¹| * ∫⁻ y : ℝ, f y) =
      ∫⁻ y : ℝ, f y := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg a), abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.mpr ha), ENNReal.ofReal_one, one_mul]
  rw [← h1, hmap]

/-- 1D Lebesgue `lintegral` invariance under negation `y = -x`. -/
private lemma lintegral_neg_eq {f : ℝ → ENNReal} (hf : Measurable f) :
    (∫⁻ y : ℝ, f y) = ∫⁻ x : ℝ, f (-x) := by
  have h := lintegral_mul_left_eq (a := (-1 : ℝ)) (by norm_num) hf
  simpa using h

/-- For any measurable `S ⊆ ℝ × ℝ` invariant under `η ↦ -η`, its 2D Lebesgue measure is twice the
measure of its upper half-plane slice `{η ∈ S | 0 < η.2}`. -/
private lemma volume_eq_two_mul_halfPlane {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsym : ∀ η : ℝ × ℝ, -η ∈ S ↔ η ∈ S) :
    volume S =
      2 * ∫⁻ η : ℝ × ℝ,
        {η : ℝ × ℝ | 0 < η.2}.indicator
          (S.indicator (fun _ => (1 : ENNReal))) η := by
  have hhp_meas : MeasurableSet {η : ℝ × ℝ | 0 < η.2} :=
    isOpen_lt continuous_const continuous_snd |>.measurableSet
  let indS : ℝ × ℝ → ENNReal := S.indicator (fun _ => (1 : ENNReal))
  have hindS_meas : Measurable indS := measurable_const.indicator hS
  have hind_sym : ∀ x y : ℝ, indS (-x, -y) = indS (x, y) := fun x y => by
    dsimp [indS]
    have hxy : (-x, -y) = -(x, y) := rfl
    by_cases h : (x, y) ∈ S
    · have hn : (-x, -y) ∈ S := by rw [hxy]; exact (hsym (x, y)).mpr h
      rw [Set.indicator_of_mem hn, Set.indicator_of_mem h]
    · have hn : (-x, -y) ∉ S := by rw [hxy]; exact fun hm => h ((hsym (x, y)).mp hm)
      rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem h]
  have hvol_eq : volume S = ∫⁻ y : ℝ, ∫⁻ x : ℝ, indS (x, y) := by
    rw [← lintegral_indicator_one hS]
    change (∫⁻ η : ℝ × ℝ, indS η) = _
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hindS_meas.aemeasurable]
  have hpos_eq :
      (∫⁻ η : ℝ × ℝ, {η : ℝ × ℝ | 0 < η.2}.indicator indS η) =
        ∫⁻ y : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun y => ∫⁻ x : ℝ, indS (x, y)) y := by
    have hm : Measurable ({η : ℝ × ℝ | 0 < η.2}.indicator indS) :=
      hindS_meas.indicator hhp_meas
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable]
    congr 1; ext y
    by_cases hy : 0 < y
    · have hy' : y ∈ Set.Ioi (0 : ℝ) := hy
      rw [Set.indicator_of_mem hy']
      congr 1; ext x
      have hxy : (x, y) ∈ {η : ℝ × ℝ | 0 < η.2} := hy
      exact Set.indicator_of_mem hxy _
    · have hy' : y ∉ Set.Ioi (0 : ℝ) := hy
      rw [Set.indicator_of_notMem hy']
      have hz : (fun x : ℝ => {η : ℝ × ℝ | 0 < η.2}.indicator indS (x, y)) = fun _ => 0 := by
        ext x
        have hxy : (x, y) ∉ {η : ℝ × ℝ | 0 < η.2} := hy
        exact Set.indicator_of_notMem hxy _
      rw [hz, lintegral_zero]
  let φ : ℝ → ENNReal := fun y => ∫⁻ x : ℝ, indS (x, y)
  have hφ_meas : Measurable φ := hindS_meas.lintegral_prod_left'
  have hφ_even : ∀ y : ℝ, φ (-y) = φ y := fun y => by
    dsimp [φ]
    rw [lintegral_neg_eq (f := fun x => indS (x, -y))
      (hindS_meas.comp (Continuous.prodMk continuous_id continuous_const).measurable)]
    congr 1; ext x; exact hind_sym x y
  have hae_ne0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff]
    have : {y : ℝ | ¬ y ≠ 0} = {0} := by ext y; simp
    rw [this, Real.volume_singleton]
  have hsplit_y :
      ∀ᵐ y : ℝ ∂volume,
        φ y = (Set.Ioi (0 : ℝ)).indicator φ y + (Set.Iio (0 : ℝ)).indicator φ y := by
    filter_upwards [hae_ne0] with y hy
    rcases lt_trichotomy y 0 with hlt | rfl | hgt
    · have h1 : y ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hlt.le
      have h2 : y ∈ Set.Iio (0 : ℝ) := hlt
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
    · exact False.elim (hy rfl)
    · have h1 : y ∈ Set.Ioi (0 : ℝ) := hgt
      have h2 : y ∉ Set.Iio (0 : ℝ) := not_lt.mpr hgt.le
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
  have hneg_half :
      (∫⁻ y : ℝ, (Set.Iio (0 : ℝ)).indicator φ y) =
        ∫⁻ y : ℝ, (Set.Ioi (0 : ℝ)).indicator φ y := by
    rw [lintegral_neg_eq (hφ_meas.indicator measurableSet_Iio)]
    congr 1; ext y
    by_cases hy : 0 < y
    · have h1 : -y ∈ Set.Iio (0 : ℝ) := neg_lt_zero.mpr hy
      have h2 : y ∈ Set.Ioi (0 : ℝ) := hy
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hφ_even y]
    · have h1 : -y ∉ Set.Iio (0 : ℝ) := by
        change ¬ (-y < 0); linarith
      have h2 : y ∉ Set.Ioi (0 : ℝ) := hy
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hvol_eq, hpos_eq]
  change (∫⁻ y : ℝ, φ y) = 2 * ∫⁻ y : ℝ, (Set.Ioi (0 : ℝ)).indicator φ y
  rw [lintegral_congr_ae hsplit_y,
    lintegral_add_left (hφ_meas.indicator measurableSet_Ioi), hneg_half, two_mul]

/-- Polar ray parametrization `polarVec u X = ((X / max |u| 1) * u, X / max |u| 1)` on `{q | 0 < q.2}`
with supremum norm `realNorm2 (polarVec u X) = X` for `0 < X`. -/
private def polarVec (u X : ℝ) : ℝ × ℝ :=
  ((X / max |u| 1) * u, X / max |u| 1)

private lemma continuous_polarVec : Continuous fun p : ℝ × ℝ => polarVec p.1 p.2 := by
  unfold polarVec
  have hU : Continuous fun p : ℝ × ℝ => max |p.1| 1 :=
    (continuous_abs.comp continuous_fst).max continuous_const
  have hU_ne : ∀ p : ℝ × ℝ, max |p.1| 1 ≠ 0 := fun p =>
    (lt_of_lt_of_le zero_lt_one (le_max_right |p.1| 1)).ne'
  have hq : Continuous fun p : ℝ × ℝ => p.2 / max |p.1| 1 :=
    continuous_snd.div hU hU_ne
  exact Continuous.prodMk (hq.mul continuous_fst) hq

private lemma polarVec_snd_pos {u X : ℝ} (hX : 0 < X) : 0 < (polarVec u X).2 :=
  div_pos hX (lt_of_lt_of_le zero_lt_one (le_max_right |u| 1))

private lemma realNorm2_polarVec {u X : ℝ} (hX : 0 < X) : realNorm2 (polarVec u X) = X := by
  unfold realNorm2 polarVec
  dsimp only
  have hU_pos : 0 < max |u| 1 := lt_of_lt_of_le zero_lt_one (le_max_right |u| 1)
  have hq_pos : 0 < X / max |u| 1 := div_pos hX hU_pos
  rw [abs_mul, abs_of_pos hq_pos]
  calc max ((X / max |u| 1) * |u|) (X / max |u| 1)
      = max ((X / max |u| 1) * |u|) ((X / max |u| 1) * 1) := by rw [mul_one]
    _ = (X / max |u| 1) * max |u| 1 := (mul_max_of_nonneg |u| 1 hq_pos.le).symm
    _ = X := div_mul_cancel₀ X hU_pos.ne'

/-- **Half-Plane Polar `lintegral` Identity**:
Integrating any measurable `g : ℝ × ℝ → ENNReal` over the upper half-plane `{q | 0 < q.2}` transforms
via two 1D scalings (`q₁ = q₂ * u`, `q₂ = X / max |u| 1`) into `(u, X) ∈ ℝ × (0, ∞)` with Jacobian
`X / (max |u| 1)²`. -/
private lemma lintegral_halfPlane_polar {g : ℝ × ℝ → ENNReal} (hg : Measurable g) :
    (∫⁻ q : ℝ × ℝ, {q : ℝ × ℝ | 0 < q.2}.indicator g q) =
      ∫⁻ u : ℝ, ∫⁻ X : ℝ,
        (Set.Ioi (0 : ℝ)).indicator
          (fun X => ENNReal.ofReal (X / (max |u| 1) ^ 2) * g (polarVec u X)) X := by
  have hhp_meas : MeasurableSet {q : ℝ × ℝ | 0 < q.2} :=
    isOpen_lt continuous_const continuous_snd |>.measurableSet
  have hind_meas : Measurable ({q : ℝ × ℝ | 0 < q.2}.indicator g) := hg.indicator hhp_meas
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hind_meas.aemeasurable]
  -- Step 1: At each `q₂ > 0`, scale `q₁ = q₂ * u`
  have hstep1 :
      (∫⁻ q₂ : ℝ, ∫⁻ q₁ : ℝ, {q : ℝ × ℝ | 0 < q.2}.indicator g (q₁, q₂)) =
        ∫⁻ q₂ : ℝ, ∫⁻ u : ℝ,
          (Set.Ioi (0 : ℝ)).indicator
            (fun y => ENNReal.ofReal y * g (y * u, y)) q₂ := by
    congr 1; ext q₂
    by_cases hq₂ : 0 < q₂
    · have hm : q₂ ∈ Set.Ioi (0 : ℝ) := hq₂
      have h1 : (fun q₁ : ℝ => {q : ℝ × ℝ | 0 < q.2}.indicator g (q₁, q₂)) =
          fun q₁ : ℝ => g (q₁, q₂) := by
        ext q₁
        have hmem : (q₁, q₂) ∈ {q : ℝ × ℝ | 0 < q.2} := hq₂
        exact Set.indicator_of_mem hmem _
      have h2 : (fun u : ℝ => (Set.Ioi (0 : ℝ)).indicator
          (fun y => ENNReal.ofReal y * g (y * u, y)) q₂) =
          fun u : ℝ => ENNReal.ofReal q₂ * g (q₂ * u, q₂) := by
        ext u; exact Set.indicator_of_mem hm _
      rw [h1, h2,
        lintegral_mul_left_eq (f := fun q₁ => g (q₁, q₂)) hq₂.ne'
          (hg.comp (Continuous.prodMk continuous_id continuous_const).measurable),
        abs_of_pos hq₂,
        lintegral_const_mul _ (f := fun u => g (q₂ * u, q₂))
          (hg.comp (Continuous.prodMk (continuous_const.mul continuous_id) continuous_const).measurable)]
    · have hm : q₂ ∉ Set.Ioi (0 : ℝ) := hq₂
      have h1 : (fun q₁ : ℝ => {q : ℝ × ℝ | 0 < q.2}.indicator g (q₁, q₂)) = fun _ => 0 := by
        ext q₁
        have hmem : (q₁, q₂) ∉ {q : ℝ × ℝ | 0 < q.2} := hq₂
        exact Set.indicator_of_notMem hmem _
      have h2 : (fun u : ℝ => (Set.Ioi (0 : ℝ)).indicator
          (fun y => ENNReal.ofReal y * g (y * u, y)) q₂) = fun _ => 0 := by
        ext u; exact Set.indicator_of_notMem hm _
      rw [h1, h2, lintegral_zero]
  rw [hstep1]
  -- Step 2: Swap `q₂` and `u`
  let F₁ : ℝ → ℝ → ENNReal := fun q₂ u =>
    (Set.Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal y * g (y * u, y)) q₂
  have hF₁_meas : Measurable (Function.uncurry F₁) := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
      isOpen_lt continuous_const continuous_fst |>.measurableSet
    have hinner : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (p.1 * p.2, p.1) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hg.comp (Continuous.prodMk (continuous_fst.mul continuous_snd) continuous_fst).measurable)
    have heq : Function.uncurry F₁ =
        {p : ℝ × ℝ | 0 < p.1}.indicator
          (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (p.1 * p.2, p.1)) := by
      ext ⟨q₂, u⟩
      by_cases h : 0 < q₂
      · have h1 : q₂ ∈ Set.Ioi (0 : ℝ) := h
        have h2 : (q₂, u) ∈ {p : ℝ × ℝ | 0 < p.1} := h
        dsimp [Function.uncurry, F₁]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : q₂ ∉ Set.Ioi (0 : ℝ) := h
        have h2 : (q₂, u) ∉ {p : ℝ × ℝ | 0 < p.1} := h
        dsimp [Function.uncurry, F₁]
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [heq]; exact hinner.indicator hset
  change (∫⁻ q₂ : ℝ, ∫⁻ u : ℝ, F₁ q₂ u) = _
  rw [lintegral_lintegral_swap hF₁_meas.aemeasurable]
  -- Step 3: At each `u`, scale `q₂ = (max |u| 1)⁻¹ * X`
  congr 1; ext u
  let U : ℝ := max |u| 1
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right |u| 1)
  have hphi_meas : Measurable fun q₂ : ℝ => F₁ q₂ u :=
    hF₁_meas.comp (Continuous.prodMk continuous_id continuous_const).measurable
  rw [lintegral_mul_left_eq (inv_ne_zero hU_pos.ne') hphi_meas,
    abs_of_pos (inv_pos.mpr hU_pos),
    ← lintegral_const_mul _ (f := fun x => F₁ (U⁻¹ * x) u)
      (hphi_meas.comp (measurable_const_mul U⁻¹))]
  congr 1; ext X
  dsimp only [F₁]
  by_cases hX : 0 < X
  · have hX_mem : X ∈ Set.Ioi (0 : ℝ) := hX
    have hq_mem : U⁻¹ * X ∈ Set.Ioi (0 : ℝ) := mul_pos (inv_pos.mpr hU_pos) hX
    rw [Set.indicator_of_mem hq_mem, Set.indicator_of_mem hX_mem, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hU_pos.le)]
    have hjac : U⁻¹ * (U⁻¹ * X) = X / U ^ 2 := by
      field_simp [hU_pos.ne']
    have hvec : (U⁻¹ * X * u, U⁻¹ * X) = polarVec u X := by
      unfold polarVec; dsimp [U]; simp [div_eq_inv_mul]
    rw [hjac, hvec]
  · have hX_nmem : X ∉ Set.Ioi (0 : ℝ) := hX
    have hq_nmem : U⁻¹ * X ∉ Set.Ioi (0 : ℝ) := fun hpos =>
      hX ((mul_pos_iff_of_pos_left (inv_pos.mpr hU_pos)).mp hpos)
    rw [Set.indicator_of_notMem hq_nmem, Set.indicator_of_notMem hX_nmem, mul_zero]

/-! #### Algebraic Polar Identities -/

private lemma abs_sQuadReal_polarVec {u w X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z) :
    |sQuadReal (polarVec w Z) (polarVec u X)| =
      (|u ^ 2 - w| / ((max |u| 1) ^ 2 * max |w| 1)) * X ^ 2 * Z := by
  unfold sQuadReal polarVec
  dsimp only
  set U := max |u| 1
  set W := max |w| 1
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right |u| 1)
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right |w| 1)
  have hfactor :
      (Z / W) * ((X / U) * u) ^ 2 - ((Z / W) * w) * (X / U) ^ 2 =
        (X ^ 2 * Z / (U ^ 2 * W)) * (u ^ 2 - w) := by
    field_simp [hU.ne', hW.ne']
  rw [hfactor, abs_mul, abs_of_pos (by positivity : 0 < X ^ 2 * Z / (U ^ 2 * W))]
  ring

private lemma abs_F1RealVec_polarVec {u v X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    |F1RealVec (polarVec u X) (polarVec v Y)| =
      (|u - v| / (max |u| 1 * max |v| 1)) * X * Y := by
  unfold F1RealVec polarVec
  dsimp only
  set U := max |u| 1
  set V := max |v| 1
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right |u| 1)
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right |v| 1)
  have hfactor :
      ((X / U) * u) * (Y / V) - (X / U) * ((Y / V) * v) =
        (X * Y / (U * V)) * (u - v) := by
    field_simp [hU.ne', hV.ne']
  rw [hfactor, abs_mul, abs_of_pos (by positivity : 0 < X * Y / (U * V))]
  ring

private lemma heightProd_polarVec_eq_omegaDenom {u v w X Y Z : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    realNorm2 (polarVec u X) * realNorm2 (polarVec v Y) * realNorm2 (polarVec w Z) *
      max (|F1RealVec (polarVec u X) (polarVec v Y)| * realNorm2 (polarVec w Z))
        |F2RealVec (polarVec u X) (polarVec w Z) (polarVec v Y)| =
      (X ^ 2 * Y ^ 2 * Z ^ 2 /
        ((max |u| 1) ^ 2 * (max |v| 1) ^ 2 * (max |w| 1) ^ 2)) *
        omegaDenom (u, (v, w)) := by
  rw [realNorm2_polarVec hX, realNorm2_polarVec hY, realNorm2_polarVec hZ,
    abs_F1RealVec_polarVec hX hY]
  set U := max |u| 1
  set V := max |v| 1
  set W := max |w| 1
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right |u| 1)
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right |v| 1)
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right |w| 1)
  have hF2 :
      |F2RealVec (polarVec u X) (polarVec w Z) (polarVec v Y)| =
        (|u * v - w| / (U * V * W)) * X * Y * Z := by
    unfold F2RealVec polarVec
    dsimp only
    have hf :
        ((X / U) * u) * ((Y / V) * v) * (Z / W) -
            (X / U) * (Y / V) * ((Z / W) * w) =
          (X * Y * Z / (U * V * W)) * (u * v - w) := by
      field_simp [hU.ne', hV.ne', hW.ne']
    rw [hf, abs_mul, abs_of_pos (by positivity : 0 < X * Y * Z / (U * V * W))]
    ring
  rw [hF2]
  unfold omegaDenom
  dsimp only
  have hc_pos : 0 < X * Y * Z / (U * V * W) := by positivity
  have hm1 : (|u - v| / (U * V)) * X * Y * Z =
      (X * Y * Z / (U * V * W)) * (|u - v| * W) := by
    field_simp [hU.ne', hV.ne', hW.ne']
  have hm2 : (|u * v - w| / (U * V * W)) * X * Y * Z =
      (X * Y * Z / (U * V * W)) * |u * v - w| := by
    ring
  rw [hm1, hm2, ← mul_max_of_nonneg _ _ hc_pos.le]
  field_simp [hU.ne', hV.ne', hW.ne']
  rw [mul_comm W |u - v|]

/-! #### `4D` Polar Cone Fiber Set, `ENNReal` Kernel, and `7D` Tonelli Identity -/

/-- `4D` polar scale fiber `(X, Y, E, Z)` at fixed projective slope parameter `p = (u, v, w)`. -/
private def polarConeSet (B : ℝ) (p : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  let u := p.1; let v := p.2.1; let w := p.2.2
  let U := max |u| 1; let V := max |v| 1; let W := max |w| 1
  let H := (Nat.floor B : ℝ)
  { q : ℝ × ℝ × ℝ × ℝ |
    let X := q.1; let Y := q.2.1; let E := q.2.2.1; let Z := q.2.2.2
    (X_cut B : ℝ) < X ∧ X ≤ H ∧
    (Z_cut B : ℝ) < Z ∧ Z ≤ H ∧
    (1 : ℝ) ≤ E ∧ E ≤ (|u ^ 2 - w| / (U ^ 2 * W)) * X ^ 2 * Z ∧
    (K_diag B : ℝ) * X < Y ∧
    (K_w B : ℝ) * E < (|u - v| / (U * V)) * X * Y ∧
    (X ^ 2 * Y ^ 2 * Z ^ 2 / (U ^ 2 * V ^ 2 * W ^ 2)) * omegaDenom p ≤ E * H }

private lemma measurableSet_polarConeJoint (B : ℝ) :
    MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | pq.2 ∈ polarConeSet B pq.1 } := by
  have cu : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.1.1 :=
    continuous_fst.comp continuous_fst
  have cv : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have cw : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have cX : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.2.1 :=
    continuous_fst.comp continuous_snd
  have cY : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have cE : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have cZ : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have cU : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => max |pq.1.1| 1 :=
    (continuous_abs.comp cu).max continuous_const
  have cV : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => max |pq.1.2.1| 1 :=
    (continuous_abs.comp cv).max continuous_const
  have cW : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => max |pq.1.2.2| 1 :=
    (continuous_abs.comp cw).max continuous_const
  have hU_ne : ∀ pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ), max |pq.1.1| 1 ≠ 0 := fun pq =>
    (lt_of_lt_of_le zero_lt_one (le_max_right |pq.1.1| 1)).ne'
  have hV_ne : ∀ pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ), max |pq.1.2.1| 1 ≠ 0 := fun pq =>
    (lt_of_lt_of_le zero_lt_one (le_max_right |pq.1.2.1| 1)).ne'
  have hW_ne : ∀ pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ), max |pq.1.2.2| 1 ≠ 0 := fun pq =>
    (lt_of_lt_of_le zero_lt_one (le_max_right |pq.1.2.2| 1)).ne'
  have cDenom : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => omegaDenom pq.1 := by
    unfold omegaDenom
    exact (((cU.mul cV).mul cW).mul
      (((continuous_abs.comp (cu.sub cv)).mul cW).max
        (continuous_abs.comp ((cu.mul cv).sub cw))))
  have m1 : MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | (X_cut B : ℝ) < pq.2.1 } :=
    (isOpen_lt continuous_const cX).measurableSet
  have m2 : MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | pq.2.1 ≤ (Nat.floor B : ℝ) } :=
    (isClosed_le cX continuous_const).measurableSet
  have m3 : MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | (Z_cut B : ℝ) < pq.2.2.2.2 } :=
    (isOpen_lt continuous_const cZ).measurableSet
  have m4 : MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | pq.2.2.2.2 ≤ (Nat.floor B : ℝ) } :=
    (isClosed_le cZ continuous_const).measurableSet
  have m5 : MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | (1 : ℝ) ≤ pq.2.2.2.1 } :=
    (isClosed_le continuous_const cE).measurableSet
  have m6 : MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) |
      pq.2.2.2.1 ≤
        (|pq.1.1 ^ 2 - pq.1.2.2| / ((max |pq.1.1| 1) ^ 2 * max |pq.1.2.2| 1)) *
          pq.2.1 ^ 2 * pq.2.2.2.2 } :=
    (isClosed_le cE
      ((((continuous_abs.comp ((cu.pow 2).sub cw)).div
        ((cU.pow 2).mul cW) (fun pq => mul_ne_zero (pow_ne_zero 2 (hU_ne pq)) (hW_ne pq))).mul
        (cX.pow 2)).mul cZ)).measurableSet
  have m7 : MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) |
      (K_diag B : ℝ) * pq.2.1 < pq.2.2.1 } :=
    (isOpen_lt (continuous_const.mul cX) cY).measurableSet
  have m8 : MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) |
      (K_w B : ℝ) * pq.2.2.2.1 <
        (|pq.1.1 - pq.1.2.1| / (max |pq.1.1| 1 * max |pq.1.2.1| 1)) * pq.2.1 * pq.2.2.1 } :=
    (isOpen_lt (continuous_const.mul cE)
      ((((continuous_abs.comp (cu.sub cv)).div (cU.mul cV)
        (fun pq => mul_ne_zero (hU_ne pq) (hV_ne pq))).mul cX).mul cY)).measurableSet
  have m9 : MeasurableSet { pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) |
      (pq.2.1 ^ 2 * pq.2.2.1 ^ 2 * pq.2.2.2.2 ^ 2 /
        ((max |pq.1.1| 1) ^ 2 * (max |pq.1.2.1| 1) ^ 2 * (max |pq.1.2.2| 1) ^ 2)) *
        omegaDenom pq.1 ≤ pq.2.2.2.1 * (Nat.floor B : ℝ) } :=
    (isClosed_le
      (((((cX.pow 2).mul (cY.pow 2)).mul (cZ.pow 2)).div
        (((cU.pow 2).mul (cV.pow 2)).mul (cW.pow 2))
        (fun pq => mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hU_ne pq)) (pow_ne_zero 2 (hV_ne pq)))
          (pow_ne_zero 2 (hW_ne pq)))).mul cDenom)
      (cE.mul continuous_const)).measurableSet
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter (m7.inter (m8.inter m9)))))))

/-- `ENNReal`-valued `4D` polar scale integral at fixed `p = (u, v, w)`. -/
private def polarConeENN (B : ℝ) (p : ℝ × ℝ × ℝ) : ENNReal :=
  let U := max |p.1| 1; let V := max |p.2.1| 1; let W := max |p.2.2| 1
  ∫⁻ X : ℝ, ∫⁻ Y : ℝ, ∫⁻ E : ℝ, ∫⁻ Z : ℝ,
    (polarConeSet B p).indicator
      (fun q => ENNReal.ofReal
        ((2 / (U ^ 2 * V ^ 2 * W ^ 2)) * (q.1 * q.2.1 * q.2.2.2 / q.2.2.1 ^ 2)))
      (X, (Y, (E, Z)))

/-- Real-valued polar scale kernel `(polarConeENN B p).toReal`. -/
private def polarConeReal (B : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (polarConeENN B p).toReal

private lemma measurable_polarConeENN (B : ℝ) : Measurable (polarConeENN B) := by
  let J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) → ENNReal := fun pq =>
    ({ pq' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | pq'.2 ∈ polarConeSet B pq'.1 }).indicator
      (fun pq' => ENNReal.ofReal
        ((2 / ((max |pq'.1.1| 1) ^ 2 * (max |pq'.1.2.1| 1) ^ 2 * (max |pq'.1.2.2| 1) ^ 2)) *
          (pq'.2.1 * pq'.2.2.1 * pq'.2.2.2.2 / pq'.2.2.2.1 ^ 2))) pq
  have hJ_meas : Measurable J := by
    have cu : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.1.1 :=
      continuous_fst.comp continuous_fst
    have cv : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.1.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_fst)
    have cw : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_fst)
    have cX : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.2.1 :=
      continuous_fst.comp continuous_snd
    have cY : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have cE : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.2.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have cZ : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => pq.2.2.2.2 :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have cU : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => max |pq.1.1| 1 :=
      (continuous_abs.comp cu).max continuous_const
    have cV : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => max |pq.1.2.1| 1 :=
      (continuous_abs.comp cv).max continuous_const
    have cW : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => max |pq.1.2.2| 1 :=
      (continuous_abs.comp cw).max continuous_const
    have hden_ne : ∀ pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ),
        (max |pq.1.1| 1) ^ 2 * (max |pq.1.2.1| 1) ^ 2 * (max |pq.1.2.2| 1) ^ 2 ≠ 0 := fun pq =>
      mul_ne_zero
        (mul_ne_zero
          (pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |pq.1.1| 1)).ne')
          (pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |pq.1.2.1| 1)).ne'))
        (pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |pq.1.2.2| 1)).ne')
    have h1 : Measurable fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) =>
        2 / ((max |pq.1.1| 1) ^ 2 * (max |pq.1.2.1| 1) ^ 2 * (max |pq.1.2.2| 1) ^ 2) :=
      (continuous_const.div (((cU.pow 2).mul (cV.pow 2)).mul (cW.pow 2)) hden_ne).measurable
    have h2 : Measurable fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) =>
        pq.2.1 * pq.2.2.1 * pq.2.2.2.2 / pq.2.2.2.1 ^ 2 :=
      (((cX.mul cY).mul cZ).measurable).div ((cE.pow 2).measurable)
    exact (ENNReal.measurable_ofReal.comp (h1.mul h2)).indicator (measurableSet_polarConeJoint B)
  -- Apply `lintegral_prod_right'` successively over `Z`, `E`, `Y`, `X`
  let J₃ : ((ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) × ℝ → ENNReal := fun t =>
    J (t.1.1, (t.1.2.1, (t.1.2.2.1, (t.1.2.2.2, t.2))))
  have hJ₃ : Measurable J₃ := by
    refine hJ_meas.comp ?_
    exact (Continuous.prodMk (continuous_fst.comp continuous_fst)
      (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))
        (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
          (Continuous.prodMk (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
            continuous_snd)))).measurable
  let M₃ := hJ₃.lintegral_prod_right' (ν := (volume : Measure ℝ))
  let J₂ : ((ℝ × ℝ × ℝ) × ℝ × ℝ) × ℝ → ENNReal := fun t =>
    ∫⁻ Z : ℝ, J₃ ((t.1.1, (t.1.2.1, (t.1.2.2, t.2))), Z)
  have hJ₂ : Measurable J₂ := by
    refine M₃.comp ?_
    exact (Continuous.prodMk (continuous_fst.comp continuous_fst)
      (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))
        (Continuous.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))
          continuous_snd))).measurable
  let M₂ := hJ₂.lintegral_prod_right' (ν := (volume : Measure ℝ))
  let J₁ : ((ℝ × ℝ × ℝ) × ℝ) × ℝ → ENNReal := fun t =>
    ∫⁻ E : ℝ, J₂ ((t.1.1, (t.1.2, t.2)), E)
  have hJ₁ : Measurable J₁ := by
    refine M₂.comp ?_
    exact (Continuous.prodMk (continuous_fst.comp continuous_fst)
      (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)).measurable
  let M₁ := hJ₁.lintegral_prod_right' (ν := (volume : Measure ℝ))
  let J₀ : (ℝ × ℝ × ℝ) × ℝ → ENNReal := fun t =>
    ∫⁻ Y : ℝ, J₁ ((t.1, t.2), Y)
  have hJ₀ : Measurable J₀ := M₁
  have hM₀ : Measurable fun p : ℝ × ℝ × ℝ => ∫⁻ X : ℝ, J₀ (p, X) :=
    hJ₀.lintegral_prod_right' (ν := (volume : Measure ℝ))
  exact hM₀

private lemma measurable_polarConeReal (B : ℝ) : Measurable (polarConeReal B) :=
  (measurable_polarConeENN B).ennreal_toReal

/-- `7D` Cartesian shaved cone domain `(ξ, ζ, E, η)` prior to polar transformation. -/
private def cartConeSet (B : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ)) :=
  let H : ℝ := (Nat.floor B : ℝ)
  { t |
    (X_cut B : ℝ) < realNorm2 t.1 ∧ realNorm2 t.1 ≤ H ∧
    (Z_cut B : ℝ) < realNorm2 t.2.1 ∧ realNorm2 t.2.1 ≤ H ∧
    1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ |sQuadReal t.2.1 t.1| ∧
    t.2.2.2 ∈ contShavedYSet B H t.2.2.1 t.1 t.2.1 }

private lemma measurableSet_cartConeSet (B : ℝ) : MeasurableSet (cartConeSet B) := by
  have cξ1 : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => t.1.1 :=
    continuous_fst.comp continuous_fst
  have cξ2 : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => t.1.2 :=
    continuous_snd.comp continuous_fst
  have cζ1 : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => t.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  have cζ2 : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => t.2.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have cE : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => t.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have cη1 : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => t.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have cη2 : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => t.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have cnξ : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => realNorm2 t.1 := by
    unfold realNorm2; exact (continuous_abs.comp cξ1).max (continuous_abs.comp cξ2)
  have cnζ : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => realNorm2 t.2.1 := by
    unfold realNorm2; exact (continuous_abs.comp cζ1).max (continuous_abs.comp cζ2)
  have cnη : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => realNorm2 t.2.2.2 := by
    unfold realNorm2; exact (continuous_abs.comp cη1).max (continuous_abs.comp cη2)
  have cs : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => |sQuadReal t.2.1 t.1| := by
    unfold sQuadReal; exact ((cζ2.mul (cξ1.pow 2)).sub (cζ1.mul (cξ2.pow 2))).abs
  have cf1 : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) =>
      |F1RealVec t.1 t.2.2.2| := by
    unfold F1RealVec; exact ((cξ1.mul cη2).sub (cξ2.mul cη1)).abs
  have cf2 : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) =>
      |F2RealVec t.1 t.2.1 t.2.2.2| := by
    unfold F2RealVec; exact (((cξ1.mul cη1).mul cζ2).sub ((cξ2.mul cη2).mul cζ1)).abs
  exact (isOpen_lt continuous_const cnξ).measurableSet.inter
    ((isClosed_le cnξ continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const cnζ).measurableSet.inter
        ((isClosed_le cnζ continuous_const).measurableSet.inter
          ((isClosed_le continuous_const cE).measurableSet.inter
            ((isClosed_le cE cs).measurableSet.inter
              ((isOpen_lt (continuous_const.mul cnξ) cnη).measurableSet.inter
                ((isOpen_lt (continuous_const.mul cE) cf1).measurableSet.inter
                  (isClosed_le
                    (((cnξ.mul cnη).mul cnζ).mul ((cf1.mul cnζ).max cf2))
                    (cE.mul continuous_const)).measurableSet)))))))

private def cartConeENN (B : ℝ) (t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ)) : ENNReal :=
  (cartConeSet B).indicator (fun q => ENNReal.ofReal (2 / q.2.2.1 ^ 2)) t

private lemma measurable_cartConeENN (B : ℝ) : Measurable (cartConeENN B) := by
  have cE : Continuous fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) => t.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  exact (ENNReal.measurable_ofReal.comp
    (continuous_const.measurable.div (cE.pow 2).measurable)).indicator (measurableSet_cartConeSet B)

/-- Step 1a of Tonelli + Polar: lift `shavedConeIntegral B` to the `7D` Cartesian half-plane `lintegral`
of `cartConeENN B`. -/
private lemma ofReal_shavedConeIntegral_eq_cartConeENN {B : ℝ} (hB : Real.exp 32 ≤ B) :
    ENNReal.ofReal (shavedConeIntegral B) =
      ∫⁻ ξ : ℝ × ℝ, {q : ℝ × ℝ | 0 < q.2}.indicator
        (fun ξ => ∫⁻ ζ : ℝ × ℝ, {q : ℝ × ℝ | 0 < q.2}.indicator
          (fun ζ => ∫⁻ E : ℝ, ∫⁻ η : ℝ × ℝ,
            {q : ℝ × ℝ | 0 < q.2}.indicator
              (fun η => cartConeENN B (ξ, (ζ, (E, η)))) η) ζ) ξ := by
  let H : ℝ := (Nat.floor B : ℝ)
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hKw_ge1 : (1 : ℝ) ≤ (K_w B : ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_pow₀ (by linarith)))
  obtain ⟨hy_int, _, _⟩ := integrableOn_shavedXZDomain_yScaleIntegral_and_le hB
  have hy_nn : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), 0 ≤ yScaleIntegral B p.1 p.2 := fun p => by
    unfold yScaleIntegral
    exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun E _ =>
      div_nonneg (contShavedYArea_nonneg B H E p.1 p.2) (sq_nonneg E)
  have hdom_meas : MeasurableSet (shavedXZDomain B) := by
    unfold shavedXZDomain
    have c1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 := continuous_snd.comp continuous_fst
    have c2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2 := continuous_snd.comp continuous_snd
    have cn1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => realNorm2 p.1 := by
      unfold realNorm2
      exact ((continuous_abs.comp (continuous_fst.comp continuous_fst)).max
        (continuous_abs.comp (continuous_snd.comp continuous_fst)))
    have cn2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => realNorm2 p.2 := by
      unfold realNorm2
      exact ((continuous_abs.comp (continuous_fst.comp continuous_snd)).max
        (continuous_abs.comp (continuous_snd.comp continuous_snd)))
    exact (isOpen_lt continuous_const c1).measurableSet.inter
      ((isOpen_lt continuous_const c2).measurableSet.inter
        ((isOpen_lt continuous_const cn1).measurableSet.inter
          ((isClosed_le cn1 continuous_const).measurableSet.inter
            ((isOpen_lt continuous_const cn2).measurableSet.inter
              (isClosed_le cn2 continuous_const).measurableSet))))
  have hstep1 :
      ENNReal.ofReal (shavedConeIntegral B) =
        ∫⁻ xz : (ℝ × ℝ) × (ℝ × ℝ),
          (shavedXZDomain B).indicator
            (fun p => ENNReal.ofReal (yScaleIntegral B p.1 p.2)) xz := by
    unfold shavedConeIntegral
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hy_int (Eventually.of_forall hy_nn),
      ← lintegral_indicator hdom_meas]
  let S_y (E : ℝ) (ξ ζ : ℝ × ℝ) : Set (ℝ × ℝ) := contShavedYSet B H E ξ ζ
  have hSy_meas : ∀ E ξ ζ, MeasurableSet (S_y E ξ ζ) := fun E ξ ζ => by
    dsimp [S_y, contShavedYSet, contParamYSet]
    have cn : Continuous (realNorm2 : ℝ × ℝ → ℝ) := by
      unfold realNorm2
      exact (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)
    have cf1 : Continuous fun η : ℝ × ℝ => |F1RealVec ξ η| := by unfold F1RealVec; fun_prop
    have cf2 : Continuous fun η : ℝ × ℝ => |F2RealVec ξ ζ η| := by unfold F2RealVec; fun_prop
    exact (isOpen_lt continuous_const cn).measurableSet.inter
      ((isOpen_lt continuous_const cf1).measurableSet.inter
        (isClosed_le
          (((continuous_const.mul cn).mul continuous_const).mul
            ((cf1.mul continuous_const).max cf2))
          continuous_const).measurableSet)
  have hSy_sym : ∀ E ξ ζ (η : ℝ × ℝ), -η ∈ S_y E ξ ζ ↔ η ∈ S_y E ξ ζ := by
    have hsub : ∀ E ξ ζ (η : ℝ × ℝ), η ∈ S_y E ξ ζ → -η ∈ S_y E ξ ζ := by
      intro E ξ ζ η ⟨h1, h2, h3⟩
      have hn : realNorm2 (-η) = realNorm2 η := by unfold realNorm2; simp
      have hf1 : |F1RealVec ξ (-η)| = |F1RealVec ξ η| := by
        have : F1RealVec ξ (-η) = -F1RealVec ξ η := by unfold F1RealVec; dsimp; ring
        rw [this, abs_neg]
      have hf2 : |F2RealVec ξ ζ (-η)| = |F2RealVec ξ ζ η| := by
        have : F2RealVec ξ ζ (-η) = -F2RealVec ξ ζ η := by unfold F2RealVec; dsimp; ring
        rw [this, abs_neg]
      dsimp [S_y, contShavedYSet, contParamYSet]; rw [hn, hf1, hf2]; exact ⟨h1, h2, h3⟩
    exact fun E ξ ζ η => ⟨fun h => by simpa using hsub E ξ ζ (-η) h, hsub E ξ ζ η⟩
  have hy_slice : ∀ xz ∈ shavedXZDomain B,
      ENNReal.ofReal (yScaleIntegral B xz.1 xz.2) =
        ∫⁻ E : ℝ,
          (Set.Icc (1 : ℝ) |sQuadReal xz.2 xz.1|).indicator
            (fun E => ENNReal.ofReal (2 / E ^ 2) *
              ∫⁻ η : ℝ × ℝ,
                {η : ℝ × ℝ | 0 < η.2}.indicator
                  ((S_y E xz.1 xz.2).indicator (fun _ => (1 : ENNReal))) η) E := by
    rintro ⟨ξ, ζ⟩ ⟨_, _, hξ_lo, _, hζ_lo, _⟩
    dsimp only
    have hX_pos : 0 < realNorm2 ξ := lt_of_le_of_lt (Nat.cast_nonneg _) hξ_lo
    have hZ_pos : 0 < realNorm2 ζ := lt_of_le_of_lt (Nat.cast_nonneg _) hζ_lo
    by_cases hs1 : 1 ≤ |sQuadReal ζ ξ|
    · have hs_ne : sQuadReal ζ ξ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hs1; linarith
      have hfin_om : volume (omegaZeroSet H ξ ζ) ≠ ⊤ :=
        volume_omegaZeroSet_ne_top H hZ_pos hs_ne
      have hjoint_Eη : MeasurableSet { q : ℝ × (ℝ × ℝ) | q.2 ∈ S_y q.1 ξ ζ } := by
        have cE : Continuous fun q : ℝ × (ℝ × ℝ) => q.1 := continuous_fst
        have cn : Continuous fun q : ℝ × (ℝ × ℝ) => realNorm2 q.2 := by
          unfold realNorm2
          exact ((continuous_abs.comp (continuous_fst.comp continuous_snd)).max
            (continuous_abs.comp (continuous_snd.comp continuous_snd)))
        have cf1 : Continuous fun q : ℝ × (ℝ × ℝ) => |F1RealVec ξ q.2| := by
          unfold F1RealVec
          exact ((continuous_const.mul (continuous_snd.comp continuous_snd)).sub
            (continuous_const.mul (continuous_fst.comp continuous_snd))).abs
        have cf2 : Continuous fun q : ℝ × (ℝ × ℝ) => |F2RealVec ξ ζ q.2| := by
          unfold F2RealVec
          exact (((continuous_const.mul (continuous_fst.comp continuous_snd)).mul continuous_const).sub
            ((continuous_const.mul (continuous_snd.comp continuous_snd)).mul continuous_const)).abs
        exact (isOpen_lt continuous_const cn).measurableSet.inter
          ((isOpen_lt (continuous_const.mul cE) cf1).measurableSet.inter
            (isClosed_le
              (((continuous_const.mul cn).mul continuous_const).mul
                ((cf1.mul continuous_const).max cf2))
              (cE.mul continuous_const)).measurableSet)
      have hvol_meas : Measurable fun E : ℝ => volume (S_y E ξ ζ) := by
        have h1 : Measurable fun q : ℝ × (ℝ × ℝ) =>
            ({ q' : ℝ × (ℝ × ℝ) | q'.2 ∈ S_y q'.1 ξ ζ }).indicator (fun _ => (1 : ENNReal)) q :=
          measurable_const.indicator hjoint_Eη
        have hm := h1.lintegral_prod_right' (ν := (volume : Measure (ℝ × ℝ)))
        have heq : (fun E : ℝ => volume (S_y E ξ ζ)) =
            fun E : ℝ => ∫⁻ η : ℝ × ℝ,
              ({ q' : ℝ × (ℝ × ℝ) | q'.2 ∈ S_y q'.1 ξ ζ }).indicator
                (fun _ => (1 : ENNReal)) (E, η) := by
          ext E
          rw [← lintegral_indicator_one (hSy_meas E ξ ζ)]
          rfl
        rw [heq]; exact hm
      have harea_meas : Measurable fun E : ℝ => contShavedYArea B H E ξ ζ / E ^ 2 :=
        hvol_meas.ennreal_toReal.div (measurable_id.pow_const 2)
      have hint_E : IntegrableOn (fun E : ℝ => contShavedYArea B H E ξ ζ / E ^ 2)
          (Set.Icc (1 : ℝ) |sQuadReal ζ ξ|) volume := by
        refine Integrable.mono'
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
            (C := omegaZeroArea H ξ ζ))
          harea_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with E hE
        have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE.1
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (contShavedYArea_nonneg B H E ξ ζ) (sq_nonneg E))]
        have hle_norm := normShavedYArea_le_omegaZeroArea B H E ξ ζ hfin_om
        unfold normShavedYArea at hle_norm
        simp only [hE_pos, ↓reduceIte] at hle_norm
        calc contShavedYArea B H E ξ ζ / E ^ 2
            = (contShavedYArea B H E ξ ζ / E) / E := by rw [div_div, sq]
          _ ≤ (contShavedYArea B H E ξ ζ / E) / 1 :=
              div_le_div_of_nonneg_left
                (div_nonneg (contShavedYArea_nonneg B H E ξ ζ) hE_pos.le) zero_lt_one hE.1
          _ = contShavedYArea B H E ξ ζ / E := div_one _
          _ ≤ omegaZeroArea H ξ ζ := hle_norm
      unfold yScaleIntegral
      change ENNReal.ofReal (∫ E in Set.Icc (1 : ℝ) |sQuadReal ζ ξ|,
        contShavedYArea B H E ξ ζ / E ^ 2) = _
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_E
          (Eventually.of_forall fun E =>
            div_nonneg (contShavedYArea_nonneg B H E ξ ζ) (sq_nonneg E)),
        ← lintegral_indicator measurableSet_Icc]
      congr 1; ext E
      by_cases hE_mem : E ∈ Set.Icc (1 : ℝ) |sQuadReal ζ ξ|
      · rw [Set.indicator_of_mem hE_mem, Set.indicator_of_mem hE_mem]
        have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE_mem.1
        have hvol_fin : volume (S_y E ξ ζ) ≠ ⊤ := by
          let R : ℝ := (E * max H 0) / (realNorm2 ξ * (realNorm2 ζ) ^ 2)
          have hsub : S_y E ξ ζ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
            intro η ⟨_, h2, h3⟩
            have hF1_ge1 : (1 : ℝ) ≤ |F1RealVec ξ η| := by
              have : (1 : ℝ) ≤ (K_w B : ℝ) * E := one_le_mul_of_one_le_of_one_le hKw_ge1 hE_mem.1
              linarith
            have hprod :
                realNorm2 η * (realNorm2 ξ * (realNorm2 ζ) ^ 2) ≤ E * max H 0 := by
              calc realNorm2 η * (realNorm2 ξ * (realNorm2 ζ) ^ 2)
                  = realNorm2 ξ * realNorm2 η * realNorm2 ζ * (1 * realNorm2 ζ) := by ring
                _ ≤ realNorm2 ξ * realNorm2 η * realNorm2 ζ * (|F1RealVec ξ η| * realNorm2 ζ) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hF1_ge1 hZ_pos.le)
                      (mul_nonneg (mul_nonneg hX_pos.le (realNorm2_nonneg η)) hZ_pos.le)
                _ ≤ realNorm2 ξ * realNorm2 η * realNorm2 ζ *
                      max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| :=
                    mul_le_mul_of_nonneg_left (le_max_left _ _)
                      (mul_nonneg (mul_nonneg hX_pos.le (realNorm2_nonneg η)) hZ_pos.le)
                _ ≤ E * H := h3
                _ ≤ E * max H 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hE_pos.le
            have hle_R : realNorm2 η ≤ R := by
              dsimp [R]; rw [le_div_iff₀ (by positivity)]; exact hprod
            exact ⟨abs_le.mp ((le_max_left _ _).trans hle_R),
              abs_le.mp ((le_max_right _ _).trans hle_R)⟩
          refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        have hofReal_area : ENNReal.ofReal (contShavedYArea B H E ξ ζ) = volume (S_y E ξ ζ) := by
          unfold contShavedYArea Measure.real
          exact ENNReal.ofReal_toReal hvol_fin
        have h2 : ENNReal.ofReal (2 / E ^ 2) = ENNReal.ofReal ((E ^ 2)⁻¹) * 2 := by
          have : 2 / E ^ 2 = (E ^ 2)⁻¹ * 2 := by ring
          rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), hofReal_area,
          volume_eq_two_mul_halfPlane (hSy_meas E ξ ζ) (hSy_sym E ξ ζ), h2, mul_assoc]
      · rw [Set.indicator_of_notMem hE_mem, Set.indicator_of_notMem hE_mem]
    · have hemp : Set.Icc (1 : ℝ) |sQuadReal ζ ξ| = ∅ :=
        Set.Icc_eq_empty_of_lt (not_le.mp hs1)
      have hy0 : yScaleIntegral B ξ ζ = 0 := by
        unfold yScaleIntegral
        rw [hemp, MeasureTheory.setIntegral_empty]
      rw [hy0, ENNReal.ofReal_zero, hemp]
      simp
  have hhp_m : MeasurableSet {q : ℝ × ℝ | 0 < q.2} :=
    isOpen_lt continuous_const continuous_snd |>.measurableSet
  rw [hstep1]
  have hlhs :
      (∫⁻ xz : (ℝ × ℝ) × (ℝ × ℝ),
        (shavedXZDomain B).indicator
          (fun p => ENNReal.ofReal (yScaleIntegral B p.1 p.2)) xz) =
      ∫⁻ xz : (ℝ × ℝ) × (ℝ × ℝ),
        (shavedXZDomain B).indicator
          (fun p => ∫⁻ E : ℝ,
            (Set.Icc (1 : ℝ) |sQuadReal p.2 p.1|).indicator
              (fun E => ENNReal.ofReal (2 / E ^ 2) *
                ∫⁻ η : ℝ × ℝ,
                  {η : ℝ × ℝ | 0 < η.2}.indicator
                    ((S_y E p.1 p.2).indicator (fun _ => (1 : ENNReal))) η) E) xz := by
    congr 1; ext xz
    by_cases h : xz ∈ shavedXZDomain B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hy_slice xz h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have hmeas_xz : Measurable fun xz : (ℝ × ℝ) × (ℝ × ℝ) =>
      (shavedXZDomain B).indicator (fun p => ENNReal.ofReal (yScaleIntegral B p.1 p.2)) xz :=
    (ENNReal.measurable_ofReal.comp (measurable_yScaleIntegral B)).indicator hdom_meas
  have hmeas_rhs : Measurable fun xz : (ℝ × ℝ) × (ℝ × ℝ) =>
      (shavedXZDomain B).indicator
        (fun p => ∫⁻ E : ℝ,
          (Set.Icc (1 : ℝ) |sQuadReal p.2 p.1|).indicator
            (fun E => ENNReal.ofReal (2 / E ^ 2) *
              ∫⁻ η : ℝ × ℝ,
                {η : ℝ × ℝ | 0 < η.2}.indicator
                  ((S_y E p.1 p.2).indicator (fun _ => (1 : ENNReal))) η) E) xz := by
    have heq_fn :
        (fun xz : (ℝ × ℝ) × (ℝ × ℝ) =>
          (shavedXZDomain B).indicator
            (fun p => ∫⁻ E : ℝ,
              (Set.Icc (1 : ℝ) |sQuadReal p.2 p.1|).indicator
                (fun E => ENNReal.ofReal (2 / E ^ 2) *
                  ∫⁻ η : ℝ × ℝ,
                    {η : ℝ × ℝ | 0 < η.2}.indicator
                      ((S_y E p.1 p.2).indicator (fun _ => (1 : ENNReal))) η) E) xz) =
        fun xz => (shavedXZDomain B).indicator
          (fun p => ENNReal.ofReal (yScaleIntegral B p.1 p.2)) xz := by
      ext xz
      by_cases h : xz ∈ shavedXZDomain B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hy_slice xz h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [heq_fn]; exact hmeas_xz
  rw [hlhs, Measure.volume_eq_prod, lintegral_prod _ hmeas_rhs.aemeasurable]
  congr 1; ext ξ
  by_cases hξ2 : 0 < ξ.2
  · have hξ_hp : ξ ∈ {q : ℝ × ℝ | 0 < q.2} := hξ2
    rw [Set.indicator_of_mem hξ_hp]
    congr 1; ext ζ
    by_cases hζ2 : 0 < ζ.2
    · have hζ_hp : ζ ∈ {q : ℝ × ℝ | 0 < q.2} := hζ2
      rw [Set.indicator_of_mem hζ_hp]
      by_cases hnorm :
          (X_cut B : ℝ) < realNorm2 ξ ∧ realNorm2 ξ ≤ H ∧
          (Z_cut B : ℝ) < realNorm2 ζ ∧ realNorm2 ζ ≤ H
      · have hxz_mem : (ξ, ζ) ∈ shavedXZDomain B :=
          ⟨hξ2, hζ2, hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2⟩
        rw [Set.indicator_of_mem hxz_mem]
        congr 1; ext E
        by_cases hE : E ∈ Set.Icc (1 : ℝ) |sQuadReal ζ ξ|
        · rw [Set.indicator_of_mem hE,
            ← lintegral_const_mul _
              ((measurable_const.indicator (hSy_meas E ξ ζ)).indicator hhp_m)]
          congr 1; ext η
          by_cases hη2 : 0 < η.2
          · have hη_hp : η ∈ {q : ℝ × ℝ | 0 < q.2} := hη2
            rw [Set.indicator_of_mem hη_hp, Set.indicator_of_mem hη_hp]
            by_cases hηS : η ∈ S_y E ξ ζ
            · have hm7 : (ξ, (ζ, (E, η))) ∈ cartConeSet B :=
                ⟨hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2, hE.1, hE.2, hηS⟩
              unfold cartConeENN
              rw [Set.indicator_of_mem hηS, mul_one, Set.indicator_of_mem hm7]
            · have hm7 : (ξ, (ζ, (E, η))) ∉ cartConeSet B := fun hc => hηS hc.2.2.2.2.2.2
              unfold cartConeENN
              rw [Set.indicator_of_notMem hηS, mul_zero, Set.indicator_of_notMem hm7]
          · have hη_hp : η ∉ {q : ℝ × ℝ | 0 < q.2} := hη2
            rw [Set.indicator_of_notMem hη_hp, Set.indicator_of_notMem hη_hp, mul_zero]
        · rw [Set.indicator_of_notMem hE]
          have hz : (fun η : ℝ × ℝ =>
              {q : ℝ × ℝ | 0 < q.2}.indicator
                (fun η => cartConeENN B (ξ, (ζ, (E, η)))) η) = fun _ => 0 := by
            ext η
            by_cases hη2 : 0 < η.2
            · have hη_hp : η ∈ {q : ℝ × ℝ | 0 < q.2} := hη2
              have hm7 : (ξ, (ζ, (E, η))) ∉ cartConeSet B := fun hc =>
                hE ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
              unfold cartConeENN
              rw [Set.indicator_of_mem hη_hp, Set.indicator_of_notMem hm7]
            · have hη_hp : η ∉ {q : ℝ × ℝ | 0 < q.2} := hη2
              exact Set.indicator_of_notMem hη_hp _
          rw [hz, lintegral_zero]
      · have hxz_nmem : (ξ, ζ) ∉ shavedXZDomain B := fun hm =>
          hnorm ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
        rw [Set.indicator_of_notMem hxz_nmem]
        symm
        have hzE : (fun E : ℝ => ∫⁻ η : ℝ × ℝ,
            {q : ℝ × ℝ | 0 < q.2}.indicator
              (fun η => cartConeENN B (ξ, (ζ, (E, η)))) η) = fun _ => 0 := by
          ext E
          have hzη : (fun η : ℝ × ℝ =>
              {q : ℝ × ℝ | 0 < q.2}.indicator
                (fun η => cartConeENN B (ξ, (ζ, (E, η)))) η) = fun _ => 0 := by
            ext η
            by_cases hη2 : 0 < η.2
            · have hη_hp : η ∈ {q : ℝ × ℝ | 0 < q.2} := hη2
              have hm7 : (ξ, (ζ, (E, η))) ∉ cartConeSet B := fun hc =>
                hnorm ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
              unfold cartConeENN
              rw [Set.indicator_of_mem hη_hp, Set.indicator_of_notMem hm7]
            · have hη_hp : η ∉ {q : ℝ × ℝ | 0 < q.2} := hη2
              exact Set.indicator_of_notMem hη_hp _
          rw [hzη, lintegral_zero]
        rw [hzE, lintegral_zero]
    · have hζ_hp : ζ ∉ {q : ℝ × ℝ | 0 < q.2} := hζ2
      have hxz_nmem : (ξ, ζ) ∉ shavedXZDomain B := fun hm => hζ2 hm.2.1
      rw [Set.indicator_of_notMem hxz_nmem, Set.indicator_of_notMem hζ_hp]
  · have hξ_hp : ξ ∉ {q : ℝ × ℝ | 0 < q.2} := hξ2
    rw [Set.indicator_of_notMem hξ_hp]
    have hz : (fun ζ : ℝ × ℝ => (shavedXZDomain B).indicator
        (fun p => ∫⁻ E : ℝ,
          (Set.Icc (1 : ℝ) |sQuadReal p.2 p.1|).indicator
            (fun E => ENNReal.ofReal (2 / E ^ 2) *
              ∫⁻ η : ℝ × ℝ,
                {η : ℝ × ℝ | 0 < η.2}.indicator
                  ((S_y E p.1 p.2).indicator (fun _ => (1 : ENNReal))) η) E) (ξ, ζ)) =
        fun _ => 0 := by
      ext ζ
      have hxz_nmem : (ξ, ζ) ∉ shavedXZDomain B := fun hm => hξ2 hm.1
      exact Set.indicator_of_notMem hxz_nmem _
    rw [hz, lintegral_zero]

/-- Top-level `(E, v, Y)` polar slice integral at fixed `(ξ, ζ)` so `rw` / `congr` never unfolds `let`s. -/
private def polarEYSliceENN (B : ℝ) (ξ ζ : ℝ × ℝ) : ENNReal :=
  ∫⁻ E : ℝ, ∫⁻ v : ℝ, ∫⁻ Y : ℝ,
    (Set.Ioi (0 : ℝ)).indicator
      (fun Y => ENNReal.ofReal (Y / (max |v| 1) ^ 2) *
        cartConeENN B (ξ, (ζ, (E, polarVec v Y)))) Y

private lemma measurable_polarEYSliceENN (B : ℝ) :
    Measurable fun xz : (ℝ × ℝ) × (ℝ × ℝ) => polarEYSliceENN B xz.1 xz.2 := by
  let G_Y : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ) × ℝ → ENNReal := fun t =>
    ({ q : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ) × ℝ | 0 < q.2 }).indicator
      (fun q => ENNReal.ofReal (q.2 / (max |q.1.2.2| 1) ^ 2) *
        cartConeENN B (q.1.1.1, (q.1.1.2, (q.1.2.1, polarVec q.1.2.2 q.2)))) t
  have hGY : Measurable G_Y := by
    have hset : MeasurableSet { q : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ) × ℝ | 0 < q.2 } :=
      (isOpen_lt continuous_const continuous_snd).measurableSet
    have cv : Continuous fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ) × ℝ => q.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_fst)
    have cV : Continuous fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ) × ℝ => max |q.1.2.2| 1 :=
      (continuous_abs.comp cv).max continuous_const
    have hV_ne : ∀ q : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ) × ℝ, (max |q.1.2.2| 1) ^ 2 ≠ 0 := fun q =>
      pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |q.1.2.2| 1)).ne'
    have hjac : Measurable fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (q.2 / (max |q.1.2.2| 1) ^ 2) :=
      ENNReal.measurable_ofReal.comp (continuous_snd.div (cV.pow 2) hV_ne).measurable
    have hpv : Continuous fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ) × ℝ => polarVec q.1.2.2 q.2 :=
      continuous_polarVec.comp (Continuous.prodMk cv continuous_snd)
    have hk : Measurable fun q : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ × ℝ) × ℝ =>
        cartConeENN B (q.1.1.1, (q.1.1.2, (q.1.2.1, polarVec q.1.2.2 q.2))) :=
      (measurable_cartConeENN B).comp
        (Continuous.prodMk (continuous_fst.comp (continuous_fst.comp continuous_fst))
          (Continuous.prodMk (continuous_snd.comp (continuous_fst.comp continuous_fst))
            (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))
              hpv))).measurable
    exact (hjac.mul hk).indicator hset
  have h1 := hGY.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have h2 : Measurable fun t : (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) × ℝ =>
      ∫⁻ Y : ℝ, G_Y ((t.1.1, (t.1.2, t.2)), Y) :=
    h1.comp
      (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)).measurable
  exact (h2.lintegral_prod_right' (ν := (volume : Measure ℝ))).lintegral_prod_right'
    (ν := (volume : Measure ℝ))

/-- Top-level `(w, Z, E, v, Y)` polar slice integral at fixed `ξ`. -/
private def polarZEYSliceENN (B : ℝ) (ξ : ℝ × ℝ) : ENNReal :=
  ∫⁻ w : ℝ, ∫⁻ Z : ℝ,
    (Set.Ioi (0 : ℝ)).indicator
      (fun Z => ENNReal.ofReal (Z / (max |w| 1) ^ 2) *
        polarEYSliceENN B ξ (polarVec w Z)) Z

private lemma measurable_polarZEYSliceENN (B : ℝ) : Measurable (polarZEYSliceENN B) := by
  let G_Z : ((ℝ × ℝ) × ℝ) × ℝ → ENNReal := fun t =>
    ({ q : ((ℝ × ℝ) × ℝ) × ℝ | 0 < q.2 }).indicator
      (fun q => ENNReal.ofReal (q.2 / (max |q.1.2| 1) ^ 2) *
        polarEYSliceENN B q.1.1 (polarVec q.1.2 q.2)) t
  have hGZ : Measurable G_Z := by
    have hset : MeasurableSet { q : ((ℝ × ℝ) × ℝ) × ℝ | 0 < q.2 } :=
      (isOpen_lt continuous_const continuous_snd).measurableSet
    have cw : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2 :=
      continuous_snd.comp continuous_fst
    have cW : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => max |q.1.2| 1 :=
      (continuous_abs.comp cw).max continuous_const
    have hW_ne : ∀ q : ((ℝ × ℝ) × ℝ) × ℝ, (max |q.1.2| 1) ^ 2 ≠ 0 := fun q =>
      pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |q.1.2| 1)).ne'
    have hjac : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        ENNReal.ofReal (q.2 / (max |q.1.2| 1) ^ 2) :=
      ENNReal.measurable_ofReal.comp (continuous_snd.div (cW.pow 2) hW_ne).measurable
    have hpv : Continuous fun q : ((ℝ × ℝ) × ℝ) × ℝ => polarVec q.1.2 q.2 :=
      continuous_polarVec.comp (Continuous.prodMk cw continuous_snd)
    have hinner : Measurable fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        polarEYSliceENN B q.1.1 (polarVec q.1.2 q.2) :=
      (measurable_polarEYSliceENN B).comp
        (Continuous.prodMk (continuous_fst.comp continuous_fst) hpv).measurable
    exact (hjac.mul hinner).indicator hset
  exact (hGZ.lintegral_prod_right' (ν := (volume : Measure ℝ))).lintegral_prod_right'
    (ν := (volume : Measure ℝ))

/-- Top-level `7D` polar integrand `polarJointENN B (p, q)` so `isDefEq` never unfolds a local `let`. -/
private def polarJointENN (B : ℝ) (pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)) : ENNReal :=
  ({ pq' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | pq'.2 ∈ polarConeSet B pq'.1 }).indicator
    (fun pq' => ENNReal.ofReal
      ((2 / ((max |pq'.1.1| 1) ^ 2 * (max |pq'.1.2.1| 1) ^ 2 * (max |pq'.1.2.2| 1) ^ 2)) *
        (pq'.2.1 * pq'.2.2.1 * pq'.2.2.2.2 / pq'.2.2.2.1 ^ 2))) pq

private lemma measurable_polarJointENN (B : ℝ) : Measurable (polarJointENN B) := by
  have hden_ne : ∀ pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ),
      (max |pq.1.1| 1) ^ 2 * (max |pq.1.2.1| 1) ^ 2 * (max |pq.1.2.2| 1) ^ 2 ≠ 0 := fun pq =>
    mul_ne_zero
      (mul_ne_zero
        (pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |pq.1.1| 1)).ne')
        (pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |pq.1.2.1| 1)).ne'))
      (pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |pq.1.2.2| 1)).ne')
  have h1 : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) =>
      2 / ((max |pq.1.1| 1) ^ 2 * (max |pq.1.2.1| 1) ^ 2 * (max |pq.1.2.2| 1) ^ 2) :=
    continuous_const.div (by fun_prop) hden_ne
  have h2 : Measurable fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) =>
      pq.2.1 * pq.2.2.1 * pq.2.2.2.2 / pq.2.2.2.1 ^ 2 :=
    (by fun_prop : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) =>
      pq.2.1 * pq.2.2.1 * pq.2.2.2.2).measurable.div
      (by fun_prop : Continuous fun pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) =>
        pq.2.2.2.1 ^ 2).measurable
  exact (ENNReal.measurable_ofReal.comp (h1.measurable.mul h2)).indicator
    (measurableSet_polarConeJoint B)

/-- Top-level `(Y, E, Z)` slice of `polarJointENN B` taking a single tuple `t = ((v, w), X)`
so `Measurable.comp` unifies syntactically in 1 heartbeat without unfolding `lintegral`. -/
private def polarXSliceENN (B : ℝ) (u : ℝ) (t : (ℝ × ℝ) × ℝ) : ENNReal :=
  ∫⁻ Y : ℝ, ∫⁻ E : ℝ, ∫⁻ Z : ℝ, polarJointENN B ((u, (t.1.1, t.1.2)), (t.2, (Y, (E, Z))))

private lemma measurable_polarXSliceENN (B : ℝ) (u : ℝ) :
    Measurable (polarXSliceENN B u) := by
  let φ : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) :=
    fun t => ((u, (t.1.1.1.1.1, t.1.1.1.1.2)), (t.1.1.1.2, (t.1.1.2, (t.1.2, t.2))))
  have hφ : Continuous φ := by dsimp [φ]; fun_prop
  have hmZ : Measurable fun t : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ) × ℝ => polarJointENN B (φ t) :=
    (measurable_polarJointENN B).comp hφ.measurable
  exact ((hmZ.lintegral_prod_right' (ν := (volume : Measure ℝ))).lintegral_prod_right'
    (ν := (volume : Measure ℝ))).lintegral_prod_right' (ν := (volume : Measure ℝ))

/-- Tonelli reordering of `(X, w, Z, E, v, Y)` into `(vw, (X, Y, E, Z))` at fixed `u`. -/
private lemma lintegral_polarJointENN_swap (B : ℝ) (u : ℝ) :
    (∫⁻ X : ℝ, ∫⁻ w : ℝ, ∫⁻ Z : ℝ, ∫⁻ E : ℝ, ∫⁻ v : ℝ, ∫⁻ Y : ℝ,
      polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) =
    ∫⁻ vw : ℝ × ℝ, polarConeENN B (u, vw) := by
  have hj := measurable_polarJointENN B
  have hsw1 : ∀ X w Z,
      (∫⁻ E : ℝ, ∫⁻ v : ℝ, ∫⁻ Y : ℝ, polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) =
      ∫⁻ v : ℝ, ∫⁻ Y : ℝ, ∫⁻ E : ℝ, polarJointENN B ((u, (v, w)), (X, (Y, (E, Z)))) := by
    intro X w Z
    let φ₁ : (ℝ × ℝ) × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) :=
      fun q => ((u, (q.1.2, w)), (X, (q.2, (q.1.1, Z))))
    have h0 : Measurable fun q : (ℝ × ℝ) × ℝ => polarJointENN B (φ₁ q) :=
      hj.comp (by dsimp [φ₁]; fun_prop : Continuous φ₁).measurable
    rw [lintegral_lintegral_swap (h0.lintegral_prod_right' (ν := (volume : Measure ℝ))).aemeasurable]
    congr 1; ext v
    let φ₂ : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) :=
      fun p => ((u, (v, w)), (X, (p.2, (p.1, Z))))
    have hm2 : Measurable fun p : ℝ × ℝ => polarJointENN B (φ₂ p) :=
      hj.comp (by dsimp [φ₂]; fun_prop : Continuous φ₂).measurable
    exact lintegral_lintegral_swap hm2.aemeasurable
  have hsw2 : ∀ X w,
      (∫⁻ Z : ℝ, ∫⁻ E : ℝ, ∫⁻ v : ℝ, ∫⁻ Y : ℝ, polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) =
      ∫⁻ v : ℝ, polarXSliceENN B u ((v, w), X) := by
    intro X w
    have heq1 :
        (fun Z : ℝ => ∫⁻ E : ℝ, ∫⁻ v : ℝ, ∫⁻ Y : ℝ, polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) =
        fun Z : ℝ => ∫⁻ v : ℝ, ∫⁻ Y : ℝ, ∫⁻ E : ℝ, polarJointENN B ((u, (v, w)), (X, (Y, (E, Z)))) := by
      ext Z; exact hsw1 X w Z
    rw [heq1]
    let ψ₁ : ((ℝ × ℝ) × ℝ) × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) :=
      fun t => ((u, (t.1.1.2, w)), (X, (t.1.2, (t.2, t.1.1.1))))
    have hmE : Measurable fun t : ((ℝ × ℝ) × ℝ) × ℝ => polarJointENN B (ψ₁ t) :=
      hj.comp (by dsimp [ψ₁]; fun_prop : Continuous ψ₁).measurable
    have hmv := (hmE.lintegral_prod_right' (ν := (volume : Measure ℝ))).lintegral_prod_right'
      (ν := (volume : Measure ℝ))
    rw [lintegral_lintegral_swap hmv.aemeasurable]
    congr 1; ext v
    unfold polarXSliceENN
    let ψ₂ : (ℝ × ℝ) × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) :=
      fun t => ((u, (v, w)), (X, (t.1.2, (t.2, t.1.1))))
    have hmE' : Measurable fun t : (ℝ × ℝ) × ℝ => polarJointENN B (ψ₂ t) :=
      hj.comp (by dsimp [ψ₂]; fun_prop : Continuous ψ₂).measurable
    rw [lintegral_lintegral_swap (hmE'.lintegral_prod_right' (ν := (volume : Measure ℝ))).aemeasurable]
    congr 1; ext Y
    let ψ₃ : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) :=
      fun t => ((u, (v, w)), (X, (Y, (t.2, t.1))))
    have hmZ' : Measurable fun t : ℝ × ℝ => polarJointENN B (ψ₃ t) :=
      hj.comp (by dsimp [ψ₃]; fun_prop : Continuous ψ₃).measurable
    exact lintegral_lintegral_swap hmZ'.aemeasurable
  have hKX := measurable_polarXSliceENN B u
  have heq2 :
      (∫⁻ X : ℝ, ∫⁻ w : ℝ, ∫⁻ Z : ℝ, ∫⁻ E : ℝ, ∫⁻ v : ℝ, ∫⁻ Y : ℝ,
        polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) =
      ∫⁻ X : ℝ, ∫⁻ w : ℝ, ∫⁻ v : ℝ, polarXSliceENN B u ((v, w), X) := by
    congr 1; ext X; congr 1; ext w; exact hsw2 X w
  rw [heq2]
  have heq3 :
      (∫⁻ X : ℝ, ∫⁻ w : ℝ, ∫⁻ v : ℝ, polarXSliceENN B u ((v, w), X)) =
      ∫⁻ X : ℝ, ∫⁻ v : ℝ, ∫⁻ w : ℝ, polarXSliceENN B u ((v, w), X) := by
    congr 1; ext X
    have hm : Measurable fun p : ℝ × ℝ => polarXSliceENN B u ((p.2, p.1), X) :=
      hKX.comp (Measurable.prodMk (Measurable.prodMk measurable_snd measurable_fst)
        (measurable_const (a := X)))
    exact lintegral_lintegral_swap hm.aemeasurable
  rw [heq3]
  have hm1 : Measurable fun p : (ℝ × ℝ) × ℝ => polarXSliceENN B u ((p.1.2, p.2), p.1.1) :=
    hKX.comp
      (Measurable.prodMk
        (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd)
        (measurable_fst.comp measurable_fst))
  rw [lintegral_lintegral_swap (hm1.lintegral_prod_right' (ν := (volume : Measure ℝ))).aemeasurable]
  have heq4 :
      (∫⁻ v : ℝ, ∫⁻ X : ℝ, ∫⁻ w : ℝ, polarXSliceENN B u ((v, w), X)) =
      ∫⁻ v : ℝ, ∫⁻ w : ℝ, polarConeENN B (u, (v, w)) := by
    congr 1; ext v
    have hm : Measurable fun p : ℝ × ℝ => polarXSliceENN B u ((v, p.2), p.1) :=
      hKX.comp (Measurable.prodMk (Measurable.prodMk (measurable_const (a := v)) measurable_snd)
        measurable_fst)
    exact lintegral_lintegral_swap hm.aemeasurable
  rw [heq4]
  symm
  have hm_vw : Measurable fun vw : ℝ × ℝ => polarConeENN B (u, vw) :=
    (measurable_polarConeENN B).comp (Measurable.prodMk (measurable_const (a := u)) measurable_id)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm_vw.aemeasurable]

/-- Top-level `Y`-integral slice taking `Ev : ℝ × ℝ` directly so `Measurable.comp` is instant. -/
private def polarYSliceENN (B : ℝ) (ξ ζ : ℝ × ℝ) (Ev : ℝ × ℝ) : ENNReal :=
  ∫⁻ Y : ℝ,
    (Set.Ioi (0 : ℝ)).indicator
      (fun Y => ENNReal.ofReal (Y / (max |Ev.2| 1) ^ 2) *
        cartConeENN B (ξ, (ζ, (Ev.1, polarVec Ev.2 Y)))) Y

private lemma measurable_polarYSliceENN (B : ℝ) (ξ ζ : ℝ × ℝ) :
    Measurable (polarYSliceENN B ξ ζ) := by
  have hpv_c := continuous_polarVec
  let gy : (ℝ × ℝ) × ℝ → ENNReal := fun q =>
    ({ q' : (ℝ × ℝ) × ℝ | 0 < q'.2 }).indicator
      (fun q' => ENNReal.ofReal (q'.2 / (max |q'.1.2| 1) ^ 2) *
        cartConeENN B (ξ, (ζ, (q'.1.1, polarVec q'.1.2 q'.2)))) q
  have hgy : Measurable gy := by
    have hset : MeasurableSet { q' : (ℝ × ℝ) × ℝ | 0 < q'.2 } :=
      (isOpen_lt continuous_const continuous_snd).measurableSet
    have hV_ne : ∀ q' : (ℝ × ℝ) × ℝ, (max |q'.1.2| 1) ^ 2 ≠ 0 := fun q' =>
      pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |q'.1.2| 1)).ne'
    have hjac : Measurable fun q' : (ℝ × ℝ) × ℝ =>
        ENNReal.ofReal (q'.2 / (max |q'.1.2| 1) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        (continuous_snd.div (by fun_prop) hV_ne).measurable
    let γ₁ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) :=
      fun q' => (ξ, (ζ, (q'.1.1, polarVec q'.1.2 q'.2)))
    have hγ₁ : Continuous γ₁ :=
      continuous_const.prodMk
        (continuous_const.prodMk
          ((continuous_fst.comp continuous_fst).prodMk
            (hpv_c.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
    have hin : Measurable fun q' : (ℝ × ℝ) × ℝ =>
        cartConeENN B (ξ, (ζ, (q'.1.1, polarVec q'.1.2 q'.2))) :=
      (measurable_cartConeENN B).comp hγ₁.measurable
    exact (hjac.mul hin).indicator hset
  exact hgy.lintegral_prod_right' (ν := (volume : Measure ℝ))

/-- Pushing the `(X, Z)` polar Jacobian factors inside `(w, Z, E, v, Y)` matches `polarJointENN B`. -/
private lemma lintegral_polarZEYSlice_eq_polarJoint (B : ℝ) (u : ℝ) :
    (∫⁻ X : ℝ,
      (Set.Ioi (0 : ℝ)).indicator
        (fun X => ENNReal.ofReal (X / (max |u| 1) ^ 2) *
          polarZEYSliceENN B (polarVec u X)) X) =
    ∫⁻ X : ℝ, ∫⁻ w : ℝ, ∫⁻ Z : ℝ, ∫⁻ E : ℝ, ∫⁻ v : ℝ, ∫⁻ Y : ℝ,
      polarJointENN B ((u, (v, w)), (X, (Y, (E, Z)))) := by
  have hpv_c := continuous_polarVec
  congr 1; ext X
  by_cases hX : 0 < X
  · have hXm : X ∈ Set.Ioi (0 : ℝ) := hX
    rw [Set.indicator_of_mem hXm]
    unfold polarZEYSliceENN
    have hm_w : Measurable fun w : ℝ => ∫⁻ Z : ℝ,
        (Set.Ioi (0 : ℝ)).indicator
          (fun Z => ENNReal.ofReal (Z / (max |w| 1) ^ 2) *
            polarEYSliceENN B (polarVec u X) (polarVec w Z)) Z := by
      let gz : ℝ × ℝ → ENNReal := fun wz =>
        ({ q : ℝ × ℝ | 0 < q.2 }).indicator
          (fun q => ENNReal.ofReal (q.2 / (max |q.1| 1) ^ 2) *
            polarEYSliceENN B (polarVec u X) (polarVec q.1 q.2)) wz
      have hgz : Measurable gz := by
        have hset : MeasurableSet { q : ℝ × ℝ | 0 < q.2 } :=
          (isOpen_lt continuous_const continuous_snd).measurableSet
        have hW_ne : ∀ q : ℝ × ℝ, (max |q.1| 1) ^ 2 ≠ 0 := fun q =>
          pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one (le_max_right |q.1| 1)).ne'
        have hjac : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.2 / (max |q.1| 1) ^ 2) :=
          ENNReal.measurable_ofReal.comp
            (continuous_snd.div (by fun_prop) hW_ne).measurable
        have hin : Measurable fun q : ℝ × ℝ =>
            polarEYSliceENN B (polarVec u X) (polarVec q.1 q.2) :=
          (measurable_polarEYSliceENN B).comp
            (Measurable.prodMk (measurable_const (a := polarVec u X)) hpv_c.measurable)
        exact (hjac.mul hin).indicator hset
      exact hgz.lintegral_prod_right' (ν := (volume : Measure ℝ))
    rw [← lintegral_const_mul _ hm_w]
    congr 1; ext w
    let β₂ : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun Z => (polarVec u X, polarVec w Z)
    have hβ₂ : Continuous β₂ :=
      continuous_const.prodMk (hpv_c.comp (continuous_const.prodMk continuous_id))
    have hm_Z : Measurable fun Z : ℝ =>
        (Set.Ioi (0 : ℝ)).indicator
          (fun Z => ENNReal.ofReal (Z / (max |w| 1) ^ 2) *
            polarEYSliceENN B (polarVec u X) (polarVec w Z)) Z :=
      ((ENNReal.measurable_ofReal.comp (measurable_id.div measurable_const)).mul
        ((measurable_polarEYSliceENN B).comp hβ₂.measurable)).indicator measurableSet_Ioi
    rw [← lintegral_const_mul _ hm_Z]
    congr 1; ext Z
    by_cases hZ : 0 < Z
    · have hZm : Z ∈ Set.Ioi (0 : ℝ) := hZ
      rw [Set.indicator_of_mem hZm, ← mul_assoc]
      have hEY_eq : polarEYSliceENN B (polarVec u X) (polarVec w Z) =
          ∫⁻ E : ℝ, ∫⁻ v : ℝ, polarYSliceENN B (polarVec u X) (polarVec w Z) (E, v) := rfl
      rw [hEY_eq]
      have hm_vY := measurable_polarYSliceENN B (polarVec u X) (polarVec w Z)
      have hm_E : Measurable fun E : ℝ =>
          ∫⁻ v : ℝ, polarYSliceENN B (polarVec u X) (polarVec w Z) (E, v) :=
        hm_vY.lintegral_prod_right' (ν := (volume : Measure ℝ))
      rw [← lintegral_const_mul _ hm_E]
      congr 1; ext E
      have hm_v : Measurable fun v : ℝ =>
          polarYSliceENN B (polarVec u X) (polarVec w Z) (E, v) :=
        hm_vY.comp (Measurable.prodMk (measurable_const (a := E)) measurable_id)
      rw [← lintegral_const_mul _ hm_v]
      congr 1; ext v
      unfold polarYSliceENN
      dsimp only
      let γ₂ : ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ × (ℝ × ℝ) :=
        fun Y => (polarVec u X, (polarVec w Z, (E, polarVec v Y)))
      have hγ₂ : Continuous γ₂ :=
        continuous_const.prodMk
          (continuous_const.prodMk
            (continuous_const.prodMk (hpv_c.comp (continuous_const.prodMk continuous_id))))
      have hm_Y : Measurable fun Y : ℝ =>
          (Set.Ioi (0 : ℝ)).indicator
            (fun Y => ENNReal.ofReal (Y / (max |v| 1) ^ 2) *
              cartConeENN B (polarVec u X, (polarVec w Z, (E, polarVec v Y)))) Y :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.div measurable_const)).mul
          ((measurable_cartConeENN B).comp hγ₂.measurable)).indicator measurableSet_Ioi
      rw [← lintegral_const_mul _ hm_Y]
      congr 1; ext Y
      by_cases hY : 0 < Y
      · have hYm : Y ∈ Set.Ioi (0 : ℝ) := hY
        rw [Set.indicator_of_mem hYm]
        have hmem_iff :
            (polarVec u X, (polarVec w Z, (E, polarVec v Y))) ∈ cartConeSet B ↔
              (X, (Y, (E, Z))) ∈ polarConeSet B (u, (v, w)) := by
          unfold cartConeSet contShavedYSet contParamYSet polarConeSet
          simp only [Set.mem_ofPred_eq]
          rw [heightProd_polarVec_eq_omegaDenom hX hY hZ,
            realNorm2_polarVec hX, realNorm2_polarVec hZ, realNorm2_polarVec hY,
            abs_sQuadReal_polarVec hX hZ, abs_F1RealVec_polarVec hX hY]
        by_cases hm : (X, (Y, (E, Z))) ∈ polarConeSet B (u, (v, w))
        · have hm7 : (polarVec u X, (polarVec w Z, (E, polarVec v Y))) ∈ cartConeSet B :=
            hmem_iff.mpr hm
          have hm' : ((u, (v, w)), (X, (Y, (E, Z)))) ∈
              { pq' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | pq'.2 ∈ polarConeSet B pq'.1 } := hm
          unfold cartConeENN polarJointENN
          rw [Set.indicator_of_mem hm7, Set.indicator_of_mem hm',
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        · have hm7 : (polarVec u X, (polarVec w Z, (E, polarVec v Y))) ∉ cartConeSet B :=
            fun h => hm (hmem_iff.mp h)
          have hm' : ((u, (v, w)), (X, (Y, (E, Z)))) ∉
              { pq' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | pq'.2 ∈ polarConeSet B pq'.1 } := hm
          unfold cartConeENN polarJointENN
          rw [Set.indicator_of_notMem hm7, Set.indicator_of_notMem hm', mul_zero, mul_zero]
      · have hYm : Y ∉ Set.Ioi (0 : ℝ) := hY
        rw [Set.indicator_of_notMem hYm, mul_zero]
        have hnm : ((u, (v, w)), (X, (Y, (E, Z)))) ∉
            { pq' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) | pq'.2 ∈ polarConeSet B pq'.1 } := by
          intro hm
          have hK_nn : 0 ≤ (K_diag B : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX.le
          exact hY (lt_of_le_of_lt hK_nn hm.2.2.2.2.2.2.1)
        unfold polarJointENN
        rw [Set.indicator_of_notMem hnm]
    · have hZm : Z ∉ Set.Ioi (0 : ℝ) := hZ
      rw [Set.indicator_of_notMem hZm, mul_zero]
      symm
      have hzE : (fun E : ℝ => ∫⁻ v : ℝ, ∫⁻ Y : ℝ,
          polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) = fun _ => 0 := by
        ext E; have hzv : (fun v : ℝ => ∫⁻ Y : ℝ,
            polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) = fun _ => 0 := by
          ext v; have hzY : (fun Y : ℝ =>
              polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) = fun _ => 0 := by
            ext Y
            have hnm : ((u, (v, w)), (X, (Y, (E, Z)))) ∉
                { pq' | pq'.2 ∈ polarConeSet B pq'.1 } := fun hm =>
              hZ (lt_of_le_of_lt (Nat.cast_nonneg _) hm.2.2.1)
            unfold polarJointENN; exact Set.indicator_of_notMem hnm _
          rw [hzY, lintegral_zero]
        rw [hzv, lintegral_zero]
      rw [hzE, lintegral_zero]
  · have hXm : X ∉ Set.Ioi (0 : ℝ) := hX
    rw [Set.indicator_of_notMem hXm]
    symm
    have hzw : (fun w : ℝ => ∫⁻ Z : ℝ, ∫⁻ E : ℝ, ∫⁻ v : ℝ, ∫⁻ Y : ℝ,
        polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) = fun _ => 0 := by
      ext w; have hzZ : (fun Z : ℝ => ∫⁻ E : ℝ, ∫⁻ v : ℝ, ∫⁻ Y : ℝ,
          polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) = fun _ => 0 := by
        ext Z; have hzE : (fun E : ℝ => ∫⁻ v : ℝ, ∫⁻ Y : ℝ,
            polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) = fun _ => 0 := by
          ext E; have hzv : (fun v : ℝ => ∫⁻ Y : ℝ,
              polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) = fun _ => 0 := by
            ext v; have hzY : (fun Y : ℝ =>
                polarJointENN B ((u, (v, w)), (X, (Y, (E, Z))))) = fun _ => 0 := by
              ext Y
              have hnm : ((u, (v, w)), (X, (Y, (E, Z)))) ∉
                  { pq' | pq'.2 ∈ polarConeSet B pq'.1 } := fun hm =>
                hX (lt_of_le_of_lt (Nat.cast_nonneg _) hm.1)
              unfold polarJointENN; exact Set.indicator_of_notMem hnm _
            rw [hzY, lintegral_zero]
          rw [hzv, lintegral_zero]
        rw [hzE, lintegral_zero]
      rw [hzZ, lintegral_zero]
    rw [hzw, lintegral_zero]

/-- **Exact `7D` Tonelli and Polar Coordinate Transformation**:
For `B ≥ exp 32`, `ENNReal.ofReal (shavedConeIntegral B) = ∫⁻ p : ℝ × ℝ × ℝ, polarConeENN B p`. -/
private lemma ofReal_shavedConeIntegral_eq_lintegral_polarConeENN {B : ℝ}
    (hB : Real.exp 32 ≤ B) :
    ENNReal.ofReal (shavedConeIntegral B) = ∫⁻ p : ℝ × ℝ × ℝ, polarConeENN B p := by
  rw [ofReal_shavedConeIntegral_eq_cartConeENN hB]
  have h1 :
      (∫⁻ ξ : ℝ × ℝ, {q : ℝ × ℝ | 0 < q.2}.indicator
        (fun ξ => ∫⁻ ζ : ℝ × ℝ, {q : ℝ × ℝ | 0 < q.2}.indicator
          (fun ζ => ∫⁻ E : ℝ, ∫⁻ η : ℝ × ℝ,
            {q : ℝ × ℝ | 0 < q.2}.indicator
              (fun η => cartConeENN B (ξ, (ζ, (E, η)))) η) ζ) ξ) =
      ∫⁻ u : ℝ, ∫⁻ X : ℝ,
        (Set.Ioi (0 : ℝ)).indicator
          (fun X => ENNReal.ofReal (X / (max |u| 1) ^ 2) *
            polarZEYSliceENN B (polarVec u X)) X := by
    have ha :
        (fun ξ : ℝ × ℝ => ∫⁻ ζ : ℝ × ℝ, {q : ℝ × ℝ | 0 < q.2}.indicator
          (fun ζ => ∫⁻ E : ℝ, ∫⁻ η : ℝ × ℝ,
            {q : ℝ × ℝ | 0 < q.2}.indicator
              (fun η => cartConeENN B (ξ, (ζ, (E, η)))) η) ζ) =
        polarZEYSliceENN B := by
      ext ξ
      have hb :
          (fun ζ : ℝ × ℝ => ∫⁻ E : ℝ, ∫⁻ η : ℝ × ℝ,
            {q : ℝ × ℝ | 0 < q.2}.indicator
              (fun η => cartConeENN B (ξ, (ζ, (E, η)))) η) =
          polarEYSliceENN B ξ := by
        ext ζ; unfold polarEYSliceENN; congr 1; ext E
        exact lintegral_halfPlane_polar
          ((measurable_cartConeENN B).comp
            (Measurable.prodMk (measurable_const (a := ξ))
              (Measurable.prodMk (measurable_const (a := ζ))
                (Measurable.prodMk (measurable_const (a := E)) measurable_id))))
      rw [hb]
      have hpe : Measurable fun ζ : ℝ × ℝ => polarEYSliceENN B ξ ζ := by
        let f0 : (ℝ × ℝ) × (ℝ × ℝ) → ENNReal := fun xz => polarEYSliceENN B xz.1 xz.2
        change Measurable (f0 ∘ fun ζ : ℝ × ℝ => (ξ, ζ))
        exact (measurable_polarEYSliceENN B).comp
          (Measurable.prodMk (measurable_const (a := ξ)) measurable_id)
      exact lintegral_halfPlane_polar hpe
    rw [ha]
    exact lintegral_halfPlane_polar (measurable_polarZEYSliceENN B)
  rw [h1]
  have heq_u :
      (fun u : ℝ => ∫⁻ X : ℝ,
        (Set.Ioi (0 : ℝ)).indicator
          (fun X => ENNReal.ofReal (X / (max |u| 1) ^ 2) *
            polarZEYSliceENN B (polarVec u X)) X) =
      fun u : ℝ => ∫⁻ vw : ℝ × ℝ, polarConeENN B (u, vw) := by
    ext u
    exact (lintegral_polarZEYSlice_eq_polarJoint B u).trans (lintegral_polarJointENN_swap B u)
  rw [heq_u]
  symm
  rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_polarConeENN B).aemeasurable]

/-! ### Section 2: Exact `(Z, E)` Fiber Integration, Universal Majorant, and Floor Error -/

/-- `∫⁻ z in Set.Ioc a b, ENNReal.ofReal (2 * z) = ENNReal.ofReal (b ^ 2 - a ^ 2)` for `0 ≤ a ≤ b`. -/
private lemma lintegral_Ioc_two_mul_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫⁻ z in Set.Ioc a b, ENNReal.ofReal (2 * z)) = ENNReal.ofReal (b ^ 2 - a ^ 2) := by
  have hd : ∀ z ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := fun z _ => by
    have h1 := hasDerivAt_pow 2 z
    have h2 : ((2 : ℕ) : ℝ) * z ^ (2 - 1) = 2 * z := by push_cast; ring
    rwa [h2] at h1
  have hii : IntervalIntegrable (fun z : ℝ => 2 * z) volume a b :=
    (by fun_prop : Continuous fun z : ℝ => 2 * z).intervalIntegrable (μ := volume) a b
  have hint_on : IntegrableOn (fun z : ℝ => 2 * z) (Set.Ioc a b) volume :=
    (by fun_prop : Continuous fun z : ℝ => 2 * z).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun z : ℝ => 2 * z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have : 0 < z := lt_of_le_of_lt ha hz.1
    positivity
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on hae_nn,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii]

/-- `∫⁻ t in Set.Ioc a b, ENNReal.ofReal (1 / t) = ENNReal.ofReal (Real.log (b / a))` for `0 < a ≤ b`. -/
private lemma lintegral_Ioc_inv_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Set.Ioc a b, ENNReal.ofReal (1 / t)) = ENNReal.ofReal (Real.log (b / a)) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc_on : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc a b) := fun t ht =>
    (continuousAt_inv₀ (lt_of_lt_of_le ha ht.1).ne').continuousWithinAt
  have hint_on : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc a b) volume :=
    hc_on.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun t : ℝ => t⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.mpr (lt_trans ha ht.1).le
  simp_rw [one_div]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on hae_nn,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb]

private lemma lintegral_Ioo_inv_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Set.Ioo a b, ENNReal.ofReal (1 / t)) = ENNReal.ofReal (Real.log (b / a)) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_Ioc_inv_eq ha hab]

/-- `∫⁻ t in Set.Ioo a b, ENNReal.ofReal (1 / t ^ 2) ≤ ENNReal.ofReal (1 / a)` for `0 < a ≤ b`. -/
private lemma lintegral_Ioo_inv_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Set.Ioo a b, ENNReal.ofReal (1 / t ^ 2)) ≤ ENNReal.ofReal (1 / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -x⁻¹) (1 / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 := (hasDerivAt_inv ht_pos.ne').neg
    have h2 : -(-(t ^ 2)⁻¹) = 1 / t ^ 2 := by rw [neg_neg, one_div]
    rwa [h2] at h1
  have hc_on : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.Icc a b) := fun t ht =>
    (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
  have hii : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hc_on.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_on : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Set.Ioc a b) volume :=
    hc_on.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun t : ℝ => 1 / t ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    positivity
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on hae_nn,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii]
  apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ b⁻¹ := inv_nonneg.mpr hb.le
  rw [one_div]; linarith

private lemma lintegral_Ioo_const_le {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) :
    (∫⁻ _t in Set.Ioo a b, ENNReal.ofReal c) ≤ ENNReal.ofReal (c * b) := by
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hc)

/-! #### Slope Invariants and Scale Fiber Endpoints -/

private def coneAlpha1 (p : ℝ × ℝ × ℝ) : ℝ :=
  |p.1 - p.2.1| / (max |p.1| 1 * max |p.2.1| 1)

private def coneAlphaS (p : ℝ × ℝ × ℝ) : ℝ :=
  |p.1 ^ 2 - p.2.2| / ((max |p.1| 1) ^ 2 * max |p.2.2| 1)

private def coneKappa (p : ℝ × ℝ × ℝ) : ℝ :=
  (max |p.1| 1) ^ 2 * (max |p.2.1| 1) ^ 2 * (max |p.2.2| 1) ^ 2 * omegaIntegrand p

private def coneELo (B : ℝ) (p : ℝ × ℝ × ℝ) (X Y : ℝ) : ℝ :=
  max (1 : ℝ) (((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / ((Nat.floor B : ℝ) * coneKappa p))

private def coneEHi (B : ℝ) (p : ℝ × ℝ × ℝ) (X Y : ℝ) : ℝ :=
  min ((coneAlpha1 p / (K_w B : ℝ)) * X * Y)
    ((coneAlphaS p ^ 2 * (Nat.floor B : ℝ) * coneKappa p * X ^ 2) / Y ^ 2)

private lemma coneAlpha1_le_two (p : ℝ × ℝ × ℝ) : coneAlpha1 p ≤ 2 := by
  unfold coneAlpha1
  set U := max |p.1| 1
  set V := max |p.2.1| 1
  have hU1 : 1 ≤ U := le_max_right _ _
  have hV1 : 1 ≤ V := le_max_right _ _
  have hu : |p.1| ≤ U := le_max_left _ _
  have hv : |p.2.1| ≤ V := le_max_left _ _
  rw [div_le_iff₀ (by positivity)]
  have htri : |p.1 - p.2.1| ≤ |p.1| + |p.2.1| := abs_sub _ _
  nlinarith

private lemma coneKappa_mul_coneAlpha1_le_one (p : ℝ × ℝ × ℝ) :
    coneKappa p * coneAlpha1 p ≤ 1 := by
  unfold coneKappa coneAlpha1 omegaIntegrand
  set U := max |p.1| 1
  set V := max |p.2.1| 1
  set W := max |p.2.2| 1
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  by_cases hD0 : omegaDenom p = 0
  · rw [hD0, inv_zero]; norm_num
  · have hD_pos : 0 < omegaDenom p :=
      lt_of_le_of_ne (omegaDenom_nonneg p) (Ne.symm hD0)
    unfold omegaDenom at hD_pos ⊢
    set M := max (|p.1 - p.2.1| * W) |p.1 * p.2.1 - p.2.2|
    have hM_pos : 0 < M := pos_of_mul_pos_right hD_pos (by positivity)
    have hle : |p.1 - p.2.1| * W ≤ M := le_max_left _ _
    have heq :
        U ^ 2 * V ^ 2 * W ^ 2 * (U * V * W * M)⁻¹ * (|p.1 - p.2.1| / (U * V)) =
          (|p.1 - p.2.1| * W) / M := by
      field_simp [hU.ne', hV.ne', hW.ne', hM_pos.ne']
    rw [heq, div_le_one hM_pos]
    exact hle

private lemma polarConeENN_eq_zero_of_degen {B : ℝ} (hB : Real.exp 32 ≤ B)
    {p : ℝ × ℝ × ℝ} (hdeg : p.1 = p.2.1 ∨ p.2.2 = p.1 ^ 2) :
    polarConeENN B p = 0 := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hKw : (1 : ℝ) ≤ (K_w B : ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_pow₀ (by linarith)))
  have hemp : polarConeSet B p = ∅ := by
    ext ⟨X, Y, E, Z⟩
    simp only [polarConeSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, _, hE1, hEs, _, hEf1, _⟩
    rcases hdeg with huv | hw
    · rw [huv, sub_self, abs_zero, zero_div, zero_mul, zero_mul] at hEf1
      have : (1 : ℝ) ≤ (K_w B : ℝ) * E := one_le_mul_of_one_le_of_one_le hKw hE1
      linarith
    · rw [hw, sub_self, abs_zero, zero_div, zero_mul, zero_mul] at hEs
      linarith
  unfold polarConeENN
  simp [hemp]

private lemma cone_pos_of_nondegen {p : ℝ × ℝ × ℝ} (huv : p.1 ≠ p.2.1) (hw : p.2.2 ≠ p.1 ^ 2) :
    0 < coneAlpha1 p ∧ 0 < coneAlphaS p ∧ 0 < omegaDenom p ∧
      0 < omegaIntegrand p ∧ 0 < coneKappa p := by
  have hU : 0 < max |p.1| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hV : 0 < max |p.2.1| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW : 0 < max |p.2.2| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd1 : 0 < |p.1 - p.2.1| := abs_pos.mpr (sub_ne_zero.mpr huv)
  have hds : 0 < |p.1 ^ 2 - p.2.2| := abs_pos.mpr (sub_ne_zero.mpr hw.symm)
  have ha1 : 0 < coneAlpha1 p := by unfold coneAlpha1; positivity
  have has : 0 < coneAlphaS p := by unfold coneAlphaS; positivity
  have hD : 0 < omegaDenom p := by
    unfold omegaDenom
    have hm : 0 < max (|p.1 - p.2.1| * max |p.2.2| 1) |p.1 * p.2.1 - p.2.2| :=
      lt_of_lt_of_le (mul_pos hd1 hW) (le_max_left _ _)
    positivity
  have hΩ : 0 < omegaIntegrand p := inv_pos.mpr hD
  have hκ : 0 < coneKappa p := by unfold coneKappa; positivity
  exact ⟨ha1, has, hD, hΩ, hκ⟩

/-- Universal geometry lemma: whenever `X > X_cut B`, `Y > K_diag B * X`, and
`coneELo B p X Y < coneEHi B p X Y`, we automatically have `X * Y < ⌊B⌋₊`, `X < B`, `Y < B`,
and for every `E < coneEHi B p X Y`, `Z_hi(E) < ⌊B⌋₊`. -/
private lemma cone_XY_Zhi_lt_of_ELo_lt_EHi {B : ℝ} (hB : Real.exp 32 ≤ B)
    {p : ℝ × ℝ × ℝ} (huv : p.1 ≠ p.2.1) (hw : p.2.2 ≠ p.1 ^ 2)
    {X Y : ℝ} (hX : (X_cut B : ℝ) < X) (hY : (K_diag B : ℝ) * X < Y)
    (hE_lt : coneELo B p X Y < coneEHi B p X Y) :
    let H := (Nat.floor B : ℝ)
    X * Y < H ∧ X ≤ H ∧ X < B ∧ Y < B ∧
      ∀ E : ℝ, 0 < E → E < coneEHi B p X Y →
        Real.sqrt (E * H * coneKappa p) / (X * Y) < H := by
  intro H
  obtain ⟨_, _, _, _, hκ_pos⟩ := cone_pos_of_nondegen huv hw
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hH_le_B : H ≤ B := Nat.floor_le hB_pos.le
  have hH_ge1 : (1 : ℝ) ≤ H :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)))
  have hKw_ge1 : (1 : ℝ) ≤ (K_w B : ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_pow₀ (by linarith)))
  have hKd_ge1 : (1 : ℝ) ≤ (K_diag B : ℝ) := hKw_ge1
  have hZc_ge1 : (1 : ℝ) ≤ (Z_cut B : ℝ) := by
    have : (1 : ℝ) ≤ 32 * (Real.log B) ^ 160 := by
      have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
      linarith
    exact Nat.one_le_cast.mpr (Nat.floor_pos.mpr this)
  have hXc_ge1 : (1 : ℝ) ≤ (X_cut B : ℝ) := by
    have : (1 : ℝ) ≤ 32 * (Real.log B) ^ 100 := by
      have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith)
      linarith
    exact Nat.one_le_cast.mpr (Nat.floor_pos.mpr this)
  have hX_gt1 : 1 < X := lt_of_le_of_lt hXc_ge1 hX
  have hY_gt1 : 1 < Y := by
    have : 1 < (K_diag B : ℝ) * X := by nlinarith
    linarith
  have hXY_pos : 0 < X * Y := by positivity
  have hHK_pos : 0 < H * coneKappa p := mul_pos (lt_of_lt_of_le zero_lt_one hH_ge1) hκ_pos
  -- Bound `Z_hi(E) < H` for any `0 < E < coneEHi B p X Y`
  have hZhi_lt : ∀ E : ℝ, 0 < E → E < coneEHi B p X Y →
      Real.sqrt (E * H * coneKappa p) / (X * Y) < H := by
    intro E hE_pos hE_hi
    have hE1 : E < (coneAlpha1 p / (K_w B : ℝ)) * X * Y :=
      lt_of_lt_of_le hE_hi (min_le_left _ _)
    have hE2 : E < coneAlpha1 p * X * Y := by
      refine lt_of_lt_of_le hE1 ?_
      have : coneAlpha1 p / (K_w B : ℝ) ≤ coneAlpha1 p / 1 :=
        div_le_div_of_nonneg_left (by unfold coneAlpha1; positivity) zero_lt_one hKw_ge1
      rw [div_one] at this
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
    have hsq_lt : E * H * coneKappa p < H * (X * Y) := by
      calc E * H * coneKappa p
          < (coneAlpha1 p * X * Y) * H * coneKappa p :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hE2 (by linarith)) hκ_pos
        _ = (coneKappa p * coneAlpha1 p) * (H * (X * Y)) := by ring
        _ ≤ 1 * (H * (X * Y)) :=
            mul_le_mul_of_nonneg_right (coneKappa_mul_coneAlpha1_le_one p) (by positivity)
        _ = H * (X * Y) := one_mul _
    rw [div_lt_iff₀ hXY_pos]
    have hRHS_pos : 0 < H * (X * Y) := by positivity
    rw [← Real.sqrt_sq hRHS_pos.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have : 1 < H * (X * Y) := by nlinarith
    nlinarith
  -- Deduce `X * Y < H` from `((Z_cut B)^2 * X^2 * Y^2) / (H * κ) < (coneAlpha1 / K_w B) * X * Y`
  have hXY_lt_H : X * Y < H := by
    have hlo_lt_hi :
        ((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / (H * coneKappa p) <
          (coneAlpha1 p / (K_w B : ℝ)) * X * Y :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hE_lt (min_le_left _ _))
    rw [div_lt_iff₀ hHK_pos] at hlo_lt_hi
    have hZc2 : (1 : ℝ) ≤ (Z_cut B : ℝ) ^ 2 := one_le_pow₀ hZc_ge1
    have h1 : (X * Y) ^ 2 ≤ (Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2 := by nlinarith
    have h2 : (coneAlpha1 p / (K_w B : ℝ)) * X * Y * (H * coneKappa p) ≤ H * (X * Y) := by
      have ha_le : coneAlpha1 p / (K_w B : ℝ) ≤ coneAlpha1 p := by
        simpa using div_le_div_of_nonneg_left (by unfold coneAlpha1; positivity) zero_lt_one hKw_ge1
      calc (coneAlpha1 p / (K_w B : ℝ)) * X * Y * (H * coneKappa p)
          ≤ coneAlpha1 p * X * Y * (H * coneKappa p) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le (lt_trans zero_lt_one hX_gt1).le) (lt_trans zero_lt_one hY_gt1).le)
              hHK_pos.le
        _ = (coneKappa p * coneAlpha1 p) * (H * (X * Y)) := by ring
        _ ≤ 1 * (H * (X * Y)) :=
            mul_le_mul_of_nonneg_right (coneKappa_mul_coneAlpha1_le_one p) (by positivity)
        _ = H * (X * Y) := one_mul _
    nlinarith
  have hX_lt_H : X < H := by nlinarith
  have hY_lt_H : Y < H := by nlinarith
  exact ⟨hXY_lt_H, hX_lt_H.le, lt_of_lt_of_le hX_lt_H hH_le_B,
    lt_of_lt_of_le hY_lt_H hH_le_B, hZhi_lt⟩

/-! #### Main `(X, Y)` Kernel After Exact `(Z, E)` Integration -/

private def polarConeMainIntegrand (B : ℝ) (p : ℝ × ℝ × ℝ) (X Y : ℝ) : ℝ :=
  ((Nat.floor B : ℝ) * omegaIntegrand p) *
    (max 0 (Real.log (coneEHi B p X Y / coneELo B p X Y))) / (X * Y)

private def polarConeMainENN (B : ℝ) (p : ℝ × ℝ × ℝ) : ENNReal :=
  ∫⁻ X in Set.Ioc (X_cut B : ℝ) B,
    ∫⁻ Y in Set.Ioc ((K_diag B : ℝ) * X) B,
      ENNReal.ofReal (polarConeMainIntegrand B p X Y)

private def polarConeMainReal (B : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (polarConeMainENN B p).toReal

/-- Universal `2 * B * (log B)³ * omegaIntegrand p` upper bound on `polarConeMainENN B p`. -/
private lemma polarConeMainENN_le_univ {B : ℝ} (hB : Real.exp 32 ≤ B)
    {p : ℝ × ℝ × ℝ} (huv : p.1 ≠ p.2.1) (hw : p.2.2 ≠ p.1 ^ 2) :
    polarConeMainENN B p ≤
      ENNReal.ofReal (2 * B * (Real.log B) ^ 3 * omegaIntegrand p) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hB_ge2 : (2 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
  have hB_gt1 : 1 < B := lt_of_lt_of_le one_lt_two hB_ge2
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hH_le_B : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
  have hKw_ge1 : (1 : ℝ) ≤ (K_w B : ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_pow₀ (by linarith)))
  have hXc_ge1 : (1 : ℝ) ≤ (X_cut B : ℝ) := by
    have : (1 : ℝ) ≤ 32 * (Real.log B) ^ 100 := by
      have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith)
      linarith
    exact Nat.one_le_cast.mpr (Nat.floor_pos.mpr this)
  have hΩ_nn : 0 ≤ omegaIntegrand p := omegaIntegrand_nonneg p
  have hpt : ∀ X ∈ Set.Ioc (X_cut B : ℝ) B, ∀ Y ∈ Set.Ioc ((K_diag B : ℝ) * X) B,
      polarConeMainIntegrand B p X Y ≤
        (2 * B * Real.log B * omegaIntegrand p) * (1 / X) * (1 / Y) := by
    intro X hX Y hY
    have hX_pos : 0 < X := lt_trans zero_lt_one (lt_of_le_of_lt hXc_ge1 hX.1)
    have hY_pos : 0 < Y := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hX_pos.le) hY.1
    have hmax_le : max 0 (Real.log (coneEHi B p X Y / coneELo B p X Y)) ≤ 2 * Real.log B := by
      by_cases hlt : coneELo B p X Y < coneEHi B p X Y
      · obtain ⟨hXY_lt_H, _, _, _, _⟩ :=
          cone_XY_Zhi_lt_of_ELo_lt_EHi hB huv hw hX.1 hY.1 hlt
        have hlo_ge1 : 1 ≤ coneELo B p X Y := le_max_left _ _
        have hhi_le : coneEHi B p X Y ≤ B ^ 2 := by
          calc coneEHi B p X Y
              ≤ (coneAlpha1 p / (K_w B : ℝ)) * X * Y := min_le_left _ _
            _ ≤ (2 / 1) * (X * Y) := by
                have ha : coneAlpha1 p / (K_w B : ℝ) ≤ 2 / 1 :=
                  div_le_div₀ zero_le_two (coneAlpha1_le_two p) zero_lt_one hKw_ge1
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right ha (by positivity)
            _ ≤ 2 * B := by linarith
            _ ≤ B ^ 2 := by nlinarith
        have hrat_pos : 0 < coneEHi B p X Y / coneELo B p X Y :=
          div_pos (lt_trans zero_lt_one (lt_of_le_of_lt hlo_ge1 hlt))
            (lt_of_lt_of_le zero_lt_one hlo_ge1)
        have hrat_le : coneEHi B p X Y / coneELo B p X Y ≤ B ^ 2 := by
          calc coneEHi B p X Y / coneELo B p X Y
              ≤ coneEHi B p X Y / 1 :=
                div_le_div_of_nonneg_left (lt_of_le_of_lt (by positivity) hlt).le zero_lt_one hlo_ge1
            _ = coneEHi B p X Y := div_one _
            _ ≤ B ^ 2 := hhi_le
        have hlog_le : Real.log (coneEHi B p X Y / coneELo B p X Y) ≤ 2 * Real.log B := by
          calc Real.log (coneEHi B p X Y / coneELo B p X Y)
              ≤ Real.log (B ^ 2) := Real.log_le_log hrat_pos hrat_le
            _ = 2 * Real.log B := by rw [Real.log_pow]; norm_num
        exact max_le (by positivity) hlog_le
      · have hle : coneEHi B p X Y ≤ coneELo B p X Y := not_lt.mp hlt
        have hlo_pos : 0 < coneELo B p X Y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hlog_np : Real.log (coneEHi B p X Y / coneELo B p X Y) ≤ 0 := by
          obtain ⟨ha1_p, has_p, _, _, hκ_p⟩ := cone_pos_of_nondegen huv hw
          have hH_p : (0 : ℝ) < (Nat.floor B : ℝ) :=
            Nat.cast_pos.mpr (Nat.floor_pos.mpr (le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)))
          have hKw_p : (0 : ℝ) < (K_w B : ℝ) := lt_of_lt_of_le zero_lt_one hKw_ge1
          have hhi_pos : 0 < coneEHi B p X Y := by unfold coneEHi; positivity
          exact Real.log_nonpos (div_pos hhi_pos hlo_pos).le ((div_le_one hlo_pos).mpr hle)
        rw [max_eq_left hlog_np]
        positivity
    unfold polarConeMainIntegrand
    calc ((Nat.floor B : ℝ) * omegaIntegrand p) *
            max 0 (Real.log (coneEHi B p X Y / coneELo B p X Y)) / (X * Y)
        ≤ (B * omegaIntegrand p) * (2 * Real.log B) / (X * Y) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hH_le_B hΩ_nn) hmax_le
            (le_max_left _ _) (by positivity)
      _ = (2 * B * Real.log B * omegaIntegrand p) * (1 / X) * (1 / Y) := by ring
  unfold polarConeMainENN
  have hsub_X : Set.Ioc (X_cut B : ℝ) B ⊆ Set.Ioc (1 : ℝ) B :=
    Set.Ioc_subset_Ioc_left hXc_ge1
  calc (∫⁻ X in Set.Ioc (X_cut B : ℝ) B,
          ∫⁻ Y in Set.Ioc ((K_diag B : ℝ) * X) B,
            ENNReal.ofReal (polarConeMainIntegrand B p X Y))
      ≤ ∫⁻ X in Set.Ioc (X_cut B : ℝ) B,
          ENNReal.ofReal ((2 * B * Real.log B ^ 2 * omegaIntegrand p) * (1 / X)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun X hX => ?_
        have hX_gt1 : 1 < X := lt_of_le_of_lt hXc_ge1 hX.1
        have hKdX_ge1 : (1 : ℝ) ≤ (K_diag B : ℝ) * X := by
          have hKd_ge1 : (1 : ℝ) ≤ (K_diag B : ℝ) := hKw_ge1
          nlinarith
        have hsub_Y : Set.Ioc ((K_diag B : ℝ) * X) B ⊆ Set.Ioc (1 : ℝ) B :=
          Set.Ioc_subset_Ioc_left hKdX_ge1
        calc (∫⁻ Y in Set.Ioc ((K_diag B : ℝ) * X) B,
                ENNReal.ofReal (polarConeMainIntegrand B p X Y))
            ≤ ∫⁻ Y in Set.Ioc ((K_diag B : ℝ) * X) B,
                ENNReal.ofReal ((2 * B * Real.log B * omegaIntegrand p) * (1 / X) * (1 / Y)) :=
              setLIntegral_mono' measurableSet_Ioc fun Y hY =>
                ENNReal.ofReal_le_ofReal (hpt X hX Y hY)
          _ ≤ ∫⁻ Y in Set.Ioc (1 : ℝ) B,
                ENNReal.ofReal ((2 * B * Real.log B * omegaIntegrand p) * (1 / X)) *
                  ENNReal.ofReal (1 / Y) := by
              refine (lintegral_mono' (Measure.restrict_mono hsub_Y le_rfl) le_rfl).trans_eq ?_
              refine setLIntegral_congr_fun measurableSet_Ioc fun Y _ => ?_
              exact ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal ((2 * B * Real.log B * omegaIntegrand p) * (1 / X)) *
                ENNReal.ofReal (Real.log B) := by
              rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioc_inv_eq zero_lt_one hB_gt1.le,
                div_one]
          _ = ENNReal.ofReal ((2 * B * Real.log B ^ 2 * omegaIntegrand p) * (1 / X)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
    _ ≤ ∫⁻ X in Set.Ioc (1 : ℝ) B,
          ENNReal.ofReal (2 * B * Real.log B ^ 2 * omegaIntegrand p) *
            ENNReal.ofReal (1 / X) := by
        refine (lintegral_mono' (Measure.restrict_mono hsub_X le_rfl) le_rfl).trans_eq ?_
        refine setLIntegral_congr_fun measurableSet_Ioc fun X _ => ?_
        exact ENNReal.ofReal_mul (by positivity)
    _ = ENNReal.ofReal (2 * B * (Real.log B) ^ 3 * omegaIntegrand p) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioc_inv_eq zero_lt_one hB_gt1.le,
          div_one, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Exact `Z`-slice `lintegral` evaluation at fixed `(X, Y, E)`. -/
private def polarZSliceENN (B : ℝ) (p : ℝ × ℝ × ℝ) (X Y E : ℝ) : ENNReal :=
  let U := max |p.1| 1; let V := max |p.2.1| 1; let W := max |p.2.2| 1
  ∫⁻ Z : ℝ,
    (polarConeSet B p).indicator
      (fun q => ENNReal.ofReal
        ((2 / (U ^ 2 * V ^ 2 * W ^ 2)) * (q.1 * q.2.1 * q.2.2.2 / q.2.2.1 ^ 2)))
      (X, (Y, (E, Z)))

private lemma polarZSliceENN_eq_zero_outside {B : ℝ} (hB : Real.exp 32 ≤ B)
    {p : ℝ × ℝ × ℝ} (huv : p.1 ≠ p.2.1) (hw : p.2.2 ≠ p.1 ^ 2)
    (X Y E : ℝ)
    (hout : ¬ ((X_cut B : ℝ) < X ∧ (K_diag B : ℝ) * X < Y ∧
      E ∈ Set.Icc (coneELo B p X Y) (coneEHi B p X Y))) :
    polarZSliceENN B p X Y E = 0 := by
  let H := (Nat.floor B : ℝ)
  set U := max |p.1| 1; set V := max |p.2.1| 1; set W := max |p.2.2| 1
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨_, has_pos, hD_pos, _, hκ_pos⟩ := cone_pos_of_nondegen huv hw
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hH_ge1 : (1 : ℝ) ≤ H :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)))
  have hKw_ge1 : (1 : ℝ) ≤ (K_w B : ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_pow₀ (by linarith)))
  unfold polarZSliceENN
  dsimp only
  have hz : (fun Z : ℝ => (polarConeSet B p).indicator
      (fun q => ENNReal.ofReal
        ((2 / (U ^ 2 * V ^ 2 * W ^ 2)) * (q.1 * q.2.1 * q.2.2.2 / q.2.2.1 ^ 2)))
      (X, (Y, (E, Z)))) = fun _ => 0 := by
    ext Z
    have hnm : (X, (Y, (E, Z))) ∉ polarConeSet B p := by
      rintro ⟨hX_lo, _, hZ_lo, _, hE1, hEs, hY_lo, hEf1, hht⟩
      have hX_pos : 0 < X := lt_of_le_of_lt (Nat.cast_nonneg _) hX_lo
      have hY_pos : 0 < Y := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hX_pos.le) hY_lo
      have hZ_pos : 0 < Z := lt_of_le_of_lt (Nat.cast_nonneg _) hZ_lo
      have hht_κ : X ^ 2 * Y ^ 2 * Z ^ 2 ≤ E * H * coneKappa p := by
        have hmul := mul_le_mul_of_nonneg_right hht
          (by unfold omegaIntegrand; positivity : 0 ≤ U ^ 2 * V ^ 2 * W ^ 2 * omegaIntegrand p)
        unfold coneKappa omegaIntegrand at *
        have hl : (X ^ 2 * Y ^ 2 * Z ^ 2 / (U ^ 2 * V ^ 2 * W ^ 2)) * omegaDenom p *
            (U ^ 2 * V ^ 2 * W ^ 2 * (omegaDenom p)⁻¹) = X ^ 2 * Y ^ 2 * Z ^ 2 := by
          field_simp [hU.ne', hV.ne', hW.ne', hD_pos.ne']
        rw [hl] at hmul; linarith
      have hlo : coneELo B p X Y ≤ E := by
        unfold coneELo
        refine max_le hE1 ?_
        rw [div_le_iff₀ (by positivity)]
        have hZ2 : (Z_cut B : ℝ) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_lo.le 2
        have hZ2_mul : (Z_cut B : ℝ) ^ 2 * (X ^ 2 * Y ^ 2) ≤ Z ^ 2 * (X ^ 2 * Y ^ 2) :=
          mul_le_mul_of_nonneg_right hZ2 (by positivity)
        linarith
      have hhi : E ≤ coneEHi B p X Y := by
        unfold coneEHi
        refine le_min ?_ ?_
        · have hKw_pos : (0 : ℝ) < (K_w B : ℝ) := lt_of_lt_of_le zero_lt_one hKw_ge1
          have h1 : E < (coneAlpha1 p * X * Y) / (K_w B : ℝ) := by
            rw [lt_div_iff₀' hKw_pos]; exact hEf1
          have h2 : (coneAlpha1 p * X * Y) / (K_w B : ℝ) =
              (coneAlpha1 p / (K_w B : ℝ)) * X * Y := by ring
          linarith
        · rw [le_div_iff₀ (pow_pos hY_pos 2)]
          have hEs_sq : E ^ 2 ≤ (coneAlphaS p) ^ 2 * X ^ 4 * Z ^ 2 := by
            have hEs' : E ≤ coneAlphaS p * X ^ 2 * Z := hEs
            have hE_nn : 0 ≤ E := le_trans zero_le_one hE1
            nlinarith
          have hmul_y : E ^ 2 * Y ^ 2 ≤
              (coneAlphaS p) ^ 2 * X ^ 2 * (X ^ 2 * Y ^ 2 * Z ^ 2) := by
            calc E ^ 2 * Y ^ 2 ≤ ((coneAlphaS p) ^ 2 * X ^ 4 * Z ^ 2) * Y ^ 2 :=
                  mul_le_mul_of_nonneg_right hEs_sq (sq_nonneg Y)
              _ = (coneAlphaS p) ^ 2 * X ^ 2 * (X ^ 2 * Y ^ 2 * Z ^ 2) := by ring
          have hmul_ht : (coneAlphaS p) ^ 2 * X ^ 2 * (X ^ 2 * Y ^ 2 * Z ^ 2) ≤
              E * ((coneAlphaS p) ^ 2 * H * coneKappa p * X ^ 2) := by
            calc (coneAlphaS p) ^ 2 * X ^ 2 * (X ^ 2 * Y ^ 2 * Z ^ 2)
                ≤ (coneAlphaS p) ^ 2 * X ^ 2 * (E * H * coneKappa p) :=
                  mul_le_mul_of_nonneg_left hht_κ (by positivity)
              _ = E * ((coneAlphaS p) ^ 2 * H * coneKappa p * X ^ 2) := by ring
          have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE1
          nlinarith
      exact hout ⟨hX_lo, hY_lo, ⟨hlo, hhi⟩⟩
    exact Set.indicator_of_notMem hnm _
  rw [hz, lintegral_zero]

private lemma polarZSliceENN_eq_inside {B : ℝ} (hB : Real.exp 32 ≤ B)
    {p : ℝ × ℝ × ℝ} (huv : p.1 ≠ p.2.1) (hw : p.2.2 ≠ p.1 ^ 2)
    {X Y E : ℝ} (hX : (X_cut B : ℝ) < X) (hY : (K_diag B : ℝ) * X < Y)
    (hE : E ∈ Set.Ioo (coneELo B p X Y) (coneEHi B p X Y)) :
    let H := (Nat.floor B : ℝ)
    let U := max |p.1| 1; let V := max |p.2.1| 1; let W := max |p.2.2| 1
    let Z_lo := max (Z_cut B : ℝ) (E / (coneAlphaS p * X ^ 2))
    let Z_hi := Real.sqrt (E * H * coneKappa p) / (X * Y)
    Z_lo < Z_hi ∧
      polarZSliceENN B p X Y E =
        ENNReal.ofReal
          ((1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (X * Y / E ^ 2) * (Z_hi ^ 2 - Z_lo ^ 2)) := by
  intro H U V W Z_lo Z_hi
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨_, has_pos, hD_pos, _, hκ_pos⟩ := cone_pos_of_nondegen huv hw
  have hE_lt : coneELo B p X Y < coneEHi B p X Y := lt_trans hE.1 hE.2
  obtain ⟨_, hX_le_H, _, _, hZhi_lt_H⟩ :=
    cone_XY_Zhi_lt_of_ELo_lt_EHi hB huv hw hX hY hE_lt
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hH_ge1 : (1 : ℝ) ≤ H :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)))
  have hKw_ge1 : (1 : ℝ) ≤ (K_w B : ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_pow₀ (by linarith)))
  have hX_pos : 0 < X := lt_of_le_of_lt (Nat.cast_nonneg _) hX
  have hY_pos : 0 < Y := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hX_pos.le) hY
  have hE1 : 1 < E := lt_of_le_of_lt (le_max_left _ _) hE.1
  have hE_pos : 0 < E := lt_trans zero_lt_one hE1
  have hZhi_pos : 0 < Z_hi := by dsimp [Z_hi]; positivity
  have hZhi_sq : Z_hi ^ 2 = (E * H * coneKappa p) / (X ^ 2 * Y ^ 2) := by
    dsimp [Z_hi]
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow]
  -- Prove `Z_lo < Z_hi`
  have hZlo_lt_Zhi : Z_lo < Z_hi := by
    dsimp [Z_lo]
    refine max_lt ?_ ?_
    · have h1 : ((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / (H * coneKappa p) < E :=
        lt_of_le_of_lt (le_max_right _ _) hE.1
      rw [div_lt_iff₀ (by positivity)] at h1
      have hsq : (Z_cut B : ℝ) ^ 2 < Z_hi ^ 2 := by
        rw [hZhi_sq, lt_div_iff₀ (by positivity)]
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Z_cut B), hZhi_pos]
    · have h1 : E < (coneAlphaS p ^ 2 * H * coneKappa p * X ^ 2) / Y ^ 2 :=
        lt_of_lt_of_le hE.2 (min_le_right _ _)
      rw [lt_div_iff₀ (pow_pos hY_pos 2)] at h1
      have hsq : (E / (coneAlphaS p * X ^ 2)) ^ 2 < Z_hi ^ 2 := by
        rw [hZhi_sq, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
        calc E ^ 2 * (X ^ 2 * Y ^ 2) = E * X ^ 2 * (E * Y ^ 2) := by ring
          _ < E * X ^ 2 * (coneAlphaS p ^ 2 * H * coneKappa p * X ^ 2) :=
              mul_lt_mul_of_pos_left h1 (by positivity)
          _ = E * H * coneKappa p * (coneAlphaS p * X ^ 2) ^ 2 := by ring
      have hc_pos : 0 < E / (coneAlphaS p * X ^ 2) := by positivity
      nlinarith
  refine ⟨hZlo_lt_Zhi, ?_⟩
  -- For a.e. `Z` (`Z ≠ E / (coneAlphaS p * X ^ 2)`), `(X, Y, E, Z) ∈ polarConeSet B p ↔ Z ∈ Set.Ioc Z_lo Z_hi`
  let z₀ : ℝ := E / (coneAlphaS p * X ^ 2)
  have hae_Z : ∀ᵐ Z : ℝ ∂volume, Z ≠ z₀ := by
    rw [ae_iff]
    have : {Z : ℝ | ¬ Z ≠ z₀} = {z₀} := by ext Z; simp
    rw [this, Real.volume_singleton]
  have hKwE_lt : (K_w B : ℝ) * E < coneAlpha1 p * X * Y := by
    have hKw_pos : (0 : ℝ) < (K_w B : ℝ) := lt_of_lt_of_le zero_lt_one hKw_ge1
    have h1 : E < (coneAlpha1 p / (K_w B : ℝ)) * X * Y :=
      lt_of_lt_of_le hE.2 (min_le_left _ _)
    calc (K_w B : ℝ) * E < (K_w B : ℝ) * ((coneAlpha1 p / (K_w B : ℝ)) * X * Y) :=
          mul_lt_mul_of_pos_left h1 hKw_pos
      _ = coneAlpha1 p * X * Y := by field_simp [hKw_pos.ne']
  have hZhi_lt_H' : Z_hi < H := hZhi_lt_H E hE_pos hE.2
  have hae_eq : ∀ᵐ Z : ℝ ∂volume,
      (polarConeSet B p).indicator
        (fun q => ENNReal.ofReal
          ((2 / (U ^ 2 * V ^ 2 * W ^ 2)) * (q.1 * q.2.1 * q.2.2.2 / q.2.2.1 ^ 2)))
        (X, (Y, (E, Z))) =
      (Set.Ioc Z_lo Z_hi).indicator
        (fun Z => ENNReal.ofReal ((1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (X * Y / E ^ 2)) *
          ENNReal.ofReal (2 * Z)) Z := by
    filter_upwards [hae_Z] with Z hZ_ne
    have hiff : (X, (Y, (E, Z))) ∈ polarConeSet B p ↔ Z ∈ Set.Ioc Z_lo Z_hi := by
      constructor
      · rintro ⟨_, _, hZ_lo, _, _, hEs, _, _, hht⟩
        have hZ_pos : 0 < Z := lt_of_le_of_lt (Nat.cast_nonneg _) hZ_lo
        have hz₀_le : z₀ ≤ Z := by
          dsimp [z₀]; rw [div_le_iff₀ (by positivity)]
          have hEs' : E ≤ coneAlphaS p * X ^ 2 * Z := hEs
          linarith
        have hz₀_lt : z₀ < Z := lt_of_le_of_ne hz₀_le hZ_ne.symm
        have hht_κ : X ^ 2 * Y ^ 2 * Z ^ 2 ≤ E * H * coneKappa p := by
          have hmul := mul_le_mul_of_nonneg_right hht
            (by unfold omegaIntegrand; positivity : 0 ≤ U ^ 2 * V ^ 2 * W ^ 2 * omegaIntegrand p)
          unfold coneKappa omegaIntegrand at *
          have hl : (X ^ 2 * Y ^ 2 * Z ^ 2 / (U ^ 2 * V ^ 2 * W ^ 2)) * omegaDenom p *
              (U ^ 2 * V ^ 2 * W ^ 2 * (omegaDenom p)⁻¹) = X ^ 2 * Y ^ 2 * Z ^ 2 := by
            field_simp [hU.ne', hV.ne', hW.ne', hD_pos.ne']
          rw [hl] at hmul; linarith
        have hZ_sq_le : Z ^ 2 ≤ Z_hi ^ 2 := by
          rw [hZhi_sq, le_div_iff₀ (by positivity)]
          linarith
        exact ⟨max_lt hZ_lo hz₀_lt, by nlinarith⟩
      · rintro ⟨hZ_gt, hZ_le⟩
        have hZ_cut_lt : (Z_cut B : ℝ) < Z := lt_of_le_of_lt (le_max_left _ _) hZ_gt
        have hz₀_lt : z₀ < Z := lt_of_le_of_lt (le_max_right _ _) hZ_gt
        have hZ_pos : 0 < Z := lt_of_le_of_lt (Nat.cast_nonneg _) hZ_cut_lt
        have hEs : E ≤ (|p.1 ^ 2 - p.2.2| / (U ^ 2 * W)) * X ^ 2 * Z := by
          have h1 : E ≤ coneAlphaS p * X ^ 2 * Z := by
            have := (div_lt_iff₀ (by positivity : 0 < coneAlphaS p * X ^ 2)).mp hz₀_lt
            linarith
          simpa [coneAlphaS] using h1
        have hht : (X ^ 2 * Y ^ 2 * Z ^ 2 / (U ^ 2 * V ^ 2 * W ^ 2)) * omegaDenom p ≤ E * H := by
          have hZ2 : Z ^ 2 ≤ Z_hi ^ 2 := pow_le_pow_left₀ hZ_pos.le hZ_le 2
          rw [hZhi_sq, le_div_iff₀ (by positivity)] at hZ2
          have hmul := mul_le_mul_of_nonneg_right hZ2
            (by positivity : 0 ≤ omegaDenom p / (U ^ 2 * V ^ 2 * W ^ 2))
          unfold coneKappa omegaIntegrand at hmul
          have hr : E * H * (U ^ 2 * V ^ 2 * W ^ 2 * (omegaDenom p)⁻¹) *
              (omegaDenom p / (U ^ 2 * V ^ 2 * W ^ 2)) = E * H := by
            field_simp [hU.ne', hV.ne', hW.ne', hD_pos.ne']
          have hl : Z ^ 2 * (X ^ 2 * Y ^ 2) * (omegaDenom p / (U ^ 2 * V ^ 2 * W ^ 2)) =
              (X ^ 2 * Y ^ 2 * Z ^ 2 / (U ^ 2 * V ^ 2 * W ^ 2)) * omegaDenom p := by ring
          linarith
        exact ⟨hX, hX_le_H, hZ_cut_lt, (hZ_le.trans hZhi_lt_H'.le),
          hE1.le, hEs, hY, by simpa [coneAlpha1] using hKwE_lt, hht⟩
    by_cases hm : Z ∈ Set.Ioc Z_lo Z_hi
    · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have hnm : (X, (Y, (E, Z))) ∉ polarConeSet B p := fun h => hm (hiff.mp h)
      rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hm]
  unfold polarZSliceENN
  rw [lintegral_congr_ae hae_eq, lintegral_indicator measurableSet_Ioc,
    lintegral_const_mul _ (by fun_prop)]
  have hZlo_nn : 0 ≤ Z_lo := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  rw [lintegral_Ioc_two_mul_eq hZlo_nn hZlo_lt_Zhi.le,
    ← ENNReal.ofReal_mul (by positivity)]

/-- Exact `(Z, E)` fiber sandwich at non-degenerate `p` (`p.1 ≠ p.2.1`, `p.2.2 ≠ p.1 ^ 2`):
`polarConeENN B p ≤ polarConeMainENN B p` and
`polarConeMainENN B p ≤ polarConeENN B p + ENNReal.ofReal (2 * B * (log B)² * omegaIntegrand p)`. -/
private lemma polarConeENN_sandwich_main {B : ℝ} (hB : Real.exp 32 ≤ B)
    {p : ℝ × ℝ × ℝ} (huv : p.1 ≠ p.2.1) (hw : p.2.2 ≠ p.1 ^ 2) :
    polarConeENN B p ≤ polarConeMainENN B p ∧
      polarConeMainENN B p ≤
        polarConeENN B p + ENNReal.ofReal (2 * B * (Real.log B) ^ 2 * omegaIntegrand p) := by
  let H := (Nat.floor B : ℝ)
  set U := max |p.1| 1; set V := max |p.2.1| 1; set W := max |p.2.2| 1
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hV : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨_, has_pos, _, hΩ_pos, hκ_pos⟩ := cone_pos_of_nondegen huv hw
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hB_gt1 : 1 < B := lt_of_lt_of_le one_lt_two
    (le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB))
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hH_le_B : H ≤ B := Nat.floor_le hB_pos.le
  have hH_ge1 : (1 : ℝ) ≤ H :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)))
  have hXc_ge1 : (1 : ℝ) ≤ (X_cut B : ℝ) := by
    have : (1 : ℝ) ≤ 32 * (Real.log B) ^ 100 := by
      have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith)
      linarith
    exact Nat.one_le_cast.mpr (Nat.floor_pos.mpr this)
  have hKd_ge1 : (1 : ℝ) ≤ (K_diag B : ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_pow₀ (by linarith)))
  have hZc_ge1 : (1 : ℝ) ≤ (Z_cut B : ℝ) := by
    have : (1 : ℝ) ≤ 32 * (Real.log B) ^ 160 := by
      have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
      linarith
    exact Nat.one_le_cast.mpr (Nat.floor_pos.mpr this)
  -- At any `(X, Y)`, relate `∫⁻ E, polarZSliceENN B p X Y E` to `polarConeMainIntegrand B p X Y`
  have hE_slice : ∀ X Y : ℝ,
      (∫⁻ E : ℝ, polarZSliceENN B p X Y E) ≤
        (Set.Ioc (X_cut B : ℝ) B).indicator
          (fun X => (Set.Ioc ((K_diag B : ℝ) * X) B).indicator
            (fun Y => ENNReal.ofReal (polarConeMainIntegrand B p X Y)) Y) X ∧
      (Set.Ioc (X_cut B : ℝ) B).indicator
          (fun X => (Set.Ioc ((K_diag B : ℝ) * X) B).indicator
            (fun Y => ENNReal.ofReal (polarConeMainIntegrand B p X Y)) Y) X ≤
        (∫⁻ E : ℝ, polarZSliceENN B p X Y E) +
          (Set.Ioc (1 : ℝ) B).indicator
            (fun X => (Set.Ioc (1 : ℝ) B).indicator
              (fun Y => ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))) Y) X := by
    intro X Y
    by_cases hXY : (X_cut B : ℝ) < X ∧ (K_diag B : ℝ) * X < Y
    · obtain ⟨hX_lo, hY_lo⟩ := hXY
      have hX_gt1 : 1 < X := lt_of_le_of_lt hXc_ge1 hX_lo
      have hY_gt1 : 1 < Y := by nlinarith
      -- `a.e. E` (`E ≠ coneELo ∧ E ≠ coneEHi`), `polarZSliceENN` vanishes outside `Ioo coneELo coneEHi`
      let Elo := coneELo B p X Y
      let Ehi := coneEHi B p X Y
      have hElo_ge1 : 1 ≤ Elo := le_max_left _ _
      have hElo_pos : 0 < Elo := lt_of_lt_of_le zero_lt_one hElo_ge1
      have hae_E : ∀ᵐ E : ℝ ∂volume, E ≠ Elo ∧ E ≠ Ehi := by
        have h1 : ∀ a : ℝ, ∀ᵐ E : ℝ ∂volume, E ≠ a := fun a => by
          rw [ae_iff]
          have : {E : ℝ | ¬ E ≠ a} = {a} := by ext E; simp
          rw [this, Real.volume_singleton]
        filter_upwards [h1 Elo, h1 Ehi] with E hlo hhi
        exact ⟨hlo, hhi⟩
      by_cases hlt : Elo < Ehi
      · obtain ⟨_, _, hX_lt_B, hY_lt_B, _⟩ :=
          cone_XY_Zhi_lt_of_ELo_lt_EHi hB huv hw hX_lo hY_lo hlt
        have hX_mem : X ∈ Set.Ioc (X_cut B : ℝ) B := ⟨hX_lo, hX_lt_B.le⟩
        have hY_mem : Y ∈ Set.Ioc ((K_diag B : ℝ) * X) B := ⟨hY_lo, hY_lt_B.le⟩
        have hX_mem1 : X ∈ Set.Ioc (1 : ℝ) B := ⟨hX_gt1, hX_lt_B.le⟩
        have hY_mem1 : Y ∈ Set.Ioc (1 : ℝ) B := ⟨hY_gt1, hY_lt_B.le⟩
        rw [Set.indicator_of_mem hX_mem, Set.indicator_of_mem hY_mem,
          Set.indicator_of_mem hX_mem1, Set.indicator_of_mem hY_mem1]
        -- Express `∫⁻ E, polarZSliceENN` as `∫⁻ E in Set.Ioo Elo Ehi, polarZSliceENN`
        have hE_eq_Ioo :
            (∫⁻ E : ℝ, polarZSliceENN B p X Y E) =
              ∫⁻ E in Set.Ioo Elo Ehi, polarZSliceENN B p X Y E := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr_ae ?_
          filter_upwards [hae_E] with E ⟨hne_lo, hne_hi⟩
          by_cases hm : E ∈ Set.Ioo Elo Ehi
          · exact (Set.indicator_of_mem hm _).symm
          · rw [Set.indicator_of_notMem hm]
            have hnot_Icc : E ∉ Set.Icc Elo Ehi := by
              intro ⟨h1, h2⟩
              exact hm ⟨lt_of_le_of_ne h1 hne_lo.symm, lt_of_le_of_ne h2 hne_hi⟩
            exact polarZSliceENN_eq_zero_outside hB huv hw X Y E (fun h => hnot_Icc h.2.2)
        rw [hE_eq_Ioo]
        -- Evaluate `polarConeMainIntegrand B p X Y` as `∫⁻ E in Ioo Elo Ehi, ENNReal.ofReal (H * Ω / (X * Y * E))`
        have hlog_pos : 0 < Real.log (Ehi / Elo) :=
          Real.log_pos ((one_lt_div hElo_pos).mpr hlt)
        have hmain_int_eq :
            ENNReal.ofReal (polarConeMainIntegrand B p X Y) =
              ∫⁻ E in Set.Ioo Elo Ehi,
                ENNReal.ofReal ((H * omegaIntegrand p / (X * Y)) * (1 / E)) := by
          have hm : Measurable fun E : ℝ => ENNReal.ofReal (1 / E) := by fun_prop
          have hpull :
              (∫⁻ E in Set.Ioo Elo Ehi,
                ENNReal.ofReal ((H * omegaIntegrand p / (X * Y)) * (1 / E))) =
              ENNReal.ofReal (H * omegaIntegrand p / (X * Y)) *
                ∫⁻ E in Set.Ioo Elo Ehi, ENNReal.ofReal (1 / E) := by
            rw [← lintegral_const_mul _ hm]
            refine setLIntegral_congr_fun measurableSet_Ioo fun E hE => ?_
            exact ENNReal.ofReal_mul (by positivity)
          rw [hpull, lintegral_Ioo_inv_eq hElo_pos hlt.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          unfold polarConeMainIntegrand
          rw [max_eq_right hlog_pos.le]
          ring
        -- Algebraic cancellation `(1 / (U^2 V^2 W^2)) * (X * Y / E^2) * Z_hi^2 = (H * Ω / (X * Y)) * (1 / E)`
        have hZhi_main : ∀ E ∈ Set.Ioo Elo Ehi,
            let Z_lo := max (Z_cut B : ℝ) (E / (coneAlphaS p * X ^ 2))
            let Z_hi := Real.sqrt (E * H * coneKappa p) / (X * Y)
            (1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (X * Y / E ^ 2) * Z_hi ^ 2 =
              (H * omegaIntegrand p / (X * Y)) * (1 / E) ∧
            (1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (X * Y / E ^ 2) * Z_lo ^ 2 ≤
              ((1 / (U ^ 2 * V ^ 2 * W ^ 2)) * X * Y * (Z_cut B : ℝ) ^ 2) * (1 / E ^ 2) +
                (1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (Y / (coneAlphaS p ^ 2 * X ^ 3)) := by
          intro E hE Z_lo Z_hi
          have hE_pos : 0 < E := lt_trans hElo_pos hE.1
          have hZhi_sq : Z_hi ^ 2 = (E * H * coneKappa p) / (X ^ 2 * Y ^ 2) := by
            dsimp [Z_hi]; rw [div_pow, Real.sq_sqrt (by positivity), mul_pow]
          refine ⟨?_, ?_⟩
          · rw [hZhi_sq]
            unfold coneKappa
            field_simp [hU.ne', hV.ne', hW.ne', hX_gt1.ne', hY_gt1.ne', hE_pos.ne']; rfl
          · have hZlo_sq : Z_lo ^ 2 ≤ (Z_cut B : ℝ) ^ 2 + (E / (coneAlphaS p * X ^ 2)) ^ 2 := by
              dsimp [Z_lo]
              rcases max_choice (Z_cut B : ℝ) (E / (coneAlphaS p * X ^ 2)) with h1 | h2
              · rw [h1]; linarith [sq_nonneg (E / (coneAlphaS p * X ^ 2))]
              · rw [h2]; linarith [sq_nonneg (Z_cut B : ℝ)]
            calc (1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (X * Y / E ^ 2) * Z_lo ^ 2
                ≤ (1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (X * Y / E ^ 2) *
                    ((Z_cut B : ℝ) ^ 2 + (E / (coneAlphaS p * X ^ 2)) ^ 2) :=
                  mul_le_mul_of_nonneg_left hZlo_sq (by positivity)
              _ = ((1 / (U ^ 2 * V ^ 2 * W ^ 2)) * X * Y * (Z_cut B : ℝ) ^ 2) * (1 / E ^ 2) +
                    (1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (Y / (coneAlphaS p ^ 2 * X ^ 3)) := by
                  field_simp [hU.ne', hV.ne', hW.ne', hE_pos.ne', has_pos.ne', hX_gt1.ne']
        refine ⟨?_, ?_⟩
        · -- Upper bound: `polarZSliceENN ≤ main`
          rw [hmain_int_eq]
          refine setLIntegral_mono' measurableSet_Ioo fun E hE => ?_
          obtain ⟨_, hZ_eq⟩ := polarZSliceENN_eq_inside hB huv hw hX_lo hY_lo hE
          rw [hZ_eq, ← (hZhi_main E hE).1]
          apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ (max (Z_cut B : ℝ) (E / (coneAlphaS p * X ^ 2))) ^ 2 := sq_nonneg _
          nlinarith [show 0 ≤ (1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (X * Y / E ^ 2) by
            have : 0 < E := lt_trans hElo_pos hE.1; positivity]
        · -- Lower bound via `lintegral_add_right`: `main ≤ polarZSliceENN + floor_err`
          let c₁ : ℝ := (1 / (U ^ 2 * V ^ 2 * W ^ 2)) * X * Y * (Z_cut B : ℝ) ^ 2
          let c₂ : ℝ := (1 / (U ^ 2 * V ^ 2 * W ^ 2)) * (Y / (coneAlphaS p ^ 2 * X ^ 3))
          have hpt_add : ∀ E ∈ Set.Ioo Elo Ehi,
              ENNReal.ofReal ((H * omegaIntegrand p / (X * Y)) * (1 / E)) ≤
                polarZSliceENN B p X Y E +
                  (ENNReal.ofReal c₁ * ENNReal.ofReal (1 / E ^ 2) + ENNReal.ofReal c₂) := by
            intro E hE
            obtain ⟨hZ_lt, hZ_eq⟩ := polarZSliceENN_eq_inside hB huv hw hX_lo hY_lo hE
            obtain ⟨hm_eq, hfl_le⟩ := hZhi_main E hE
            have hE_pos : 0 < E := lt_trans hElo_pos hE.1
            have hZlo_nn : 0 ≤ max (Z_cut B : ℝ) (E / (coneAlphaS p * X ^ 2)) :=
              le_trans (Nat.cast_nonneg _) (le_max_left _ _)
            have hdiff_nn :
                0 ≤ (Real.sqrt (E * H * coneKappa p) / (X * Y)) ^ 2 -
                  (max (Z_cut B : ℝ) (E / (coneAlphaS p * X ^ 2))) ^ 2 :=
              sub_nonneg.mpr (pow_le_pow_left₀ hZlo_nn hZ_lt.le 2)
            rw [hZ_eq, ← hm_eq, ← ENNReal.ofReal_mul (by dsimp [c₁]; positivity),
              ← ENNReal.ofReal_add (by dsimp [c₁]; positivity) (by dsimp [c₂]; positivity),
              ← ENNReal.ofReal_add (by positivity) (by dsimp [c₁, c₂]; positivity)]
            apply ENNReal.ofReal_le_ofReal
            linarith
          have herr_meas : Measurable fun E : ℝ =>
              ENNReal.ofReal c₁ * ENNReal.ofReal (1 / E ^ 2) + ENNReal.ofReal c₂ := by
            fun_prop
          have herr_int_le :
              (∫⁻ E in Set.Ioo Elo Ehi,
                (ENNReal.ofReal c₁ * ENNReal.ofReal (1 / E ^ 2) + ENNReal.ofReal c₂)) ≤
              ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y)) := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul _ (by fun_prop)]
            have hb1 : ENNReal.ofReal c₁ * (∫⁻ E in Set.Ioo Elo Ehi, ENNReal.ofReal (1 / E ^ 2)) ≤
                ENNReal.ofReal (H * omegaIntegrand p / (X * Y)) := by
              calc ENNReal.ofReal c₁ * (∫⁻ E in Set.Ioo Elo Ehi, ENNReal.ofReal (1 / E ^ 2))
                  ≤ ENNReal.ofReal c₁ * ENNReal.ofReal (1 / Elo) :=
                    by have h := lintegral_Ioo_inv_sq_le hElo_pos hlt.le; gcongr
                _ = ENNReal.ofReal (c₁ * (1 / Elo)) :=
                    (ENNReal.ofReal_mul (by dsimp [c₁]; positivity)).symm
                _ ≤ ENNReal.ofReal (H * omegaIntegrand p / (X * Y)) := by
                    apply ENNReal.ofReal_le_ofReal
                    have hElo_ge : ((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / (H * coneKappa p) ≤ Elo :=
                      le_max_right _ _
                    have hinv_le : 1 / Elo ≤
                        (H * coneKappa p) / ((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) := by
                      have hpos : 0 < ((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / (H * coneKappa p) := by
                        positivity
                      calc 1 / Elo ≤ 1 / (((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / (H * coneKappa p)) :=
                            one_div_le_one_div_of_le hpos hElo_ge
                        _ = (H * coneKappa p) / ((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) := one_div_div _ _
                    calc c₁ * (1 / Elo)
                        ≤ c₁ * ((H * coneKappa p) / ((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2)) :=
                          mul_le_mul_of_nonneg_left hinv_le (by dsimp [c₁]; positivity)
                      _ = H * omegaIntegrand p / (X * Y) := by
                          dsimp [c₁]; unfold coneKappa
                          field_simp [hU.ne', hV.ne', hW.ne',
                            (lt_of_lt_of_le zero_lt_one hZc_ge1).ne', hX_gt1.ne', hY_gt1.ne']; rfl
            have hb2 : (∫⁻ _E in Set.Ioo Elo Ehi, ENNReal.ofReal c₂) ≤
                ENNReal.ofReal (H * omegaIntegrand p / (X * Y)) := by
              calc (∫⁻ _E in Set.Ioo Elo Ehi, ENNReal.ofReal c₂)
                  ≤ ENNReal.ofReal (c₂ * Ehi) :=
                    lintegral_Ioo_const_le (by dsimp [c₂]; positivity) hElo_pos
                _ ≤ ENNReal.ofReal (H * omegaIntegrand p / (X * Y)) := by
                    apply ENNReal.ofReal_le_ofReal
                    have hEhi_le : Ehi ≤ (coneAlphaS p ^ 2 * H * coneKappa p * X ^ 2) / Y ^ 2 :=
                      min_le_right _ _
                    calc c₂ * Ehi
                        ≤ c₂ * ((coneAlphaS p ^ 2 * H * coneKappa p * X ^ 2) / Y ^ 2) :=
                          mul_le_mul_of_nonneg_left hEhi_le (by dsimp [c₂]; positivity)
                      _ = H * omegaIntegrand p / (X * Y) := by
                          dsimp [c₂]; unfold coneKappa
                          field_simp [hU.ne', hV.ne', hW.ne', has_pos.ne', hX_gt1.ne', hY_gt1.ne']; rfl
            calc ENNReal.ofReal c₁ * (∫⁻ E in Set.Ioo Elo Ehi, ENNReal.ofReal (1 / E ^ 2)) +
                    (∫⁻ _E in Set.Ioo Elo Ehi, ENNReal.ofReal c₂)
                ≤ ENNReal.ofReal (H * omegaIntegrand p / (X * Y)) +
                    ENNReal.ofReal (H * omegaIntegrand p / (X * Y)) := add_le_add hb1 hb2
              _ = ENNReal.ofReal ((2 * H * omegaIntegrand p) * (1 / X) * (1 / Y)) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                  congr 1; ring
              _ ≤ ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y)) := by
                  apply ENNReal.ofReal_le_ofReal
                  have : 2 * H ≤ 2 * B := by linarith
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right this hΩ_pos.le) (by positivity))
                    (by positivity)
          rw [hmain_int_eq]
          calc (∫⁻ E in Set.Ioo Elo Ehi,
                  ENNReal.ofReal ((H * omegaIntegrand p / (X * Y)) * (1 / E)))
              ≤ ∫⁻ E in Set.Ioo Elo Ehi,
                  (polarZSliceENN B p X Y E +
                    (ENNReal.ofReal c₁ * ENNReal.ofReal (1 / E ^ 2) + ENNReal.ofReal c₂)) :=
                setLIntegral_mono' measurableSet_Ioo hpt_add
            _ = (∫⁻ E in Set.Ioo Elo Ehi, polarZSliceENN B p X Y E) +
                  ∫⁻ E in Set.Ioo Elo Ehi,
                    (ENNReal.ofReal c₁ * ENNReal.ofReal (1 / E ^ 2) + ENNReal.ofReal c₂) :=
                lintegral_add_right _ herr_meas
            _ ≤ (∫⁻ E in Set.Ioo Elo Ehi, polarZSliceENN B p X Y E) +
                  ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y)) :=
                add_le_add le_rfl herr_int_le
      · -- `Ehi ≤ Elo`: `∫⁻ E, polarZSliceENN = 0` and `polarConeMainIntegrand ≤ 0`
        have hle : Ehi ≤ Elo := not_lt.mp hlt
        have hE0 : (∫⁻ E : ℝ, polarZSliceENN B p X Y E) = 0 := by
          refine (lintegral_congr_ae ?_).trans lintegral_zero
          filter_upwards [hae_E] with E ⟨hne_lo, hne_hi⟩
          have hnot : E ∉ Set.Icc Elo Ehi := by
            intro ⟨h1, h2⟩
            have : Elo < Ehi := lt_of_lt_of_le (lt_of_le_of_ne h1 hne_lo.symm) h2
            exact hlt this
          exact polarZSliceENN_eq_zero_outside hB huv hw X Y E (fun h => hnot h.2.2)
        have hmain0 : ENNReal.ofReal (polarConeMainIntegrand B p X Y) = 0 := by
          have hlog_np : Real.log (Ehi / Elo) ≤ 0 := by
            obtain ⟨ha1_p, _, _, _, _⟩ := cone_pos_of_nondegen huv hw
            have hKw_p : (0 : ℝ) < (K_w B : ℝ) := lt_of_lt_of_le zero_lt_one hKd_ge1
            have hEhi_pos : 0 < Ehi := by dsimp [Ehi]; unfold coneEHi; positivity
            exact Real.log_nonpos (div_pos hEhi_pos hElo_pos).le ((div_le_one hElo_pos).mpr hle)
          unfold polarConeMainIntegrand
          change ENNReal.ofReal ((H * omegaIntegrand p) * max 0 (Real.log (Ehi / Elo)) / (X * Y)) = 0
          rw [max_eq_left hlog_np, mul_zero, zero_div, ENNReal.ofReal_zero]
        have hind0 :
            (Set.Ioc (X_cut B : ℝ) B).indicator
              (fun X => (Set.Ioc ((K_diag B : ℝ) * X) B).indicator
                (fun Y => ENNReal.ofReal (polarConeMainIntegrand B p X Y)) Y) X = 0 := by
          by_cases hXm : X ∈ Set.Ioc (X_cut B : ℝ) B
          · rw [Set.indicator_of_mem hXm]
            by_cases hYm : Y ∈ Set.Ioc ((K_diag B : ℝ) * X) B
            · rw [Set.indicator_of_mem hYm, hmain0]
            · exact Set.indicator_of_notMem hYm _
          · exact Set.indicator_of_notMem hXm _
        rw [hE0, hind0, zero_add]
        exact ⟨le_rfl, bot_le⟩
    · -- Outside `(X_cut B < X ∧ K_diag B * X < Y)`: both `∫⁻ E, polarZSliceENN` and `main` indicator vanish
      have hE0 : (∫⁻ E : ℝ, polarZSliceENN B p X Y E) = 0 := by
        have hz : (fun E : ℝ => polarZSliceENN B p X Y E) = fun _ => 0 := by
          ext E
          exact polarZSliceENN_eq_zero_outside hB huv hw X Y E (fun h => hXY ⟨h.1, h.2.1⟩)
        rw [hz, lintegral_zero]
      have hind0 :
          (Set.Ioc (X_cut B : ℝ) B).indicator
            (fun X => (Set.Ioc ((K_diag B : ℝ) * X) B).indicator
              (fun Y => ENNReal.ofReal (polarConeMainIntegrand B p X Y)) Y) X = 0 := by
        by_cases hXm : X ∈ Set.Ioc (X_cut B : ℝ) B
        · rw [Set.indicator_of_mem hXm]
          have hYn : Y ∉ Set.Ioc ((K_diag B : ℝ) * X) B := fun hYm => hXY ⟨hXm.1, hYm.1⟩
          exact Set.indicator_of_notMem hYn _
        · exact Set.indicator_of_notMem hXm _
      rw [hE0, hind0, zero_add]
      exact ⟨le_rfl, bot_le⟩
  -- Integrate `hE_slice` over `Y` and `X`
  have hmain_eq_ind :
      polarConeMainENN B p =
        ∫⁻ X : ℝ, ∫⁻ Y : ℝ,
          (Set.Ioc (X_cut B : ℝ) B).indicator
            (fun X => (Set.Ioc ((K_diag B : ℝ) * X) B).indicator
              (fun Y => ENNReal.ofReal (polarConeMainIntegrand B p X Y)) Y) X := by
    unfold polarConeMainENN
    rw [← lintegral_indicator measurableSet_Ioc]
    congr 1; ext X
    by_cases hXm : X ∈ Set.Ioc (X_cut B : ℝ) B
    · rw [Set.indicator_of_mem hXm, ← lintegral_indicator measurableSet_Ioc]
      congr 1; ext Y
      rw [Set.indicator_of_mem hXm]
    · rw [Set.indicator_of_notMem hXm]
      have hz : (fun Y : ℝ => (Set.Ioc (X_cut B : ℝ) B).indicator
          (fun X => (Set.Ioc ((K_diag B : ℝ) * X) B).indicator
            (fun Y => ENNReal.ofReal (polarConeMainIntegrand B p X Y)) Y) X) = fun _ => 0 := by
        ext Y; exact Set.indicator_of_notMem hXm _
      rw [hz, lintegral_zero]
  have hcone_eq : polarConeENN B p = ∫⁻ X : ℝ, ∫⁻ Y : ℝ, ∫⁻ E : ℝ, polarZSliceENN B p X Y E := rfl
  refine ⟨?_, ?_⟩
  · rw [hcone_eq, hmain_eq_ind]
    exact lintegral_mono fun X => lintegral_mono fun Y => (hE_slice X Y).1
  · -- Floor bound integral over `(1, B] × (1, B]`
    have hfl_Y : ∀ X : ℝ,
        (∫⁻ Y : ℝ,
          (Set.Ioc (1 : ℝ) B).indicator
            (fun X => (Set.Ioc (1 : ℝ) B).indicator
              (fun Y => ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))) Y) X) =
        (Set.Ioc (1 : ℝ) B).indicator
          (fun X => ENNReal.ofReal ((2 * B * Real.log B * omegaIntegrand p) * (1 / X))) X := by
      intro X
      by_cases hXm : X ∈ Set.Ioc (1 : ℝ) B
      · have hX_pos : 0 < X := lt_trans zero_lt_one hXm.1
        have heq_Y : (fun Y : ℝ => (Set.Ioc (1 : ℝ) B).indicator
            (fun X => (Set.Ioc (1 : ℝ) B).indicator
              (fun Y => ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))) Y) X) =
            (Set.Ioc (1 : ℝ) B).indicator
              (fun Y => ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X)) *
                ENNReal.ofReal (1 / Y)) := by
          ext Y
          rw [Set.indicator_of_mem hXm]
          by_cases hYm : Y ∈ Set.Ioc (1 : ℝ) B
          · rw [Set.indicator_of_mem hYm, Set.indicator_of_mem hYm,
              ENNReal.ofReal_mul (by positivity)]
          · rw [Set.indicator_of_notMem hYm, Set.indicator_of_notMem hYm]
        rw [heq_Y, Set.indicator_of_mem hXm, lintegral_indicator measurableSet_Ioc,
          lintegral_const_mul _ (by fun_prop), lintegral_Ioc_inv_eq zero_lt_one hB_gt1.le,
          div_one, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · rw [Set.indicator_of_notMem hXm]
        have hz : (fun Y : ℝ => (Set.Ioc (1 : ℝ) B).indicator
            (fun X => (Set.Ioc (1 : ℝ) B).indicator
              (fun Y => ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))) Y) X) =
            fun _ => 0 := by
          ext Y; exact Set.indicator_of_notMem hXm _
        rw [hz, lintegral_zero]
    have hfl_X :
        (∫⁻ X : ℝ,
          (Set.Ioc (1 : ℝ) B).indicator
            (fun X => ENNReal.ofReal ((2 * B * Real.log B * omegaIntegrand p) * (1 / X))) X) =
        ENNReal.ofReal (2 * B * (Real.log B) ^ 2 * omegaIntegrand p) := by
      have heq_X :
          (Set.Ioc (1 : ℝ) B).indicator
            (fun X => ENNReal.ofReal ((2 * B * Real.log B * omegaIntegrand p) * (1 / X))) =
          (Set.Ioc (1 : ℝ) B).indicator
            (fun X => ENNReal.ofReal (2 * B * Real.log B * omegaIntegrand p) *
              ENNReal.ofReal (1 / X)) := by
        ext X
        by_cases hXm : X ∈ Set.Ioc (1 : ℝ) B
        · rw [Set.indicator_of_mem hXm, Set.indicator_of_mem hXm,
            ENNReal.ofReal_mul (by positivity)]
        · rw [Set.indicator_of_notMem hXm, Set.indicator_of_notMem hXm]
      rw [heq_X, lintegral_indicator measurableSet_Ioc,
        lintegral_const_mul _ (by fun_prop), lintegral_Ioc_inv_eq zero_lt_one hB_gt1.le,
        div_one, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hm_fl_Y : ∀ X : ℝ, Measurable fun Y : ℝ =>
        (Set.Ioc (1 : ℝ) B).indicator
          (fun X => (Set.Ioc (1 : ℝ) B).indicator
            (fun Y => ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))) Y) X := by
      intro X
      by_cases hXm : X ∈ Set.Ioc (1 : ℝ) B
      · have heq : (fun Y : ℝ => (Set.Ioc (1 : ℝ) B).indicator
            (fun X => (Set.Ioc (1 : ℝ) B).indicator
              (fun Y => ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))) Y) X) =
            (Set.Ioc (1 : ℝ) B).indicator
              (fun Y => ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))) := by
          ext Y; exact Set.indicator_of_mem hXm _
        rw [heq]
        exact (by fun_prop : Measurable fun Y : ℝ =>
          ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))).indicator measurableSet_Ioc
      · have heq : (fun Y : ℝ => (Set.Ioc (1 : ℝ) B).indicator
            (fun X => (Set.Ioc (1 : ℝ) B).indicator
              (fun Y => ENNReal.ofReal ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))) Y) X) =
            fun _ => 0 := by
          ext Y; exact Set.indicator_of_notMem hXm _
        rw [heq]; exact measurable_const
    have hm_fl_X : Measurable fun X : ℝ =>
        (Set.Ioc (1 : ℝ) B).indicator
          (fun X => ENNReal.ofReal ((2 * B * Real.log B * omegaIntegrand p) * (1 / X))) X :=
      (by fun_prop : Measurable fun X : ℝ =>
        ENNReal.ofReal ((2 * B * Real.log B * omegaIntegrand p) * (1 / X))).indicator measurableSet_Ioc
    rw [hmain_eq_ind, hcone_eq]
    calc (∫⁻ X : ℝ, ∫⁻ Y : ℝ,
            (Set.Ioc (X_cut B : ℝ) B).indicator
              (fun X => (Set.Ioc ((K_diag B : ℝ) * X) B).indicator
                (fun Y => ENNReal.ofReal (polarConeMainIntegrand B p X Y)) Y) X)
        ≤ ∫⁻ X : ℝ,
            ((∫⁻ Y : ℝ, ∫⁻ E : ℝ, polarZSliceENN B p X Y E) +
              (Set.Ioc (1 : ℝ) B).indicator
                (fun X => ENNReal.ofReal ((2 * B * Real.log B * omegaIntegrand p) * (1 / X))) X) := by
          refine lintegral_mono fun X => ?_
          calc (∫⁻ Y : ℝ, _)
              ≤ ∫⁻ Y : ℝ,
                  ((∫⁻ E : ℝ, polarZSliceENN B p X Y E) +
                    (Set.Ioc (1 : ℝ) B).indicator
                      (fun X => (Set.Ioc (1 : ℝ) B).indicator
                        (fun Y => ENNReal.ofReal
                          ((2 * B * omegaIntegrand p) * (1 / X) * (1 / Y))) Y) X) :=
                lintegral_mono fun Y => (hE_slice X Y).2
            _ = (∫⁻ Y : ℝ, ∫⁻ E : ℝ, polarZSliceENN B p X Y E) +
                  (Set.Ioc (1 : ℝ) B).indicator
                    (fun X => ENNReal.ofReal
                      ((2 * B * Real.log B * omegaIntegrand p) * (1 / X))) X := by
                rw [lintegral_add_right _ (hm_fl_Y X), hfl_Y X]
      _ = (∫⁻ X : ℝ, ∫⁻ Y : ℝ, ∫⁻ E : ℝ, polarZSliceENN B p X Y E) +
            ENNReal.ofReal (2 * B * (Real.log B) ^ 2 * omegaIntegrand p) := by
          rw [lintegral_add_right _ hm_fl_X, hfl_X]

/-- Universal `ENNReal` and `ℝ` majorant on `polarConeENN B p` and `polarConeReal B p` for ALL `p ∈ ℝ³`. -/
private lemma polarConeReal_bounds {B : ℝ} (hB : Real.exp 32 ≤ B) (p : ℝ × ℝ × ℝ) :
    polarConeENN B p ≤ ENNReal.ofReal (2 * B * (Real.log B) ^ 3 * omegaIntegrand p) ∧
    0 ≤ polarConeReal B p ∧
    polarConeReal B p ≤ 2 * B * (Real.log B) ^ 3 * omegaIntegrand p := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hΩ_nn : 0 ≤ omegaIntegrand p := omegaIntegrand_nonneg p
  have hrhs_nn : 0 ≤ 2 * B * (Real.log B) ^ 3 * omegaIntegrand p := by positivity
  have henn : polarConeENN B p ≤ ENNReal.ofReal (2 * B * (Real.log B) ^ 3 * omegaIntegrand p) := by
    by_cases huv : p.1 = p.2.1
    · rw [polarConeENN_eq_zero_of_degen hB (Or.inl huv)]; exact bot_le
    · by_cases hw : p.2.2 = p.1 ^ 2
      · rw [polarConeENN_eq_zero_of_degen hB (Or.inr hw)]; exact bot_le
      · exact (polarConeENN_sandwich_main hB huv hw).1.trans
          (polarConeMainENN_le_univ hB huv hw)
  refine ⟨henn, ENNReal.toReal_nonneg, ?_⟩
  unfold polarConeReal
  exact ENNReal.toReal_le_of_le_ofReal hrhs_nn henn

private lemma integrable_polarConeReal {B : ℝ} (hB : Real.exp 32 ≤ B) :
    Integrable (polarConeReal B) volume := by
  refine Integrable.mono'
    (integrable_omegaIntegrand.const_mul (2 * B * (Real.log B) ^ 3))
    (measurable_polarConeReal B).aestronglyMeasurable ?_
  filter_upwards with p
  obtain ⟨_, hnn, hle⟩ := polarConeReal_bounds hB p
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith

/-- **Bochner Integral Polar Cone Representation**:
For `B ≥ exp 32`, `shavedConeIntegral B = ∫ p : ℝ × ℝ × ℝ, polarConeReal B p`. -/
private lemma shavedConeIntegral_eq_integral_polarConeReal {B : ℝ} (hB : Real.exp 32 ≤ B) :
    shavedConeIntegral B = ∫ p : ℝ × ℝ × ℝ, polarConeReal B p := by
  obtain ⟨_, hcone_nn, _⟩ := integrableOn_shavedXZDomain_yScaleIntegral_and_le hB
  have hint := integrable_polarConeReal hB
  have hofReal_eq :
      ENNReal.ofReal (shavedConeIntegral B) =
        ENNReal.ofReal (∫ p : ℝ × ℝ × ℝ, polarConeReal B p) := by
    rw [ofReal_shavedConeIntegral_eq_lintegral_polarConeENN hB,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun p => (polarConeReal_bounds hB p).2.1)]
    congr 1; ext p
    unfold polarConeReal
    have hfin : polarConeENN B p ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (polarConeReal_bounds hB p).1
    exact (ENNReal.ofReal_toReal hfin).symm
  have hrhs_nn : 0 ≤ ∫ p : ℝ × ℝ × ℝ, polarConeReal B p :=
    integral_nonneg fun p => (polarConeReal_bounds hB p).2.1
  calc shavedConeIntegral B
      = (ENNReal.ofReal (shavedConeIntegral B)).toReal := (ENNReal.toReal_ofReal hcone_nn).symm
    _ = (ENNReal.ofReal (∫ p : ℝ × ℝ × ℝ, polarConeReal B p)).toReal := by rw [hofReal_eq]
    _ = ∫ p : ℝ × ℝ × ℝ, polarConeReal B p := ENNReal.toReal_ofReal hrhs_nn

/-- Pointwise real sandwich at non-degenerate `p` (`p.1 ≠ p.2.1`, `p.2.2 ≠ p.1 ^ 2`):
`|polarConeReal B p - polarConeMainReal B p| ≤ 2 * B * (log B)² * omegaIntegrand p`. -/
private lemma abs_polarConeReal_sub_main_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {p : ℝ × ℝ × ℝ} (huv : p.1 ≠ p.2.1) (hw : p.2.2 ≠ p.1 ^ 2) :
    |polarConeReal B p - polarConeMainReal B p| ≤
      2 * B * (Real.log B) ^ 2 * omegaIntegrand p := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hΩ_nn : 0 ≤ omegaIntegrand p := omegaIntegrand_nonneg p
  have herr_nn : 0 ≤ 2 * B * (Real.log B) ^ 2 * omegaIntegrand p := by positivity
  obtain ⟨hle1, hle2⟩ := polarConeENN_sandwich_main hB huv hw
  have hm_fin : polarConeMainENN B p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (polarConeMainENN_le_univ hB huv hw)
  have hc_fin : polarConeENN B p ≠ ⊤ := ne_top_of_le_ne_top hm_fin hle1
  have h1_r : polarConeReal B p ≤ polarConeMainReal B p :=
    ENNReal.toReal_mono hm_fin hle1
  have h2_r : polarConeMainReal B p ≤
      polarConeReal B p + 2 * B * (Real.log B) ^ 2 * omegaIntegrand p := by
    have ht := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hc_fin, ENNReal.ofReal_ne_top⟩) hle2
    rw [ENNReal.toReal_add hc_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal herr_nn] at ht
    exact ht
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Section 3: Truncated Good Parameter Domain and `5`-Piece `O(1 / L)` Tail Bound -/

/-- Truncated parameter box away from infinity, the diagonal `u = v`, and the parabola `w = u²`. -/
private def goodParamSet (L : ℝ) : Set (ℝ × ℝ × ℝ) :=
  { p : ℝ × ℝ × ℝ |
    |p.1| ≤ L ^ 8 ∧
    |p.2.1| ≤ L ^ 8 ∧
    |p.2.2| ≤ L ^ 36 ∧
    (L ^ 40)⁻¹ ≤ |p.1 - p.2.1| ∧
    (L ^ 60)⁻¹ ≤ |p.2.2 - p.1 ^ 2| }

private lemma measurableSet_goodParamSet (L : ℝ) : MeasurableSet (goodParamSet L) := by
  unfold goodParamSet
  have m1 : MeasurableSet { p : ℝ × ℝ × ℝ | |p.1| ≤ L ^ 8 } :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have m2 : MeasurableSet { p : ℝ × ℝ × ℝ | |p.2.1| ≤ L ^ 8 } :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have m3 : MeasurableSet { p : ℝ × ℝ × ℝ | |p.2.2| ≤ L ^ 36 } :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have m4 : MeasurableSet { p : ℝ × ℝ × ℝ | (L ^ 40)⁻¹ ≤ |p.1 - p.2.1| } :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have m5 : MeasurableSet { p : ℝ × ℝ × ℝ | (L ^ 60)⁻¹ ≤ |p.2.2 - p.1 ^ 2| } :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  exact m1.inter (m2.inter (m3.inter (m4.inter m5)))

private lemma lintegral_rpow_neg_ball_le_tail {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫⁻ x : ℝ, (Set.Icc (a - R) (a + R)).indicator
        (fun x => ENNReal.ofReal (|x - a| ^ (-θ))) x) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (1 + θ) / (1 - (2 : ℝ) ^ (θ - 1))) * R ^ (1 - θ)) := by
  let B_n (n : ℕ) : Set ℝ := Set.Icc (a - R * (1 / 2 : ℝ) ^ n) (a + R * (1 / 2 : ℝ) ^ n)
  let c_n (n : ℕ) : ℝ := R ^ (-θ) * (2 : ℝ) ^ (θ * ((n : ℝ) + 1))
  have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ a := by
    rw [ae_iff]
    have : {x : ℝ | ¬ x ≠ a} = {a} := by ext x; simp
    rw [this, Real.volume_singleton]
  have hpt : ∀ᵐ x : ℝ ∂volume,
      (Set.Icc (a - R) (a + R)).indicator (fun x => ENNReal.ofReal (|x - a| ^ (-θ))) x ≤
        ∑' n : ℕ, ENNReal.ofReal (c_n n) * (B_n n).indicator (fun _ => (1 : ENNReal)) x := by
    filter_upwards [hae_ne] with x hxa
    by_cases hx_mem : x ∈ Set.Icc (a - R) (a + R)
    · rw [Set.indicator_of_mem hx_mem]
      have habs_pos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hxa)
      have habs_le : |x - a| ≤ R := abs_le.mpr ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
      have hrat_pos : 0 < |x - a| / R := div_pos habs_pos hR
      have hrat_le1 : |x - a| / R ≤ 1 := (div_le_one hR).mpr habs_le
      have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < |x - a| / R := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hrat_pos (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn⟩
      let n₀ : ℕ := Nat.find hex
      have hn₀_gt : (1 / 2 : ℝ) ^ (n₀ + 1) < |x - a| / R := Nat.find_spec hex
      have hn₀_le : |x - a| / R ≤ (1 / 2 : ℝ) ^ n₀ := by
        rcases eq_zero_or_pos n₀ with hn0 | hn0_pos
        · rw [hn0]; simpa using hrat_le1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0_pos.ne'
          have hk_lt : k < Nat.find hex := by change k < n₀; omega
          have hnot := not_lt.mp (Nat.find_min hex hk_lt)
          rwa [hk]
      have hx_Bn : x ∈ B_n n₀ := by
        have h1 : |x - a| ≤ R * (1 / 2 : ℝ) ^ n₀ := by
          have := (div_le_iff₀ hR).mp hn₀_le; linarith
        obtain ⟨hl, hr⟩ := abs_le.mp h1
        exact ⟨by linarith, by linarith⟩
      have hval_le : |x - a| ^ (-θ) ≤ c_n n₀ := by
        have hlo : R * (1 / 2 : ℝ) ^ (n₀ + 1) < |x - a| := by
          have := (lt_div_iff₀ hR).mp hn₀_gt; linarith
        have hlo_pos : 0 < R * (1 / 2 : ℝ) ^ (n₀ + 1) := by positivity
        have hr1 : |x - a| ^ (-θ) ≤ (R * (1 / 2 : ℝ) ^ (n₀ + 1)) ^ (-θ) := by
          rw [Real.rpow_neg habs_pos.le, Real.rpow_neg hlo_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hlo_pos θ)
            (Real.rpow_le_rpow hlo_pos.le hlo.le hθ0.le)
        have hr2 : (R * (1 / 2 : ℝ) ^ (n₀ + 1)) ^ (-θ) = c_n n₀ := by
          rw [Real.mul_rpow hR.le (by positivity)]
          dsimp [c_n]; congr 1
          have hhalf : (1 / 2 : ℝ) ^ (n₀ + 1) = (2 : ℝ) ^ (-((n₀ : ℝ) + 1)) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
            push_cast; rfl
          rw [hhalf, ← Real.rpow_mul zero_le_two]; congr 1; ring
        exact hr1.trans_eq hr2
      calc ENNReal.ofReal (|x - a| ^ (-θ))
          ≤ ENNReal.ofReal (c_n n₀) := ENNReal.ofReal_le_ofReal hval_le
        _ = ENNReal.ofReal (c_n n₀) * (B_n n₀).indicator (fun _ => (1 : ENNReal)) x := by
            rw [Set.indicator_of_mem hx_Bn, mul_one]
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (c_n n) * (B_n n).indicator (fun _ => (1 : ENNReal)) x :=
            ENNReal.le_tsum (f := fun n =>
              ENNReal.ofReal (c_n n) * (B_n n).indicator (fun _ => (1 : ENNReal)) x) n₀
    · rw [Set.indicator_of_notMem hx_mem]; exact bot_le
  have hmeas_term : ∀ n : ℕ,
      AEMeasurable (fun x : ℝ => ENNReal.ofReal (c_n n) *
        (B_n n).indicator (fun _ => (1 : ENNReal)) x) volume := fun _ =>
    (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).aemeasurable
  set r : ℝ := (2 : ℝ) ^ (θ - 1)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  calc (∫⁻ x : ℝ, (Set.Icc (a - R) (a + R)).indicator
          (fun x => ENNReal.ofReal (|x - a| ^ (-θ))) x)
      ≤ ∫⁻ x : ℝ, ∑' n : ℕ, ENNReal.ofReal (c_n n) *
          (B_n n).indicator (fun _ => (1 : ENNReal)) x := lintegral_mono_ae hpt
    _ = ∑' n : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (c_n n) *
          (B_n n).indicator (fun _ => (1 : ENNReal)) x := lintegral_tsum hmeas_term
    _ = ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * r ^ n) := by
        congr 1; ext n
        rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc),
          lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
        have hlen : (a + R * (1 / 2 : ℝ) ^ n) - (a - R * (1 / 2 : ℝ) ^ n) =
            2 * R * (1 / 2 : ℝ) ^ n := by ring
        rw [hlen, ← ENNReal.ofReal_mul (by dsimp [c_n]; positivity)]
        congr 1; dsimp [c_n, r]
        have hR_pow : R ^ (-θ) * (2 * R * (1 / 2 : ℝ) ^ n) =
            2 * R ^ (1 - θ) * ((2 : ℝ) ^ (-(n : ℝ))) := by
          have h1 : R ^ (-θ) * R = R ^ (1 - θ) := by
            rw [← Real.rpow_add_one hR.ne']; congr 1; ring
          have h2 : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
          rw [h2]
          calc R ^ (-θ) * (2 * R * (2 : ℝ) ^ (-(n : ℝ)))
              = 2 * (R ^ (-θ) * R) * (2 : ℝ) ^ (-(n : ℝ)) := by ring
            _ = 2 * R ^ (1 - θ) * (2 : ℝ) ^ (-(n : ℝ)) := by rw [h1]
        have h2_pow : (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (2 * R ^ (1 - θ) * (2 : ℝ) ^ (-(n : ℝ))) =
            (2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * ((2 : ℝ) ^ (θ - 1)) ^ n := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (θ - 1)) n, ← Real.rpow_mul zero_le_two]
          calc (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (2 * R ^ (1 - θ) * (2 : ℝ) ^ (-(n : ℝ)))
              = R ^ (1 - θ) * ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) *
                  (2 : ℝ) ^ (-(n : ℝ))) := by rw [Real.rpow_one]; ring
            _ = R ^ (1 - θ) * (2 : ℝ) ^ (1 + θ + (θ - 1) * (n : ℝ)) := by
                rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]; congr 2; ring
            _ = (2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * (2 : ℝ) ^ ((θ - 1) * (n : ℝ)) := by
                rw [Real.rpow_add zero_lt_two]; ring
        calc R ^ (-θ) * (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (2 * R * (1 / 2 : ℝ) ^ n)
            = (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (R ^ (-θ) * (2 * R * (1 / 2 : ℝ) ^ n)) := by ring
          _ = (2 : ℝ) ^ (θ * ((n : ℝ) + 1)) * (2 * R ^ (1 - θ) * (2 : ℝ) ^ (-(n : ℝ))) := by
              rw [hR_pow]
          _ = (2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * ((2 : ℝ) ^ (θ - 1)) ^ n := h2_pow
    _ = ENNReal.ofReal (((2 : ℝ) ^ (1 + θ) / (1 - r)) * R ^ (1 - θ)) := by
        have hgeom : Summable fun n : ℕ => (2 : ℝ) ^ (1 + θ) * R ^ (1 - θ) * r ^ n :=
          (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
        congr 1; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]; ring

private lemma lintegral_max_abs_one_rpow_neg_le_tail {s : ℝ} (hs : 1 < s) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((max |x| 1) ^ (-s))) ≤
      ENNReal.ofReal (2 + 4 / (1 - (2 : ℝ) ^ (1 - s))) := by
  let A₀ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let A_n (n : ℕ) : Set ℝ := Set.Icc (-(2 : ℝ) ^ (n + 1)) ((2 : ℝ) ^ (n + 1))
  let d_n (n : ℕ) : ℝ := ((2 : ℝ) ^ (-s)) ^ n
  have hpt : ∀ x : ℝ,
      ENNReal.ofReal ((max |x| 1) ^ (-s)) ≤
        A₀.indicator (fun _ => (1 : ENNReal)) x +
          ∑' n : ℕ, ENNReal.ofReal (d_n n) * (A_n n).indicator (fun _ => (1 : ENNReal)) x := by
    intro x
    by_cases hx1 : |x| ≤ 1
    · have hmem : x ∈ A₀ := abs_le.mp hx1
      rw [max_eq_right hx1, Real.one_rpow, ENNReal.ofReal_one, Set.indicator_of_mem hmem]
      exact le_self_add
    · push Not at hx1
      have hex : ∃ n : ℕ, |x| ≤ (2 : ℝ) ^ (n + 1) := by
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| one_lt_two
        exact ⟨n, hn.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ n))⟩
      let n₀ : ℕ := Nat.find hex
      have hn₀_le : |x| ≤ (2 : ℝ) ^ (n₀ + 1) := Nat.find_spec hex
      have hn₀_gt : (2 : ℝ) ^ n₀ < |x| := by
        rcases eq_zero_or_pos n₀ with hn0 | hn0_pos
        · rw [hn0, pow_zero]; exact hx1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0_pos.ne'
          have hk_lt : k < Nat.find hex := by change k < n₀; omega
          have hnot := not_le.mp (Nat.find_min hex hk_lt)
          rwa [hk]
      have hx_An : x ∈ A_n n₀ := abs_le.mp hn₀_le
      have hval_le : (max |x| 1) ^ (-s) ≤ d_n n₀ := by
        rw [max_eq_left hx1.le]
        have hpos_x : 0 < |x| := lt_trans zero_lt_one hx1
        have hpos_2 : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
        have hr1 : |x| ^ (-s) ≤ ((2 : ℝ) ^ n₀) ^ (-s) := by
          rw [Real.rpow_neg hpos_x.le, Real.rpow_neg hpos_2.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos_2 s)
            (Real.rpow_le_rpow hpos_2.le hn₀_gt.le (by linarith))
        have hr2 : ((2 : ℝ) ^ n₀) ^ (-s) = d_n n₀ := by
          dsimp [d_n]
          rw [← Real.rpow_natCast (2 : ℝ) n₀, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) n₀, ← Real.rpow_mul zero_le_two, mul_comm]
        exact hr1.trans_eq hr2
      calc ENNReal.ofReal ((max |x| 1) ^ (-s))
          ≤ ENNReal.ofReal (d_n n₀) := ENNReal.ofReal_le_ofReal hval_le
        _ = ENNReal.ofReal (d_n n₀) * (A_n n₀).indicator (fun _ => (1 : ENNReal)) x := by
            rw [Set.indicator_of_mem hx_An, mul_one]
        _ ≤ ∑' n : ℕ, ENNReal.ofReal (d_n n) * (A_n n).indicator (fun _ => (1 : ENNReal)) x :=
            ENNReal.le_tsum (f := fun n =>
              ENNReal.ofReal (d_n n) * (A_n n).indicator (fun _ => (1 : ENNReal)) x) n₀
        _ ≤ A₀.indicator (fun _ => (1 : ENNReal)) x + _ := le_add_self
  have hmeas0 : Measurable (A₀.indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator measurableSet_Icc
  have hmeas_n : ∀ n : ℕ,
      AEMeasurable (fun x : ℝ => ENNReal.ofReal (d_n n) *
        (A_n n).indicator (fun _ => (1 : ENNReal)) x) volume := fun _ =>
    (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).aemeasurable
  set r : ℝ := (2 : ℝ) ^ (1 - s)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  calc (∫⁻ x : ℝ, ENNReal.ofReal ((max |x| 1) ^ (-s)))
      ≤ ∫⁻ x : ℝ, (A₀.indicator (fun _ => (1 : ENNReal)) x +
          ∑' n : ℕ, ENNReal.ofReal (d_n n) *
            (A_n n).indicator (fun _ => (1 : ENNReal)) x) := lintegral_mono hpt
    _ = (∫⁻ x : ℝ, A₀.indicator (fun _ => (1 : ENNReal)) x) +
          ∑' n : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal (d_n n) *
            (A_n n).indicator (fun _ => (1 : ENNReal)) x := by
        rw [lintegral_add_left hmeas0, lintegral_tsum hmeas_n]
    _ = ENNReal.ofReal 2 + ∑' n : ℕ, ENNReal.ofReal (4 * r ^ n) := by
        congr 1
        · rw [lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]; norm_num
        · congr 1; ext n
          rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Icc),
            lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
          have hlen : (2 : ℝ) ^ (n + 1) - -(2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ n := by ring
          rw [hlen, ← ENNReal.ofReal_mul (by dsimp [d_n]; positivity)]
          congr 1; dsimp [d_n, r]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) n, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) n,
            ← Real.rpow_mul zero_le_two]
          calc (2 : ℝ) ^ (-s * (n : ℝ)) * (4 * (2 : ℝ) ^ (n : ℝ))
              = 4 * ((2 : ℝ) ^ (-s * (n : ℝ)) * (2 : ℝ) ^ (n : ℝ)) := by ring
            _ = 4 * (2 : ℝ) ^ (-s * (n : ℝ) + (n : ℝ)) := by rw [← Real.rpow_add zero_lt_two]
            _ = 4 * (2 : ℝ) ^ ((1 - s) * (n : ℝ)) := by congr 2; ring
    _ = ENNReal.ofReal (2 + 4 / (1 - r)) := by
        have hgeom : Summable fun n : ℕ => 4 * r ^ n :=
          (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left 4
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom,
          ← ENNReal.ofReal_add (by norm_num) (tsum_nonneg fun _ => by positivity)]
        congr 1; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]; ring

private lemma max_ge_rpow_geom_tail {A B θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    A ^ θ * B ^ (1 - θ) ≤ max A B := by
  have h1 : A ^ θ ≤ (max A B) ^ θ := Real.rpow_le_rpow hA (le_max_left A B) hθ0
  have h2 : B ^ (1 - θ) ≤ (max A B) ^ (1 - θ) :=
    Real.rpow_le_rpow hB (le_max_right A B) (by linarith)
  have hmax_nn : 0 ≤ max A B := le_trans hA (le_max_left A B)
  rcases eq_or_lt_of_le hmax_nn with hm0 | hm_pos
  · have hA0 : A = 0 := le_antisymm (hm0 ▸ le_max_left A B) hA
    have hB0 : B = 0 := le_antisymm (hm0 ▸ le_max_right A B) hB
    subst hA0; subst hB0
    rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · simp
    · rw [Real.zero_rpow hθ_pos.ne', zero_mul]; exact le_max_left 0 0
  · calc A ^ θ * B ^ (1 - θ)
        ≤ (max A B) ^ θ * (max A B) ^ (1 - θ) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hB _) (Real.rpow_nonneg hmax_nn _)
      _ = (max A B) ^ (θ + (1 - θ)) := (Real.rpow_add hm_pos θ (1 - θ)).symm
      _ = max A B := by norm_num

/-- `w`-fiber `lintegral` bound for `omegaIntegrand (u, (v, w))` at `v ≠ u`, together with its
`v`-integrated `(max |u| 1) ^ (-5/4)` bound. -/
private def tailCw1 : ℝ :=
  (2 : ℝ) ^ (7 / 4 : ℝ) *
    ((2 : ℝ) ^ (1 + (1 / 4 : ℝ)) / (1 - (2 : ℝ) ^ ((1 / 4 : ℝ) - 1))) *
    ((1 / 2 : ℝ) ^ (3 / 4 : ℝ))

private def tailCw2 : ℝ :=
  (2 : ℝ) ^ (1 / 2 : ℝ) * (2 + 4 / (1 - (2 : ℝ) ^ (1 - (3 / 2 : ℝ))))

private def tailKuv (u v : ℝ) : ENNReal :=
  let U := max |u| 1; let V := max |v| 1; let M := max |u * v| 1
  ENNReal.ofReal (tailCw1 / (U * V * M * |u - v| ^ (3 / 4 : ℝ))) +
    ENNReal.ofReal (tailCw2 / (U * V * M ^ (1 / 2 : ℝ) * |u - v| ^ (1 / 2 : ℝ)))

private lemma tailCw12_nonneg : 0 ≤ tailCw1 ∧ 0 ≤ tailCw2 := by
  have h1 : (2 : ℝ) ^ ((1 / 4 : ℝ) - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h2 : (2 : ℝ) ^ (1 - (3 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine ⟨?_, ?_⟩
  · unfold tailCw1
    exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith)))
      (by positivity)
  · unfold tailCw2
    exact mul_nonneg (by positivity) (add_nonneg zero_le_two (div_nonneg (by norm_num) (by linarith)))

private lemma lintegral_w_omegaIntegrand_le_tailKuv {u v : ℝ} (hvu : v ≠ u) :
    (∫⁻ w : ℝ, ENNReal.ofReal (omegaIntegrand (u, (v, w)))) ≤ tailKuv u v := by
  set U : ℝ := max |u| 1
  set V : ℝ := max |v| 1
  set M : ℝ := max |u * v| 1
  set δ : ℝ := |u - v|
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hvu.symm)
  have hae_w : ∀ᵐ w : ℝ ∂volume, w ≠ u * v := by
    rw [ae_iff]
    have : {w : ℝ | ¬ w ≠ u * v} = {u * v} := by ext w; simp
    rw [this, Real.volume_singleton]
  let f1_w (w : ℝ) : ENNReal :=
    ENNReal.ofReal ((2 : ℝ) ^ (7 / 4 : ℝ) / (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
      (Set.Icc (u * v - M / 2) (u * v + M / 2)).indicator
        (fun w => ENNReal.ofReal (|w - u * v| ^ (-(1 / 4 : ℝ)))) w
  let f2_w (w : ℝ) : ENNReal :=
    ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
      ENNReal.ofReal ((max |w| 1) ^ (-(3 / 2 : ℝ)))
  have hpt_w : ∀ᵐ w : ℝ ∂volume,
      ENNReal.ofReal (omegaIntegrand (u, (v, w))) ≤ f1_w w + f2_w w := by
    filter_upwards [hae_w] with w hw_ne
    set W : ℝ := max |w| 1
    have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set d2 : ℝ := |u * v - w|
    have hd2_pos : 0 < d2 := abs_pos.mpr (sub_ne_zero.mpr hw_ne.symm)
    by_cases hle_M2 : d2 ≤ M / 2
    · have hW_ge : M / 2 ≤ W := by
        by_cases huv2 : 2 ≤ |u * v|
        · have hM_eq : M = |u * v| := max_eq_left (by linarith)
          have hw_ge : M / 2 ≤ |w| := by
            have htri : |u * v| - |u * v - w| ≤ |w| := by
              have := abs_sub_abs_le_abs_sub (u * v) w
              rw [abs_sub_comm] at *
              linarith [abs_add_le (u * v - w) w, show u * v = (u * v - w) + w by ring]
            dsimp [d2] at hle_M2; linarith
          exact le_trans hw_ge (le_max_left _ _)
        · push Not at huv2
          have hM_lt2 : M < 2 := max_lt huv2 one_lt_two
          exact le_trans (by linarith) (le_max_right _ _)
      have hmax_ge : (δ * W) ^ (3 / 4 : ℝ) * d2 ^ (1 / 4 : ℝ) ≤ max (δ * W) d2 := by
        have := max_ge_rpow_geom_tail (mul_nonneg hδ_pos.le hW_pos.le) hd2_pos.le
          (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
        simpa [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] using this
      have hD_ge :
          (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)) *
            d2 ^ (1 / 4 : ℝ) ≤ omegaDenom (u, (v, w)) := by
        unfold omegaDenom; dsimp only
        have hWM : (M / 2) ^ (7 / 4 : ℝ) ≤ W * W ^ (3 / 4 : ℝ) := by
          have h1 : W * W ^ (3 / 4 : ℝ) = W ^ (7 / 4 : ℝ) := by
            calc W * W ^ (3 / 4 : ℝ) = W ^ (1 : ℝ) * W ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
              _ = W ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hW_pos]; norm_num
          rw [h1]; exact Real.rpow_le_rpow (by positivity) hW_ge (by norm_num)
        have hM2_pow : (M / 2) ^ (7 / 4 : ℝ) = (2 : ℝ) ^ (-(7 / 4 : ℝ)) * M ^ (7 / 4 : ℝ) := by
          rw [div_eq_mul_inv, Real.mul_rpow hM_pos.le (by norm_num),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
        calc (2 : ℝ) ^ (-(7 / 4 : ℝ)) * (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)) *
                d2 ^ (1 / 4 : ℝ)
            = U * V * δ ^ (3 / 4 : ℝ) * ((M / 2) ^ (7 / 4 : ℝ)) * d2 ^ (1 / 4 : ℝ) := by
              rw [hM2_pow]; ring
          _ ≤ U * V * δ ^ (3 / 4 : ℝ) * (W * W ^ (3 / 4 : ℝ)) * d2 ^ (1 / 4 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd2_pos.le _)
              exact mul_le_mul_of_nonneg_left hWM (by positivity)
          _ = U * V * W * ((δ * W) ^ (3 / 4 : ℝ) * d2 ^ (1 / 4 : ℝ)) := by
              rw [Real.mul_rpow hδ_pos.le hW_pos.le]; ring
          _ ≤ U * V * W * max (δ * W) d2 :=
              mul_le_mul_of_nonneg_left hmax_ge (by positivity)
      have hinv_le :
          omegaIntegrand (u, (v, w)) ≤
            ((2 : ℝ) ^ (7 / 4 : ℝ) / (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
              (|w - u * v| ^ (-(1 / 4 : ℝ))) := by
        unfold omegaIntegrand
        calc (omegaDenom (u, (v, w)))⁻¹
            ≤ ((2 : ℝ) ^ (-(7 / 4 : ℝ)) *
                (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ)) * d2 ^ (1 / 4 : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) hD_ge
          _ = ((2 : ℝ) ^ (7 / 4 : ℝ) / (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
                (|w - u * v| ^ (-(1 / 4 : ℝ))) := by
              have hd2_sym : d2 = |w - u * v| := abs_sub_comm (u * v) w
              rw [hd2_sym, mul_inv, mul_inv, Real.rpow_neg zero_le_two, inv_inv,
                ← Real.rpow_neg (abs_nonneg _), ← div_eq_mul_inv]
      have hw_mem : w ∈ Set.Icc (u * v - M / 2) (u * v + M / 2) := by
        have : |w - u * v| ≤ M / 2 := by rwa [abs_sub_comm]
        obtain ⟨hl, hr⟩ := abs_le.mp this
        exact ⟨by linarith, by linarith⟩
      calc ENNReal.ofReal (omegaIntegrand (u, (v, w)))
          ≤ ENNReal.ofReal (((2 : ℝ) ^ (7 / 4 : ℝ) /
              (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
              (|w - u * v| ^ (-(1 / 4 : ℝ)))) := ENNReal.ofReal_le_ofReal hinv_le
        _ = f1_w w := by
            dsimp [f1_w]; rw [Set.indicator_of_mem hw_mem, ENNReal.ofReal_mul (by positivity)]
        _ ≤ f1_w w + f2_w w := le_self_add
    · push Not at hle_M2
      have hmax_ge : (δ * W) ^ (1 / 2 : ℝ) * d2 ^ (1 / 2 : ℝ) ≤ max (δ * W) d2 := by
        have h0 := max_ge_rpow_geom_tail (mul_nonneg hδ_pos.le hW_pos.le) hd2_pos.le
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h0
      have hd2_ge : (M / 2) ^ (1 / 2 : ℝ) ≤ d2 ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hle_M2.le (by norm_num)
      have hD_ge :
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) *
            W ^ (3 / 2 : ℝ) ≤ omegaDenom (u, (v, w)) := by
        unfold omegaDenom; dsimp only
        have hM2_pow : (M / 2) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) := by
          rw [div_eq_mul_inv, Real.mul_rpow hM_pos.le (by norm_num),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
        have hW32 : W * W ^ (1 / 2 : ℝ) = W ^ (3 / 2 : ℝ) := by
          calc W * W ^ (1 / 2 : ℝ) = W ^ (1 : ℝ) * W ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = W ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hW_pos]; norm_num
        calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) *
                W ^ (3 / 2 : ℝ)
            = U * V * W * (δ ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * (M / 2) ^ (1 / 2 : ℝ)) := by
              rw [hM2_pow, ← hW32]; ring
          _ ≤ U * V * W * (δ ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) * d2 ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hd2_ge (by positivity)) (by positivity)
          _ = U * V * W * ((δ * W) ^ (1 / 2 : ℝ) * d2 ^ (1 / 2 : ℝ)) := by
              rw [Real.mul_rpow hδ_pos.le hW_pos.le]
          _ ≤ U * V * W * max (δ * W) d2 :=
              mul_le_mul_of_nonneg_left hmax_ge (by positivity)
      have hinv_le :
          omegaIntegrand (u, (v, w)) ≤
            ((2 : ℝ) ^ (1 / 2 : ℝ) / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
              (W ^ (-(3 / 2 : ℝ))) := by
        unfold omegaIntegrand
        calc (omegaDenom (u, (v, w)))⁻¹
            ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ)) *
                (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) * W ^ (3 / 2 : ℝ))⁻¹ :=
              inv_anti₀ (by positivity) hD_ge
          _ = ((2 : ℝ) ^ (1 / 2 : ℝ) / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
                (W ^ (-(3 / 2 : ℝ))) := by
              rw [mul_inv, mul_inv, Real.rpow_neg zero_le_two, inv_inv,
                ← Real.rpow_neg hW_pos.le, ← div_eq_mul_inv]
      calc ENNReal.ofReal (omegaIntegrand (u, (v, w)))
          ≤ ENNReal.ofReal (((2 : ℝ) ^ (1 / 2 : ℝ) /
              (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
              (W ^ (-(3 / 2 : ℝ)))) := ENNReal.ofReal_le_ofReal hinv_le
        _ = f2_w w := by dsimp [f2_w, W]; rw [ENNReal.ofReal_mul (by positivity)]
        _ ≤ f1_w w + f2_w w := le_add_self
  have hmeas_ind_w : Measurable fun w : ℝ =>
      (Set.Icc (u * v - M / 2) (u * v + M / 2)).indicator
        (fun w => ENNReal.ofReal (|w - u * v| ^ (-(1 / 4 : ℝ)))) w :=
    (by fun_prop : Measurable fun w : ℝ =>
      ENNReal.ofReal (|w - u * v| ^ (-(1 / 4 : ℝ)))).indicator measurableSet_Icc
  have hmeas_max_w : Measurable fun w : ℝ => ENNReal.ofReal ((max |w| 1) ^ (-(3 / 2 : ℝ))) := by
    fun_prop
  calc (∫⁻ w : ℝ, ENNReal.ofReal (omegaIntegrand (u, (v, w))))
      ≤ ∫⁻ w : ℝ, (f1_w w + f2_w w) := lintegral_mono_ae hpt_w
    _ = (∫⁻ w : ℝ, f1_w w) + (∫⁻ w : ℝ, f2_w w) :=
        lintegral_add_left (measurable_const.mul hmeas_ind_w) _
    _ ≤ tailKuv u v := by
        dsimp only [f1_w, f2_w]; unfold tailKuv; dsimp only
        rw [lintegral_const_mul _ hmeas_ind_w, lintegral_const_mul _ hmeas_max_w]
        refine add_le_add ?_ ?_
        · have hb1 := lintegral_rpow_neg_ball_le_tail (by norm_num : (0 : ℝ) < 1 / 4)
            (by norm_num : (1 / 4 : ℝ) < 1) (u * v) (half_pos hM_pos)
          calc ENNReal.ofReal ((2 : ℝ) ^ (7 / 4 : ℝ) /
                  (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
                ∫⁻ w : ℝ, (Set.Icc (u * v - M / 2) (u * v + M / 2)).indicator
                  (fun w => ENNReal.ofReal (|w - u * v| ^ (-(1 / 4 : ℝ)))) w
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (7 / 4 : ℝ) /
                  (U * V * M ^ (7 / 4 : ℝ) * δ ^ (3 / 4 : ℝ))) *
                ENNReal.ofReal (((2 : ℝ) ^ (1 + (1 / 4 : ℝ)) /
                  (1 - (2 : ℝ) ^ ((1 / 4 : ℝ) - 1))) * (M / 2) ^ (1 - (1 / 4 : ℝ))) := by
                gcongr
            _ = ENNReal.ofReal (tailCw1 / (U * V * M * δ ^ (3 / 4 : ℝ))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have hM34 : (M / 2) ^ (1 - (1 / 4 : ℝ)) = M ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ) := by
                  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, div_eq_mul_one_div,
                    Real.mul_rpow hM_pos.le (by norm_num)]
                have hM74 : M ^ (7 / 4 : ℝ) = M * M ^ (3 / 4 : ℝ) := by
                  calc M ^ (7 / 4 : ℝ) = M ^ (1 + (3 / 4 : ℝ)) := by norm_num
                    _ = M ^ (1 : ℝ) * M ^ (3 / 4 : ℝ) := Real.rpow_add hM_pos 1 (3 / 4)
                    _ = M * M ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
                have hM34_pos : 0 < M ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hM_pos _
                rw [hM34, hM74]; unfold tailCw1
                field_simp [hU_pos.ne', hV_pos.ne', hM_pos.ne', hM34_pos.ne',
                  (Real.rpow_pos_of_pos hδ_pos (3 / 4 : ℝ)).ne']
        · have hb2 := lintegral_max_abs_one_rpow_neg_le_tail (by norm_num : (1 : ℝ) < 3 / 2)
          calc ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) /
                  (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
                ∫⁻ w : ℝ, ENNReal.ofReal ((max |w| 1) ^ (-(3 / 2 : ℝ)))
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) /
                  (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) *
                ENNReal.ofReal (2 + 4 / (1 - (2 : ℝ) ^ (1 - (3 / 2 : ℝ)))) := by
                gcongr
            _ = ENNReal.ofReal (tailCw2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; unfold tailCw2; dsimp [U, V, M, δ]; ring

private lemma lintegral_vw_omegaIntegrand_le_u {u : ℝ} :
    ∃ C_u : ℝ, 0 < C_u ∧
      ∀ u' : ℝ,
        (∫⁻ vw : ℝ × ℝ, ENNReal.ofReal (omegaIntegrand (u', vw))) ≤
          ENNReal.ofReal (C_u * (max |u'| 1) ^ (-(5 / 4 : ℝ))) := by
  let _ := u
  obtain ⟨hC_w1_nn, hC_w2_nn⟩ := tailCw12_nonneg
  let C_v1A : ℝ := 8 * tailCw1 *
    ((2 : ℝ) ^ (1 + (3 / 4 : ℝ)) / (1 - (2 : ℝ) ^ ((3 / 4 : ℝ) - 1))) *
    ((1 / 2 : ℝ) ^ (1 / 4 : ℝ))
  let C_v2A : ℝ := 4 * tailCw2 *
    ((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ ((1 / 2 : ℝ) - 1))) *
    ((1 / 2 : ℝ) ^ (1 / 2 : ℝ))
  let C_vB : ℝ := (3 * tailCw1 + 2 * tailCw2) * (2 + 4 / (1 - (2 : ℝ) ^ (1 - (5 / 4 : ℝ))))
  have h1_nn : 0 ≤ C_v1A := by
    dsimp [C_v1A]
    have : (2 : ℝ) ^ ((3 / 4 : ℝ) - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (by positivity) (by linarith))) (by positivity)
  have h2_nn : 0 ≤ C_v2A := by
    dsimp [C_v2A]
    have : (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (by positivity) (by linarith))) (by positivity)
  have h3_nn : 0 ≤ C_vB := by
    dsimp [C_vB]
    have : (2 : ℝ) ^ (1 - (5 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact mul_nonneg (by positivity) (add_nonneg zero_le_two (div_nonneg (by norm_num) (by linarith)))
  refine ⟨C_v1A + C_v2A + C_vB + 1, by linarith, fun u' => ?_⟩
  have hmeas_om : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (omegaIntegrand p) :=
    ENNReal.measurable_ofReal.comp ((by unfold omegaDenom; fun_prop : Measurable omegaDenom).inv)
  have hmeas_u : Measurable fun vw : ℝ × ℝ => ENNReal.ofReal (omegaIntegrand (u', vw)) :=
    hmeas_om.comp (Measurable.prodMk (measurable_const (a := u')) measurable_id)
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_u.aemeasurable]
  set U : ℝ := max |u'| 1
  have hU_ge1 : 1 ≤ U := le_max_right _ _
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  have hae_v : ∀ᵐ v : ℝ ∂volume, v ≠ u' := by
    rw [ae_iff]
    have : {v : ℝ | ¬ v ≠ u'} = {u'} := by ext v; simp
    rw [this, Real.volume_singleton]
  have hinner : (∫⁻ v : ℝ, ∫⁻ w : ℝ, ENNReal.ofReal (omegaIntegrand (u', (v, w)))) ≤
      ∫⁻ v : ℝ, tailKuv u' v := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae_v] with v hvu
    exact lintegral_w_omegaIntegrand_le_tailKuv hvu
  let g1A (v : ℝ) : ENNReal :=
    ENNReal.ofReal (8 * tailCw1 / U ^ 4) *
      (Set.Icc (u' - U / 2) (u' + U / 2)).indicator
        (fun v => ENNReal.ofReal (|v - u'| ^ (-(3 / 4 : ℝ)))) v
  let g2A (v : ℝ) : ENNReal :=
    ENNReal.ofReal (4 * tailCw2 / U ^ 3) *
      (Set.Icc (u' - U / 2) (u' + U / 2)).indicator
        (fun v => ENNReal.ofReal (|v - u'| ^ (-(1 / 2 : ℝ)))) v
  let gB (v : ℝ) : ENNReal :=
    ENNReal.ofReal ((3 * tailCw1 + 2 * tailCw2) * U ^ (-(5 / 4 : ℝ))) *
      ENNReal.ofReal ((max |v| 1) ^ (-(5 / 4 : ℝ)))
  have hpt_v : ∀ᵐ v : ℝ ∂volume, tailKuv u' v ≤ g1A v + g2A v + gB v := by
    filter_upwards [hae_v] with v hvu
    set V : ℝ := max |v| 1
    set M : ℝ := max |u' * v| 1
    set δ : ℝ := |u' - v|
    have hV_ge1 : 1 ≤ V := le_max_right _ _
    have hM_ge1 : 1 ≤ M := le_max_right _ _
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hvu.symm)
    by_cases hle_U2 : δ ≤ U / 2
    · have hV_ge : U / 2 ≤ V := by
        by_cases hu2 : 2 ≤ |u'|
        · have hU_eq : U = |u'| := max_eq_left (by linarith)
          have hv_ge : U / 2 ≤ |v| := by
            have : |u'| ≤ |u' - v| + |v| := by
              simpa [sub_add_cancel] using abs_add_le (u' - v) v
            dsimp [δ] at hle_U2; linarith
          exact le_trans hv_ge (le_max_left _ _)
        · push Not at hu2
          have : U < 2 := max_lt hu2 one_lt_two
          exact le_trans (by linarith) hV_ge1
      have hM_ge : U ^ 2 / 4 ≤ M := by
        by_cases hu2 : 2 ≤ |u'|
        · have hU_eq : U = |u'| := max_eq_left (by linarith)
          have hv_ge : U / 2 ≤ |v| := by
            have : |u'| ≤ |u' - v| + |v| := by
              simpa [sub_add_cancel] using abs_add_le (u' - v) v
            dsimp [δ] at hle_U2; linarith
          have huv_ge : U ^ 2 / 4 ≤ |u' * v| := by
            rw [abs_mul, ← hU_eq]; nlinarith
          exact le_trans huv_ge (le_max_left _ _)
        · push Not at hu2
          have : U < 2 := max_lt hu2 one_lt_two
          exact le_trans (by nlinarith) hM_ge1
      have hv_mem : v ∈ Set.Icc (u' - U / 2) (u' + U / 2) := by
        have : |v - u'| ≤ U / 2 := by rwa [abs_sub_comm]
        obtain ⟨hl, hr⟩ := abs_le.mp this
        exact ⟨by linarith, by linarith⟩
      have hb1 : tailCw1 / (U * V * M * δ ^ (3 / 4 : ℝ)) ≤
          (8 * tailCw1 / U ^ 4) * |v - u'| ^ (-(3 / 4 : ℝ)) := by
        have hden : U ^ 4 / 8 ≤ U * V * M := by
          calc U ^ 4 / 8 = U * (U / 2) * (U ^ 2 / 4) := by ring
            _ ≤ U * V * M := mul_le_mul (mul_le_mul_of_nonneg_left hV_ge hU_pos.le)
                hM_ge (by positivity) (by positivity)
        have h1 : tailCw1 / (U * V * M * δ ^ (3 / 4 : ℝ)) ≤
            tailCw1 / ((U ^ 4 / 8) * δ ^ (3 / 4 : ℝ)) := by
          by_cases hc0 : tailCw1 = 0
          · simp [hc0]
          · have hc_pos : 0 < tailCw1 := lt_of_le_of_ne hC_w1_nn (Ne.symm hc0)
            rw [div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_right hden (by positivity)
        refine h1.trans_eq ?_
        have hsym : δ = |v - u'| := abs_sub_comm u' v
        have hvupos : 0 < |v - u'| := hsym ▸ hδ_pos
        rw [hsym, Real.rpow_neg (abs_nonneg _)]
        field_simp [hU_pos.ne', (Real.rpow_pos_of_pos hvupos (3 / 4 : ℝ)).ne']
      have hb2 : tailCw2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) ≤
          (4 * tailCw2 / U ^ 3) * |v - u'| ^ (-(1 / 2 : ℝ)) := by
        have hM12 : U / 2 ≤ M ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity)]
          linarith
        have hden : U ^ 3 / 4 ≤ U * V * M ^ (1 / 2 : ℝ) := by
          calc U ^ 3 / 4 = U * (U / 2) * (U / 2) := by ring
            _ ≤ U * V * M ^ (1 / 2 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hV_ge hU_pos.le)
                hM12 (by positivity) (by positivity)
        have h1 : tailCw2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) ≤
            tailCw2 / ((U ^ 3 / 4) * δ ^ (1 / 2 : ℝ)) := by
          by_cases hc0 : tailCw2 = 0
          · simp [hc0]
          · have hc_pos : 0 < tailCw2 := lt_of_le_of_ne hC_w2_nn (Ne.symm hc0)
            rw [div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_right hden (by positivity)
        refine h1.trans_eq ?_
        have hsym : δ = |v - u'| := abs_sub_comm u' v
        have hvupos : 0 < |v - u'| := hsym ▸ hδ_pos
        rw [hsym, Real.rpow_neg (abs_nonneg _)]
        field_simp [hU_pos.ne', (Real.rpow_pos_of_pos hvupos (1 / 2 : ℝ)).ne']
      calc tailKuv u' v
          ≤ ENNReal.ofReal ((8 * tailCw1 / U ^ 4) * |v - u'| ^ (-(3 / 4 : ℝ))) +
              ENNReal.ofReal ((4 * tailCw2 / U ^ 3) * |v - u'| ^ (-(1 / 2 : ℝ))) :=
            add_le_add (ENNReal.ofReal_le_ofReal hb1) (ENNReal.ofReal_le_ofReal hb2)
        _ = g1A v + g2A v := by
            dsimp [g1A, g2A]
            rw [Set.indicator_of_mem hv_mem, Set.indicator_of_mem hv_mem,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        _ ≤ g1A v + g2A v + gB v := le_self_add
    · push Not at hle_U2
      have hδ_gt_half : (1 / 2 : ℝ) < δ := lt_of_le_of_lt (by linarith) hle_U2
      have hV_le_3δ : V ≤ 3 * δ := by
        have hv_le : |v| ≤ 3 * δ := by
          have : |v| ≤ |u'| + |u' - v| := by
            have h1 := abs_add_le u' (v - u')
            rw [add_sub_cancel, abs_sub_comm] at h1; exact h1
          have hu_le : |u'| ≤ U := le_max_left _ _
          dsimp [δ] at this hle_U2 ⊢; linarith
        exact max_le hv_le (by linarith)
      have hden2 : (1 / 2 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ) ≤
          U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := by
        by_cases hu1 : 1 ≤ |u'|
        · by_cases hv1 : 1 ≤ |v|
          · have hM_uv : M = U * V := by
              dsimp [M, U, V]
              rw [abs_mul, max_eq_left hu1, max_eq_left hv1,
                max_eq_left (one_le_mul_of_one_le_of_one_le hu1 hv1)]
            rw [hM_uv, Real.mul_rpow hU_pos.le (by positivity)]
            have hU_p : U ^ (5 / 4 : ℝ) ≤ U * U ^ (1 / 2 : ℝ) := by
              have : U * U ^ (1 / 2 : ℝ) = U ^ (3 / 2 : ℝ) := by
                calc U * U ^ (1 / 2 : ℝ) = U ^ (1 : ℝ) * U ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
                  _ = U ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hU_pos]; norm_num
              rw [this]; exact Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
            have hV_p : V ^ (5 / 4 : ℝ) ≤ V * V ^ (1 / 2 : ℝ) := by
              have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV_ge1
              have : V * V ^ (1 / 2 : ℝ) = V ^ (3 / 2 : ℝ) := by
                calc V * V ^ (1 / 2 : ℝ) = V ^ (1 : ℝ) * V ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
                  _ = V ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hV_pos]; norm_num
              rw [this]; exact Real.rpow_le_rpow_of_exponent_le hV_ge1 (by norm_num)
            have hδ12 : (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hδ_pos.le]; linarith
            calc (1 / 2 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)
                ≤ δ ^ (1 / 2 : ℝ) * (U * U ^ (1 / 2 : ℝ)) * (V * V ^ (1 / 2 : ℝ)) :=
                  mul_le_mul (mul_le_mul hδ12 hU_p (by positivity) (by positivity))
                    hV_p (by positivity) (by positivity)
              _ = U * V * (U ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ) := by ring
          · push Not at hv1
            have hV1 : V = 1 := max_eq_right hv1.le
            rw [hV1, Real.one_rpow, mul_one, mul_one]
            have hM1 : (1 : ℝ) ≤ M ^ (1 / 2 : ℝ) := Real.one_le_rpow hM_ge1 (by norm_num)
            have hδ_u : (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
              have h1 : (1 / 2 : ℝ) * Real.sqrt U = Real.sqrt (U / 4) := by
                rw [Real.sqrt_div hU_pos.le, show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]; ring
              rw [h1]; exact Real.sqrt_le_sqrt (by linarith)
            have hU_p : U ^ (5 / 4 : ℝ) ≤ U * U ^ (1 / 2 : ℝ) := by
              have : U * U ^ (1 / 2 : ℝ) = U ^ (3 / 2 : ℝ) := by
                calc U * U ^ (1 / 2 : ℝ) = U ^ (1 : ℝ) * U ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
                  _ = U ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hU_pos]; norm_num
              rw [this]; exact Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
            calc (1 / 2 : ℝ) * U ^ (5 / 4 : ℝ)
                ≤ (1 / 2 : ℝ) * (U * U ^ (1 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hU_p (by norm_num)
              _ = U * 1 * ((1 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) := by ring
              _ ≤ U * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hM1 hU_pos.le) hδ_u
                    (by positivity) (by positivity)
        · push Not at hu1
          have hU1 : U = 1 := max_eq_right hu1.le
          rw [hU1, Real.one_rpow, mul_one, one_mul]
          have hM1 : (1 : ℝ) ≤ M ^ (1 / 2 : ℝ) := Real.one_le_rpow hM_ge1 (by norm_num)
          have hδ_v : (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ) ≤ δ ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
            have h1 : (1 / 2 : ℝ) * Real.sqrt V = Real.sqrt (V / 4) := by
              rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]; ring
            rw [h1]; exact Real.sqrt_le_sqrt (by linarith)
          have hV_p : V ^ (5 / 4 : ℝ) ≤ V * V ^ (1 / 2 : ℝ) := by
            have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one hV_ge1
            have : V * V ^ (1 / 2 : ℝ) = V ^ (3 / 2 : ℝ) := by
              calc V * V ^ (1 / 2 : ℝ) = V ^ (1 : ℝ) * V ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
                _ = V ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hV_pos]; norm_num
            rw [this]; exact Real.rpow_le_rpow_of_exponent_le hV_ge1 (by norm_num)
          calc (1 / 2 : ℝ) * V ^ (5 / 4 : ℝ)
              ≤ (1 / 2 : ℝ) * (V * V ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hV_p (by norm_num)
            _ = V * 1 * ((1 / 2 : ℝ) * V ^ (1 / 2 : ℝ)) := by ring
            _ ≤ V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hM1 (by positivity)) hδ_v
                  (by positivity) (by positivity)
      have hden1 : (1 / 3 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ) ≤
          U * V * M * δ ^ (3 / 4 : ℝ) := by
        have hM_cmp : M ^ (1 / 2 : ℝ) ≤ M := by
          calc M ^ (1 / 2 : ℝ) ≤ M ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)
            _ = M := Real.rpow_one M
        have hδ_cmp : (2 / 3 : ℝ) * δ ^ (1 / 2 : ℝ) ≤ δ ^ (3 / 4 : ℝ) := by
          have h1 : (2 / 3 : ℝ) ≤ δ ^ (1 / 4 : ℝ) := by
            have h4 : (2 / 3 : ℝ) ^ (4 : ℕ) ≤ (1 / 2 : ℝ) := by norm_num
            have h4' : ((2 / 3 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (h4.trans hδ_gt_half.le) (by norm_num)
            rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h4'
          calc (2 / 3 : ℝ) * δ ^ (1 / 2 : ℝ)
              ≤ δ ^ (1 / 4 : ℝ) * δ ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = δ ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hδ_pos]; norm_num
        calc (1 / 3 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)
            = (2 / 3 : ℝ) * ((1 / 2 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)) := by ring
          _ ≤ (2 / 3 : ℝ) * (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hden2 (by norm_num)
          _ = (U * V) * M ^ (1 / 2 : ℝ) * ((2 / 3 : ℝ) * δ ^ (1 / 2 : ℝ)) := by ring
          _ ≤ (U * V) * M * δ ^ (3 / 4 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hM_cmp (by positivity)) hδ_cmp
                (by positivity) (by positivity)
      have hb1 : tailCw1 / (U * V * M * δ ^ (3 / 4 : ℝ)) ≤
          3 * tailCw1 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ)) := by
        by_cases hc0 : tailCw1 = 0
        · simp [hc0]
        · have hc_pos : 0 < tailCw1 := lt_of_le_of_ne hC_w1_nn (Ne.symm hc0)
          calc tailCw1 / (U * V * M * δ ^ (3 / 4 : ℝ))
              ≤ tailCw1 / ((1 / 3 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)) :=
                (div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)).mpr hden1
            _ = 3 * tailCw1 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ)) := by
                rw [Real.rpow_neg hU_pos.le, Real.rpow_neg (by positivity)]
                field_simp [(Real.rpow_pos_of_pos hU_pos (5 / 4 : ℝ)).ne',
                  (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hV_ge1) (5 / 4 : ℝ)).ne']
      have hb2 : tailCw2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) ≤
          2 * tailCw2 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ)) := by
        by_cases hc0 : tailCw2 = 0
        · simp [hc0]
        · have hc_pos : 0 < tailCw2 := lt_of_le_of_ne hC_w2_nn (Ne.symm hc0)
          calc tailCw2 / (U * V * M ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ))
              ≤ tailCw2 / ((1 / 2 : ℝ) * U ^ (5 / 4 : ℝ) * V ^ (5 / 4 : ℝ)) :=
                (div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)).mpr hden2
            _ = 2 * tailCw2 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ)) := by
                rw [Real.rpow_neg hU_pos.le, Real.rpow_neg (by positivity)]
                field_simp [(Real.rpow_pos_of_pos hU_pos (5 / 4 : ℝ)).ne',
                  (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hV_ge1) (5 / 4 : ℝ)).ne']
      calc tailKuv u' v
          ≤ ENNReal.ofReal (3 * tailCw1 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ))) +
              ENNReal.ofReal (2 * tailCw2 * U ^ (-(5 / 4 : ℝ)) * V ^ (-(5 / 4 : ℝ))) :=
            add_le_add (ENNReal.ofReal_le_ofReal hb1) (ENNReal.ofReal_le_ofReal hb2)
        _ = gB v := by
            dsimp [gB, V]
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
        _ ≤ g1A v + g2A v + gB v := le_add_self
  have hmeas_ind1 : Measurable (Set.indicator (Set.Icc (u' - U / 2) (u' + U / 2))
      (fun v : ℝ => ENNReal.ofReal (|v - u'| ^ (-(3 / 4 : ℝ))))) :=
    (by fun_prop : Measurable fun v : ℝ =>
      ENNReal.ofReal (|v - u'| ^ (-(3 / 4 : ℝ)))).indicator measurableSet_Icc
  have hmeas_ind2 : Measurable (Set.indicator (Set.Icc (u' - U / 2) (u' + U / 2))
      (fun v : ℝ => ENNReal.ofReal (|v - u'| ^ (-(1 / 2 : ℝ))))) :=
    (by fun_prop : Measurable fun v : ℝ =>
      ENNReal.ofReal (|v - u'| ^ (-(1 / 2 : ℝ)))).indicator measurableSet_Icc
  have hmeas_max_v : Measurable (fun v : ℝ => ENNReal.ofReal ((max |v| 1) ^ (-(5 / 4 : ℝ)))) := by
    fun_prop
  have hmeas_g1 : Measurable g1A := measurable_const.mul hmeas_ind1
  have hmeas_g2 : Measurable g2A := measurable_const.mul hmeas_ind2
  refine hinner.trans ?_
  calc (∫⁻ v : ℝ, tailKuv u' v)
      ≤ ∫⁻ v : ℝ, (g1A v + (g2A v + gB v)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt_v] with v hv
        rwa [← add_assoc]
    _ = (∫⁻ v : ℝ, g1A v) + (∫⁻ v : ℝ, g2A v) + (∫⁻ v : ℝ, gB v) := by
        rw [lintegral_add_left hmeas_g1, lintegral_add_left hmeas_g2, add_assoc]
    _ ≤ ENNReal.ofReal (C_v1A * U ^ (-(5 / 4 : ℝ))) +
          ENNReal.ofReal (C_v2A * U ^ (-(5 / 4 : ℝ))) +
          ENNReal.ofReal (C_vB * U ^ (-(5 / 4 : ℝ))) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · dsimp [g1A]; rw [lintegral_const_mul _ hmeas_ind1]
          have hb := lintegral_rpow_neg_ball_le_tail (by norm_num : (0 : ℝ) < 3 / 4)
            (by norm_num : (3 / 4 : ℝ) < 1) u' (half_pos hU_pos)
          refine (show _ ≤ ENNReal.ofReal (8 * tailCw1 / U ^ 4) *
            ENNReal.ofReal (((2 : ℝ) ^ (1 + (3 / 4 : ℝ)) / (1 - (2 : ℝ) ^ ((3 / 4 : ℝ) - 1))) *
              (U / 2) ^ (1 - (3 / 4 : ℝ))) by gcongr).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hU14 : (U / 2) ^ (1 - (3 / 4 : ℝ)) = U ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, div_eq_mul_one_div,
              Real.mul_rpow hU_pos.le (by norm_num)]
          rw [hU14]
          have hUpow : U ^ (1 / 4 : ℝ) / U ^ 4 ≤ U ^ (-(5 / 4 : ℝ)) := by
            have h1 : U ^ (1 / 4 : ℝ) / U ^ 4 = U ^ (-(15 / 4 : ℝ)) := by
              rw [← Real.rpow_natCast U 4, ← Real.rpow_sub hU_pos]; norm_num
            rw [h1]; exact Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
          have hid : (8 * tailCw1 / U ^ 4) *
              (((2 : ℝ) ^ (1 + (3 / 4 : ℝ)) / (1 - (2 : ℝ) ^ ((3 / 4 : ℝ) - 1))) *
                (U ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ))) =
              C_v1A * (U ^ (1 / 4 : ℝ) / U ^ 4) := by dsimp [C_v1A]; ring
          rw [hid]; exact mul_le_mul_of_nonneg_left hUpow h1_nn
        · dsimp [g2A]; rw [lintegral_const_mul _ hmeas_ind2]
          have hb := lintegral_rpow_neg_ball_le_tail (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1) u' (half_pos hU_pos)
          refine (show _ ≤ ENNReal.ofReal (4 * tailCw2 / U ^ 3) *
            ENNReal.ofReal (((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ ((1 / 2 : ℝ) - 1))) *
              (U / 2) ^ (1 - (1 / 2 : ℝ))) by gcongr).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hU12 : (U / 2) ^ (1 - (1 / 2 : ℝ)) = U ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_eq_mul_one_div,
              Real.mul_rpow hU_pos.le (by norm_num)]
          rw [hU12]
          have hUpow : U ^ (1 / 2 : ℝ) / U ^ 3 ≤ U ^ (-(5 / 4 : ℝ)) := by
            have h1 : U ^ (1 / 2 : ℝ) / U ^ 3 = U ^ (-(5 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast U 3, ← Real.rpow_sub hU_pos]; norm_num
            rw [h1]; exact Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
          have hid : (4 * tailCw2 / U ^ 3) *
              (((2 : ℝ) ^ (1 + (1 / 2 : ℝ)) / (1 - (2 : ℝ) ^ ((1 / 2 : ℝ) - 1))) *
                (U ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ))) =
              C_v2A * (U ^ (1 / 2 : ℝ) / U ^ 3) := by dsimp [C_v2A]; ring
          rw [hid]; exact mul_le_mul_of_nonneg_left hUpow h2_nn
        · dsimp [gB]; rw [lintegral_const_mul _ hmeas_max_v]
          have hb := lintegral_max_abs_one_rpow_neg_le_tail (by norm_num : (1 : ℝ) < 5 / 4)
          refine (show _ ≤ ENNReal.ofReal ((3 * tailCw1 + 2 * tailCw2) * U ^ (-(5 / 4 : ℝ))) *
            ENNReal.ofReal (2 + 4 / (1 - (2 : ℝ) ^ (1 - (5 / 4 : ℝ)))) by gcongr).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [C_vB]; ring
    _ ≤ ENNReal.ofReal ((C_v1A + C_v2A + C_vB + 1) * U ^ (-(5 / 4 : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ U ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg hU_pos.le _
        nlinarith

/-- **`5`-Piece `O(1 / L)` Tail Integral Bound for `omegaIntegrand` Outside `goodParamSet L`**. -/
private lemma setIntegral_omegaIntegrand_compl_goodParamSet_le :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ L : ℝ, 2 ≤ L →
      (∫ p in (goodParamSet L)ᶜ, omegaIntegrand p) ≤ C_tail / L := by
  obtain ⟨C_u, hCu_pos, hmid⟩ := lintegral_vw_omegaIntegrand_le_u (u := 0)
  obtain ⟨hCw1_nn, hCw2_nn⟩ := tailCw12_nonneg
  let C_m98 : ℝ := 2 + 4 / (1 - (2 : ℝ) ^ (1 - (9 / 8 : ℝ)))
  let C_m32 : ℝ := 2 + 4 / (1 - (2 : ℝ) ^ (1 - (3 / 2 : ℝ)))
  let C_b34 : ℝ := (2 : ℝ) ^ (1 + (3 / 4 : ℝ)) / (1 - (2 : ℝ) ^ ((3 / 4 : ℝ) - 1))
  have hCm98_pos : 0 < C_m98 := by
    dsimp [C_m98]
    have : (2 : ℝ) ^ (1 - (9 / 8 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact add_pos_of_pos_of_nonneg zero_lt_two (div_nonneg (by norm_num) (by linarith))
  have hCm32_pos : 0 < C_m32 := by
    dsimp [C_m32]
    have : (2 : ℝ) ^ (1 - (3 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact add_pos_of_pos_of_nonneg zero_lt_two (div_nonneg (by norm_num) (by linarith))
  have hCb34_pos : 0 < C_b34 := by
    dsimp [C_b34]
    have : (2 : ℝ) ^ ((3 / 4 : ℝ) - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    exact div_pos (by positivity) (by linarith)
  let C_tail : ℝ :=
    2 * (C_u * C_m98) + 8 * C_m32 + 2 * ((tailCw1 + tailCw2 + 1) * C_b34) + 8
  refine ⟨C_tail, by dsimp [C_tail]; positivity, fun L hL => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_two hL
  have hL_ge1 : 1 ≤ L := le_trans one_le_two hL
  have hmeas_om : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (omegaIntegrand p) :=
    ENNReal.measurable_ofReal.comp ((by unfold omegaDenom; fun_prop : Measurable omegaDenom).inv)
  -- Define the 5 covering pieces of `(goodParamSet L)ᶜ`
  let P₁ : Set (ℝ × ℝ × ℝ) := { p | L ^ 8 < |p.1| }
  let P₂ : Set (ℝ × ℝ × ℝ) := { p | L ^ 8 < |p.2.1| }
  let P₃ : Set (ℝ × ℝ × ℝ) := { p | |p.1| ≤ L ^ 8 ∧ |p.2.1| ≤ L ^ 8 ∧ L ^ 36 < |p.2.2| }
  let P₄ : Set (ℝ × ℝ × ℝ) := { p | |p.1| ≤ L ^ 8 ∧ |p.1 - p.2.1| ≤ (L ^ 40)⁻¹ }
  let P₅ : Set (ℝ × ℝ × ℝ) :=
    { p | |p.1| ≤ L ^ 8 ∧ |p.2.1| ≤ L ^ 8 ∧ (L ^ 40)⁻¹ ≤ |p.1 - p.2.1| ∧
        |p.2.2 - p.1 ^ 2| ≤ (L ^ 60)⁻¹ }
  have hm_u_le : MeasurableSet { p : ℝ × ℝ × ℝ | |p.1| ≤ L ^ 8 } :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hm_v_le : MeasurableSet { p : ℝ × ℝ × ℝ | |p.2.1| ≤ L ^ 8 } :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hm_w_gt : MeasurableSet { p : ℝ × ℝ × ℝ | L ^ 36 < |p.2.2| } :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hm_uv_le : MeasurableSet { p : ℝ × ℝ × ℝ | |p.1 - p.2.1| ≤ (L ^ 40)⁻¹ } :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hm_uv_ge : MeasurableSet { p : ℝ × ℝ × ℝ | (L ^ 40)⁻¹ ≤ |p.1 - p.2.1| } :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hm_wu_le : MeasurableSet { p : ℝ × ℝ × ℝ | |p.2.2 - p.1 ^ 2| ≤ (L ^ 60)⁻¹ } :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hP₁_m : MeasurableSet P₁ := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hP₂_m : MeasurableSet P₂ := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hP₃_m : MeasurableSet P₃ := hm_u_le.inter (hm_v_le.inter hm_w_gt)
  have hP₄_m : MeasurableSet P₄ := hm_u_le.inter hm_uv_le
  have hP₅_m : MeasurableSet P₅ := hm_u_le.inter (hm_v_le.inter (hm_uv_ge.inter hm_wu_le))
  -- Pointwise indicator covering `(goodParamSet L)ᶜ ⊆ P₁ ∪ P₂ ∪ P₃ ∪ P₄ ∪ P₅`
  have hcov : ∀ p : ℝ × ℝ × ℝ,
      (goodParamSet L)ᶜ.indicator (fun p => ENNReal.ofReal (omegaIntegrand p)) p ≤
        P₁.indicator (fun p => ENNReal.ofReal (omegaIntegrand p)) p +
        P₂.indicator (fun p => ENNReal.ofReal (omegaIntegrand p)) p +
        P₃.indicator (fun p => ENNReal.ofReal (omegaIntegrand p)) p +
        P₄.indicator (fun p => ENNReal.ofReal (omegaIntegrand p)) p +
        P₅.indicator (fun p => ENNReal.ofReal (omegaIntegrand p)) p := by
    intro p
    by_cases hp : p ∈ (goodParamSet L)ᶜ
    · rw [Set.indicator_of_mem hp]
      by_cases h1 : L ^ 8 < |p.1|
      · have hm : p ∈ P₁ := h1
        calc ENNReal.ofReal (omegaIntegrand p)
            = P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p :=
              (Set.indicator_of_mem hm (fun q => ENNReal.ofReal (omegaIntegrand q))).symm
          _ ≤ _ := le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
      · by_cases h2 : L ^ 8 < |p.2.1|
        · have hm : p ∈ P₂ := h2
          calc ENNReal.ofReal (omegaIntegrand p)
              = P₂.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p :=
                (Set.indicator_of_mem hm (fun q => ENNReal.ofReal (omegaIntegrand q))).symm
            _ ≤ _ := le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
        · by_cases h3 : L ^ 36 < |p.2.2|
          · have hm : p ∈ P₃ := ⟨not_lt.mp h1, not_lt.mp h2, h3⟩
            calc ENNReal.ofReal (omegaIntegrand p)
                = P₃.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p :=
                  (Set.indicator_of_mem hm (fun q => ENNReal.ofReal (omegaIntegrand q))).symm
              _ ≤ _ := le_add_self.trans (le_self_add.trans le_self_add)
          · by_cases h4 : |p.1 - p.2.1| < (L ^ 40)⁻¹
            · have hm : p ∈ P₄ := ⟨not_lt.mp h1, h4.le⟩
              calc ENNReal.ofReal (omegaIntegrand p)
                  = P₄.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p :=
                    (Set.indicator_of_mem hm (fun q => ENNReal.ofReal (omegaIntegrand q))).symm
                _ ≤ _ := le_add_self.trans le_self_add
            · have h5 : |p.2.2 - p.1 ^ 2| < (L ^ 60)⁻¹ := by
                by_contra hge
                exact hp ⟨not_lt.mp h1, not_lt.mp h2, not_lt.mp h3, not_lt.mp h4, not_lt.mp hge⟩
              have hm : p ∈ P₅ := ⟨not_lt.mp h1, not_lt.mp h2, not_lt.mp h4, h5.le⟩
              calc ENNReal.ofReal (omegaIntegrand p)
                  = P₅.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p :=
                    (Set.indicator_of_mem hm (fun q => ENNReal.ofReal (omegaIntegrand q))).symm
                _ ≤ _ := le_add_self
    · rw [Set.indicator_of_notMem hp]; exact bot_le
  -- Piece 1 bound (`L^8 < |u|`)
  have hbP₁ :
      (∫⁻ p : ℝ × ℝ × ℝ, P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p) ≤
        ENNReal.ofReal ((C_u * C_m98) / L) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmeas_om.indicator hP₁_m).aemeasurable]
    have hslice : ∀ u : ℝ,
        (∫⁻ vw : ℝ × ℝ, P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw)) ≤
          ENNReal.ofReal ((C_u / L) * (max |u| 1) ^ (-(9 / 8 : ℝ))) := by
      intro u
      by_cases hu : L ^ 8 < |u|
      · have heq : (fun vw : ℝ × ℝ =>
            P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw)) =
            fun vw : ℝ × ℝ => ENNReal.ofReal (omegaIntegrand (u, vw)) := by
          ext vw; exact Set.indicator_of_mem (show (u, vw) ∈ P₁ from hu) _
        rw [heq]
        refine (hmid u).trans (ENNReal.ofReal_le_ofReal ?_)
        set U := max |u| 1
        have hU_gt : L ^ 8 < U := lt_of_lt_of_le hu (le_max_left _ _)
        have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hpow : U ^ (-(5 / 4 : ℝ)) ≤ L⁻¹ * U ^ (-(9 / 8 : ℝ)) := by
          have hsplit : U ^ (-(5 / 4 : ℝ)) = U ^ (-(1 / 8 : ℝ)) * U ^ (-(9 / 8 : ℝ)) := by
            rw [← Real.rpow_add hU_pos]; norm_num
          have h18 : U ^ (-(1 / 8 : ℝ)) ≤ L⁻¹ := by
            have hL8_rpow : ((L ^ 8) : ℝ) ^ (-(1 / 8 : ℝ)) = L⁻¹ := by
              rw [← Real.rpow_natCast L 8, ← Real.rpow_mul hL_pos.le]
              have : ((8 : ℕ) : ℝ) * (-(1 / 8 : ℝ)) = -1 := by norm_num
              rw [this, Real.rpow_neg_one]
            rw [← hL8_rpow, Real.rpow_neg hU_pos.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) hU_gt.le (by norm_num))
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right h18 (Real.rpow_nonneg hU_pos.le _)
        calc C_u * U ^ (-(5 / 4 : ℝ))
            ≤ C_u * (L⁻¹ * U ^ (-(9 / 8 : ℝ))) := mul_le_mul_of_nonneg_left hpow hCu_pos.le
          _ = (C_u / L) * U ^ (-(9 / 8 : ℝ)) := by ring
      · have heq : (fun vw : ℝ × ℝ =>
            P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw)) = fun _ => 0 := by
          ext vw; exact Set.indicator_of_notMem (show (u, vw) ∉ P₁ from hu) _
        rw [heq, lintegral_zero]; exact bot_le
    calc (∫⁻ u : ℝ, ∫⁻ vw : ℝ × ℝ, P₁.indicator _ (u, vw))
        ≤ ∫⁻ u : ℝ, ENNReal.ofReal (C_u / L) * ENNReal.ofReal ((max |u| 1) ^ (-(9 / 8 : ℝ))) := by
          refine lintegral_mono fun u => (hslice u).trans_eq ?_
          exact ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (C_u / L) * ∫⁻ u : ℝ, ENNReal.ofReal ((max |u| 1) ^ (-(9 / 8 : ℝ))) :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal (C_u / L) * ENNReal.ofReal C_m98 := by
          have hb := lintegral_max_abs_one_rpow_neg_le_tail (by norm_num : (1 : ℝ) < 9 / 8)
          gcongr
      _ = ENNReal.ofReal ((C_u * C_m98) / L) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  -- Piece 2 bound (`L^8 < |v|`, identical to Piece 1 by `(u, v)` symmetry of `omegaIntegrand`)
  have hbP₂ :
      (∫⁻ p : ℝ × ℝ × ℝ, P₂.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p) ≤
        ENNReal.ofReal ((C_u * C_m98) / L) := by
    have hsym_om : ∀ u v w : ℝ, omegaIntegrand (u, (v, w)) = omegaIntegrand (v, (u, w)) := by
      intro u v w
      unfold omegaIntegrand omegaDenom; dsimp only
      rw [mul_comm (max |u| 1) (max |v| 1), abs_sub_comm u v, mul_comm u v]
    have heq :
        (∫⁻ p : ℝ × ℝ × ℝ, P₂.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p) =
        ∫⁻ p : ℝ × ℝ × ℝ, P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p := by
      rw [Measure.volume_eq_prod, lintegral_prod _ (hmeas_om.indicator hP₂_m).aemeasurable,
        lintegral_prod _ (hmeas_om.indicator hP₁_m).aemeasurable]
      have h1 : ∀ u : ℝ,
          (∫⁻ vw : ℝ × ℝ, P₂.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw)) =
          ∫⁻ v : ℝ, ∫⁻ w : ℝ,
            P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (v, (u, w)) := by
        intro u
        have hm : Measurable fun vw : ℝ × ℝ =>
            P₂.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw) :=
          (hmeas_om.indicator hP₂_m).comp (Measurable.prodMk (measurable_const (a := u)) measurable_id)
        rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
        congr 1; ext v; congr 1; ext w
        by_cases hv : L ^ 8 < |v|
        · rw [Set.indicator_of_mem (show (u, (v, w)) ∈ P₂ from hv),
            Set.indicator_of_mem (show (v, (u, w)) ∈ P₁ from hv), hsym_om u v w]
        · rw [Set.indicator_of_notMem (show (u, (v, w)) ∉ P₂ from hv),
            Set.indicator_of_notMem (show (v, (u, w)) ∉ P₁ from hv)]
      simp_rw [h1]
      have hswap_uv : Measurable fun uv : ℝ × ℝ =>
          ∫⁻ w : ℝ, P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (uv.2, (uv.1, w)) := by
        let φ : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun t => (t.1.2, (t.1.1, t.2))
        have hm : Measurable fun t : (ℝ × ℝ) × ℝ =>
            (hmeas_om.indicator hP₁_m |> fun _ =>
              P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (φ t)) :=
          (hmeas_om.indicator hP₁_m).comp (by dsimp [φ]; fun_prop : Continuous φ).measurable
        exact hm.lintegral_prod_right' (ν := (volume : Measure ℝ))
      rw [lintegral_lintegral_swap hswap_uv.aemeasurable]
      congr 1; ext v
      have hm : Measurable fun uw : ℝ × ℝ =>
          P₁.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (v, uw) :=
        (hmeas_om.indicator hP₁_m).comp (Measurable.prodMk (measurable_const (a := v)) measurable_id)
      rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
    rw [heq]; exact hbP₁
  -- Piece 3 bound (`|u|, |v| ≤ L^8 ∧ L^36 < |w|`)
  have hbP₃ :
      (∫⁻ p : ℝ × ℝ × ℝ, P₃.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p) ≤
        ENNReal.ofReal ((8 * C_m32) / L) := by
    have hpt3 : ∀ p : ℝ × ℝ × ℝ,
        P₃.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p ≤
          (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator (fun _ => (1 : ENNReal)) p.1 *
          ((Set.Icc (-(L ^ 8)) (L ^ 8)).indicator (fun _ => (1 : ENNReal)) p.2.1 *
            (ENNReal.ofReal (2 / L ^ 18) *
              ENNReal.ofReal ((max |p.2.2| 1) ^ (-(3 / 2 : ℝ))))) := by
      rintro ⟨u, v, w⟩
      by_cases hm : (u, (v, w)) ∈ P₃
      · obtain ⟨hu, hv, hw⟩ := hm
        rw [Set.indicator_of_mem (show (u, (v, w)) ∈ P₃ from ⟨hu, hv, hw⟩),
          Set.indicator_of_mem (show u ∈ Set.Icc (-(L ^ 8)) (L ^ 8) from abs_le.mp hu),
          Set.indicator_of_mem (show v ∈ Set.Icc (-(L ^ 8)) (L ^ 8) from abs_le.mp hv),
          one_mul, one_mul, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        set W := max |w| 1
        have hL36_ge1 : (1 : ℝ) ≤ L ^ 36 := one_le_pow₀ hL_ge1
        have hW_eq : W = |w| := max_eq_left (hL36_ge1.trans hw.le)
        have hW_pos : 0 < W := lt_of_le_of_lt (by positivity) (hW_eq ▸ hw)
        have huv_le : |u * v| ≤ |w| / 2 := by
          rw [abs_mul]
          have h16 : |u| * |v| ≤ L ^ 16 := by
            calc |u| * |v| ≤ L ^ 8 * L ^ 8 := mul_le_mul hu hv (abs_nonneg _) (by positivity)
              _ = L ^ 16 := by ring
          have h2_16 : 2 * L ^ 16 ≤ L ^ 36 := by
            calc 2 * L ^ 16 ≤ L * L ^ 16 := mul_le_mul_of_nonneg_right hL (by positivity)
              _ = L ^ 17 := by ring
              _ ≤ L ^ 36 := pow_le_pow_right₀ hL_ge1 (by omega)
          linarith
        have hd2_ge : W / 2 ≤ |u * v - w| := by
          have htri : |w| - |u * v| ≤ |u * v - w| := by
            have h1 := abs_add_le (w - u * v) (u * v)
            rw [sub_add_cancel, abs_sub_comm] at h1; linarith
          rw [hW_eq]; linarith
        have hD_ge : W ^ 2 / 2 ≤ omegaDenom (u, (v, w)) := by
          unfold omegaDenom; dsimp only
          have hU1 : 1 ≤ max |u| 1 := le_max_right _ _
          have hV1 : 1 ≤ max |v| 1 := le_max_right _ _
          have hm_ge : W / 2 ≤ max (|u - v| * W) |u * v - w| :=
            hd2_ge.trans (le_max_right _ _)
          calc W ^ 2 / 2 = 1 * 1 * W * (W / 2) := by ring
            _ ≤ max |u| 1 * max |v| 1 * W * max (|u - v| * W) |u * v - w| :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_right (mul_le_mul hU1 hV1 zero_le_one (by positivity)) hW_pos.le)
                  hm_ge (by positivity) (by positivity)
        have hinv1 : omegaIntegrand (u, (v, w)) ≤ 2 / W ^ 2 := by
          unfold omegaIntegrand
          calc (omegaDenom (u, (v, w)))⁻¹ ≤ (W ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hD_ge
            _ = 2 / W ^ 2 := by field_simp [hW_pos.ne']
        refine hinv1.trans ?_
        have hW_rpow : L ^ 18 * W ^ (3 / 2 : ℝ) ≤ W ^ 2 := by
          have hW_gt : L ^ 36 < W := hW_eq ▸ hw
          have h1 : L ^ 18 ≤ W ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) hW_pos.le]
            calc (L ^ 18) ^ 2 = L ^ 36 := by ring
              _ ≤ W := hW_gt.le
          calc L ^ 18 * W ^ (3 / 2 : ℝ)
              ≤ W ^ (1 / 2 : ℝ) * W ^ (3 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hW_pos.le _)
            _ = W ^ ((1 / 2 : ℝ) + (3 / 2 : ℝ)) := (Real.rpow_add hW_pos _ _).symm
            _ = W ^ (2 : ℕ) := by norm_num
        rw [Real.rpow_neg hW_pos.le, ← div_eq_mul_inv, div_div,
          div_le_div_iff_of_pos_left zero_lt_two (by positivity) (by positivity)]
        exact hW_rpow
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    have hIcc_vol :
        (∫⁻ x : ℝ, (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator (fun _ => (1 : ENNReal)) x) =
          ENNReal.ofReal (2 * L ^ 8) := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
      congr 1; ring
    calc (∫⁻ p : ℝ × ℝ × ℝ, P₃.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p)
        ≤ ∫⁻ p : ℝ × ℝ × ℝ,
            (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator (fun _ => (1 : ENNReal)) p.1 *
            ((Set.Icc (-(L ^ 8)) (L ^ 8)).indicator (fun _ => (1 : ENNReal)) p.2.1 *
              (ENNReal.ofReal (2 / L ^ 18) *
                ENNReal.ofReal ((max |p.2.2| 1) ^ (-(3 / 2 : ℝ))))) := lintegral_mono hpt3
      _ = ENNReal.ofReal (2 * L ^ 8) *
            (ENNReal.ofReal (2 * L ^ 8) *
              (ENNReal.ofReal (2 / L ^ 18) *
                ∫⁻ w : ℝ, ENNReal.ofReal ((max |w| 1) ^ (-(3 / 2 : ℝ))))) := by
          have hm1 : Measurable fun x : ℝ =>
              (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator (fun _ => (1 : ENNReal)) x :=
            measurable_const.indicator measurableSet_Icc
          have hm2 : Measurable fun w : ℝ =>
              ENNReal.ofReal (2 / L ^ 18) * ENNReal.ofReal ((max |w| 1) ^ (-(3 / 2 : ℝ))) := by
            fun_prop
          have hm_vw : Measurable fun vw : ℝ × ℝ =>
              (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator (fun _ => (1 : ENNReal)) vw.1 *
                (ENNReal.ofReal (2 / L ^ 18) *
                  ENNReal.ofReal ((max |vw.2| 1) ^ (-(3 / 2 : ℝ)))) :=
            (hm1.comp measurable_fst).mul (hm2.comp measurable_snd)
          rw [Measure.volume_eq_prod ℝ (ℝ × ℝ),
            lintegral_prod_mul hm1.aemeasurable hm_vw.aemeasurable,
            Measure.volume_eq_prod ℝ ℝ,
            lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable,
            lintegral_const_mul _ (by fun_prop), hIcc_vol]
      _ ≤ ENNReal.ofReal (2 * L ^ 8) *
            (ENNReal.ofReal (2 * L ^ 8) *
              (ENNReal.ofReal (2 / L ^ 18) * ENNReal.ofReal C_m32)) := by
          have hb := lintegral_max_abs_one_rpow_neg_le_tail (by norm_num : (1 : ℝ) < 3 / 2)
          gcongr
      _ ≤ ENNReal.ofReal ((8 * C_m32) / L) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have heq : (2 * L ^ 8) * ((2 * L ^ 8) * ((2 / L ^ 18) * C_m32)) =
              (8 * C_m32) / L ^ 2 := by
            field_simp [hL_pos.ne']; norm_num
          rw [heq]
          refine div_le_div_of_nonneg_left (by positivity) hL_pos ?_
          nlinarith
  -- Piece 4 bound (`|u| ≤ L^8 ∧ |u - v| ≤ (L^40)⁻¹`)
  have hbP₄ :
      (∫⁻ p : ℝ × ℝ × ℝ, P₄.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p) ≤
        ENNReal.ofReal ((2 * ((tailCw1 + tailCw2 + 1) * C_b34)) / L) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmeas_om.indicator hP₄_m).aemeasurable]
    let R : ℝ := (L ^ 40)⁻¹
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR_le1 : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL_ge1)
    have hslice_u : ∀ u : ℝ,
        (∫⁻ vw : ℝ × ℝ, P₄.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw)) ≤
          (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator
            (fun _ => ENNReal.ofReal (((tailCw1 + tailCw2 + 1) * C_b34) / L ^ 10)) u := by
      intro u
      by_cases hu : |u| ≤ L ^ 8
      · rw [Set.indicator_of_mem (show u ∈ Set.Icc (-(L ^ 8)) (L ^ 8) from abs_le.mp hu)]
        have hm_u : Measurable fun vw : ℝ × ℝ =>
            P₄.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw) :=
          (hmeas_om.indicator hP₄_m).comp (Measurable.prodMk (measurable_const (a := u)) measurable_id)
        rw [Measure.volume_eq_prod, lintegral_prod _ hm_u.aemeasurable]
        have hae_v : ∀ᵐ v : ℝ ∂volume, v ≠ u := by
          rw [ae_iff]
          have : {v : ℝ | ¬ v ≠ u} = {u} := by ext v; simp
          rw [this, Real.volume_singleton]
        have hpt_v : ∀ᵐ v : ℝ ∂volume,
            (∫⁻ w : ℝ, P₄.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, (v, w))) ≤
              ENNReal.ofReal (tailCw1 + tailCw2 + 1) *
                (Set.Icc (u - R) (u + R)).indicator
                  (fun v => ENNReal.ofReal (|v - u| ^ (-(3 / 4 : ℝ)))) v := by
          filter_upwards [hae_v] with v hvu
          by_cases hvu_le : |u - v| ≤ R
          · have hv_mem : v ∈ Set.Icc (u - R) (u + R) := by
              have : |v - u| ≤ R := by rwa [abs_sub_comm]
              obtain ⟨hl, hr⟩ := abs_le.mp this
              exact ⟨by linarith, by linarith⟩
            have heq_w : (fun w : ℝ =>
                P₄.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, (v, w))) =
                fun w : ℝ => ENNReal.ofReal (omegaIntegrand (u, (v, w))) := by
              ext w; exact Set.indicator_of_mem (show (u, (v, w)) ∈ P₄ from ⟨hu, hvu_le⟩) _
            rw [heq_w, Set.indicator_of_mem hv_mem]
            refine (lintegral_w_omegaIntegrand_le_tailKuv hvu).trans ?_
            unfold tailKuv; dsimp only
            have hδ_pos : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr hvu)
            have hδ_le1 : |v - u| ≤ 1 := by rw [abs_sub_comm]; exact hvu_le.trans hR_le1
            have hsym : |u - v| = |v - u| := abs_sub_comm u v
            have hden1 : (1 : ℝ) ≤ max |u| 1 * max |v| 1 * max |u * v| 1 :=
              one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))
                (le_max_right _ _)
            have hden2 : (1 : ℝ) ≤ max |u| 1 * max |v| 1 * (max |u * v| 1) ^ (1 / 2 : ℝ) :=
              one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))
                (Real.one_le_rpow (le_max_right _ _) (by norm_num))
            have hb1 : tailCw1 / (max |u| 1 * max |v| 1 * max |u * v| 1 * |u - v| ^ (3 / 4 : ℝ)) ≤
                tailCw1 * |v - u| ^ (-(3 / 4 : ℝ)) := by
              rw [hsym, Real.rpow_neg hδ_pos.le, ← div_eq_mul_inv]
              by_cases hc0 : tailCw1 = 0
              · simp [hc0]
              · have hc_pos : 0 < tailCw1 := lt_of_le_of_ne hCw1_nn (Ne.symm hc0)
                rw [div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)]
                nlinarith [Real.rpow_pos_of_pos hδ_pos (3 / 4 : ℝ)]
            have hb2 : tailCw2 / (max |u| 1 * max |v| 1 * (max |u * v| 1) ^ (1 / 2 : ℝ) *
                  |u - v| ^ (1 / 2 : ℝ)) ≤
                tailCw2 * |v - u| ^ (-(3 / 4 : ℝ)) := by
              have hrpow_cmp : |v - u| ^ (3 / 4 : ℝ) ≤ |v - u| ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by norm_num)
              rw [hsym, Real.rpow_neg hδ_pos.le, ← div_eq_mul_inv]
              by_cases hc0 : tailCw2 = 0
              · simp [hc0]
              · have hc_pos : 0 < tailCw2 := lt_of_le_of_ne hCw2_nn (Ne.symm hc0)
                rw [div_le_div_iff_of_pos_left hc_pos (by positivity) (by positivity)]
                nlinarith [Real.rpow_pos_of_pos hδ_pos (1 / 2 : ℝ)]
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine (add_le_add (ENNReal.ofReal_le_ofReal hb1) (ENNReal.ofReal_le_ofReal hb2)).trans ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have : 0 ≤ |v - u| ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hδ_pos.le _
            nlinarith
          · have heq_w : (fun w : ℝ =>
                P₄.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, (v, w))) = fun _ => 0 := by
              ext w; exact Set.indicator_of_notMem (fun hm => hvu_le hm.2) _
            rw [heq_w, lintegral_zero]; exact bot_le
        have hmeas_ind : Measurable fun v : ℝ =>
            (Set.Icc (u - R) (u + R)).indicator
              (fun v => ENNReal.ofReal (|v - u| ^ (-(3 / 4 : ℝ)))) v :=
          (by fun_prop : Measurable fun v : ℝ =>
            ENNReal.ofReal (|v - u| ^ (-(3 / 4 : ℝ)))).indicator measurableSet_Icc
        calc (∫⁻ v : ℝ, ∫⁻ w : ℝ, P₄.indicator _ (u, (v, w)))
            ≤ ∫⁻ v : ℝ, ENNReal.ofReal (tailCw1 + tailCw2 + 1) *
                (Set.Icc (u - R) (u + R)).indicator
                  (fun v => ENNReal.ofReal (|v - u| ^ (-(3 / 4 : ℝ)))) v := lintegral_mono_ae hpt_v
          _ = ENNReal.ofReal (tailCw1 + tailCw2 + 1) *
                ∫⁻ v : ℝ, (Set.Icc (u - R) (u + R)).indicator
                  (fun v => ENNReal.ofReal (|v - u| ^ (-(3 / 4 : ℝ)))) v :=
              lintegral_const_mul _ hmeas_ind
          _ ≤ ENNReal.ofReal (tailCw1 + tailCw2 + 1) *
                ENNReal.ofReal (C_b34 * R ^ (1 - (3 / 4 : ℝ))) := by
              have hb := lintegral_rpow_neg_ball_le_tail (by norm_num : (0 : ℝ) < 3 / 4)
                (by norm_num : (3 / 4 : ℝ) < 1) u hR_pos
              gcongr
          _ = ENNReal.ofReal (((tailCw1 + tailCw2 + 1) * C_b34) / L ^ 10) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hR14 : R ^ (1 - (3 / 4 : ℝ)) = (L ^ 10)⁻¹ := by
                dsimp [R]
                rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
                  Real.inv_rpow (by positivity), ← Real.rpow_natCast L 40,
                  ← Real.rpow_mul hL_pos.le,
                  show ((40 : ℕ) : ℝ) * (1 / 4 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
              rw [hR14]; ring
      · rw [Set.indicator_of_notMem (show u ∉ Set.Icc (-(L ^ 8)) (L ^ 8) from
            fun hm => hu (abs_le.mpr hm))]
        have heq : (fun vw : ℝ × ℝ =>
            P₄.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw)) = fun _ => 0 := by
          ext vw; exact Set.indicator_of_notMem (fun hm => hu hm.1) _
        rw [heq, lintegral_zero]
    calc (∫⁻ u : ℝ, ∫⁻ vw : ℝ × ℝ, P₄.indicator _ (u, vw))
        ≤ ∫⁻ u : ℝ, (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator
            (fun _ => ENNReal.ofReal (((tailCw1 + tailCw2 + 1) * C_b34) / L ^ 10)) u :=
          lintegral_mono hslice_u
      _ = ENNReal.ofReal (((tailCw1 + tailCw2 + 1) * C_b34) / L ^ 10) *
            ENNReal.ofReal (2 * L ^ 8) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
          congr 2; ring
      _ ≤ ENNReal.ofReal ((2 * ((tailCw1 + tailCw2 + 1) * C_b34)) / L) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have heq : (((tailCw1 + tailCw2 + 1) * C_b34) / L ^ 10) * (2 * L ^ 8) =
              (2 * ((tailCw1 + tailCw2 + 1) * C_b34)) / L ^ 2 := by
            field_simp [hL_pos.ne']
          rw [heq]
          refine div_le_div_of_nonneg_left (by positivity) hL_pos ?_
          nlinarith
  -- Piece 5 bound (`|u|, |v| ≤ L^8 ∧ (L^40)⁻¹ ≤ |u - v| ∧ |w - u²| ≤ (L^60)⁻¹`)
  have hbP₅ :
      (∫⁻ p : ℝ × ℝ × ℝ, P₅.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) p) ≤
        ENNReal.ofReal (8 / L) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hmeas_om.indicator hP₅_m).aemeasurable]
    have hslice_u : ∀ u : ℝ,
        (∫⁻ vw : ℝ × ℝ, P₅.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw)) ≤
          (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator
            (fun _ => ENNReal.ofReal (4 / L ^ 12)) u := by
      intro u
      by_cases hu : |u| ≤ L ^ 8
      · rw [Set.indicator_of_mem (show u ∈ Set.Icc (-(L ^ 8)) (L ^ 8) from abs_le.mp hu)]
        have hm_u : Measurable fun vw : ℝ × ℝ =>
            P₅.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw) :=
          (hmeas_om.indicator hP₅_m).comp (Measurable.prodMk (measurable_const (a := u)) measurable_id)
        rw [Measure.volume_eq_prod, lintegral_prod _ hm_u.aemeasurable]
        have hslice_v : ∀ v : ℝ,
            (∫⁻ w : ℝ, P₅.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, (v, w))) ≤
              (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator
                (fun _ => ENNReal.ofReal (2 / L ^ 20)) v := by
          intro v
          by_cases hv : |v| ≤ L ^ 8
          · rw [Set.indicator_of_mem (show v ∈ Set.Icc (-(L ^ 8)) (L ^ 8) from abs_le.mp hv)]
            have hpt_w : ∀ w : ℝ,
                P₅.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, (v, w)) ≤
                  (Set.Icc (u ^ 2 - (L ^ 60)⁻¹) (u ^ 2 + (L ^ 60)⁻¹)).indicator
                    (fun _ => ENNReal.ofReal (L ^ 40)) w := by
              intro w
              by_cases h5 : (u, (v, w)) ∈ P₅
              · obtain ⟨hu5, hv5, hd1, hds⟩ := h5
                have hw_mem : w ∈ Set.Icc (u ^ 2 - (L ^ 60)⁻¹) (u ^ 2 + (L ^ 60)⁻¹) := by
                  obtain ⟨hl, hr⟩ := abs_le.mp hds
                  exact ⟨by linarith, by linarith⟩
                rw [Set.indicator_of_mem (show (u, (v, w)) ∈ P₅ from ⟨hu5, hv5, hd1, hds⟩),
                  Set.indicator_of_mem hw_mem]
                apply ENNReal.ofReal_le_ofReal
                have hD_ge : (L ^ 40)⁻¹ ≤ omegaDenom (u, (v, w)) := by
                  unfold omegaDenom; dsimp only
                  have h1 : (1 : ℝ) ≤ max |u| 1 * max |v| 1 * max |w| 1 :=
                    one_le_mul_of_one_le_of_one_le
                      (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _))
                      (le_max_right _ _)
                  have h2 : (L ^ 40)⁻¹ ≤ max (|u - v| * max |w| 1) |u * v - w| := by
                    calc (L ^ 40)⁻¹ ≤ |u - v| * 1 := by rw [mul_one]; exact hd1
                      _ ≤ |u - v| * max |w| 1 :=
                          mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
                      _ ≤ max (|u - v| * max |w| 1) |u * v - w| := le_max_left _ _
                  calc (L ^ 40)⁻¹ = 1 * (L ^ 40)⁻¹ := (one_mul _).symm
                    _ ≤ (max |u| 1 * max |v| 1 * max |w| 1) *
                          max (|u - v| * max |w| 1) |u * v - w| :=
                        mul_le_mul h1 h2 (by positivity) (by positivity)
                unfold omegaIntegrand
                calc (omegaDenom (u, (v, w)))⁻¹ ≤ ((L ^ 40)⁻¹)⁻¹ :=
                      inv_anti₀ (by positivity) hD_ge
                  _ = L ^ 40 := inv_inv _
              · rw [Set.indicator_of_notMem h5]; exact bot_le
            calc (∫⁻ w : ℝ, P₅.indicator _ (u, (v, w)))
                ≤ ∫⁻ w : ℝ, (Set.Icc (u ^ 2 - (L ^ 60)⁻¹) (u ^ 2 + (L ^ 60)⁻¹)).indicator
                    (fun _ => ENNReal.ofReal (L ^ 40)) w := lintegral_mono hpt_w
              _ = ENNReal.ofReal (L ^ 40) * ENNReal.ofReal (2 * (L ^ 60)⁻¹) := by
                  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
                  congr 2; ring
              _ = ENNReal.ofReal (2 / L ^ 20) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1; field_simp [hL_pos.ne']
          · rw [Set.indicator_of_notMem (show v ∉ Set.Icc (-(L ^ 8)) (L ^ 8) from
                fun hm => hv (abs_le.mpr hm))]
            have heq : (fun w : ℝ =>
                P₅.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, (v, w))) =
                fun _ => 0 := by
              ext w; exact Set.indicator_of_notMem (fun hm => hv hm.2.1) _
            rw [heq, lintegral_zero]
        calc (∫⁻ v : ℝ, ∫⁻ w : ℝ, P₅.indicator _ (u, (v, w)))
            ≤ ∫⁻ v : ℝ, (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator
                (fun _ => ENNReal.ofReal (2 / L ^ 20)) v := lintegral_mono hslice_v
          _ = ENNReal.ofReal (2 / L ^ 20) * ENNReal.ofReal (2 * L ^ 8) := by
              rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
              congr 2; ring
          _ = ENNReal.ofReal (4 / L ^ 12) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hL_pos.ne']; norm_num
      · rw [Set.indicator_of_notMem (show u ∉ Set.Icc (-(L ^ 8)) (L ^ 8) from
            fun hm => hu (abs_le.mpr hm))]
        have heq : (fun vw : ℝ × ℝ =>
            P₅.indicator (fun q => ENNReal.ofReal (omegaIntegrand q)) (u, vw)) = fun _ => 0 := by
          ext vw; exact Set.indicator_of_notMem (fun hm => hu hm.1) _
        rw [heq, lintegral_zero]
    calc (∫⁻ u : ℝ, ∫⁻ vw : ℝ × ℝ, P₅.indicator _ (u, vw))
        ≤ ∫⁻ u : ℝ, (Set.Icc (-(L ^ 8)) (L ^ 8)).indicator
            (fun _ => ENNReal.ofReal (4 / L ^ 12)) u := lintegral_mono hslice_u
      _ = ENNReal.ofReal (4 / L ^ 12) * ENNReal.ofReal (2 * L ^ 8) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
          congr 2; ring
      _ ≤ ENNReal.ofReal (8 / L) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have heq : (4 / L ^ 12) * (2 * L ^ 8) = 8 / L ^ 4 := by
            field_simp [hL_pos.ne']; norm_num
          rw [heq]
          refine div_le_div_of_nonneg_left (by norm_num) hL_pos ?_
          calc L = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 4 := pow_le_pow_right₀ hL_ge1 (by omega)
  -- Sum all 5 pieces and convert `lintegral` back to `setIntegral`
  let f_om (q : ℝ × ℝ × ℝ) : ENNReal := ENNReal.ofReal (omegaIntegrand q)
  have hm1 : Measurable (P₁.indicator f_om) := hmeas_om.indicator hP₁_m
  have hm2 : Measurable (P₂.indicator f_om) := hmeas_om.indicator hP₂_m
  have hm3 : Measurable (P₃.indicator f_om) := hmeas_om.indicator hP₃_m
  have hm4 : Measurable (P₄.indicator f_om) := hmeas_om.indicator hP₄_m
  have htot_enn :
      (∫⁻ p in (goodParamSet L)ᶜ, ENNReal.ofReal (omegaIntegrand p)) ≤
        ENNReal.ofReal (C_tail / L) := by
    rw [← lintegral_indicator (measurableSet_goodParamSet L).compl]
    calc (∫⁻ p : ℝ × ℝ × ℝ, (goodParamSet L)ᶜ.indicator f_om p)
        ≤ ∫⁻ p : ℝ × ℝ × ℝ,
            (P₁.indicator f_om p + (P₂.indicator f_om p + (P₃.indicator f_om p +
              (P₄.indicator f_om p + P₅.indicator f_om p)))) := by
          refine lintegral_mono fun p => (hcov p).trans_eq ?_
          simp only [f_om, add_assoc]
      _ = (∫⁻ p, P₁.indicator f_om p) + (∫⁻ p, P₂.indicator f_om p) +
            (∫⁻ p, P₃.indicator f_om p) + (∫⁻ p, P₄.indicator f_om p) +
            (∫⁻ p, P₅.indicator f_om p) := by
          rw [lintegral_add_left hm1, lintegral_add_left hm2,
            lintegral_add_left hm3, lintegral_add_left hm4]
          simp only [add_assoc]
      _ ≤ ENNReal.ofReal ((C_u * C_m98) / L) + ENNReal.ofReal ((C_u * C_m98) / L) +
            ENNReal.ofReal ((8 * C_m32) / L) +
            ENNReal.ofReal ((2 * ((tailCw1 + tailCw2 + 1) * C_b34)) / L) +
            ENNReal.ofReal (8 / L) :=
          add_le_add (add_le_add (add_le_add (add_le_add hbP₁ hbP₂) hbP₃) hbP₄) hbP₅
      _ = ENNReal.ofReal (C_tail / L) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp [C_tail]; ring
  have hofReal_int :
      ENNReal.ofReal (∫ p in (goodParamSet L)ᶜ, omegaIntegrand p) =
        ∫⁻ p in (goodParamSet L)ᶜ, ENNReal.ofReal (omegaIntegrand p) :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      integrable_omegaIntegrand.integrableOn
      (Eventually.of_forall omegaIntegrand_nonneg)
  rw [← hofReal_int] at htot_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [C_tail]; positivity)).mp htot_enn


/-! ### Section 4: Logarithmic Scale Substitution and Perturbed Effective-Cone Evaluation -/

/-- Logarithmic substitution `t = B ^ s` on `Set.Ioc (B ^ s₁) (B ^ s₂)` (`B > 1`), automatically
handling `s₂ < s₁` via `min s₁ s₂`. -/
private lemma lintegral_Ioc_rpow_div_min {B : ℝ} (hB : 1 < B) (s₁ s₂ : ℝ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ s, 0 ≤ g s) :
    (∫⁻ t in Set.Ioc (B ^ s₁) (B ^ s₂),
      ENNReal.ofReal (g (Real.log t / Real.log B) / t)) =
      ENNReal.ofReal (Real.log B * ∫ s in (min s₁ s₂)..s₂, g s) := by
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := Real.log_pos hB
  by_cases hs : s₁ ≤ s₂
  · rw [min_eq_left hs]
    have hBs_le : B ^ s₁ ≤ B ^ s₂ := Real.rpow_le_rpow_of_exponent_le hB.le hs
    have hBs1_pos : 0 < B ^ s₁ := Real.rpow_pos_of_pos hB_pos s₁
    let f (t : ℝ) : ℝ := g (Real.log t / L) / t
    have hf_contOn : ContinuousOn f (Set.Icc (B ^ s₁) (B ^ s₂)) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hBs1_pos ht.1
      have hc1 : ContinuousAt (fun x : ℝ => g (Real.log x / L)) t :=
        hg_cont.continuousAt.comp ((Real.continuousAt_log ht_pos.ne').div_const L)
      exact (hc1.div continuousAt_id ht_pos.ne').continuousWithinAt
    have hf_intOn : IntegrableOn f (Set.Ioc (B ^ s₁) (B ^ s₂)) volume :=
      hf_contOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hf_ae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (B ^ s₁) (B ^ s₂))] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (hg_nn _) (lt_trans hBs1_pos ht.1).le
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_intOn hf_ae_nn,
      ← intervalIntegral.integral_of_le hBs_le]
    congr 1
    let φ (s : ℝ) : ℝ := Real.exp (L * s)
    let φ' (s : ℝ) : ℝ := Real.exp (L * s) * L
    have hφ_eq : ∀ s : ℝ, φ s = B ^ s := fun s => by
      dsimp [φ, L]; rw [Real.rpow_def_of_pos hB_pos]
    have hφ_deriv : ∀ s ∈ Set.uIcc s₁ s₂, HasDerivAt φ (φ' s) s := fun s _ => by
      have hd := ((hasDerivAt_id s).const_mul L).exp
      simpa [φ, φ', mul_one] using hd
    have hφ'_cont : ContinuousOn φ' (Set.uIcc s₁ s₂) :=
      (by dsimp [φ']; fun_prop : Continuous φ').continuousOn
    let f_tot (t : ℝ) : ℝ := g (Real.log (max t (B ^ s₁)) / L) / max t (B ^ s₁)
    have hmax_ne : ∀ t : ℝ, max t (B ^ s₁) ≠ 0 :=
      fun t => (lt_of_lt_of_le hBs1_pos (le_max_right _ _)).ne'
    have hlog_max : Continuous (fun t : ℝ => Real.log (max t (B ^ s₁))) :=
      Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) hmax_ne
    have hf_tot_cont : Continuous f_tot :=
      (hg_cont.comp (hlog_max.div_const L)).div (continuous_id.max continuous_const) hmax_ne
    have hf_eq_ftot : Set.EqOn f f_tot (Set.uIcc (B ^ s₁) (B ^ s₂)) := by
      intro t ht
      rw [Set.uIcc_of_le hBs_le] at ht
      dsimp [f, f_tot]
      rw [max_eq_left ht.1]
    have hcomp := intervalIntegral.integral_comp_mul_deriv hφ_deriv hφ'_cont hf_tot_cont
    rw [hφ_eq s₁, hφ_eq s₂] at hcomp
    rw [intervalIntegral.integral_congr hf_eq_ftot, ← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs_mem => ?_
    rw [Set.uIcc_of_le hs] at hs_mem
    have hφ_ge : B ^ s₁ ≤ φ s := by
      rw [hφ_eq]; exact Real.rpow_le_rpow_of_exponent_le hB.le hs_mem.1
    dsimp [f_tot]
    rw [max_eq_left hφ_ge]
    dsimp [φ, φ']
    have hexp_ne : Real.exp (L * s) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.log_exp, mul_div_cancel_left₀ s hL_pos.ne']
    field_simp [hexp_ne]
  · push Not at hs
    rw [min_eq_right hs.le, intervalIntegral.integral_same, mul_zero, ENNReal.ofReal_zero]
    have hBs_gt : B ^ s₂ < B ^ s₁ := Real.rpow_lt_rpow_of_exponent_lt hB hs
    rw [Set.Ioc_eq_empty (not_lt.mpr hBs_gt.le), Measure.restrict_empty, lintegral_zero_measure]

/-- Continuity of a parametric interval integral `a ↦ ∫ b in (u a)..1, G (a, b)` with continuous
variable lower endpoint `u` and jointly continuous integrand `G`. -/
private lemma continuous_intervalIntegral_varLower {G : ℝ × ℝ → ℝ} (hG : Continuous G)
    {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (fun a : ℝ => ∫ b in (u a)..(1 : ℝ), G (a, b)) := by
  have heq : (fun a : ℝ => ∫ b in (u a)..(1 : ℝ), G (a, b)) =
      fun a : ℝ => ∫ t in (0 : ℝ)..(1 : ℝ), G (a, u a + t * (1 - u a)) * (1 - u a) := by
    ext a
    let ψ (t : ℝ) : ℝ := u a + t * (1 - u a)
    let ψ' (_ : ℝ) : ℝ := 1 - u a
    have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ => by
      have hd := ((hasDerivAt_id t).mul_const (1 - u a)).const_add (u a)
      simpa [ψ, ψ', one_mul] using hd
    have hψ'_cont : ContinuousOn ψ' (Set.uIcc (0 : ℝ) 1) := continuousOn_const
    have hGa_cont : Continuous (fun b : ℝ => G (a, b)) :=
      hG.comp (continuous_const.prodMk continuous_id)
    have hcomp := intervalIntegral.integral_comp_mul_deriv hψ_deriv hψ'_cont hGa_cont
    have h0 : ψ 0 = u a := by dsimp [ψ]; ring
    have h1 : ψ 1 = 1 := by dsimp [ψ]; ring
    rw [h0, h1] at hcomp
    exact hcomp.symm
  rw [heq]
  have hH_cont : Continuous (fun p : ℝ × ℝ => G (p.1, u p.1 + p.2 * (1 - u p.1)) * (1 - u p.1)) :=
    by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH_cont 0 1

private lemma abs_intervalIntegral_le_of_le {u v : ℝ} (M : ℝ) (huv : u ≤ v)
    {h : ℝ → ℝ} (hh : Continuous h) (hb : ∀ x ∈ Set.Icc u v, |h x| ≤ M) :
    |∫ x in u..v, h x| ≤ M * (v - u) := by
  rw [abs_le]
  constructor
  · have h1 := intervalIntegral.integral_mono_on huv
      (intervalIntegrable_const (μ := volume) (c := -M)) (hh.intervalIntegrable u v)
      (fun x hx => (abs_le.mp (hb x hx)).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  · have h2 := intervalIntegral.integral_mono_on huv
      (hh.intervalIntegrable u v) (intervalIntegrable_const (μ := volume) (c := M))
      (fun x hx => (abs_le.mp (hb x hx)).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith

private lemma abs_log_div_le_of_pow_bounds {L x : ℝ} (N : ℕ) (hL : 2 ≤ L)
    (hlo : (L ^ N)⁻¹ ≤ x) (hhi : x ≤ L ^ N) :
    |Real.log x / L| ≤ (N : ℝ) * Real.log L / L := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_two hL
  have hLN_pos : 0 < L ^ N := pow_pos hL_pos N
  have hx_pos : 0 < x := lt_of_lt_of_le (inv_pos.mpr hLN_pos) hlo
  have hlog_lo : -((N : ℝ) * Real.log L) ≤ Real.log x := by
    have h := Real.log_le_log (inv_pos.mpr hLN_pos) hlo
    rwa [Real.log_inv, Real.log_pow] at h
  have hlog_hi : Real.log x ≤ (N : ℝ) * Real.log L := by
    have h := Real.log_le_log hx_pos hhi
    rwa [Real.log_pow] at h
  rw [abs_div, abs_of_pos hL_pos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hlog_lo, hlog_hi⟩) hL_pos.le

private lemma log_min_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log (min u v) = min (Real.log u) (Real.log v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hu h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hv h)]

private lemma log_max_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log (max u v) = max (Real.log u) (Real.log v) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hu h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hv h)]

/-- Perturbed normalized cone thickness in logarithmic variables `(a, b) = (log X / L, log Y / L)`. -/
private def g_pert (c₁ c₂ c₃ a b : ℝ) : ℝ :=
  max 0 (min (a + b + c₁) (1 + 2 * a - 2 * b + c₂) - max 0 (2 * a + 2 * b - 1 + c₃))

private lemma g_pert_nonneg (c₁ c₂ c₃ a b : ℝ) : 0 ≤ g_pert c₁ c₂ c₃ a b :=
  le_max_left 0 _

private lemma continuous_g_pert (c₁ c₂ c₃ : ℝ) :
    Continuous (fun p : ℝ × ℝ => g_pert c₁ c₂ c₃ p.1 p.2) := by
  unfold g_pert; fun_prop

private lemma g_pert_zero_eq_zero_of_half_le {a b : ℝ} (hb : (1 / 2 : ℝ) ≤ b) :
    g_pert 0 0 0 a b = 0 := by
  unfold g_pert
  simp only [add_zero]
  have h1 : min (a + b) (1 + 2 * a - 2 * b) ≤ 1 + 2 * a - 2 * b := min_le_right _ _
  have h2 : 2 * a + 2 * b - 1 ≤ max 0 (2 * a + 2 * b - 1) := le_max_right _ _
  exact max_eq_left (by linarith)

private lemma g_pert_zero_eq_foldedConeThickness {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    g_pert 0 0 0 a b = foldedConeThickness a b := by
  by_cases hb : b ≤ (1 / 2 : ℝ)
  · have hnn := foldedConeThickness_nonneg ha b
    unfold foldedConeThickness at hnn ⊢
    have hcond : a ≤ b ∧ b ≤ (1 / 2 : ℝ) := ⟨hab, hb⟩
    simp only [hcond, and_self, ↓reduceIte] at hnn ⊢
    unfold g_pert
    simp only [add_zero]
    exact max_eq_right hnn
  · push Not at hb
    rw [g_pert_zero_eq_zero_of_half_le hb.le]
    unfold foldedConeThickness
    have hcond : ¬(a ≤ b ∧ b ≤ (1 / 2 : ℝ)) := fun h => hb.not_ge h.2
    simp only [hcond, ↓reduceIte]

private lemma g_pert_zero_le_two {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    g_pert 0 0 0 a b ≤ 2 := by
  unfold g_pert
  simp only [add_zero]
  refine max_le (by norm_num) ?_
  have h1 : min (a + b) (1 + 2 * a - 2 * b) ≤ a + b := min_le_left _ _
  have h2 : (0 : ℝ) ≤ max 0 (2 * a + 2 * b - 1) := le_max_left _ _
  linarith

private lemma abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rw [abs_le]
  have h1 := le_abs_self (u - v)
  have h2 := neg_le_abs (u - v)
  constructor <;> rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv <;>
    simp only [max_eq_left, max_eq_right, hu, hv] <;> linarith

private lemma abs_min_add_sub_le (x y c₁ c₂ : ℝ) :
    |min (x + c₁) (y + c₂) - min x y| ≤ |c₁| + |c₂| := by
  rw [abs_le]
  have h1 := le_abs_self c₁
  have h2 := neg_le_abs c₁
  have h3 := le_abs_self c₂
  have h4 := neg_le_abs c₂
  have hle1 : min x y - (|c₁| + |c₂|) ≤ min (x + c₁) (y + c₂) := by
    rw [le_min_iff]
    exact ⟨by linarith [min_le_left x y], by linarith [min_le_right x y]⟩
  have hle2 : min (x + c₁) (y + c₂) ≤ min x y + (|c₁| + |c₂|) := by
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy]; linarith [min_le_left (x + c₁) (y + c₂)]
    · rw [min_eq_right hxy]; linarith [min_le_right (x + c₁) (y + c₂)]
  exact ⟨by linarith, by linarith⟩

private lemma abs_g_pert_sub_zero_le (c₁ c₂ c₃ a b : ℝ) :
    |g_pert c₁ c₂ c₃ a b - g_pert 0 0 0 a b| ≤ |c₁| + |c₂| + |c₃| := by
  unfold g_pert
  simp only [add_zero]
  refine (abs_max_zero_sub_le _ _).trans ?_
  have hm := abs_min_add_sub_le (a + b) (1 + 2 * a - 2 * b) c₁ c₂
  have hM : |max 0 (2 * a + 2 * b - 1 + c₃) - max 0 (2 * a + 2 * b - 1)| ≤ |c₃| := by
    have h := abs_max_zero_sub_le (2 * a + 2 * b - 1 + c₃) (2 * a + 2 * b - 1)
    rwa [add_sub_cancel_left] at h
  have htri : |(min (a + b + c₁) (1 + 2 * a - 2 * b + c₂) - max 0 (2 * a + 2 * b - 1 + c₃)) -
        (min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1))| ≤
      |min (a + b + c₁) (1 + 2 * a - 2 * b + c₂) - min (a + b) (1 + 2 * a - 2 * b)| +
      |max 0 (2 * a + 2 * b - 1 + c₃) - max 0 (2 * a + 2 * b - 1)| := by
    have heq : (min (a + b + c₁) (1 + 2 * a - 2 * b + c₂) - max 0 (2 * a + 2 * b - 1 + c₃)) -
        (min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1)) =
      (min (a + b + c₁) (1 + 2 * a - 2 * b + c₂) - min (a + b) (1 + 2 * a - 2 * b)) -
      (max 0 (2 * a + 2 * b - 1 + c₃) - max 0 (2 * a + 2 * b - 1)) := by ring
    rw [heq]; exact abs_sub _ _
  linarith

private lemma integral_g_pert_zero_eq_alphaPeyre_div_six :
    (∫ a in (0 : ℝ)..(1 : ℝ), ∫ b in a..(1 : ℝ), g_pert 0 0 0 a b) = alphaPeyre / 6 := by
  have hF0_cont : Continuous (fun a : ℝ => ∫ b in a..(1 : ℝ), g_pert 0 0 0 a b) :=
    continuous_intervalIntegral_varLower (continuous_g_pert 0 0 0) continuous_id
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF0_cont.intervalIntegrable 0 (1 / 2)) (hF0_cont.intervalIntegrable (1 / 2) 1)]
  have h_top : (∫ a in (1 / 2 : ℝ)..(1 : ℝ), ∫ b in a..(1 : ℝ), g_pert 0 0 0 a b) = 0 := by
    have hq : Set.EqOn (fun a : ℝ => ∫ b in a..(1 : ℝ), g_pert 0 0 0 a b) (fun _ => 0)
        (Set.uIcc (1 / 2 : ℝ) 1) := by
      intro a ha; dsimp only
      rw [Set.uIcc_of_le (by norm_num)] at ha
      have hqb : Set.EqOn (fun b : ℝ => g_pert 0 0 0 a b) (fun _ => 0) (Set.uIcc a 1) := by
        intro b hb
        rw [Set.uIcc_of_le ha.2] at hb
        exact g_pert_zero_eq_zero_of_half_le (ha.1.trans hb.1)
      rw [intervalIntegral.integral_congr hqb, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_congr hq, intervalIntegral.integral_zero]
  rw [h_top, add_zero]
  have h_bot : Set.EqOn (fun a : ℝ => ∫ b in a..(1 : ℝ), g_pert 0 0 0 a b)
      (fun a : ℝ => ∫ b in a..(1 / 2 : ℝ),
        (min (a + b) (1 + 2 * a - 2 * b) - max 0 (2 * a + 2 * b - 1)))
      (Set.uIcc (0 : ℝ) (1 / 2 : ℝ)) := by
    intro a ha; dsimp only
    rw [Set.uIcc_of_le (by norm_num)] at ha
    have hga_cont : Continuous (fun b : ℝ => g_pert 0 0 0 a b) :=
      (continuous_g_pert 0 0 0).comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hga_cont.intervalIntegrable a (1 / 2)) (hga_cont.intervalIntegrable (1 / 2) 1)]
    have h_btop : (∫ b in (1 / 2 : ℝ)..(1 : ℝ), g_pert 0 0 0 a b) = 0 := by
      have hqb : Set.EqOn (fun b : ℝ => g_pert 0 0 0 a b) (fun _ => 0)
          (Set.uIcc (1 / 2 : ℝ) 1) := by
        intro b hb; rw [Set.uIcc_of_le (by norm_num)] at hb
        exact g_pert_zero_eq_zero_of_half_le hb.1
      rw [intervalIntegral.integral_congr hqb, intervalIntegral.integral_zero]
    rw [h_btop, add_zero]
    refine intervalIntegral.integral_congr fun b hb => ?_
    rw [Set.uIcc_of_le ha.2] at hb
    rw [g_pert_zero_eq_foldedConeThickness ha.1 hb.1]
    unfold foldedConeThickness
    simp only [hb.1, hb.2, and_self, ↓reduceIte]
  rw [intervalIntegral.integral_congr h_bot, foldedConeIntegral_eq_alphaPeyre_div_six]

private lemma abs_perturbed_cone_integral_sub_alphaPeyre_le
    {a₀ δ_diag : ℝ} (ha₀ : 0 ≤ a₀) (hδ : 0 ≤ δ_diag) (c₁ c₂ c₃ : ℝ) :
    |(∫ a in (min a₀ 1)..(1 : ℝ),
        ∫ b in (min (a + δ_diag) 1)..(1 : ℝ), g_pert c₁ c₂ c₃ a b) - alphaPeyre / 6| ≤
      |c₁| + |c₂| + |c₃| + 2 * δ_diag + 2 * a₀ := by
  rw [← integral_g_pert_zero_eq_alphaPeyre_div_six]
  let Fp (a : ℝ) : ℝ := ∫ b in (min (a + δ_diag) 1)..(1 : ℝ), g_pert c₁ c₂ c₃ a b
  let F1 (a : ℝ) : ℝ := ∫ b in (min (a + δ_diag) 1)..(1 : ℝ), g_pert 0 0 0 a b
  let F0 (a : ℝ) : ℝ := ∫ b in a..(1 : ℝ), g_pert 0 0 0 a b
  have hu_cont : Continuous (fun a : ℝ => min (a + δ_diag) 1) := by fun_prop
  have hFp_cont : Continuous Fp :=
    continuous_intervalIntegral_varLower (continuous_g_pert c₁ c₂ c₃) hu_cont
  have hF1_cont : Continuous F1 :=
    continuous_intervalIntegral_varLower (continuous_g_pert 0 0 0) hu_cont
  have hF0_cont : Continuous F0 :=
    continuous_intervalIntegral_varLower (continuous_g_pert 0 0 0) continuous_id
  have ha0_le1 : min a₀ 1 ≤ 1 := min_le_right _ _
  have ha0_nn : 0 ≤ min a₀ 1 := le_min ha₀ zero_le_one
  -- Step 1: `|(∫ Fp) - (∫ F1)| ≤ |c₁| + |c₂| + |c₃|` on `(min a₀ 1)..1`
  have hdiff1 : |(∫ a in (min a₀ 1)..(1 : ℝ), Fp a) - (∫ a in (min a₀ 1)..(1 : ℝ), F1 a)| ≤
      |c₁| + |c₂| + |c₃| := by
    rw [← intervalIntegral.integral_sub (hFp_cont.intervalIntegrable _ _)
      (hF1_cont.intervalIntegrable _ _)]
    refine (abs_intervalIntegral_le_of_le (|c₁| + |c₂| + |c₃|) ha0_le1
      (show Continuous fun a => Fp a - F1 a from hFp_cont.sub hF1_cont) ?_).trans ?_
    · intro a ha
      dsimp [Fp, F1]
      have hgp_a : Continuous (fun b : ℝ => g_pert c₁ c₂ c₃ a b) :=
        (continuous_g_pert c₁ c₂ c₃).comp (continuous_const.prodMk continuous_id)
      have hg0_a : Continuous (fun b : ℝ => g_pert 0 0 0 a b) :=
        (continuous_g_pert 0 0 0).comp (continuous_const.prodMk continuous_id)
      rw [← intervalIntegral.integral_sub (hgp_a.intervalIntegrable _ _)
        (hg0_a.intervalIntegrable _ _)]
      have hmin_nn : 0 ≤ min (a + δ_diag) 1 := le_min (by linarith [ha.1]) zero_le_one
      refine (abs_intervalIntegral_le_of_le (|c₁| + |c₂| + |c₃|) (min_le_right _ _)
        (show Continuous fun b => g_pert c₁ c₂ c₃ a b - g_pert 0 0 0 a b from hgp_a.sub hg0_a)
        (fun b _ => abs_g_pert_sub_zero_le c₁ c₂ c₃ a b)).trans ?_
      have hlen : 1 - min (a + δ_diag) 1 ≤ 1 := by linarith
      nlinarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]
    · have hlen : 1 - min a₀ 1 ≤ 1 := by linarith
      nlinarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]
  -- Step 2: `|(∫ F1) - (∫ F0)| ≤ 2 * δ_diag` on `(min a₀ 1)..1`
  have hdiff2 : |(∫ a in (min a₀ 1)..(1 : ℝ), F1 a) - (∫ a in (min a₀ 1)..(1 : ℝ), F0 a)| ≤
      2 * δ_diag := by
    rw [← intervalIntegral.integral_sub (hF1_cont.intervalIntegrable _ _)
      (hF0_cont.intervalIntegrable _ _)]
    refine (abs_intervalIntegral_le_of_le (2 * δ_diag) ha0_le1
      (show Continuous fun a => F1 a - F0 a from hF1_cont.sub hF0_cont) ?_).trans ?_
    · intro a ha
      have ha_nn : 0 ≤ a := le_trans ha0_nn ha.1
      have ha_le_min : a ≤ min (a + δ_diag) 1 := le_min (by linarith) ha.2
      have hg0_a : Continuous (fun b : ℝ => g_pert 0 0 0 a b) :=
        (continuous_g_pert 0 0 0).comp (continuous_const.prodMk continuous_id)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg0_a.intervalIntegrable (μ := volume) a (min (a + δ_diag) 1))
        (hg0_a.intervalIntegrable (μ := volume) (min (a + δ_diag) 1) 1)
      have hsub_eq : F1 a - F0 a = -∫ b in a..(min (a + δ_diag) 1), g_pert 0 0 0 a b := by
        dsimp [F1, F0]; linarith
      rw [hsub_eq, abs_neg]
      refine (abs_intervalIntegral_le_of_le 2 ha_le_min hg0_a ?_).trans ?_
      · intro b hb
        rw [abs_of_nonneg (g_pert_nonneg 0 0 0 a b)]
        exact g_pert_zero_le_two ha.2 (hb.2.trans (min_le_right _ _))
      · have : min (a + δ_diag) 1 - a ≤ δ_diag := by linarith [min_le_left (a + δ_diag) 1]
        linarith
    · have hlen : 1 - min a₀ 1 ≤ 1 := by linarith
      nlinarith
  -- Step 3: `|(∫_(min a₀ 1)^1 F0) - (∫_0^1 F0)| ≤ 2 * a₀`
  have hdiff3 : |(∫ a in (min a₀ 1)..(1 : ℝ), F0 a) - (∫ a in (0 : ℝ)..(1 : ℝ), F0 a)| ≤
      2 * a₀ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hF0_cont.intervalIntegrable (μ := volume) 0 (min a₀ 1))
      (hF0_cont.intervalIntegrable (μ := volume) (min a₀ 1) 1)
    have hsub_eq : (∫ a in (min a₀ 1)..(1 : ℝ), F0 a) - (∫ a in (0 : ℝ)..(1 : ℝ), F0 a) =
        -∫ a in (0 : ℝ)..(min a₀ 1), F0 a := by linarith
    rw [hsub_eq, abs_neg]
    refine (abs_intervalIntegral_le_of_le 2 ha0_nn hF0_cont ?_).trans ?_
    · intro a ha
      have ha1 : a ≤ 1 := ha.2.trans ha0_le1
      have hg0_a : Continuous (fun b : ℝ => g_pert 0 0 0 a b) :=
        (continuous_g_pert 0 0 0).comp (continuous_const.prodMk continuous_id)
      refine (abs_intervalIntegral_le_of_le 2 ha1 hg0_a ?_).trans ?_
      · intro b hb
        rw [abs_of_nonneg (g_pert_nonneg 0 0 0 a b)]
        exact g_pert_zero_le_two ha1 hb.2
      · linarith [ha.1]
    · have : min a₀ 1 ≤ a₀ := min_le_left _ _
      linarith
  have htri : |(∫ a in (min a₀ 1)..(1 : ℝ), Fp a) - (∫ a in (0 : ℝ)..(1 : ℝ), F0 a)| ≤
      |(∫ a in (min a₀ 1)..(1 : ℝ), Fp a) - (∫ a in (min a₀ 1)..(1 : ℝ), F1 a)| +
      |(∫ a in (min a₀ 1)..(1 : ℝ), F1 a) - (∫ a in (min a₀ 1)..(1 : ℝ), F0 a)| +
      |(∫ a in (min a₀ 1)..(1 : ℝ), F0 a) - (∫ a in (0 : ℝ)..(1 : ℝ), F0 a)| := by
    have heq : (∫ a in (min a₀ 1)..(1 : ℝ), Fp a) - (∫ a in (0 : ℝ)..(1 : ℝ), F0 a) =
      ((∫ a in (min a₀ 1)..(1 : ℝ), Fp a) - (∫ a in (min a₀ 1)..(1 : ℝ), F1 a)) +
      ((∫ a in (min a₀ 1)..(1 : ℝ), F1 a) - (∫ a in (min a₀ 1)..(1 : ℝ), F0 a)) +
      ((∫ a in (min a₀ 1)..(1 : ℝ), F0 a) - (∫ a in (0 : ℝ)..(1 : ℝ), F0 a)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  linarith

private lemma rpow_log_div_self {B z : ℝ} (hB : 1 < B) (hz : 0 < z) :
    B ^ (Real.log z / Real.log B) = z := by
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  have hL_ne : Real.log B ≠ 0 := (Real.log_pos hB).ne'
  rw [Real.rpow_def_of_pos hB_pos, mul_div_cancel₀ _ hL_ne, Real.exp_log hz]

private lemma max_min_mul_nonneg {L A B C : ℝ} (hL : 0 ≤ L) :
    max 0 (min (L * A) (L * B) - max 0 (L * C)) = L * max 0 (min A B - max 0 C) := by
  have h1 : min (L * A) (L * B) = L * min A B := (mul_min_of_nonneg A B hL).symm
  have h2 : max 0 (L * C) = L * max 0 C := by
    simpa using (mul_max_of_nonneg (0 : ℝ) C hL).symm
  have h3 : L * min A B - L * max 0 C = L * (min A B - max 0 C) := (mul_sub L _ _).symm
  rw [h1, h2, h3]
  simpa using (mul_max_of_nonneg (0 : ℝ) (min A B - max 0 C) hL).symm

private lemma inv_pow_div_pow (L : ℝ) (a b : ℕ) :
    (L ^ a)⁻¹ / L ^ b = (L ^ (a + b))⁻¹ := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_add]

private lemma inv_pow_mul_inv_pow (L : ℝ) (a b : ℕ) :
    (L ^ a)⁻¹ * (L ^ b)⁻¹ = (L ^ (a + b))⁻¹ := by
  rw [← mul_inv, ← pow_add]

/-- Polynomial-in-`L` upper and lower bounds on `coneAlpha1`, `coneAlphaS`, and `coneKappa`
over `goodParamSet L` (`2 ≤ L`). -/
private lemma goodParamSet_slope_bounds {L : ℝ} (hL : 2 ≤ L)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ goodParamSet L) :
    p.1 ≠ p.2.1 ∧ p.2.2 ≠ p.1 ^ 2 ∧
    (L ^ 56)⁻¹ ≤ coneAlpha1 p ∧ coneAlpha1 p ≤ L ∧
    (L ^ 112)⁻¹ ≤ coneAlphaS p ∧ coneAlphaS p ≤ L ^ 37 ∧
    (L ^ 45)⁻¹ ≤ coneKappa p ∧ coneKappa p ≤ L ^ 56 := by
  have hL_ge1 : 1 ≤ L := le_trans one_le_two hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_two hL
  obtain ⟨hu_le, hv_le, hw_le, huv_ge, hwu_ge⟩ := hp
  have huv_ne : p.1 ≠ p.2.1 := by
    intro heq; rw [heq, sub_self, abs_zero] at huv_ge
    linarith [inv_pos.mpr (pow_pos hL_pos 40)]
  have hw_ne : p.2.2 ≠ p.1 ^ 2 := by
    intro heq; rw [heq, sub_self, abs_zero] at hwu_ge
    linarith [inv_pos.mpr (pow_pos hL_pos 60)]
  set U : ℝ := max |p.1| 1
  set V : ℝ := max |p.2.1| 1
  set W : ℝ := max |p.2.2| 1
  have hU1 : 1 ≤ U := le_max_right _ _
  have hV1 : 1 ≤ V := le_max_right _ _
  have hW1 : 1 ≤ W := le_max_right _ _
  have hU_hi : U ≤ L ^ 8 := max_le hu_le (one_le_pow₀ hL_ge1)
  have hV_hi : V ≤ L ^ 8 := max_le hv_le (one_le_pow₀ hL_ge1)
  have hW_hi : W ≤ L ^ 36 := max_le hw_le (one_le_pow₀ hL_ge1)
  have hα1_lo : (L ^ 56)⁻¹ ≤ coneAlpha1 p := by
    unfold coneAlpha1
    have hUV : U * V ≤ L ^ 16 := by
      calc U * V ≤ L ^ 8 * L ^ 8 := mul_le_mul hU_hi hV_hi (by positivity) (by positivity)
        _ = L ^ 16 := by rw [← pow_add]
    calc (L ^ 56)⁻¹ = (L ^ 40)⁻¹ / L ^ 16 := (inv_pow_div_pow L 40 16).symm
      _ ≤ |p.1 - p.2.1| / (U * V) :=
          div_le_div₀ (abs_nonneg _) huv_ge
            (lt_of_lt_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le hU1 hV1)) hUV
  have hα1_hi : coneAlpha1 p ≤ L := (coneAlpha1_le_two p).trans hL
  have hαS_lo : (L ^ 112)⁻¹ ≤ coneAlphaS p := by
    unfold coneAlphaS
    have hU2W : U ^ 2 * W ≤ L ^ 52 := by
      have hU2 : U ^ 2 ≤ L ^ 16 := by
        calc U ^ 2 ≤ (L ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) hU_hi 2
          _ = L ^ 16 := by rw [← pow_mul]
      calc U ^ 2 * W ≤ L ^ 16 * L ^ 36 :=
            mul_le_mul hU2 hW_hi (le_trans zero_le_one hW1) (pow_nonneg hL_pos.le 16)
        _ = L ^ 52 := by rw [← pow_add]
    have hsym : (L ^ 60)⁻¹ ≤ |p.1 ^ 2 - p.2.2| := by
      rw [abs_sub_comm]; exact hwu_ge
    have hU2W_pos : 0 < U ^ 2 * W :=
      lt_of_lt_of_le zero_lt_one (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU1) hW1)
    calc (L ^ 112)⁻¹ = (L ^ 60)⁻¹ / L ^ 52 := (inv_pow_div_pow L 60 52).symm
      _ ≤ |p.1 ^ 2 - p.2.2| / (U ^ 2 * W) :=
          div_le_div₀ (abs_nonneg _) hsym hU2W_pos hU2W
  have hαS_hi : coneAlphaS p ≤ L ^ 37 := by
    unfold coneAlphaS
    have hnum : |p.1 ^ 2 - p.2.2| ≤ L ^ 37 := by
      have htri : |p.1 ^ 2 - p.2.2| ≤ |p.1| ^ 2 + |p.2.2| := by
        have h := abs_sub (p.1 ^ 2) p.2.2
        rwa [abs_pow] at h
      have hu2 : |p.1| ^ 2 ≤ L ^ 36 := by
        calc |p.1| ^ 2 ≤ (L ^ 8) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu_le 2
          _ = L ^ 16 := by rw [← pow_mul]
          _ ≤ L ^ 36 := pow_le_pow_right₀ hL_ge1 (by omega)
      calc |p.1 ^ 2 - p.2.2| ≤ L ^ 36 + L ^ 36 := by linarith
        _ = 2 * L ^ 36 := by ring
        _ ≤ L * L ^ 36 := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L ^ 37 := by rw [← pow_succ']
    have hden : 1 ≤ U ^ 2 * W :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU1) hW1
    exact (div_le_self (abs_nonneg _) hden).trans hnum
  have hκ_nn : 0 ≤ coneKappa p := by
    unfold coneKappa
    exact mul_nonneg (by positivity) (omegaIntegrand_nonneg p)
  have hκ_hi : coneKappa p ≤ L ^ 56 := by
    have h1 := coneKappa_mul_coneAlpha1_le_one p
    have h2 : coneKappa p * (L ^ 56)⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hα1_lo hκ_nn).trans h1
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos hL_pos 56).le
    rwa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 56 hL_pos.ne'), mul_one, one_mul] at h3
  have hκ_lo : (L ^ 45)⁻¹ ≤ coneKappa p := by
    unfold coneKappa omegaIntegrand
    have huv_hi : |p.1 - p.2.1| ≤ L ^ 9 := by
      have htri : |p.1 - p.2.1| ≤ |p.1| + |p.2.1| := abs_sub _ _
      calc |p.1 - p.2.1| ≤ L ^ 8 + L ^ 8 := by linarith
        _ = 2 * L ^ 8 := by ring
        _ ≤ L * L ^ 8 := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L ^ 9 := by rw [← pow_succ']
    have hm1 : |p.1 - p.2.1| * W ≤ L ^ 45 := by
      calc |p.1 - p.2.1| * W ≤ L ^ 9 * L ^ 36 :=
            mul_le_mul huv_hi hW_hi (by positivity) (by positivity)
        _ = L ^ 45 := by rw [← pow_add]
    have hm2 : |p.1 * p.2.1 - p.2.2| ≤ L ^ 45 := by
      have htri : |p.1 * p.2.1 - p.2.2| ≤ |p.1| * |p.2.1| + |p.2.2| := by
        have h := abs_sub (p.1 * p.2.1) p.2.2
        rwa [abs_mul] at h
      have huv_p : |p.1| * |p.2.1| ≤ L ^ 36 := by
        calc |p.1| * |p.2.1| ≤ L ^ 8 * L ^ 8 :=
              mul_le_mul hu_le hv_le (abs_nonneg _) (by positivity)
          _ = L ^ 16 := by rw [← pow_add]
          _ ≤ L ^ 36 := pow_le_pow_right₀ hL_ge1 (by omega)
      calc |p.1 * p.2.1 - p.2.2| ≤ L ^ 36 + L ^ 36 := by linarith
        _ = 2 * L ^ 36 := by ring
        _ ≤ L * L ^ 36 := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L ^ 37 := by rw [← pow_succ']
        _ ≤ L ^ 45 := pow_le_pow_right₀ hL_ge1 (by omega)
    have hD_pos : 0 < omegaDenom p := by
      unfold omegaDenom
      have h1 : 0 < |p.1 - p.2.1| * W := mul_pos (lt_of_lt_of_le (by positivity) huv_ge)
        (lt_of_lt_of_le zero_lt_one hW1)
      have h2 : 0 < max (|p.1 - p.2.1| * W) |p.1 * p.2.1 - p.2.2| :=
        lt_of_lt_of_le h1 (le_max_left _ _)
      change 0 < U * V * W * max (|p.1 - p.2.1| * W) |p.1 * p.2.1 - p.2.2|
      positivity
    have hD_hi : omegaDenom p ≤ (U * V * W) * L ^ 45 := by
      unfold omegaDenom
      change U * V * W * max (|p.1 - p.2.1| * W) |p.1 * p.2.1 - p.2.2| ≤ (U * V * W) * L ^ 45
      exact mul_le_mul_of_nonneg_left (max_le hm1 hm2) (by positivity)
    have hUVW_ge1 : 1 ≤ U * V * W :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hU1 hV1) hW1
    have hU2V2W2 : U * V * W ≤ U ^ 2 * V ^ 2 * W ^ 2 := by
      calc U * V * W = (U * V * W) * 1 := (mul_one _).symm
        _ ≤ (U * V * W) * (U * V * W) := mul_le_mul_of_nonneg_left hUVW_ge1 (by positivity)
        _ = U ^ 2 * V ^ 2 * W ^ 2 := by ring
    calc (L ^ 45)⁻¹ = (U * V * W) * ((U * V * W) * L ^ 45)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one hUVW_ge1).ne',
            one_mul]
      _ ≤ U ^ 2 * V ^ 2 * W ^ 2 * (omegaDenom p)⁻¹ :=
          mul_le_mul hU2V2W2 (inv_anti₀ hD_pos hD_hi) (by positivity) (by positivity)
  exact ⟨huv_ne, hw_ne, hα1_lo, hα1_hi, hαS_lo, hαS_hi, hκ_lo, hκ_hi⟩

/-- Exact logarithmic representation of `polarConeMainReal B p` whenever `coneAlpha1 p > 0`,
`coneAlphaS p > 0`, and `coneKappa p > 0` (`B ≥ exp 32`). -/
private lemma polarConeMainReal_eq_perturbed_integral {B : ℝ} (hB : Real.exp 32 ≤ B)
    {p : ℝ × ℝ × ℝ} (hα1_pos : 0 < coneAlpha1 p) (hαS_pos : 0 < coneAlphaS p)
    (hκ_pos : 0 < coneKappa p) :
    let L := Real.log B
    let H := (Nat.floor B : ℝ)
    let a₀ := Real.log (X_cut B : ℝ) / L
    let δ_diag := Real.log (K_diag B : ℝ) / L
    let c₁ := Real.log (coneAlpha1 p / (K_w B : ℝ)) / L
    let c₂ := Real.log (coneAlphaS p ^ 2 * (H / B) * coneKappa p) / L
    let c₃ := Real.log ((Z_cut B : ℝ) ^ 2 / ((H / B) * coneKappa p)) / L
    polarConeMainReal B p =
      H * omegaIntegrand p * L ^ 3 *
        ∫ a in (min a₀ 1)..(1 : ℝ),
          ∫ b in (min (a + δ_diag) 1)..(1 : ℝ), g_pert c₁ c₂ c₃ a b := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hB_ge33 : (33 : ℝ) ≤ B := by linarith [Real.add_one_le_exp 32]
  have hB_gt1 : 1 < B := by linarith
  set L : ℝ := Real.log B
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  set H : ℝ := (Nat.floor B : ℝ)
  have hH_pos : 0 < H := by
    have h := Nat.lt_floor_add_one B; dsimp [H]; linarith
  have hXc_pos : 0 < (X_cut B : ℝ) := by
    unfold X_cut
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr
      (by have : (1 : ℝ) ≤ L ^ 100 := one_le_pow₀ hL_ge1; linarith))
  have hZc_pos : 0 < (Z_cut B : ℝ) := by
    unfold Z_cut
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr
      (by have : (1 : ℝ) ≤ L ^ 160 := one_le_pow₀ hL_ge1; linarith))
  have hKd_pos : 0 < (K_diag B : ℝ) :=
    Nat.cast_pos.mpr (Nat.floor_pos.mpr (one_le_pow₀ hL_ge1))
  have hKw_pos : 0 < (K_w B : ℝ) :=
    Nat.cast_pos.mpr (Nat.floor_pos.mpr (one_le_pow₀ hL_ge1))
  set a₀ : ℝ := Real.log (X_cut B : ℝ) / L
  set δ_diag : ℝ := Real.log (K_diag B : ℝ) / L
  set K₁ : ℝ := coneAlpha1 p / (K_w B : ℝ)
  set K₂ : ℝ := coneAlphaS p ^ 2 * (H / B) * coneKappa p
  set K₃ : ℝ := (Z_cut B : ℝ) ^ 2 / ((H / B) * coneKappa p)
  set c₁ : ℝ := Real.log K₁ / L
  set c₂ : ℝ := Real.log K₂ / L
  set c₃ : ℝ := Real.log K₃ / L
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hK₃_pos : 0 < K₃ := by dsimp [K₃]; positivity
  have hlog_id : ∀ {X Y : ℝ}, 0 < X → 0 < Y →
      max 0 (Real.log (coneEHi B p X Y / coneELo B p X Y)) =
        L * g_pert c₁ c₂ c₃ (Real.log X / L) (Real.log Y / L) := by
    intro X Y hX hY
    set a := Real.log X / L
    set b := Real.log Y / L
    have hu1_pos : 0 < K₁ * X * Y := by positivity
    have hu2_pos : 0 < (coneAlphaS p ^ 2 * H * coneKappa p * X ^ 2) / Y ^ 2 := by positivity
    have hv2_pos : 0 < ((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / (H * coneKappa p) := by positivity
    have hEHi_pos : 0 < coneEHi B p X Y := lt_min hu1_pos hu2_pos
    have hELo_pos : 0 < coneELo B p X Y := lt_max_of_lt_left zero_lt_one
    have hlog_u1 : Real.log (K₁ * X * Y) = L * (a + b + c₁) := by
      rw [Real.log_mul (by positivity) hY.ne', Real.log_mul hK₁_pos.ne' hX.ne']
      dsimp [a, b, c₁]; field_simp [hL_pos.ne']; ring
    have hlog_u2 : Real.log ((coneAlphaS p ^ 2 * H * coneKappa p * X ^ 2) / Y ^ 2) =
        L * (1 + 2 * a - 2 * b + c₂) := by
      have hid : (coneAlphaS p ^ 2 * H * coneKappa p * X ^ 2) / Y ^ 2 =
          (K₂ * B * X ^ 2) / Y ^ 2 := by
        dsimp [K₂]; field_simp [hB_pos.ne', hY.ne']
      rw [hid, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul hK₂_pos.ne' hB_pos.ne', Real.log_pow, Real.log_pow]
      have hLB : Real.log B = L := rfl
      rw [hLB]; push_cast; dsimp [a, b, c₂]; field_simp [hL_pos.ne']; ring
    have hlog_v2 : Real.log (((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / (H * coneKappa p)) =
        L * (2 * a + 2 * b - 1 + c₃) := by
      have hid : ((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / (H * coneKappa p) =
          (K₃ * X ^ 2 * Y ^ 2) / B := by
        dsimp [K₃]; field_simp [hB_pos.ne', hH_pos.ne', hκ_pos.ne']
      rw [hid, Real.log_div (by positivity) hB_pos.ne',
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul hK₃_pos.ne' (by positivity), Real.log_pow, Real.log_pow]
      have hLB : Real.log B = L := rfl
      rw [hLB]; push_cast; dsimp [a, b, c₃]; field_simp [hL_pos.ne']; ring
    rw [Real.log_div hEHi_pos.ne' hELo_pos.ne']
    unfold coneEHi coneELo
    change max 0 (Real.log (min (K₁ * X * Y)
        ((coneAlphaS p ^ 2 * H * coneKappa p * X ^ 2) / Y ^ 2)) -
      Real.log (max 1 (((Z_cut B : ℝ) ^ 2 * X ^ 2 * Y ^ 2) / (H * coneKappa p)))) = _
    rw [log_min_pos hu1_pos hu2_pos, log_max_pos zero_lt_one hv2_pos,
      Real.log_one, hlog_u1, hlog_u2, hlog_v2, max_min_mul_nonneg hL_pos.le]
    rfl
  let Fp (a : ℝ) : ℝ := ∫ b in (min (a + δ_diag) 1)..(1 : ℝ), g_pert c₁ c₂ c₃ a b
  have hFp_cont : Continuous Fp :=
    continuous_intervalIntegral_varLower (continuous_g_pert c₁ c₂ c₃) (by fun_prop)
  have hFp_nn : ∀ a : ℝ, 0 ≤ Fp a := fun a =>
    intervalIntegral.integral_nonneg (min_le_right _ _) (fun b _ => g_pert_nonneg c₁ c₂ c₃ a b)
  have hΩ_nn : 0 ≤ omegaIntegrand p := omegaIntegrand_nonneg p
  have hInner : ∀ X ∈ Set.Ioc (X_cut B : ℝ) B,
      (∫⁻ Y in Set.Ioc ((K_diag B : ℝ) * X) B,
        ENNReal.ofReal (polarConeMainIntegrand B p X Y)) =
      ENNReal.ofReal (H * omegaIntegrand p * L ^ 2) *
        ENNReal.ofReal (Fp (Real.log X / L) / X) := by
    intro X hX
    have hX_pos : 0 < X := lt_trans hXc_pos hX.1
    have hcongr_Y : Set.EqOn
        (fun Y : ℝ => ENNReal.ofReal (polarConeMainIntegrand B p X Y))
        (fun Y : ℝ => ENNReal.ofReal ((H * omegaIntegrand p * L) / X) *
          ENNReal.ofReal (g_pert c₁ c₂ c₃ (Real.log X / L) (Real.log Y / L) / Y))
        (Set.Ioc ((K_diag B : ℝ) * X) B) := by
      intro Y hY; dsimp only
      have hY_pos : 0 < Y := lt_trans (mul_pos hKd_pos hX_pos) hY.1
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold polarConeMainIntegrand
      change (H * omegaIntegrand p) * max 0 (Real.log (coneEHi B p X Y / coneELo B p X Y)) /
          (X * Y) = _
      rw [hlog_id hX_pos hY_pos]
      field_simp [hX_pos.ne', hY_pos.ne']
    have hIoc_Y : Set.Ioc ((K_diag B : ℝ) * X) B =
        Set.Ioc (B ^ (Real.log X / L + δ_diag)) (B ^ (1 : ℝ)) := by
      have hKdX : (K_diag B : ℝ) * X = B ^ (Real.log X / L + δ_diag) := by
        rw [Real.rpow_add hB_pos, rpow_log_div_self hB_gt1 hX_pos,
          rpow_log_div_self hB_gt1 hKd_pos, mul_comm]
      rw [hKdX, Real.rpow_one]
    have hg_a_cont : Continuous (fun b : ℝ => g_pert c₁ c₂ c₃ (Real.log X / L) b) :=
      (continuous_g_pert c₁ c₂ c₃).comp (continuous_const.prodMk continuous_id)
    have hm_Y : Measurable (fun Y : ℝ =>
        ENNReal.ofReal (g_pert c₁ c₂ c₃ (Real.log X / L) (Real.log Y / L) / Y)) :=
      ENNReal.measurable_ofReal.comp
        ((hg_a_cont.measurable.comp (Real.measurable_log.div_const L)).div measurable_id)
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr_Y, lintegral_const_mul _ hm_Y, hIoc_Y,
      lintegral_Ioc_rpow_div_min hB_gt1 _ _ hg_a_cont (g_pert_nonneg c₁ c₂ c₃ _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [Fp, L]; ring
  have hm_X : Measurable (fun X : ℝ => ENNReal.ofReal (Fp (Real.log X / L) / X)) :=
    ENNReal.measurable_ofReal.comp
      ((hFp_cont.measurable.comp (Real.measurable_log.div_const L)).div measurable_id)
  have hIoc_X : Set.Ioc (X_cut B : ℝ) B = Set.Ioc (B ^ a₀) (B ^ (1 : ℝ)) := by
    rw [(rpow_log_div_self hB_gt1 hXc_pos).symm, Real.rpow_one]
  have hENN : polarConeMainENN B p =
      ENNReal.ofReal (H * omegaIntegrand p * L ^ 3 * ∫ a in (min a₀ 1)..(1 : ℝ), Fp a) := by
    unfold polarConeMainENN
    rw [setLIntegral_congr_fun measurableSet_Ioc hInner, lintegral_const_mul _ hm_X, hIoc_X,
      lintegral_Ioc_rpow_div_min hB_gt1 a₀ 1 hFp_cont hFp_nn,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [L]; ring
  unfold polarConeMainReal
  rw [hENN, ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (min_le_right _ _) (fun a _ => hFp_nn a))

/-- Pointwise evaluation and error bound for `polarConeReal B p` on `p ∈ goodParamSet (Real.log B)`
for `B ≥ exp 32`. -/
private lemma abs_polarConeReal_sub_peyre_on_goodParamSet_le
    {B : ℝ} (hB : Real.exp 32 ≤ B) {p : ℝ × ℝ × ℝ} (hp : p ∈ goodParamSet (Real.log B)) :
    |polarConeReal B p -
        (alphaPeyre / 6) * B * (Real.log B) ^ 3 * omegaIntegrand p| ≤
      1080 * B * (Real.log B) ^ 2 * Real.log (Real.log B) * omegaIntegrand p := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hB_ge33 : (33 : ℝ) ≤ B := by linarith [Real.add_one_le_exp 32]
  set L : ℝ := Real.log B
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_ge2 : 2 ≤ L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (exp_one_lt_three.le.trans (by linarith))
  have hΩ_nn : 0 ≤ omegaIntegrand p := omegaIntegrand_nonneg p
  obtain ⟨huv_ne, hw_ne, hα1_lo, hα1_hi, hαS_lo, hαS_hi, hκ_lo, hκ_hi⟩ :=
    goodParamSet_slope_bounds hL_ge2 hp
  have hα1_pos : 0 < coneAlpha1 p := lt_of_lt_of_le (by positivity) hα1_lo
  have hαS_pos : 0 < coneAlphaS p := lt_of_lt_of_le (by positivity) hαS_lo
  have hκ_pos : 0 < coneKappa p := lt_of_lt_of_le (by positivity) hκ_lo
  set H : ℝ := (Nat.floor B : ℝ)
  have hH_le_B : H ≤ B := Nat.floor_le hB_pos.le
  have hB_sub1_le_H : B - 1 ≤ H := by
    have h := Nat.lt_floor_add_one B; dsimp [H]; linarith
  have hHB_lo : L⁻¹ ≤ H / B := by
    have h1 : L⁻¹ ≤ (1 / 2 : ℝ) := by rw [one_div]; exact inv_anti₀ zero_lt_two hL_ge2
    have h2 : (1 / 2 : ℝ) ≤ H / B := by rw [div_le_div_iff₀ zero_lt_two hB_pos]; linarith
    exact h1.trans h2
  have hHB_hi : H / B ≤ 1 := div_le_one_of_le₀ hH_le_B hB_pos.le
  have hXc_ge1 : (1 : ℝ) ≤ (X_cut B : ℝ) := by
    unfold X_cut
    exact Nat.one_le_cast.mpr (Nat.floor_pos.mpr
      (by have : (1 : ℝ) ≤ L ^ 100 := one_le_pow₀ hL_ge1; linarith))
  have hXc_hi : (X_cut B : ℝ) ≤ L ^ 101 := by
    calc (X_cut B : ℝ) ≤ 32 * L ^ 100 := Nat.floor_le (by positivity)
      _ ≤ L * L ^ 100 := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L ^ 101 := by rw [← pow_succ']
  have hZc_ge1 : (1 : ℝ) ≤ (Z_cut B : ℝ) := by
    unfold Z_cut
    exact Nat.one_le_cast.mpr (Nat.floor_pos.mpr
      (by have : (1 : ℝ) ≤ L ^ 160 := one_le_pow₀ hL_ge1; linarith))
  have hZc2_hi : (Z_cut B : ℝ) ^ 2 ≤ L ^ 322 := by
    have h1 : (Z_cut B : ℝ) ≤ L ^ 161 := by
      calc (Z_cut B : ℝ) ≤ 32 * L ^ 160 := Nat.floor_le (by positivity)
        _ ≤ L * L ^ 160 := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L ^ 161 := by rw [← pow_succ']
    calc (Z_cut B : ℝ) ^ 2 ≤ (L ^ 161) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = L ^ 322 := by rw [← pow_mul]
  have hKd_ge1 : (1 : ℝ) ≤ (K_diag B : ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_pow₀ hL_ge1))
  have hKd_hi : (K_diag B : ℝ) ≤ L ^ 60 := Nat.floor_le (by positivity)
  have hKw_ge1 : (1 : ℝ) ≤ (K_w B : ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_pow₀ hL_ge1))
  have hKw_hi : (K_w B : ℝ) ≤ L ^ 60 := Nat.floor_le (by positivity)
  set a₀ : ℝ := Real.log (X_cut B : ℝ) / L
  set δ_diag : ℝ := Real.log (K_diag B : ℝ) / L
  set c₁ : ℝ := Real.log (coneAlpha1 p / (K_w B : ℝ)) / L
  set c₂ : ℝ := Real.log (coneAlphaS p ^ 2 * (H / B) * coneKappa p) / L
  set c₃ : ℝ := Real.log ((Z_cut B : ℝ) ^ 2 / ((H / B) * coneKappa p)) / L
  have ha₀_nn : 0 ≤ a₀ := div_nonneg (Real.log_nonneg hXc_ge1) hL_pos.le
  have ha₀_hi : a₀ ≤ 101 * Real.log L / L :=
    (le_abs_self a₀).trans (abs_log_div_le_of_pow_bounds 101 hL_ge2
      ((inv_le_one_of_one_le₀ (one_le_pow₀ hL_ge1)).trans hXc_ge1) hXc_hi)
  have hδ_nn : 0 ≤ δ_diag := div_nonneg (Real.log_nonneg hKd_ge1) hL_pos.le
  have hδ_hi : δ_diag ≤ 60 * Real.log L / L :=
    (le_abs_self δ_diag).trans (abs_log_div_le_of_pow_bounds 60 hL_ge2
      ((inv_le_one_of_one_le₀ (one_le_pow₀ hL_ge1)).trans hKd_ge1) hKd_hi)
  have hHB_pos : 0 < H / B := lt_of_lt_of_le (inv_pos.mpr hL_pos) hHB_lo
  have hL1_inv : L⁻¹ = (L ^ 1)⁻¹ := by rw [pow_one]
  have hc₁_abs : |c₁| ≤ 116 * Real.log L / L := by
    refine abs_log_div_le_of_pow_bounds 116 hL_ge2 ?_ ?_
    · calc (L ^ 116)⁻¹ = (L ^ 56)⁻¹ / L ^ 60 := by rw [inv_pow_div_pow]
        _ ≤ coneAlpha1 p / (K_w B : ℝ) :=
            div_le_div₀ hα1_pos.le hα1_lo (lt_of_lt_of_le zero_lt_one hKw_ge1) hKw_hi
    · calc coneAlpha1 p / (K_w B : ℝ) ≤ coneAlpha1 p := div_le_self hα1_pos.le hKw_ge1
        _ ≤ L ^ 1 := by rw [pow_one]; exact hα1_hi
        _ ≤ L ^ 116 := pow_le_pow_right₀ hL_ge1 (by omega)
  have hc₂_abs : |c₂| ≤ 270 * Real.log L / L := by
    refine abs_log_div_le_of_pow_bounds 270 hL_ge2 ?_ ?_
    · have hαS2_lo : (L ^ 224)⁻¹ ≤ coneAlphaS p ^ 2 := by
        calc (L ^ 224)⁻¹ = ((L ^ 112)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
          _ ≤ coneAlphaS p ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg hL_pos.le 112)) hαS_lo 2
      have h1 : (L ^ 270)⁻¹ = (L ^ 224)⁻¹ * L⁻¹ * (L ^ 45)⁻¹ := by
        calc (L ^ 270)⁻¹ = (L ^ 225)⁻¹ * (L ^ 45)⁻¹ := (inv_pow_mul_inv_pow L 225 45).symm
          _ = ((L ^ 224)⁻¹ * (L ^ 1)⁻¹) * (L ^ 45)⁻¹ := by
              rw [(inv_pow_mul_inv_pow L 224 1).symm]
          _ = (L ^ 224)⁻¹ * L⁻¹ * (L ^ 45)⁻¹ := by rw [← hL1_inv]
      calc (L ^ 270)⁻¹ = (L ^ 224)⁻¹ * L⁻¹ * (L ^ 45)⁻¹ := h1
        _ ≤ coneAlphaS p ^ 2 * (H / B) * coneKappa p :=
            mul_le_mul
              (mul_le_mul hαS2_lo hHB_lo (inv_nonneg.mpr hL_pos.le) (sq_nonneg _))
              hκ_lo (inv_nonneg.mpr (pow_nonneg hL_pos.le 45))
              (mul_nonneg (sq_nonneg _) hHB_pos.le)
    · have hαS2_hi : coneAlphaS p ^ 2 ≤ L ^ 74 := by
        calc coneAlphaS p ^ 2 ≤ (L ^ 37) ^ 2 := pow_le_pow_left₀ hαS_pos.le hαS_hi 2
          _ = L ^ 74 := by rw [← pow_mul]
      calc coneAlphaS p ^ 2 * (H / B) * coneKappa p
          ≤ L ^ 74 * 1 * L ^ 56 :=
            mul_le_mul (mul_le_mul hαS2_hi hHB_hi hHB_pos.le (pow_nonneg hL_pos.le 74))
              hκ_hi hκ_pos.le (mul_nonneg (pow_nonneg hL_pos.le 74) zero_le_one)
        _ = L ^ 130 := by rw [mul_one, ← pow_add]
        _ ≤ L ^ 270 := pow_le_pow_right₀ hL_ge1 (by omega)
  have hc₃_abs : |c₃| ≤ 368 * Real.log L / L := by
    refine abs_log_div_le_of_pow_bounds 368 hL_ge2 ?_ ?_
    · have hden_hi : (H / B) * coneKappa p ≤ L ^ 56 := by
        calc (H / B) * coneKappa p ≤ 1 * L ^ 56 :=
              mul_le_mul hHB_hi hκ_hi hκ_pos.le zero_le_one
          _ = L ^ 56 := one_mul _
      calc (L ^ 368)⁻¹ ≤ (L ^ 56)⁻¹ :=
            inv_anti₀ (pow_pos hL_pos 56) (pow_le_pow_right₀ hL_ge1 (by omega))
        _ = 1 / L ^ 56 := (one_div _).symm
        _ ≤ (Z_cut B : ℝ) ^ 2 / ((H / B) * coneKappa p) :=
            div_le_div₀ (sq_nonneg _) (one_le_pow₀ hZc_ge1) (mul_pos hHB_pos hκ_pos) hden_hi
    · have hden_lo : (L ^ 46)⁻¹ ≤ (H / B) * coneKappa p := by
        calc (L ^ 46)⁻¹ = (L ^ 1)⁻¹ * (L ^ 45)⁻¹ := by rw [inv_pow_mul_inv_pow]
          _ = L⁻¹ * (L ^ 45)⁻¹ := by rw [← hL1_inv]
          _ ≤ (H / B) * coneKappa p :=
              mul_le_mul hHB_lo hκ_lo (inv_nonneg.mpr (pow_nonneg hL_pos.le 45)) hHB_pos.le
      calc (Z_cut B : ℝ) ^ 2 / ((H / B) * coneKappa p)
          ≤ L ^ 322 / (L ^ 46)⁻¹ :=
            div_le_div₀ (pow_nonneg hL_pos.le 322) hZc2_hi
              (inv_pos.mpr (pow_pos hL_pos 46)) hden_lo
        _ = L ^ 368 := by rw [div_inv_eq_mul, ← pow_add]
  have hMain_eq := polarConeMainReal_eq_perturbed_integral hB hα1_pos hαS_pos hκ_pos
  dsimp only at hMain_eq
  let Ip : ℝ := ∫ a in (min a₀ 1)..(1 : ℝ),
    ∫ b in (min (a + δ_diag) 1)..(1 : ℝ), g_pert c₁ c₂ c₃ a b
  change polarConeMainReal B p = H * omegaIntegrand p * L ^ 3 * Ip at hMain_eq
  have herr1 : |polarConeReal B p - polarConeMainReal B p| ≤
      2 * B * L ^ 2 * omegaIntegrand p := abs_polarConeReal_sub_main_le hB huv_ne hw_ne
  have herr2_int : |Ip - alphaPeyre / 6| ≤ 1076 * Real.log L / L := by
    have h1 := abs_perturbed_cone_integral_sub_alphaPeyre_le ha₀_nn hδ_nn c₁ c₂ c₃
    change |Ip - alphaPeyre / 6| ≤ _ at h1
    calc |Ip - alphaPeyre / 6|
        ≤ |c₁| + |c₂| + |c₃| + 2 * δ_diag + 2 * a₀ := h1
      _ ≤ 116 * Real.log L / L + 270 * Real.log L / L + 368 * Real.log L / L +
            2 * (60 * Real.log L / L) + 2 * (101 * Real.log L / L) := by linarith
      _ = 1076 * Real.log L / L := by ring
  have herr2 : |polarConeMainReal B p - (alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p| ≤
      1076 * B * L ^ 2 * Real.log L * omegaIntegrand p := by
    rw [hMain_eq]
    have hfac : H * omegaIntegrand p * L ^ 3 * Ip -
        (alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p =
      (H * L ^ 3 * omegaIntegrand p) * (Ip - alphaPeyre / 6) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    calc (H * L ^ 3 * omegaIntegrand p) * |Ip - alphaPeyre / 6|
        ≤ (B * L ^ 3 * omegaIntegrand p) * (1076 * Real.log L / L) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH_le_B (by positivity)) hΩ_nn)
            herr2_int (abs_nonneg _) (by positivity)
      _ = 1076 * B * L ^ 2 * Real.log L * omegaIntegrand p := by field_simp [hL_pos.ne']
  have herr3 : |(alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p -
        (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p| ≤
      B * L ^ 2 * omegaIntegrand p := by
    have hα_le1 : alphaPeyre / 6 ≤ 1 := by unfold alphaPeyre; norm_num
    have hα_nn : 0 ≤ alphaPeyre / 6 := by unfold alphaPeyre; norm_num
    have hL_le_B : L ≤ B := by
      have h := Real.add_one_le_exp L; rw [Real.exp_log hB_pos] at h; linarith
    have hBH_le1 : B - H ≤ 1 := by linarith
    have hBH_nn : 0 ≤ B - H := by linarith
    have hfac : (alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p -
        (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p =
      -((alphaPeyre / 6) * (B - H) * L * (L ^ 2 * omegaIntegrand p)) := by ring
    rw [hfac, abs_neg, abs_of_nonneg (by positivity)]
    have h1 : (alphaPeyre / 6) * (B - H) * L ≤ B := by
      calc (alphaPeyre / 6) * (B - H) * L
          ≤ (1 * 1) * B :=
            mul_le_mul (mul_le_mul hα_le1 hBH_le1 hBH_nn zero_le_one) hL_le_B
              hL_pos.le (by norm_num)
        _ = B := by ring
    calc (alphaPeyre / 6) * (B - H) * L * (L ^ 2 * omegaIntegrand p)
        ≤ B * (L ^ 2 * omegaIntegrand p) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = B * L ^ 2 * omegaIntegrand p := by ring
  have hBL2_le : B * L ^ 2 * omegaIntegrand p ≤ B * L ^ 2 * Real.log L * omegaIntegrand p :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hlogL_ge1) hΩ_nn
  calc |polarConeReal B p - (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p|
      = |(polarConeReal B p - polarConeMainReal B p) +
          (polarConeMainReal B p - (alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p) +
          ((alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p -
            (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p)| := by congr 1; ring
    _ ≤ |polarConeReal B p - polarConeMainReal B p| +
          |polarConeMainReal B p - (alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p| +
          |(alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p -
            (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p| := by
        have h1 := abs_add_le
          ((polarConeReal B p - polarConeMainReal B p) +
            (polarConeMainReal B p - (alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p))
          ((alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p -
            (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p)
        have h2 := abs_add_le (polarConeReal B p - polarConeMainReal B p)
          (polarConeMainReal B p - (alphaPeyre / 6) * H * L ^ 3 * omegaIntegrand p)
        exact h1.trans (add_le_add h2 le_rfl)
    _ ≤ 2 * (B * L ^ 2 * omegaIntegrand p) +
          1076 * B * L ^ 2 * Real.log L * omegaIntegrand p +
          B * L ^ 2 * omegaIntegrand p := by
        have : 2 * B * L ^ 2 * omegaIntegrand p = 2 * (B * L ^ 2 * omegaIntegrand p) := by ring
        rw [← this]
        exact add_le_add (add_le_add herr1 herr2) herr3
    _ ≤ 2 * (B * L ^ 2 * Real.log L * omegaIntegrand p) +
          1076 * B * L ^ 2 * Real.log L * omegaIntegrand p +
          (B * L ^ 2 * Real.log L * omegaIntegrand p) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hBL2_le zero_le_two) le_rfl) hBL2_le
    _ = 1079 * B * L ^ 2 * Real.log L * omegaIntegrand p := by ring
    _ ≤ 1080 * B * L ^ 2 * Real.log L * omegaIntegrand p := by
        have : 0 ≤ B * L ^ 2 * Real.log L * omegaIntegrand p := by positivity
        linarith

private lemma abs_shavedConeIntegral_sub_peyre_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 32 ≤ B →
      |shavedConeIntegral B - (alphaPeyre / 6) * omegaInfty * B * (Real.log B) ^ 3| ≤
        C * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
  obtain ⟨C_tail, hCt_pos, htail⟩ := setIntegral_omegaIntegrand_compl_goodParamSet_le
  have hΩ_pos : 0 < omegaInfty := omegaInfty_pos
  refine ⟨1080 * omegaInfty + 3 * C_tail + 1, by positivity, fun B hB => ?_⟩
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  set L : ℝ := Real.log B
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_ge2 : 2 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (exp_one_lt_three.le.trans (by linarith))
  let S : Set (ℝ × ℝ × ℝ) := goodParamSet L
  have hS_meas : MeasurableSet S := measurableSet_goodParamSet L
  have hint_cone : Integrable (polarConeReal B) volume := integrable_polarConeReal hB
  have hint_om : Integrable omegaIntegrand volume := integrable_omegaIntegrand
  have hsplit_cone : shavedConeIntegral B =
      (∫ p in S, polarConeReal B p) + (∫ p in Sᶜ, polarConeReal B p) := by
    rw [shavedConeIntegral_eq_integral_polarConeReal hB,
      ← integral_add_compl hS_meas hint_cone]
  have hsplit_om : omegaInfty =
      (∫ p in S, omegaIntegrand p) + (∫ p in Sᶜ, omegaIntegrand p) := by
    unfold omegaInfty omegaIntegrand omegaDenom at hint_om ⊢
    exact (integral_add_compl hS_meas hint_om).symm
  -- Bound on `S`
  have hS_diff :
      |(∫ p in S, polarConeReal B p) -
          (alphaPeyre / 6) * B * L ^ 3 * (∫ p in S, omegaIntegrand p)| ≤
        1080 * omegaInfty * B * L ^ 2 * Real.log L := by
    rw [← integral_const_mul, ← integral_sub hint_cone.integrableOn
      (hint_om.integrableOn.const_mul _)]
    have hnorm := norm_integral_le_integral_norm
      (μ := volume.restrict S)
      (fun p => polarConeReal B p - (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p)
    simp only [Real.norm_eq_abs] at hnorm
    have hint_abs : IntegrableOn
        (fun p => |polarConeReal B p - (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p|) S :=
      (hint_cone.integrableOn.sub (hint_om.integrableOn.const_mul _)).norm
    have hmono : (∫ p in S, |polarConeReal B p -
          (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p|) ≤
        ∫ p in S, (1080 * B * L ^ 2 * Real.log L) * omegaIntegrand p := by
      refine setIntegral_mono_on hint_abs (hint_om.integrableOn.const_mul _) hS_meas ?_
      intro p hp
      have hb := abs_polarConeReal_sub_peyre_on_goodParamSet_le hB hp
      dsimp [L] at hb ⊢
      linarith
    have hS_le_om : (∫ p in S, omegaIntegrand p) ≤ omegaInfty := by
      have hc_nn : 0 ≤ ∫ p in Sᶜ, omegaIntegrand p :=
        setIntegral_nonneg hS_meas.compl (fun p _ => omegaIntegrand_nonneg p)
      linarith [hsplit_om]
    rw [integral_const_mul] at hmono
    calc |(∫ p in S, (polarConeReal B p - (alphaPeyre / 6) * B * L ^ 3 * omegaIntegrand p))|
        ≤ (1080 * B * L ^ 2 * Real.log L) * ∫ p in S, omegaIntegrand p := hnorm.trans hmono
      _ ≤ (1080 * B * L ^ 2 * Real.log L) * omegaInfty :=
          mul_le_mul_of_nonneg_left hS_le_om (by positivity)
      _ = 1080 * omegaInfty * B * L ^ 2 * Real.log L := by ring
  -- Tail bounds on `Sᶜ`
  have hSc_cone_nn : 0 ≤ ∫ p in Sᶜ, polarConeReal B p :=
    setIntegral_nonneg hS_meas.compl (fun p _ => (polarConeReal_bounds hB p).2.1)
  have hSc_cone_hi : (∫ p in Sᶜ, polarConeReal B p) ≤ 2 * C_tail * B * L ^ 2 := by
    have hm : (∫ p in Sᶜ, polarConeReal B p) ≤
        ∫ p in Sᶜ, (2 * B * L ^ 3) * omegaIntegrand p := by
      refine setIntegral_mono_on hint_cone.integrableOn
        (hint_om.integrableOn.const_mul _) hS_meas.compl ?_
      intro p _; exact (polarConeReal_bounds hB p).2.2
    rw [integral_const_mul] at hm
    calc (∫ p in Sᶜ, polarConeReal B p)
        ≤ (2 * B * L ^ 3) * (C_tail / L) :=
          hm.trans (mul_le_mul_of_nonneg_left (htail L hL_ge2) (by positivity))
      _ = 2 * C_tail * B * L ^ 2 := by field_simp [hL_pos.ne']
  have hSc_om_nn : 0 ≤ (alphaPeyre / 6) * B * L ^ 3 * (∫ p in Sᶜ, omegaIntegrand p) := by
    have hα_nn : 0 ≤ alphaPeyre / 6 := by unfold alphaPeyre; norm_num
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg hS_meas.compl (fun p _ => omegaIntegrand_nonneg p))
  have hSc_om_hi : (alphaPeyre / 6) * B * L ^ 3 * (∫ p in Sᶜ, omegaIntegrand p) ≤
      C_tail * B * L ^ 2 := by
    have hα_le1 : alphaPeyre / 6 ≤ 1 := by unfold alphaPeyre; norm_num
    have hα_nn : 0 ≤ alphaPeyre / 6 := by unfold alphaPeyre; norm_num
    calc (alphaPeyre / 6) * B * L ^ 3 * (∫ p in Sᶜ, omegaIntegrand p)
        ≤ (1 * B * L ^ 3) * (C_tail / L) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le1 hB_pos.le) (by positivity))
            (htail L hL_ge2)
            (setIntegral_nonneg hS_meas.compl (fun p _ => omegaIntegrand_nonneg p))
            (by positivity)
      _ = C_tail * B * L ^ 2 := by field_simp [hL_pos.ne']
  have htri : |shavedConeIntegral B - (alphaPeyre / 6) * omegaInfty * B * L ^ 3| ≤
      |(∫ p in S, polarConeReal B p) -
        (alphaPeyre / 6) * B * L ^ 3 * (∫ p in S, omegaIntegrand p)| +
      |(∫ p in Sᶜ, polarConeReal B p)| +
      |(alphaPeyre / 6) * B * L ^ 3 * (∫ p in Sᶜ, omegaIntegrand p)| := by
    have heq : shavedConeIntegral B - (alphaPeyre / 6) * omegaInfty * B * L ^ 3 =
      ((∫ p in S, polarConeReal B p) -
        (alphaPeyre / 6) * B * L ^ 3 * (∫ p in S, omegaIntegrand p)) +
      (∫ p in Sᶜ, polarConeReal B p) -
      (alphaPeyre / 6) * B * L ^ 3 * (∫ p in Sᶜ, omegaIntegrand p) := by
      rw [hsplit_cone, hsplit_om]; ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_of_nonneg hSc_cone_nn, abs_of_nonneg hSc_om_nn] at htri
  have htail_logL : C_tail * B * L ^ 2 ≤ C_tail * B * L ^ 2 * Real.log L :=
    le_mul_of_one_le_right (by positivity) hlogL_ge1
  have hBL2_pos : 0 ≤ B * L ^ 2 * Real.log L := by positivity
  nlinarith

/-! ### Section 5: Final Assembly of Quantitative Thin-Set Manin–Peyre for All `B ≥ 3` -/

/-- **Quantitative Thin-Set Manin–Peyre Formula Implementation for All `B ≥ 3`**. -/
theorem fano43_thin_manin_peyre_error_impl :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 3 ≤ B →
      |((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3| ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, herr_lat⟩ := abs_openTriples_sub_eulerProduct_cone_le
  obtain ⟨C₂, hC₂_pos, herr_cone⟩ := abs_shavedConeIntegral_sub_peyre_le
  have hEP_pos : 0 < eulerProductAdic := tendsto_eulerProductAdic_and_pos.2
  have hPeyre_pos : 0 < peyreConstant := peyreConstant_pos_impl
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three
  have hllog3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  let m₀ : ℝ := 3 * (Real.log 3) ^ 2 * (Real.log (Real.log 3)) ^ 2
  have hm₀_pos : 0 < m₀ := by dsimp [m₀]; positivity
  let M₀ : ℝ := ((thinComplementBoundedHeight (Real.exp 32)).ncard : ℝ) +
    peyreConstant * Real.exp 32 * (32 : ℝ) ^ 3 + 1
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  let C_big : ℝ := C₁ + eulerProductAdic * C₂
  refine ⟨C_big + M₀ / m₀, by dsimp [C_big]; positivity, fun B hB3 => ?_⟩
  by_cases hB32 : Real.exp 32 ≤ B
  · -- Large `B ≥ exp 32` regime
    have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB32
    set L : ℝ := Real.log B
    have hL : 32 ≤ L := by
      dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB32
    have hlogL_ge1 : 1 ≤ Real.log L := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (exp_one_lt_three.le.trans (by linarith))
    have hcard_eq : ((thinComplementBoundedHeight B).ncard : ℝ) =
        ((openTriplesFinset B).card : ℝ) := by
      exact_mod_cast ncard_thinComplementBoundedHeight_eq B
    rw [hcard_eq]
    have hpeyre_split : peyreConstant * B * L ^ 3 =
        eulerProductAdic * ((alphaPeyre / 6) * omegaInfty * B * L ^ 3) := by
      unfold peyreConstant; ring
    have htri : |((openTriplesFinset B).card : ℝ) - peyreConstant * B * L ^ 3| ≤
        |((openTriplesFinset B).card : ℝ) - eulerProductAdic * shavedConeIntegral B| +
        eulerProductAdic *
          |shavedConeIntegral B - (alphaPeyre / 6) * omegaInfty * B * L ^ 3| := by
      have heq : ((openTriplesFinset B).card : ℝ) - peyreConstant * B * L ^ 3 =
        (((openTriplesFinset B).card : ℝ) - eulerProductAdic * shavedConeIntegral B) +
        eulerProductAdic *
          (shavedConeIntegral B - (alphaPeyre / 6) * omegaInfty * B * L ^ 3) := by
        rw [hpeyre_split]; ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hEP_pos]
    have h1 := herr_lat B hB32
    have h2 := herr_cone B hB32
    have hlog_sq : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith
    have h2' : eulerProductAdic *
          |shavedConeIntegral B - (alphaPeyre / 6) * omegaInfty * B * L ^ 3| ≤
        (eulerProductAdic * C₂) * B * L ^ 2 * (Real.log L) ^ 2 := by
      calc eulerProductAdic *
            |shavedConeIntegral B - (alphaPeyre / 6) * omegaInfty * B * L ^ 3|
          ≤ eulerProductAdic * (C₂ * B * L ^ 2 * Real.log L) :=
            mul_le_mul_of_nonneg_left h2 hEP_pos.le
        _ = (eulerProductAdic * C₂ * B * L ^ 2) * Real.log L := by ring
        _ ≤ (eulerProductAdic * C₂ * B * L ^ 2) * (Real.log L) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = (eulerProductAdic * C₂) * B * L ^ 2 * (Real.log L) ^ 2 := by ring
    have hextra : 0 ≤ (M₀ / m₀) * B * L ^ 2 * (Real.log L) ^ 2 := by positivity
    dsimp [L, C_big] at h1 htri h2' hextra ⊢
    linarith
  · -- Compact `3 ≤ B < exp 32` regime via Northcott finiteness
    push Not at hB32
    have hB_pos : 0 < B := by linarith
    have hlogB_ge : Real.log 3 ≤ Real.log B := Real.log_le_log (by norm_num) hB3
    have hlogB_hi : Real.log B ≤ 32 := by
      have := Real.log_le_log hB_pos hB32.le
      rwa [Real.log_exp] at this
    have hllogB_ge : Real.log (Real.log 3) ≤ Real.log (Real.log B) :=
      Real.log_le_log (lt_trans zero_lt_one hlog3_gt1) hlogB_ge
    have hm₀_le : m₀ ≤ B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
      dsimp [m₀]
      have h1 : 3 * (Real.log 3) ^ 2 ≤ B * (Real.log B) ^ 2 :=
        mul_le_mul hB3 (pow_le_pow_left₀ (by positivity) hlogB_ge 2) (by positivity) hB_pos.le
      have h2 : (Real.log (Real.log 3)) ^ 2 ≤ (Real.log (Real.log B)) ^ 2 :=
        pow_le_pow_left₀ hllog3_pos.le hllogB_ge 2
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hfin32 : (thinComplementBoundedHeight (Real.exp 32)).Finite :=
      (northcott_finite (Real.exp 32)).subset (fun _ h => h.2)
    have hsub : thinComplementBoundedHeight B ⊆ thinComplementBoundedHeight (Real.exp 32) :=
      fun _ h => ⟨h.1, h.2.trans hB32.le⟩
    have hncard_le : ((thinComplementBoundedHeight B).ncard : ℝ) ≤
        ((thinComplementBoundedHeight (Real.exp 32)).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hfin32
    have hmain_hi : peyreConstant * B * (Real.log B) ^ 3 ≤
        peyreConstant * Real.exp 32 * (32 : ℝ) ^ 3 := by
      have hlogB_nn : 0 ≤ Real.log B := le_trans (le_trans zero_le_one hlog3_gt1.le) hlogB_ge
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hB32.le hPeyre_pos.le)
        (pow_le_pow_left₀ hlogB_nn hlogB_hi 3)
        (by positivity) (by positivity)
    have habs_le_M₀ :
        |((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3| ≤
          M₀ := by
      refine (abs_sub _ _).trans ?_
      have hnn1 : (0 : ℝ) ≤ ((thinComplementBoundedHeight B).ncard : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ peyreConstant * B * (Real.log B) ^ 3 := by
        have : 0 ≤ Real.log B := le_trans (le_trans zero_le_one hlog3_gt1.le) hlogB_ge
        positivity
      rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
      dsimp [M₀]; linarith
    have hM₀_scale : M₀ ≤ (M₀ / m₀) * (B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2) := by
      calc M₀ = (M₀ / m₀) * m₀ := (div_mul_cancel₀ M₀ hm₀_pos.ne').symm
        _ ≤ (M₀ / m₀) * (B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2) :=
            mul_le_mul_of_nonneg_left hm₀_le (div_nonneg hM₀_pos.le hm₀_pos.le)
    have hextra : 0 ≤ C_big * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
      dsimp [C_big]; positivity
    linarith

end TruthMines.FanoThreefold43Manin

end
