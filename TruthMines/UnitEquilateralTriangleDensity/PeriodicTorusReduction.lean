import TruthMines.UnitEquilateralTriangleDensity.Defs
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Periodic Torus Reduction for Upper Banach Density (`UnitAddTorus (Fin 2)`)

Reduces upper-bounding `upperBanachDensity E` (and hence `unitEquilateralSupremeDensity`) for arbitrary
Lebesgue-measurable unit-equilateral-triangle-avoiding sets `E ⊆ ℝ²` to bounding the Haar
probability measure `(volume S).toReal` of measurable subsets `S ⊆ UnitAddTorus (Fin 2)` whose
pullback under `p ↦ (p₀ / L, p₁ / L) mod ℤ²` (`L > 4`) avoids unit equilateral triangles in `ℝ²`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

noncomputable section

open scoped Pointwise
open MeasureTheory Set

/-- Two-dimensional unit additive torus `(ℝ / ℤ)²`. -/
abbrev Torus2 := UnitAddTorus (Fin 2)

/-- Normalize Haar measure on `UnitAddCircle = ℝ / ℤ` to total measure `1`, matching
`Mathlib.Analysis.Fourier.AddCircleMulti`. -/
scoped instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

scoped instance instIsAddHaarMeasureUnitAddCircle :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

scoped instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Projection `p ↦ (p₀ / L, p₁ / L) mod ℤ²` from `Plane = ℝ²` to `Torus2 = (ℝ / ℤ)²`. -/
noncomputable def planeToTorus (L : ℝ) (p : Plane) : Torus2 :=
  fun i => ((p i / L : ℝ) : UnitAddCircle)

theorem planeToTorus_add (L : ℝ) (p q : Plane) :
    planeToTorus L (p + q) = planeToTorus L p + planeToTorus L q := by
  ext i
  change (((p i + q i) / L : ℝ) : UnitAddCircle) =
    ((p i / L : ℝ) : UnitAddCircle) + ((q i / L : ℝ) : UnitAddCircle)
  rw [add_div, QuotientAddGroup.mk_add]

theorem measurable_planeToTorus (L : ℝ) : Measurable (planeToTorus L) := by
  refine Measurable.of_eval fun i => ?_
  have hc : Continuous (fun p : Plane => p i / L) :=
    Continuous.div_const ((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin 2 => ℝ)) L
  exact AddCircle.measurable_mk'.comp hc.measurable

/-- A torus subset `S ⊆ (ℝ / ℤ)²` avoids `L`-scaled unit equilateral triangles if no unit
equilateral triangle `{p, q, r} ⊆ ℝ²` projects into `S` under `planeToTorus L`. -/
def AvoidsTorusEquilateralTriangle (L : ℝ) (S : Set Torus2) : Prop :=
  ∀ ⦃p q r : Plane⦄, IsUnitEquilateralTriangle p q r →
    ¬ (planeToTorus L p ∈ S ∧ planeToTorus L q ∈ S ∧ planeToTorus L r ∈ S)

/-- Inner margin-1 square `u + [1, L - 1]²` inside `squareAt u L`. -/
def innerSquareAt (u : Plane) (L : ℝ) : Set Plane :=
  {p : Plane | ∀ i : Fin 2, u i + 1 ≤ p i ∧ p i ≤ u i + L - 1}

private lemma innerSquareAt_subset_squareAt (u : Plane) {L : ℝ} (_hL : 4 < L) :
    innerSquareAt u L ⊆ squareAt u L := by
  intro p hp i
  have hi := hp i
  exact ⟨by linarith, by linarith⟩

private lemma measurableSet_innerSquareAt (u : Plane) (L : ℝ) :
    MeasurableSet (innerSquareAt u L) := by
  have heq : innerSquareAt u L =
      {p : Plane | p 0 ∈ Icc (u 0 + 1) (u 0 + L - 1) ∧ p 1 ∈ Icc (u 1 + 1) (u 1 + L - 1)} := by
    ext p; simp [innerSquareAt, Fin.forall_fin_two]
  rw [heq]
  exact measurableSet_planeBox measurableSet_Icc measurableSet_Icc

private lemma volume_innerSquareAt (u : Plane) {L : ℝ} (hL : 4 < L) :
    volume (innerSquareAt u L) = ENNReal.ofReal ((L - 2) ^ 2) := by
  have heq : innerSquareAt u L =
      {p : Plane | p 0 ∈ Icc (u 0 + 1) (u 0 + L - 1) ∧ p 1 ∈ Icc (u 1 + 1) (u 1 + L - 1)} := by
    ext p; simp [innerSquareAt, Fin.forall_fin_two]
  rw [heq, volume_planeBox measurableSet_Icc measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
  have hs0 : u 0 + L - 1 - (u 0 + 1) = L - 2 := by ring
  have hs1 : u 1 + L - 1 - (u 1 + 1) = L - 2 := by ring
  rw [hs0, hs1, ← ENNReal.ofReal_mul (by linarith)]
  ring_nf

/-- Scaled copy of `(E ∩ innerSquareAt u L) - u` inside `[1/L, (L-1)/L]² ⊆ (0, 1]²`. -/
def scaledInnerSet (E : Set Plane) (u : Plane) (L : ℝ) : Set (Fin 2 → ℝ) :=
  {y : Fin 2 → ℝ | (∀ i : Fin 2, 1 / L ≤ y i ∧ y i ≤ (L - 1) / L) ∧
    WithLp.toLp 2 (fun i => u i + L * y i) ∈ E}

/-- Torus subset obtained by pulling `scaledInnerSet E u L` back via `measurableEquivPiIoc 0`. -/
noncomputable def periodizedTorusSet (E : Set Plane) (u : Plane) (L : ℝ) : Set Torus2 :=
  (Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)) ⁻¹' scaledInnerSet E u L

private lemma measurableSet_scaledInnerSet {E : Set Plane} (hE : MeasurableSet E)
    (u : Plane) (L : ℝ) : MeasurableSet (scaledInnerSet E u L) := by
  have hbox : MeasurableSet {y : Fin 2 → ℝ | ∀ i : Fin 2, 1 / L ≤ y i ∧ y i ≤ (L - 1) / L} := by
    have heq : {y : Fin 2 → ℝ | ∀ i : Fin 2, 1 / L ≤ y i ∧ y i ≤ (L - 1) / L} =
        univ.pi (fun _ : Fin 2 => Icc (1 / L) ((L - 1) / L)) := by
      ext y; simp only [mem_univ_pi, mem_Icc]; rfl
    rw [heq]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hmap : Continuous (fun y : Fin 2 → ℝ => WithLp.toLp 2 (fun i => u i + L * y i)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fun_prop)
  exact hbox.inter (hE.preimage hmap.measurable)

theorem measurableSet_periodizedTorusSet {E : Set Plane} (hE : MeasurableSet E)
    (u : Plane) (L : ℝ) : MeasurableSet (periodizedTorusSet E u L) :=
  (measurableSet_scaledInnerSet hE u L).preimage
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)).measurable)

private lemma coord_diff_le_dist (p q : Plane) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  have h1 : dist (p i) (q i) ≤ dist p q := PiLp.dist_apply_le p q i
  simpa [Real.dist_eq] using h1

private lemma int_shift_eq_zero_of_short {L x y : ℝ} {m : ℤ}
    (hL : 4 < L) (hx : 1 / L ≤ x ∧ x ≤ (L - 1) / L) (hy : 1 / L ≤ y ∧ y ≤ (L - 1) / L)
    (hdiff : |L * (x - y + (m : ℝ))| ≤ 1) : m = 0 := by
  have hL_pos : 0 < L := by linarith
  have hxL : 1 ≤ L * x ∧ L * x ≤ L - 1 :=
    ⟨(div_le_iff₀' hL_pos).mp hx.1, (le_div_iff₀' hL_pos).mp hx.2⟩
  have hyL : 1 ≤ L * y ∧ L * y ≤ L - 1 :=
    ⟨(div_le_iff₀' hL_pos).mp hy.1, (le_div_iff₀' hL_pos).mp hy.2⟩
  have hexp : L * (x - y + (m : ℝ)) = (L * x - L * y) + L * (m : ℝ) := by ring
  rw [hexp, abs_le] at hdiff
  by_contra hm0
  rcases lt_or_gt_of_ne hm0 with hneg | hpos
  · have hm_le : (m : ℝ) ≤ -1 := by
      have : m ≤ -1 := by omega
      exact_mod_cast this
    nlinarith
  · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := by omega
      exact_mod_cast this
    nlinarith

theorem avoidsTorusEquilateralTriangle_periodizedTorusSet {E : Set Plane}
    (hE : AvoidsUnitEquilateralTriangle E) (u : Plane) {L : ℝ} (hL : 4 < L) :
    AvoidsTorusEquilateralTriangle L (periodizedTorusSet E u L) := by
  intro p q r htri ⟨hp, hq, hr⟩
  have hL_pos : 0 < L := by linarith
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  let yp : Fin 2 → ℝ := (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) (planeToTorus L p)).1
  let yq : Fin 2 → ℝ := (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) (planeToTorus L q)).1
  let yr : Fin 2 → ℝ := (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) (planeToTorus L r)).1
  have hp_in : yp ∈ scaledInnerSet E u L := hp
  have hq_in : yq ∈ scaledInnerSet E u L := hq
  have hr_in : yr ∈ scaledInnerSet E u L := hr
  have lift_z : ∀ (w : Plane),
      let yw : Fin 2 → ℝ :=
        (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) (planeToTorus L w)).1
      ∀ i : Fin 2, ∃ m : ℤ, w i = L * (yw i + (m : ℝ)) := by
    intro w yw i
    have hcoe : ((yw i : ℝ) : UnitAddCircle) = ((w i / L : ℝ) : UnitAddCircle) := by
      change ((AddCircle.equivIoc (1 : ℝ) 0 ((w i / L : ℝ) : UnitAddCircle) : ℝ) : UnitAddCircle) = _
      exact AddCircle.coe_equivIoc
    rcases QuotientAddGroup.eq.mp hcoe with ⟨m, hm⟩
    simp only [zsmul_one] at hm
    refine ⟨m, ?_⟩
    have hwdiv : w i / L = yw i + (m : ℝ) := by linarith
    calc w i = L * (w i / L) := by field_simp
      _ = L * (yw i + (m : ℝ)) := by rw [hwdiv]
  let p' : Plane := WithLp.toLp 2 (fun i => u i + L * yp i)
  let q' : Plane := WithLp.toLp 2 (fun i => u i + L * yq i)
  let r' : Plane := WithLp.toLp 2 (fun i => u i + L * yr i)
  have hdist_eq : ∀ {a b : Plane} {ya yb : Fin 2 → ℝ}
      (ha : ∀ i, 1 / L ≤ ya i ∧ ya i ≤ (L - 1) / L)
      (hb : ∀ i, 1 / L ≤ yb i ∧ yb i ≤ (L - 1) / L)
      (hza : ∀ i, ∃ m : ℤ, a i = L * (ya i + (m : ℝ)))
      (hzb : ∀ i, ∃ m : ℤ, b i = L * (yb i + (m : ℝ)))
      (hd : dist a b = 1),
      dist (WithLp.toLp 2 (fun i => u i + L * ya i) : Plane)
           (WithLp.toLp 2 (fun i => u i + L * yb i) : Plane) = 1 := by
    intro a b ya yb ha hb hza hzb hd
    suffices hcoord : ∀ i : Fin 2, u i + L * ya i - (u i + L * yb i) = a i - b i by
      rw [← hd, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Real.dist_eq]
      change |u i + L * ya i - (u i + L * yb i)| ^ 2 = |a i - b i| ^ 2
      rw [hcoord i]
    intro i
    rcases hza i with ⟨ma, hma⟩
    rcases hzb i with ⟨mb, hmb⟩
    have hbd : |L * (ya i - yb i + ((ma - mb : ℤ) : ℝ))| ≤ 1 := by
      have heq_ab : a i - b i = L * (ya i - yb i + ((ma - mb : ℤ) : ℝ)) := by
        rw [hma, hmb]; push_cast; ring
      rw [← heq_ab, ← hd]
      exact coord_diff_le_dist a b i
    have hm0 : ma - mb = 0 := int_shift_eq_zero_of_short hL (ha i) (hb i) hbd
    have hma_eq : ma = mb := sub_eq_zero.mp hm0
    rw [hma, hmb, hma_eq]
    ring
  have htri' : IsUnitEquilateralTriangle p' q' r' :=
    ⟨hdist_eq hp_in.1 hq_in.1 (lift_z p) (lift_z q) htri.1,
     hdist_eq hq_in.1 hr_in.1 (lift_z q) (lift_z r) htri.2.1,
     hdist_eq hr_in.1 hp_in.1 (lift_z r) (lift_z p) htri.2.2⟩
  exact hE hp_in.2 hq_in.2 hr_in.2 htri'

private lemma scaledInnerSet_subset_unitIoc (E : Set Plane) (u : Plane) {L : ℝ} (hL : 4 < L) :
    scaledInnerSet E u L ⊆ {y : Fin 2 → ℝ | ∀ i, y i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)} := by
  intro y hy i
  have hL_pos : 0 < L := by linarith
  have h1 : 0 < 1 / L := by positivity
  have h2 : (L - 1) / L < 0 + 1 := by
    rw [zero_add, div_lt_one hL_pos]
    linarith
  exact ⟨lt_of_lt_of_le h1 (hy.1 i).1, le_trans (hy.1 i).2 (le_of_lt h2)⟩

theorem volume_periodizedTorusSet {E : Set Plane} (hE : MeasurableSet E)
    (u : Plane) {L : ℝ} (hL : 4 < L) :
    volume (periodizedTorusSet E u L) =
      ENNReal.ofReal ((L⁻¹) ^ 2) * volume (E ∩ innerSquareAt u L) := by
  have hL_pos : 0 < L := by linarith
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hS_meas := measurableSet_periodizedTorusSet hE u L
  have hscaled_meas := measurableSet_scaledInnerSet hE u L
  rw [← lintegral_indicator_one hS_meas,
    UnitAddTorus.lintegral_preimage ((periodizedTorusSet E u L).indicator 1) (0 : Fin 2 → ℝ)]
  have hind_eq :
      ∫⁻ (x : Fin 2 → ℝ) in {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)},
        (periodizedTorusSet E u L).indicator 1 (fun i => (x i : UnitAddCircle)) =
      ∫⁻ (x : Fin 2 → ℝ) in {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)},
        (scaledInnerSet E u L).indicator 1 x := by
    refine setLIntegral_congr_fun
      (by
        have heq : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin 2 → ℝ) i) ((0 : Fin 2 → ℝ) i + 1)} =
            univ.pi (fun _ : Fin 2 => Ioc (0 : ℝ) (0 + 1)) := by
          ext x; simp only [mem_univ_pi, Pi.zero_apply]; rfl
        rw [heq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
      (fun x hx => ?_)
    have hpt : Subtype.val (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)
        (fun i => (x i : UnitAddCircle))) = x := by
      ext i
      exact AddCircle.equivIoc_coe_of_mem (hx i)
    have hmem : ((fun i => (x i : UnitAddCircle)) ∈ periodizedTorusSet E u L) ↔
        x ∈ scaledInnerSet E u L := by
      unfold periodizedTorusSet
      change Subtype.val (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)
        (fun i => (x i : UnitAddCircle))) ∈ scaledInnerSet E u L ↔ _
      rw [hpt]
    by_cases hx_in : x ∈ scaledInnerSet E u L
    · rw [indicator_of_mem (hmem.mpr hx_in), indicator_of_mem hx_in]; rfl
    · rw [indicator_of_notMem (mt hmem.mp hx_in), indicator_of_notMem hx_in]
  rw [hind_eq, lintegral_indicator_one hscaled_meas, Measure.restrict_apply hscaled_meas,
    inter_eq_self_of_subset_left (scaledInnerSet_subset_unitIoc E u hL)]
  -- Now relate `volume (scaledInnerSet E u L)` on `Fin 2 → ℝ` to `volume (E ∩ innerSquareAt u L)`
  have hsmul : scaledInnerSet E u L =
      (L⁻¹ : ℝ) • ((fun i : Fin 2 => -u i) +ᵥ
        ((WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' (E ∩ innerSquareAt u L))) := by
    ext y
    simp only [Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · intro hy
      refine ⟨fun i => L * y i, ⟨fun i => u i + L * y i, ?_, ?_⟩, ?_⟩
      · refine ⟨hy.2, fun i => ?_⟩
        have hi := hy.1 i
        have h1 : 1 ≤ L * y i := (div_le_iff₀' hL_pos).mp hi.1
        have h2 : L * y i ≤ L - 1 := (le_div_iff₀' hL_pos).mp hi.2
        change u i + 1 ≤ u i + L * y i ∧ u i + L * y i ≤ u i + L - 1
        exact ⟨by linarith, by linarith⟩
      · ext i; simp
      · ext i; simp [hL_ne]
    · rintro ⟨w, ⟨z, ⟨hzE, hzin⟩, rfl⟩, rfl⟩
      have hz_eq : (fun i : Fin 2 => u i + L * (L⁻¹ * (-u i + z i))) = z := by
        ext i; field_simp; ring
      refine ⟨fun i => ?_, ?_⟩
      · have hi := hzin i
        change 1 / L ≤ L⁻¹ * (-u i + z i) ∧ L⁻¹ * (-u i + z i) ≤ (L - 1) / L
        have hzi0 : z i = (WithLp.toLp 2 z : Plane) i := rfl
        rw [← hzi0] at hi
        rw [div_eq_inv_mul, div_eq_inv_mul]
        exact ⟨mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt hL_pos)),
               mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt hL_pos))⟩
      · change (WithLp.toLp 2 (fun i : Fin 2 => u i + L * (L⁻¹ * (-u i + z i)))) ∈ E
        rw [hz_eq]; exact hzE
  rw [hsmul, Measure.addHaar_smul]
  have hrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hrank, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hL_pos))]
  have hvadd : volume ((fun i : Fin 2 => -u i) +ᵥ
      ((WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' (E ∩ innerSquareAt u L))) =
      volume ((WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' (E ∩ innerSquareAt u L)) := by
    have hpre_eq : (fun i : Fin 2 => -u i) +ᵥ
        ((WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' (E ∩ innerSquareAt u L)) =
        ((fun i : Fin 2 => u i) + ·) ⁻¹'
          ((WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' (E ∩ innerSquareAt u L)) := by
      ext x
      simp only [mem_vadd_set, vadd_eq_add, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hsum : (fun i : Fin 2 => u i) + ((fun i : Fin 2 => -u i) + z) = z := by ext i; simp
        rwa [hsum]
      · intro hx
        refine ⟨(fun i : Fin 2 => u i) + x, hx, ?_⟩
        ext i; simp
    rw [hpre_eq]
    exact measure_preimage_add volume (fun i : Fin 2 => u i) _
  rw [hvadd, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (hE.inter (measurableSet_innerSquareAt u L)).nullMeasurableSet]

/-- **Periodic Torus Reduction Theorem:**
If `u ≥ 0` bounds `(volume S).toReal` for every measurable `S ⊆ Torus2` avoiding `L`-scaled unit
equilateral triangles (for all `L > 4`), then `upperBanachDensity E ≤ u` for every measurable
`E ⊆ ℝ²` avoiding unit equilateral triangles. -/
theorem upperBanachDensity_le_of_torus_bound {u_bound : ℝ}
    (htorus : ∀ {L : ℝ}, 4 < L → ∀ S : Set Torus2,
      MeasurableSet S → AvoidsTorusEquilateralTriangle L S → (volume S).toReal ≤ u_bound)
    {E : Set Plane} (hEm : MeasurableSet E) (hEa : AvoidsUnitEquilateralTriangle E) :
    upperBanachDensity E ≤ u_bound := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := (upperBanachDensity E - u_bound) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have h_ev : ∀ᶠ L : ℝ in Filter.atTop,
      (⨆ u : Plane, squareDensityAt E u L) ≤ u_bound + ε := by
    rw [Filter.eventually_atTop]
    refine ⟨max 5 (4 / ε + 1), fun L hL => ?_⟩
    have hL4 : 4 < L := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hL)
    have hL_pos : 0 < L := by linarith
    have hL_eps : 4 / L ≤ ε := by
      have h1 : 4 / ε < L := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hL)
      rw [div_le_iff₀ hL_pos]
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    refine ciSup_le fun u => ?_
    have hS_bound := htorus hL4 (periodizedTorusSet E u L)
      (measurableSet_periodizedTorusSet hEm u L)
      (avoidsTorusEquilateralTriangle_periodizedTorusSet hEa u hL4)
    have hvolS := volume_periodizedTorusSet hEm u hL4
    have hfin_sq : volume (squareAt u L) ≠ ⊤ := by
      rw [volume_squareAt u (le_of_lt hL_pos)]; exact ENNReal.ofReal_ne_top
    have hfin_in : volume (E ∩ innerSquareAt u L) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_sq (measure_mono
        (Set.inter_subset_right.trans (innerSquareAt_subset_squareAt u hL4)))
    have htoS : (volume (periodizedTorusSet E u L)).toReal =
        (L⁻¹) ^ 2 * (volume (E ∩ innerSquareAt u L)).toReal := by
      rw [hvolS, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hdecomp : E ∩ squareAt u L ⊆
        (E ∩ innerSquareAt u L) ∪ (squareAt u L \ innerSquareAt u L) := by
      intro p ⟨hpE, hpsq⟩
      by_cases hpin : p ∈ innerSquareAt u L
      · exact Or.inl ⟨hpE, hpin⟩
      · exact Or.inr ⟨hpsq, hpin⟩
    have hdiff_vol : volume (squareAt u L \ innerSquareAt u L) =
        ENNReal.ofReal (4 * L - 4) := by
      rw [measure_sdiff (innerSquareAt_subset_squareAt u hL4)
        (measurableSet_innerSquareAt u L).nullMeasurableSet
        (ne_top_of_le_ne_top hfin_sq (measure_mono (innerSquareAt_subset_squareAt u hL4))),
        volume_squareAt u (le_of_lt hL_pos), volume_innerSquareAt u hL4,
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; ring
    have hvol_le : volume (E ∩ squareAt u L) ≤
        volume (E ∩ innerSquareAt u L) + ENNReal.ofReal (4 * L - 4) := by
      rw [← hdiff_vol]
      exact (measure_mono hdecomp).trans (measure_union_le _ _)
    have hto_le : (volume (E ∩ squareAt u L)).toReal ≤
        (volume (E ∩ innerSquareAt u L)).toReal + (4 * L - 4) := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_in, ENNReal.ofReal_ne_top⟩)
        hvol_le
      rwa [ENNReal.toReal_add hfin_in ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith)] at h1
    have hdens : squareDensityAt E u L ≤ (volume (periodizedTorusSet E u L)).toReal + 4 / L := by
      unfold squareDensityAt
      rw [htoS]
      have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL_pos
      have h1 : (volume (E ∩ squareAt u L)).toReal / L ^ 2 ≤
          ((volume (E ∩ innerSquareAt u L)).toReal + (4 * L - 4)) / L ^ 2 :=
        div_le_div_of_nonneg_right hto_le (le_of_lt hL2)
      have h2 : ((volume (E ∩ innerSquareAt u L)).toReal + (4 * L - 4)) / L ^ 2 =
          (L⁻¹) ^ 2 * (volume (E ∩ innerSquareAt u L)).toReal + (4 * L - 4) / L ^ 2 := by
        field_simp
      have h3 : (4 * L - 4) / L ^ 2 ≤ 4 / L := by
        rw [div_le_div_iff₀ hL2 hL_pos]
        nlinarith
      linarith
    linarith
  have hlim : upperBanachDensity E ≤ u_bound + ε := by
    unfold upperBanachDensity
    refine Filter.limsup_le_of_le ?_ h_ev
    exact ⟨0, fun a ha => by
      rcases (Filter.eventually_map.mp ha).exists with ⟨L, hL⟩
      exact le_trans (iSup_squareDensityAt_nonneg E L) hL⟩
  dsimp [ε] at hlim
  linarith

theorem unitEquilateralSupremeDensity_le_of_torus_bound {u_bound : ℝ}
    (htorus : ∀ {L : ℝ}, 4 < L → ∀ S : Set Torus2,
      MeasurableSet S → AvoidsTorusEquilateralTriangle L S → (volume S).toReal ≤ u_bound) :
    unitEquilateralSupremeDensity ≤ u_bound := by
  unfold unitEquilateralSupremeDensity
  refine csSup_le ⟨upperBanachDensity ∅, ∅, MeasurableSet.empty,
    fun _ _ _ hx => False.elim hx, rfl⟩ ?_
  rintro d ⟨E, hEm, hEa, rfl⟩
  exact upperBanachDensity_le_of_torus_bound htorus hEm hEa

end

end TruthMines.UnitEquilateralTriangleDensity
