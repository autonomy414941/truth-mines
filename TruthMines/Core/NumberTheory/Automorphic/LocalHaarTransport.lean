/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealCompletion
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WeilQuotient
public import TruthMines.Core.NumberTheory.Automorphic.LocalIntegralDeterminant
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TruthMines.Core.NumberTheory.Arith.Place.BaseField

/-! # Actual transport of all local general linear Haar normalizations

The finite-place hyperspecial normalization, the existing real-place
normalization and an arbitrary common complex Haar normalization are
preserved exactly by isomorphisms of the number-field completions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open NumberField Matrix Set _root_.MeasureTheory _root_.MeasureTheory.Measure Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
namespace TruthMines.Core.NumberTheory.Automorphic
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- The native completion field map induces the native matrix group
multiplicative homeomorphism, also at archimedean places. -/
def placeGLTransport (e : K ≃+* L) {v : Place K} {w : Place L}
    (h : w.comap e.toRingHom = v) (n : ℕ) :
    PlaceGL n v ≃ₜ* PlaceGL n w where
  toMulEquiv := Units.mapEquiv (Place.mapEquiv e h).mapMatrix.toMulEquiv
  continuous_toFun := by
    change Continuous (GeneralLinearGroup.map (Place.map e.toRingHom h))
    exact Units.continuous_map (continuous_id.matrix_map (Place.continuous_map _ _))
  continuous_invFun := by
    change Continuous (GeneralLinearGroup.map ((Place.mapEquiv e h).symm.toRingHom))
    rw [Place.mapEquiv_symm]
    change Continuous (GeneralLinearGroup.map (Place.map e.symm.toRingHom (Place.comap_symm_eq e h)))
    exact Units.continuous_map (continuous_id.matrix_map (Place.continuous_map _ _))

@[simp] theorem placeGLTransport_entry (e : K ≃+* L) {v : Place K} {w : Place L}
    (h : w.comap e.toRingHom = v) (n : ℕ) (g : PlaceGL n v) (i j : Fin n) :
    placeGLTransport e h n g i j = Place.map e.toRingHom h (g i j) := rfl

theorem placeGLTransport_det (e : K ≃+* L) {v : Place K} {w : Place L}
    (h : w.comap e.toRingHom = v) (n : ℕ) (g : PlaceGL n v) :
    (placeGLTransport e h n g).val.det = Place.map e.toRingHom h g.val.det := by
  have hM : (placeGLTransport e h n g).val = g.val.map (Place.map e.toRingHom h) := by
    ext i j
    exact placeGLTransport_entry e h n g i j
  rw [hM]
  exact (RingHom.map_det (Place.map e.toRingHom h) g.val).symm

/-- The finite-place maximal compact subgroup is preserved exactly,
not up to an arbitrary normalization of its total measure. -/
theorem placeGLTransport_mem_integral_iff (e : K ≃+* L) {v : FinPlace K} {w : FinPlace L}
    (h : (Place.fin w).comap e.toRingHom = Place.fin v) (n : ℕ)
    (g : FinitePlaceGL n v) :
    placeGLTransport e h n g ∈ finitePlaceIntegralSubgroup n w ↔
      g ∈ finitePlaceIntegralSubgroup n v := by
  constructor
  · intro hg
    apply mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one v g
    · intro i j
      have hi := finitePlaceIntegralEntryNorm w hg i j
      simpa using hi
    · have hd := finitePlaceIntegralSubgroup_norm_det w hg
      rw [placeGLTransport_det,Place.norm_map] at hd
      exact hd
  · intro hg
    apply mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one w
    · intro i j
      simpa using finitePlaceIntegralEntryNorm v hg i j
    · rw [placeGLTransport_det,Place.norm_map]
      exact finitePlaceIntegralSubgroup_norm_det v hg

local instance (n : ℕ) (v : FinPlace K) :
    SecondCountableTopology (FinitePlaceGL n v) := generalLinearGroup_secondCountable n
local instance (n : ℕ) (v : FinPlace K) :
    LocallyCompactSpace (FinitePlaceGL n v) :=
  (finitePlaceIntegralPositiveCompact n v).locallyCompactSpace_of_group

theorem map_finitePlaceSphericalHaar_placeGLTransport (e : K ≃+* L)
    {v : FinPlace K} {w : FinPlace L}
    (h : (Place.fin w).comap e.toRingHom = Place.fin v) (n : ℕ) :
    (finitePlaceSphericalHaar n v).map (placeGLTransport e h n) = finitePlaceSphericalHaar n w := by
  let T := placeGLTransport e h n
  let μ := finitePlaceSphericalHaar n v
  let C := finitePlaceIntegralPositiveCompact n w
  let : LocallyCompactSpace (FinitePlaceGL n w) := C.locallyCompactSpace_of_group
  let : SecondCountableTopology (FinitePlaceGL n w) := generalLinearGroup_secondCountable n
  let : (μ.map T).IsHaarMeasure := T.isHaarMeasure_map μ
  have hmass : (μ.map T) (C : Set (FinitePlaceGL n w)) = 1 := by
    have hm : Measurable (T : FinitePlaceGL n v → FinitePlaceGL n w) := T.continuous.measurable
    rw [Measure.map_apply hm C.isCompact.measurableSet]
    have hpre : T ⁻¹' (C : Set (FinitePlaceGL n w)) = (finitePlaceIntegralSubgroup n v : Set _) :=
      Set.ext fun g => placeGLTransport_mem_integral_iff e h n g
    rw [hpre]
    exact finitePlaceSphericalHaar_unitMass v
  change μ.map T = Measure.haarMeasure C
  rw [Measure.haarMeasure_unique (μ.map T) C,hmass,one_smul]


open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
theorem realCoordinateTransport_eq (e : K ≃+* L)
    {v : InfinitePlace K} {w : InfinitePlace L}
    (hv : v.IsReal) (hw : w.IsReal)
    (h : (Place.inf w).comap e.toRingHom = Place.inf v) :
    (Place.Infinity.equivReal hw).toRingEquiv.toRingHom.comp (Place.map e.toRingHom h) =
      (Place.Infinity.equivReal hv).toRingEquiv.toRingHom := by
  ext x
  change Place.Infinity.equivReal hw (Place.map e.toRingHom h x) = _
  rw [Place.Infinity.map_real hv h,AlgEquiv.commutes]
  rfl

theorem realPlaceGL_placeGLTransport (e : K ≃+* L)
    {v : InfinitePlace K} {w : InfinitePlace L}
    (hv : v.IsReal) (hw : w.IsReal)
    (h : (Place.inf w).comap e.toRingHom = Place.inf v) (n : ℕ) :
    (fun g : PlaceGL n (Place.inf v) => realPlaceGL n hw (placeGLTransport e h n g)) =
      (realPlaceGL n hv : PlaceGL n (Place.inf v) → _) := by
  funext g
  apply Units.ext
  ext i j
  exact RingHom.congr_fun (realCoordinateTransport_eq e hv hw h) (g i j)

theorem map_realPlaceHaar_placeGLTransport (e : K ≃+* L)
    {v : InfinitePlace K} {w : InfinitePlace L}
    (hv : v.IsReal) (hw : w.IsReal)
    (h : (Place.inf w).comap e.toRingHom = Place.inf v) (n : ℕ) :
    (realPlaceHaar n hv).map (placeGLTransport e h n) = realPlaceHaar n hw := by
  let T := placeGLTransport e h n
  let Ev := realPlaceGL n hv
  let Ew := realPlaceGL n hw
  have hT : (fun g : PlaceGL n (Place.inf v) => Ew (T g)) = Ev :=
    realPlaceGL_placeGLTransport e hv hw h n
  have he : (fun g => T (Ev.symm g)) = Ew.symm := by
    funext g
    apply Ew.injective
    have hh := congrFun hT (Ev.symm g)
    simpa using hh
  have hmT : Measurable (T : PlaceGL n (Place.inf v) → PlaceGL n (Place.inf w)) := T.continuous.measurable
  have hmEv : Measurable (Ev.symm : _ → PlaceGL n (Place.inf v)) := Ev.symm.continuous.measurable
  change ((RealWhittaker.realGLHaar n).map (Ev.symm : _ → PlaceGL n (Place.inf v))).map T = _
  rw [Measure.map_map hmT hmEv]
  change (RealWhittaker.realGLHaar n).map (fun g => T (Ev.symm g)) = _
  rw [he]
  rfl


/-- Fixed complex coordinates on the genuine completion matrix group. -/
def complexPlaceGL {v : InfinitePlace K} (n : ℕ) (hv : v.IsComplex) :
    PlaceGL n (Place.inf v) ≃ₜ* GeneralLinearGroup (Fin n) ℂ where
  toMulEquiv := Units.mapEquiv (Place.Infinity.equivComplex hv).toRingEquiv.mapMatrix.toMulEquiv
  continuous_toFun := by
    change Continuous (GeneralLinearGroup.map (Place.Infinity.equivComplex hv).toRingEquiv.toRingHom)
    exact Units.continuous_map (continuous_id.matrix_map
      (Place.Infinity.equivComplex hv).toLinearEquiv.toContinuousLinearEquiv.continuous)
  continuous_invFun := by
    change Continuous (GeneralLinearGroup.map (Place.Infinity.equivComplex hv).symm.toRingEquiv.toRingHom)
    exact Units.continuous_map (continuous_id.matrix_map
      (Place.Infinity.equivComplex hv).symm.toLinearEquiv.toContinuousLinearEquiv.continuous)

/-- The complex coordinate change is identity or conjugation, hence is
involutive on the genuine matrix group. -/
theorem complexCoordinateTransport_involutive (e : K ≃+* L)
    {v : InfinitePlace K} {w : InfinitePlace L}
    (hv : v.IsComplex) (hw : w.IsComplex)
    (h : (Place.inf w).comap e.toRingHom = Place.inf v) (n : ℕ) :
    Function.Involutive (((complexPlaceGL n hv).symm.trans (placeGLTransport e h n)).trans
      (complexPlaceGL n hw)) := by
  let Ev := Place.Infinity.equivComplex hv
  let Ew := Place.Infinity.equivComplex hw
  let B := Ew.toRingEquiv.toRingHom.comp ((Place.map e.toRingHom h).comp
    Ev.symm.toRingEquiv.toRingHom)
  have hB : Continuous B := Ew.toLinearEquiv.toContinuousLinearEquiv.continuous.comp
    ((Place.continuous_map e.toRingHom h).comp Ev.symm.toLinearEquiv.toContinuousLinearEquiv.continuous)
  have hi (x : ℂ) : B (B x) = x := by
    rcases Complex.ringHom_eq_id_or_conj_of_continuous hB with he|he <;> simp [he]
  intro g
  apply Units.ext
  ext i j
  exact hi (g.val i j)

section ComplexNormalization
open scoped Matrix.Norms.Operator
local instance (n : ℕ) : SecondCountableTopology (GeneralLinearGroup (Fin n) ℂ) :=
  generalLinearGroup_secondCountable n
local instance (n : ℕ) : LocallyCompactSpace (GeneralLinearGroup (Fin n) ℂ) :=
  (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℂ)).locallyCompactSpace

/-- Any common Haar normalization in the actual complex GL coordinates
is independent of the continuous field isomorphism used to transport it. -/
theorem map_complexPlaceHaar_placeGLTransport (e : K ≃+* L)
    {v : InfinitePlace K} {w : InfinitePlace L}
    (hv : v.IsComplex) (hw : w.IsComplex)
    (h : (Place.inf w).comap e.toRingHom = Place.inf v) (n : ℕ)
    (μ : Measure (GeneralLinearGroup (Fin n) ℂ)) [μ.IsHaarMeasure] :
    (μ.map (complexPlaceGL n hv).symm).map (placeGLTransport e h n) =
      μ.map (complexPlaceGL n hw).symm := by
  let Ev := complexPlaceGL n hv
  let Ew := complexPlaceGL n hw
  let T := placeGLTransport e h n
  let φ := (Ev.symm.trans T).trans Ew
  have hi := complexCoordinateTransport_involutive e hv hw h n
  have hs : φ.trans φ = ContinuousMulEquiv.refl _ := by
    ext g : 1
    exact hi g
  have hpow : mulEquivHaarChar φ ^ 2 = 1 := by
    rw [pow_two,←mulEquivHaarChar_trans,hs,mulEquivHaarChar_refl]
  have hχ : mulEquivHaarChar φ = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le (by decide : (2:ℕ) ≠ 0)).mp hpow
  have hmass : μ.map φ = μ := by
    simpa [hχ] using mulEquivHaarChar_smul_map μ φ
  have hT : (fun g => T (Ev.symm g)) = (fun g => Ew.symm (φ g)) := by
    funext g
    simp [φ]
  have hmT : Measurable (T : PlaceGL n (Place.inf v) → PlaceGL n (Place.inf w)) := T.continuous.measurable
  have hmEv : Measurable (Ev.symm : _ → PlaceGL n (Place.inf v)) := Ev.symm.continuous.measurable
  have hmEw : Measurable (Ew.symm : _ → PlaceGL n (Place.inf w)) := Ew.symm.continuous.measurable
  have hmφ : Measurable (φ : GeneralLinearGroup (Fin n) ℂ → _) := φ.continuous.measurable
  change (μ.map (Ev.symm : _ → PlaceGL n (Place.inf v))).map T = μ.map Ew.symm
  rw [Measure.map_map hmT hmEv]
  change μ.map (fun g => T (Ev.symm g)) = _
  rw [hT,show (fun g => Ew.symm (φ g)) = Ew.symm ∘ φ from rfl,
    ←Measure.map_map hmEw hmφ,hmass]

end ComplexNormalization


section AllPlaces
open scoped Classical Matrix.Norms.Operator
/-- The existing spherical finite-place and real-place normalization,
with a common complex Haar normalization as the remaining free choice. -/
def placeGLHaar (n : ℕ) (μC : Measure (GeneralLinearGroup (Fin n) ℂ))
    (w : Place K) : Measure (PlaceGL n w) :=
  match w with
  | .fin v => finitePlaceSphericalHaar n v
  | .inf v => if h : v.IsReal then realPlaceHaar n h else
      μC.map (complexPlaceGL n (InfinitePlace.not_isReal_iff_isComplex.mp h)).symm

theorem placeGLHaar_isHaar (n : ℕ) (μC : Measure (GeneralLinearGroup (Fin n) ℂ))
    [μC.IsHaarMeasure] (w : Place K) : (placeGLHaar n μC w).IsHaarMeasure := by
  cases w with
  | fin v => exact finitePlaceSphericalHaar_isHaar (n:=n) v
  | inf v =>
    by_cases h : v.IsReal
    · simpa [placeGLHaar,h] using realPlaceHaar_isHaar n h
    · let hC := InfinitePlace.not_isReal_iff_isComplex.mp h
      let : LocallyCompactSpace (GeneralLinearGroup (Fin n) ℂ) :=
        (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℂ)).locallyCompactSpace
      simpa [placeGLHaar,h] using (complexPlaceGL n hC).symm.isHaarMeasure_map μC

/-- For every place the native local matrix Haar normalization commutes
exactly with field isomorphisms, including the complex conjugation ambiguity. -/
theorem map_placeGLHaar_placeGLTransport (e : K ≃+* L) {v : Place K} {w : Place L}
    (h : w.comap e.toRingHom = v) (n : ℕ)
    (μC : Measure (GeneralLinearGroup (Fin n) ℂ)) [μC.IsHaarMeasure] :
    (placeGLHaar n μC v).map (placeGLTransport e h n) = placeGLHaar n μC w := by
  cases v with
  | fin v =>
    cases w with
    | fin w => exact map_finitePlaceSphericalHaar_placeGLTransport e h n
    | inf w => simp [Place.comap] at h
  | inf v =>
    cases w with
    | fin w => simp [Place.comap] at h
    | inf w =>
      have hvw : v.IsReal ↔ w.IsReal := by
        have he : w.comap e.toRingHom = v := Place.inf.inj h
        rw [← he]
        exact InfinitePlace.isReal_comap_iff e
      by_cases hv : v.IsReal
      · have hw := hvw.mp hv
        simpa [placeGLHaar,hv,hw] using map_realPlaceHaar_placeGLTransport e hv hw h n
      · have hw : ¬ w.IsReal := hvw.not.mp hv
        simpa [placeGLHaar,hv,hw] using map_complexPlaceHaar_placeGLTransport e
          (InfinitePlace.not_isReal_iff_isComplex.mp hv)
          (InfinitePlace.not_isReal_iff_isComplex.mp hw) h n μC

end AllPlaces


end TruthMines.Core.NumberTheory.Automorphic
