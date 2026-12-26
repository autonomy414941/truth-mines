-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.RestrictedProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Real coordinates for the joint archimedean block

The arithmetic additive trace is the ordinary real coordinate pairing with diagonal
weights 1 at real places and 2, −2 at complex places. This uses the actual local
self-dual measures, including twice complex Lebesgue measure.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure NumberField Filter Set
open TruthMines.Core.NumberTheory.Arith
open scoped Classical NNReal ENNReal RealInnerProductSpace FourierTransform SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

open Place.Infinity in
private lemma localTrace_real {w : InfinitePlace K} (hw : w.IsReal) (x : (Place.inf w).Completion) :
    localTrace w x = equivReal hw x := by
  change (w.mult : ℝ) * (embedding w x).re = _
  rw [← coe_equivReal hw, Complex.ofReal_re]
  simp [InfinitePlace.mult, hw]

open Place.Infinity in
private lemma localTrace_complex {w : InfinitePlace K} (hw : w.IsComplex)
    (x : (Place.inf w).Completion) :
    localTrace w x = 2 * (equivComplex hw x).re := by
  change (w.mult : ℝ) * (embedding w x).re = _
  rw [equivComplex_apply]
  simp [InfinitePlace.mult, InfinitePlace.not_isReal_iff_isComplex.mpr hw]

private structure ArchPlaceCoordinates (w : InfinitePlace K) (J : Type) [Fintype J] where
  e : (Place.inf w).Completion ≃L[ℝ] (J → ℝ)
  c : ℝ
  d : J → ℝ
  c_pos : 0 < c
  mass : Measure.map e (Place.inf w).dx = ENNReal.ofReal c • volume
  ltrace : ∀ x y, Place.Infinity.localTrace w (x*y) = ∑ j, e x j * (d j * e y j)
  det_abs : |∏ j, d j| = c*c

private def realCoordinates {w : InfinitePlace K} (hw : w.IsReal) :
    ArchPlaceCoordinates w Unit := by
  let a := (Place.Infinity.equivReal hw).toLinearEquiv.toContinuousLinearEquiv
  let b := (LinearEquiv.funUnique Unit ℝ ℝ).symm.toContinuousLinearEquiv
  have hb : MeasurePreserving b := (volume_preserving_funUnique Unit ℝ).symm
  refine ⟨a.trans b, 1, fun _ => 1, one_pos, ?_, ?_, by simp⟩
  · change Measure.map (b ∘ a) (Place.inf w).dx = _
    rw [← Measure.map_map b.continuous.measurable a.continuous.measurable, Place.dx_real hw]
    change Measure.map b (Measure.map a (Measure.map a.symm volume)) = _
    rw [Measure.map_map a.continuous.measurable a.symm.continuous.measurable]
    have hi : (a ∘ a.symm : ℝ → ℝ) = id := funext a.apply_symm_apply
    rw [hi, Measure.map_id, hb.map_eq, ENNReal.ofReal_one, one_smul]
  · intro x y
    rw [localTrace_real hw, map_mul]
    simp [a, b]

private def complexCoordinates {w : InfinitePlace K} (hw : w.IsComplex) :
    ArchPlaceCoordinates w (Fin 2) := by
  let a := (Place.Infinity.equivComplex hw).toLinearEquiv.toContinuousLinearEquiv
  let b := Complex.basisOneI.equivFun.toContinuousLinearEquiv
  have hb : MeasurePreserving b := Complex.volume_preserving_equiv_pi
  refine ⟨a.trans b, 2, ![2,-2], by norm_num, ?_, ?_, by norm_num [Fin.prod_univ_two]⟩
  · change Measure.map (b ∘ a) (Place.inf w).dx = _
    rw [← Measure.map_map b.continuous.measurable a.continuous.measurable, Place.dx_complex hw]
    change Measure.map b (Measure.map a (Measure.map a.symm ((2 : ℝ≥0∞) • volume))) = _
    rw [Measure.map_map a.continuous.measurable a.symm.continuous.measurable]
    have hi : (a ∘ a.symm : ℂ → ℂ) = id := funext a.apply_symm_apply
    rw [hi, Measure.map_id, Measure.map_smul _ hb.measurable.aemeasurable, hb.map_eq,
      ENNReal.ofReal_ofNat]
  · intro x y
    rw [localTrace_complex hw, map_mul, Complex.mul_re, Fin.sum_univ_two]
    change 2 * ((a x).re * (a y).re - (a x).im * (a y).im) =
      (a x).re * (2 * (a y).re) + (a x).im * (-2 * (a y).im)
    ring

private def placeCoordsData (w : InfinitePlace K) :
    Σ J : Type, Σ h : Fintype J, @ArchPlaceCoordinates K _ _ w J h :=
  if h : w.IsReal then ⟨Unit, inferInstance, realCoordinates h⟩
  else ⟨Fin 2, inferInstance, complexCoordinates (InfinitePlace.not_isReal_iff_isComplex.mp h)⟩

private abbrev archIndex (w : InfinitePlace K) : Type := (placeCoordsData w).1

private instance archIndex_fintype (w : InfinitePlace K) : Fintype (archIndex w) :=
  (placeCoordsData w).2.1

private abbrev placeCoords (w : InfinitePlace K) : ArchPlaceCoordinates w (archIndex w) :=
  (placeCoordsData w).2.2

/-- A real Euclidean row coordinate system and its additive dual.
The pairing uses precisely the arithmetic additive character of the
infinite completion; in the complex case the inverse diagonal weights
are (1/2) and (-1/2) on the two real coordinates. -/
structure LocalArchRowCoordinates (w : InfinitePlace K) (I : Type) [Fintype I] where
  index : Type
  [finiteIndex : Fintype index]
  e : (I→(Place.inf w).Completion) ≃L[ℝ] EuclideanSpace ℝ index
  d : EuclideanSpace ℝ index→L[ℝ](I→(Place.inf w).Completion)
  pairing : ∀ y u, (Place.inf w).psi (∑ i,y i*d u i) =
    Complex.exp ((2*Real.pi*inner ℝ u (e y) : ℝ)*Complex.I)

attribute [instance] LocalArchRowCoordinates.finiteIndex

/-- Reuse the actual real coordinate trace computation to identify
the row characters used by Archimedean mirabolic Fourier synthesis. -/
@[no_expose] def localArchRowCoordinates (w : InfinitePlace K) (I : Type) [Fintype I] :
    LocalArchRowCoordinates w I := by
  let J := Σ _ : I, archIndex w
  let e₀ := LinearEquiv.piCongrRight (fun _ : I=>(placeCoords w).e.toLinearEquiv)
  let e₁ := (LinearEquiv.piCurry ℝ (fun (_ : I) (_ : archIndex w)=>ℝ)).symm
  let e : (I→(Place.inf w).Completion) ≃L[ℝ] EuclideanSpace ℝ J :=
    ((e₀.trans e₁).toContinuousLinearEquiv).trans (PiLp.continuousLinearEquiv 2 ℝ _).symm
  have he (y : I→(Place.inf w).Completion) (i : I) (j : archIndex w) :
      e y ⟨i,j⟩=(placeCoords w).e (y i) j := rfl
  let scale : EuclideanSpace ℝ J→L[ℝ] EuclideanSpace ℝ J :=
    ({ toFun:=fun u=>WithLp.toLp 2 (fun p : J=>u p/(placeCoords w).d p.2)
       map_add':=by intro u u'; ext p; simp [add_div]
       map_smul':=by intro t u; ext p; simp [smul_eq_mul,mul_div_assoc] } :
      EuclideanSpace ℝ J→ₗ[ℝ] EuclideanSpace ℝ J).toContinuousLinearMap
  let d := (e.symm : EuclideanSpace ℝ J→L[ℝ](I→(Place.inf w).Completion)).comp scale
  refine ⟨J,e,d,?_⟩
  intro y u
  have hne (j : archIndex w) : (placeCoords w).d j≠0 := by
    intro hj
    have hz : ∏ j,(placeCoords w).d j=0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
    have h := (placeCoords w).det_abs
    rw [hz,abs_zero] at h
    exact (mul_pos (placeCoords w).c_pos (placeCoords w).c_pos).ne' h.symm
  have hd (i : I) (j : archIndex w) :
      (placeCoords w).e (d u i) j=u ⟨i,j⟩/(placeCoords w).d j := by
    rw [←he]
    change e (e.symm (scale u)) ⟨i,j⟩=_
    rw [e.apply_symm_apply]
    rfl
  rw [Place.psi_inf,Thesis.phase_def]
  congr 2
  congr 1
  rw [_root_.map_sum]
  congr 1
  have hd' (i : I) (j : archIndex w) : (placeCoords w).d j * (placeCoords w).e (d u i) j=u ⟨i,j⟩ := by
    rw [hd,←mul_div_assoc,mul_div_cancel_left₀ _ (hne _)]
  simp_rw [(placeCoords w).ltrace,hd']
  simp only [PiLp.inner_apply,Real.inner_apply]
  change (∑ i,∑ j,(placeCoords w).e (y i) j*u ⟨i,j⟩)=
    ∑ p : Σ _ : I,archIndex w,u p*e y p
  rw [Fintype.sum_sigma]
  simp only [he]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>mul_comm _ _


section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma fourier_phase (f : E → ℂ) (x : E) :
    𝓕 f x = ∫ y, f y * Thesis.phase (-⟪y,x⟫) := by
  rw [Real.fourier_eq']
  congr 1
  funext y
  rw [Thesis.phase_def, smul_eq_mul, mul_comm (f y)]
  simp only [neg_mul, mul_neg]

private def weightedFourier (B : E ≃L[ℝ] E) (c : ℝ) (f : E → ℂ) (x : E) : ℂ :=
  c * 𝓕 f (B x)

private lemma weightedFourier_coe (B : E ≃L[ℝ] E) (c : ℝ) (f : 𝓢(E, ℂ)) :
    ((c : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ B (𝓕 f) : 𝓢(E, ℂ)) =
      weightedFourier B c (f : E → ℂ) := by
  funext x
  simp [weightedFourier, SchwartzMap.fourier_coe]

private lemma weightedFourier_inversion (B : E ≃L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hs : ∀ x y, ⟪x,B y⟫ = ⟪B x,y⟫)
    (hm : Measure.map B volume = ENNReal.ofReal (c*c)⁻¹ • volume)
    (f : 𝓢(E,ℂ)) (x : E) :
    weightedFourier B c (weightedFourier B c (f : E → ℂ)) x = f (-x) := by
  let F := 𝓕 (f : E → ℂ)
  let g (y : E) := F y * Thesis.phase (-⟪y,x⟫)
  have he (y : E) : weightedFourier B c (f : E → ℂ) y * Thesis.phase (-⟪y,B x⟫) =
      (c : ℂ) * g (B y) := by
    rw [weightedFourier, hs, ← mul_assoc]
  have hm' : (∫ y, g (B y)) = ((c*c)⁻¹ : ℝ) • ∫ y, g y := by
    calc
      _ = ∫ y, g y ∂Measure.map B volume :=
        (integral_map_equiv (μ := volume) B.toHomeomorph.toMeasurableEquiv g).symm
      _ = _ := by rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  calc
    _ = (c : ℂ) * ((c : ℂ) * (∫ y, g (B y))) := by
      rw [weightedFourier, fourier_phase]
      exact congrArg ((c : ℂ) * ·)
        ((integral_congr_ae (.of_forall he)).trans (integral_const_mul _ _))
    _ = 𝓕 F x := by
      rw [hm', fourier_phase, Complex.real_smul]
      change (c : ℂ) * ((c : ℂ) * (↑((c*c)⁻¹) * ∫ y, g y)) = ∫ y, g y
      have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      push_cast
      field_simp
    _ = f (-x) := by
      have h := congrArg (fun g : 𝓢(E, ℂ) => g (-x))
        (FourierPair.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) f)
      simpa only [F, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
        Real.fourierInv_eq_fourier_neg, neg_neg] using h

end Euclidean


section ProductCoordinates

variable (I K : Type*) [Fintype I] [Field K] [NumberField K]

/-- All archimedean vectors form one real vector space; the Schwartz functions
on this space need not factor across the infinite places. -/
abbrev ArchVector := (w : InfinitePlace K) → I → (Place.inf w).Completion

def archVectorMeasure : Measure (ArchVector I K) :=
  Measure.pi fun w => Measure.pi fun _ => (Place.inf w).dx

instance : SigmaFinite (archVectorMeasure I K) := by
  unfold archVectorMeasure
  infer_instance

private abbrev ArchRealIndex := Σ w : InfinitePlace K, Σ _ : I, archIndex w

private abbrev ArchEuclidean := EuclideanSpace ℝ (ArchRealIndex I K)

private def archCoordPi : ArchVector I K ≃L[ℝ] (ArchRealIndex I K → ℝ) :=
  let e₁ := LinearEquiv.piCongrRight fun w : InfinitePlace K =>
    LinearEquiv.piCongrRight fun _ : I => (placeCoords w).e.toLinearEquiv
  let e₂ := LinearEquiv.piCongrRight fun w : InfinitePlace K =>
    (LinearEquiv.piCurry ℝ (fun (_ : I) (_ : archIndex w) => ℝ)).symm
  let e₃ := (LinearEquiv.piCurry ℝ
    (fun (w : InfinitePlace K) (_ : Σ _ : I, archIndex w) => ℝ)).symm
  ((e₁.trans e₂).trans e₃).toContinuousLinearEquiv

private def archCoord : ArchVector I K ≃L[ℝ] ArchEuclidean I K :=
  (archCoordPi I K).trans (PiLp.continuousLinearEquiv 2 ℝ _).symm

private lemma archCoord_apply (x : ArchVector I K) (w : InfinitePlace K) (i : I) (j : archIndex w) :
    archCoord I K x ⟨w,i,j⟩ = (placeCoords w).e (x w i) j := rfl

private def archScale : ℝ≥0 :=
  ∏ w : InfinitePlace K, ∏ _ : I, (placeCoords w).c.toNNReal

private lemma archScale_pos : 0 < (archScale I K : ℝ) := by
  unfold archScale
  push_cast
  exact Finset.prod_pos fun w _ => Finset.prod_pos fun _ _ =>
    Real.toNNReal_pos.mpr (placeCoords w).c_pos

section Products

/-- A finite product of scaled measures carries the product of the scalars. -/
theorem pi_nnreal_smul {A : Type*} [Fintype A] {X : A → Type*}
    [∀ a, MeasurableSpace (X a)] (ν : ∀ a, Measure (X a)) [∀ a, SigmaFinite (ν a)]
    (c : A → ℝ≥0) :
    Measure.pi (fun i => c i • ν i) = (∏ i, c i) • Measure.pi ν := by
  refine Measure.pi_eq fun s _ => ?_
  change ((↑(∏ i, c i) : ℝ≥0∞) * Measure.pi ν (Set.pi Set.univ s)) =
    ∏ i, (c i : ℝ≥0∞) * ν i (s i)
  rw [Measure.pi_pi, ENNReal.ofNNReal_finsetProd, Finset.prod_mul_distrib]

end Products

/-- The scalar change of measures at all infinite places, with the complex
factor counted once for each complex entry, not once for each real coordinate. -/
private lemma archCoord_map :
    Measure.map (archCoord I K) (archVectorMeasure I K) =
      archScale I K • (volume : Measure (ArchEuclidean I K)) := by
  let aw (w : InfinitePlace K) := (placeCoords w).c.toNNReal
  let M (w : InfinitePlace K) : Measure (archIndex w → ℝ) := volume
  have hf := measurePreserving_pi
    (fun w : InfinitePlace K => Measure.pi fun _ : I => (Place.inf w).dx)
    (fun w => Measure.pi fun _ : I => aw w • M w)
    (f := fun w x i => (placeCoords w).e (x i))
    (fun w => measurePreserving_pi _ _ fun _ =>
      ⟨(placeCoords w).e.continuous.measurable, (placeCoords w).mass⟩)
  let μ (w : InfinitePlace K) : Measure (I → archIndex w → ℝ) := Measure.pi (fun _ => M w)
  have hs :
      Measure.pi (fun w : InfinitePlace K => Measure.pi fun _ : I => aw w • M w) =
      archScale I K • Measure.pi μ := by
    simp only [pi_nnreal_smul, μ, archScale, aw]
  rw [hs] at hf
  have h₁ := measurePreserving_pi μ
    (fun w : InfinitePlace K => Measure.pi fun _ : Σ _ : I, archIndex w => (volume : Measure ℝ))
    (fun w => sigmaFlatten_preserving (A := I) (fun _ (_ : archIndex w) => (volume : Measure ℝ)))
  have h₂ := sigmaFlatten_preserving
    (fun (w : InfinitePlace K) (_ : Σ _ : I, archIndex w) => (volume : Measure ℝ))
  have h₃ := PiLp.volume_preserving_toLp (ArchRealIndex I K)
  have h : MeasurePreserving
      (fun x : ∀ (w : InfinitePlace K), I → archIndex w → ℝ =>
        WithLp.toLp 2 (fun p : ArchRealIndex I K => x p.1 p.2.1 p.2.2))
      (Measure.pi μ) volume :=
    h₃.comp (h₂.comp h₁)
  exact (Measure.map_map h.measurable hf.measurable).symm.trans
    (by unfold archVectorMeasure
        rw [hf.map_eq]
        change Measure.map _ ((archScale I K : ℝ≥0∞) • _) = _
        rw [Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]
        rfl)

theorem archSchwartz_integrable (f : 𝓢(ArchVector I K, ℂ)) :
    Integrable f (archVectorMeasure I K) := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archCoord I K).symm f
  let ν := (archScale I K : ℝ≥0∞) • (volume : Measure (ArchEuclidean I K))
  have hg : Integrable g ν := (g.integrable (μ := volume)).smul_measure ENNReal.coe_ne_top
  have hm : MeasurePreserving (archCoord I K) (archVectorMeasure I K) ν :=
    ⟨(archCoord I K).continuous.measurable, archCoord_map I K⟩
  have he : (fun x => g (archCoord I K x)) = (f : ArchVector I K → ℂ) := by ext x; simp [g]
  exact he ▸ (hm.integrable_comp hg.1).mpr hg

private def archWeight (p : ArchRealIndex I K) : ℝ := (placeCoords p.1).d p.2.2

private lemma archWeight_prod_abs :
    |∏ p, archWeight I K p| = (archScale I K : ℝ) * (archScale I K : ℝ) := by
  simp only [archWeight, archScale, Fintype.prod_sigma, NNReal.coe_prod]
  rw [Finset.abs_prod]
  have he (w : InfinitePlace K) :
      |∏ _ : I, ∏ j, (placeCoords w).d j| = ∏ _ : I, (placeCoords w).c * (placeCoords w).c := by
    rw [Finset.abs_prod]
    simp_rw [(placeCoords w).det_abs]
  have hc (w : InfinitePlace K) :
      ((placeCoords w).c.toNNReal : ℝ) = (placeCoords w).c :=
    Real.coe_toNNReal _ (placeCoords w).c_pos.le
  simp_rw [he, hc, Finset.prod_mul_distrib]

private lemma archWeight_ne_zero (p : ArchRealIndex I K) : archWeight I K p ≠ 0 := by
  intro h
  have hz := Finset.prod_eq_zero (Finset.mem_univ p) h
  have hp := archWeight_prod_abs I K
  rw [hz, abs_zero] at hp
  exact (mul_pos (archScale_pos I K) (archScale_pos I K)).ne' hp.symm

private def archPair : ArchEuclidean I K ≃L[ℝ] ArchEuclidean I K :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ArchRealIndex I K => ℝ)
  let d : (ArchRealIndex I K → ℝ) ≃L[ℝ] (ArchRealIndex I K → ℝ) :=
    (LinearEquiv.piCongrRight fun p =>
      LinearEquiv.smulOfUnit (M := ℝ) (Units.mk0 (archWeight I K p)
        (archWeight_ne_zero I K p))).toContinuousLinearEquiv
  (e.trans d).trans e.symm

private lemma archPair_apply (x : ArchEuclidean I K) (p : ArchRealIndex I K) :
    archPair I K x p = archWeight I K p * x p := rfl

private lemma archPair_symm (x y : ArchEuclidean I K) :
    ⟪x, archPair I K y⟫ = ⟪archPair I K x, y⟫ := by
  simp only [PiLp.inner_apply, archPair_apply, Real.inner_apply]
  exact Finset.sum_congr rfl fun p _ => by ring

private lemma archPair_map :
    Measure.map (archPair I K) volume =
      ENNReal.ofReal ((archScale I K : ℝ) * (archScale I K : ℝ))⁻¹ • volume := by
  let d := Matrix.diagonal (archWeight I K)
  have hd : d.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => archWeight_ne_zero I K p
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hd
  rw [Matrix.det_diagonal, abs_inv, archWeight_prod_abs] at h
  let a : ArchEuclidean I K → (ArchRealIndex I K → ℝ) := WithLp.ofLp
  let b : (ArchRealIndex I K → ℝ) → ArchEuclidean I K := WithLp.toLp 2
  have ha : MeasurePreserving a := PiLp.volume_preserving_ofLp _
  have hb : MeasurePreserving b := PiLp.volume_preserving_toLp _
  have hc : Measurable (Matrix.toLin' d) := (Matrix.toLin' d).continuous_of_finiteDimensional.measurable
  have he : (archPair I K : ArchEuclidean I K → _) = b ∘ (Matrix.toLin' d) ∘ a := by
    ext x p
    simp [a, b, d, archPair_apply, Matrix.diagonal_toLin']
  rw [he, ← Measure.map_map hb.measurable (hc.comp ha.measurable),
    ← Measure.map_map hc ha.measurable, ha.map_eq, h,
    Measure.map_smul _ hb.measurable.aemeasurable, hb.map_eq]

def archVectorFourier (f : ArchVector I K → ℂ) (y : ArchVector I K) : ℂ :=
  ∫ x, f x * Thesis.phase (-(∑ w : InfinitePlace K, ∑ i : I,
    Place.Infinity.localTrace w (x w i * y w i))) ∂(archVectorMeasure I K)

private lemma archPair_trace (x y : ArchVector I K) :
    ⟪archCoord I K x, archPair I K (archCoord I K y)⟫ =
      ∑ w : InfinitePlace K, ∑ i : I, Place.Infinity.localTrace w (x w i * y w i) := by
  simp only [PiLp.inner_apply, archPair_apply, Real.inner_apply, Fintype.sum_sigma]
  simp only [archWeight, archCoord_apply, (placeCoords _).ltrace]

private theorem archVectorFourier_coord (g : ArchEuclidean I K → ℂ) :
    archVectorFourier I K (fun x => g (archCoord I K x)) =
      fun x => weightedFourier (archPair I K) (archScale I K) g (archCoord I K x) := by
  funext y
  rw [archVectorFourier, weightedFourier, fourier_phase]
  simp_rw [← archPair_trace]
  calc
    _ = ∫ z, g z * Thesis.phase (-⟪z,archPair I K (archCoord I K y)⟫)
          ∂Measure.map (archCoord I K) (archVectorMeasure I K) :=
      (integral_map_equiv (μ := archVectorMeasure I K) (archCoord I K).toHomeomorph.toMeasurableEquiv
        (fun z => g z * Thesis.phase (-⟪z,archPair I K (archCoord I K y)⟫))).symm
    _ = _ := by
      rw [archCoord_map]
      change (∫ z, _ ∂((archScale I K : ℝ≥0∞) • volume)) = _
      rw [integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul]

/-- The native arithmetic Fourier transform on the joint archimedean
Schwartz space as a continuous linear map, with its established trace and
self-dual Haar normalization. -/
@[no_expose] def archVectorFourierCLM :
    𝓢(ArchVector I K,ℂ) →L[ℝ] 𝓢(ArchVector I K,ℂ) :=
  (archScale I K : ℝ) • ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archCoord I K)).comp
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archPair I K)).comp
      ((SchwartzMap.fourierTransformCLM ℝ).comp
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archCoord I K).symm))))

theorem archVectorFourierCLM_apply (f : 𝓢(ArchVector I K,ℂ)) (x : ArchVector I K) :
    archVectorFourierCLM I K f x = archVectorFourier I K f x := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archCoord I K).symm f
  have hf : (f : ArchVector I K → ℂ) = fun x => g (archCoord I K x) := by
    ext x
    simp [g]
  rw [hf,archVectorFourier_coord]
  have h := congrFun (weightedFourier_coe (archPair I K) (archScale I K) g) (archCoord I K x)
  simpa [archVectorFourierCLM,Complex.real_smul,g] using h

/-- Fourier inversion on all Schwartz functions of the joint archimedean block. -/
theorem archVectorFourier_inversion (f : 𝓢(ArchVector I K,ℂ)) :
    (∃ F : 𝓢(ArchVector I K,ℂ), (F : ArchVector I K → ℂ) = archVectorFourier I K f) ∧
      ∀ x, archVectorFourier I K (archVectorFourier I K f) x = f (-x) := by
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (archCoord I K).symm f
  have hf : (f : ArchVector I K → ℂ) = fun x => g (archCoord I K x) := by
    ext x
    simp [g]
  have hg := archVectorFourier_coord I K (g : ArchEuclidean I K → ℂ)
  rw [hf, hg]
  constructor
  · exact ⟨archVectorFourierCLM I K f,funext fun x=>by
      rw [archVectorFourierCLM_apply,hf,archVectorFourier_coord]⟩
  · rw [archVectorFourier_coord]
    intro x
    simpa [g] using weightedFourier_inversion (archPair I K) (archScale I K)
      (archScale_pos I K) (archPair_symm I K) (archPair_map I K) g (archCoord I K x)

end ProductCoordinates

end

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

end
