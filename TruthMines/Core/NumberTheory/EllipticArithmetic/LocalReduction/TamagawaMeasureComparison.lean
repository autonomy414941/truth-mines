module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.TamagawaHaar
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffineChartTransition
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# The local Tamagawa measure formula over the rational p-adic fields

The identity-chart measure is transported isometrically to every smooth
residue chart. Translation within the smooth reduction subgroup permutes
these charts, and the resulting invariant gauge is extended over the finite
coset partition. Its total volume is the genuine index times the local
Euler polynomial evaluated at the reciprocal residue cardinality. No
Tamagawa-index algorithm or global BSD formula is asserted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

section CosetExtension
open MeasureTheory Set
open scoped Classical ENNReal


variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

private def quotientMeasureRep (H : AddSubgroup G) (q : G ⧸ H) : G :=
  if q = 0 then 0 else Quotient.out q

omit [MeasurableSpace G] in
private theorem quotientMeasureRep_spec (H : AddSubgroup G) (q : G ⧸ H) :
    QuotientAddGroup.mk' H (quotientMeasureRep H q) = q := by
  by_cases h : q = 0
  · subst q
    rw [quotientMeasureRep, ite_eq_left rfl, map_zero]
  · rw [quotientMeasureRep, ite_eq_right h]
    exact Quotient.out_eq q

/-- Extend a measure supported on a finite-index subgroup by one translated
copy on each coset. No locally compact group structure is needed for this
step: all group translations are measurable on the ambient space. -/
private theorem exists_restricting_invariant_coset_measure
    (H : AddSubgroup G) [Finite (G ⧸ H)]
    (m : Measure G) (hH : MeasurableSet (H : Set G))
    (hsupp : m ((H : Set G)ᶜ) = 0)
    (hT : ∀ a : G, Measurable (fun x : G => a + x))
    (hI : ∀ a ∈ H, Measure.map (fun x : G => a + x) m = m) :
    ∃ μ : Measure G, μ.restrict (H : Set G) = m ∧
      μ univ = (Nat.card (G ⧸ H) : ℝ≥0∞) * m univ ∧
      ∀ a : G, Measure.map (fun x : G => a + x) μ = μ := by
  let f := QuotientAddGroup.mk' H
  let r := quotientMeasureRep H
  let M (q : G ⧸ H) := Measure.map (fun x : G => r q + x) m
  let μ : Measure G := Measure.sum M
  have hr0 : r 0 = 0 := by simp [r,quotientMeasureRep]
  have hrep (q : G ⧸ H) : f (r q) = q := quotientMeasureRep_spec H q
  have heq (x : G) : f x = 0 ↔ x ∈ H := by
    rw [← map_zero f]
    exact QuotientAddGroup.eq_iff_sub_mem.trans (by rw [sub_zero])
  have hSa (q : G ⧸ H) (hq : q ≠ 0) {s : Set G} (hs : MeasurableSet s) :
      M q (s ∩ (H : Set G)) = 0 := by
    rw [show M q = Measure.map (fun x : G => r q + x) m from rfl,
      Measure.map_apply (hT (r q)) (hs.inter hH)]
    apply measure_mono_null _ hsupp
    intro x hx hxH
    have hh : r q + x ∈ H := hx.2
    have hhr : r q ∈ H := by simpa using H.sub_mem hh hxH
    exact hq ((hrep q).symm.trans ((heq _).mpr hhr))
  have hS₀ {s : Set G} (hs : MeasurableSet s) : M 0 (s ∩ (H : Set G)) = m s := by
    rw [show M 0 = Measure.map (fun x : G => r 0 + x) m from rfl,
      hr0, Measure.map_apply (hT 0) (hs.inter hH)]
    simp only [zero_add]
    change m (s ∩ (H : Set G)) = m s
    have he : m.restrict (H : Set G) = m := by
      exact Measure.restrict_eq_self_of_ae_mem (by
        rw [ae_iff]
        change m ((H : Set G)ᶜ) = 0
        exact hsupp)
    rw [← Measure.restrict_apply hs, he]
  refine ⟨μ,?_,?_,?_⟩
  · ext s hs
    rw [Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter hH), tsum_eq_single 0]
    · exact hS₀ hs
    · intro q hq
      exact hSa q hq hs
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    have hM (q) : M q univ = m univ := by
      rw [show M q = Measure.map (fun x : G => r q + x) m from rfl,
        Measure.map_apply (hT (r q)) MeasurableSet.univ, preimage_univ]
    simp only [hM]
    let := Fintype.ofFinite (G ⧸ H)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  · intro a
    ext s hs
    rw [Measure.map_apply (hT a) hs, Measure.sum_apply _ (hT a hs), Measure.sum_apply _ hs]
    let e : (G ⧸ H) ≃ (G ⧸ H) := Equiv.addLeft (f a)
    have hterm (q : G ⧸ H) : M q ((fun x : G => a+x) ⁻¹' s) = M (e q) s := by
      let d := a + r q - r (e q)
      have hd : d ∈ H := by
        apply (heq _).mp
        change f (a + r q - r (e q)) = 0
        rw [map_sub, map_add, hrep, hrep]
        exact sub_self _
      have hfun : (fun x : G => a + x) ∘ (fun x : G => r q + x) =
          (fun x : G => r (e q) + x) ∘ (fun x : G => d + x) := by
        funext x
        dsimp only [Function.comp_apply,d]
        abel
      rw [← Measure.map_apply (hT a) hs, show M q = _ from rfl,
        Measure.map_map (hT a) (hT (r q)), hfun,
        ← Measure.map_map (hT (r (e q))) (hT d), hI d hd]
    exact (tsum_congr hterm).trans (e.tsum_eq (fun q : G ⧸ H => M q s))

end CosetExtension


section ChartShift
open MeasureTheory WeierstrassCurve Set IsLocalRing
open scoped Classical Padic
open TruthMines.Core.NumberTheory.Arith.Local (integers)

variable {p : ℕ} [Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "O" => integers K
local notation "ρ" => residue O

private def nativeSmoothFiberShift (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P : W.toAffine.Point} {q : (W.reduction O).toAffine.Point}
    (hP : nativeSmoothSpecializes W P q) : NativeSmoothFiber W 0 ≃ NativeSmoothFiber W q := by
  let f (Q : NativeSmoothFiber W 0) : NativeSmoothFiber W q :=
    ⟨P + Q.val, addInfinity_preserves_smoothSpecialization W hP
      ((nativeSmoothSpecializes_zero_iff W _).mp Q.prop)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro Q R he
    exact Subtype.ext (add_left_cancel (congrArg Subtype.val he))
  · intro R
    obtain ⟨Q,hQ,he⟩ := same_smoothSpecialization_translate W hP R.prop
    exact ⟨⟨Q, (nativeSmoothSpecializes_zero_iff W _).mpr hQ⟩, Subtype.ext he⟩

private def nativeSmoothChartTransport (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P : W.toAffine.Point} {q : (W.reduction O).toAffine.Point}
    (hP : nativeSmoothSpecializes W P q) :
    {t : O // t ∈ nativeSmoothFiberChartSet W 0} ≃ {t : O // t ∈ nativeSmoothFiberChartSet W q} :=
  ((nativeSmoothFiberAtlas W 0).trans (nativeSmoothFiberShift W hP)).trans
    (nativeSmoothFiberAtlas W q).symm

private theorem nativeSmoothChartTransport_intertwines (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P : W.toAffine.Point} {q : (W.reduction O).toAffine.Point}
    (hP : nativeSmoothSpecializes W P q) (t : {t : O // t ∈ nativeSmoothFiberChartSet W 0}) :
    (nativeSmoothFiberAtlas W q (nativeSmoothChartTransport W hP t)).val =
      P + (nativeSmoothFiberAtlas W 0 t).val := by
  simp only [nativeSmoothChartTransport, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem nativeSmoothFiberParameter_of_atlas (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (q : (W.reduction O).toAffine.Point)
    (t : {t : O // t ∈ nativeSmoothFiberChartSet W q}) :
    (t.val : K) = nativeSmoothFiberParameter W q (nativeSmoothFiberAtlas W q t).val := by
  have h := nativeSmoothFiberParameter_atlas_inv W q (nativeSmoothFiberAtlas W q t)
  rwa [Equiv.symm_apply_apply] at h

private theorem nativeSmoothChartTransport_isometry (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P : W.toAffine.Point} {q : (W.reduction O).toAffine.Point}
    (hP : nativeSmoothSpecializes W P q) : Isometry (nativeSmoothChartTransport W hP) := by
  apply Isometry.of_dist_eq
  intro s t
  let S := nativeSmoothFiberAtlas W 0 s
  let T := nativeSmoothFiberAtlas W 0 t
  let e := nativeSmoothChartTransport W hP
  have hS := (nativeSmoothSpecializes_zero_iff W S.val).mp S.prop
  have hT := (nativeSmoothSpecializes_zero_iff W T.val).mp T.prop
  change dist ((e s).val : K) ((e t).val : K) = dist (s.val : K) (t.val : K)
  rw [dist_eq_norm,dist_eq_norm,
    nativeSmoothFiberParameter_of_atlas W q (e s), nativeSmoothFiberParameter_of_atlas W q (e t),
    nativeSmoothFiberParameter_of_atlas W 0 s, nativeSmoothFiberParameter_of_atlas W 0 t]
  change ‖nativeSmoothFiberParameter W q (nativeSmoothFiberAtlas W q (nativeSmoothChartTransport W hP s)).val -
    nativeSmoothFiberParameter W q (nativeSmoothFiberAtlas W q (nativeSmoothChartTransport W hP t)).val‖ =
      ‖nativeZ W S.val - nativeZ W T.val‖
  rw [nativeSmoothChartTransport_intertwines W hP s, nativeSmoothChartTransport_intertwines W hP t]
  cases q with
  | zero =>
    change ‖nativeZ W (P + S.val) - nativeZ W (P + T.val)‖ = ‖nativeZ W S.val - nativeZ W T.val‖
    exact (padicNativeFormalDisc_add_isometry p W).2.2 P S.val T.val
      ((nativeSmoothSpecializes_zero_iff W _).mp hP) hS hT
  | some xbar ybar hR =>
    cases P with
    | zero => exact False.elim hP
    | some x y hn =>
      obtain ⟨X,Y,hX,hY,hρX,hρY⟩ := hP
      subst x
      subst y
      subst xbar
      subst ybar
      have hrs := ((W.reduction O).toAffine.nonsingular_iff' _ _).mp hR
      by_cases hu : affineGradientY (W.reduction O) (ρ X) (ρ Y) ≠ 0
      · have hU : affineComplementaryUnit W (X : K) (Y : K) true :=
          (affineComplementaryUnit_iff W X Y true).mpr hu
        simp only [nativeSmoothFiberParameter, ite_eq_left hu]
        exact (nativeTranslate_identity_to_affineResidue W X Y hn true hU).2.2 S.val T.val hS hT
      · have hU : affineComplementaryUnit W (X : K) (Y : K) false :=
          (affineComplementaryUnit_iff W X Y false).mpr (hrs.2.resolve_right hu)
        simp only [nativeSmoothFiberParameter, ite_eq_right hu]
        exact (nativeTranslate_identity_to_affineResidue W X Y hn false hU).2.2 S.val T.val hS hT

end ChartShift


section CanonicalPadicMeasures
open TopologicalSpace

open MeasureTheory WeierstrassCurve Set IsLocalRing
open scoped Classical Padic ENNReal
open TruthMines.Core.NumberTheory.Arith.Local (integers card_res_qp)

variable {p : ℕ} [Fact p.Prime]

variable (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] [W.IsMinimal (integers ℚ_[p])]

local instance tamagawaLocalAmbientSpace {L : Type*} [Field L] [TopologicalSpace L]
    (E : WeierstrassCurve L) : MeasurableSpace E.toAffine.Point := nativePointAmbientBorel E

private theorem padicChart_integers_borel :
    (inferInstance : MeasurableSpace (integers ℚ_[p])) = (borel ℚ_[p]).comap Subtype.val :=
  (BorelSpace.measurable_eq (α := (integers ℚ_[p]))).trans borel_comap

private theorem canonicalPadicChart_embedding (q : (W.reduction (integers ℚ_[p])).toAffine.Point) :
    MeasurableEmbedding (fun t : {t : (integers ℚ_[p]) // t ∈ nativeSmoothFiberChartSet W q} =>
      (nativeSmoothFiberAtlas W q t).val) := by
  let Goal (m : MeasurableSpace (integers ℚ_[p])) : Prop :=
    letI : MeasurableSpace (integers ℚ_[p]) := m
    MeasurableEmbedding (fun t : {t : (integers ℚ_[p]) // t ∈ nativeSmoothFiberChartSet W q} =>
      (nativeSmoothFiberAtlas W q t).val)
  change Goal inferInstance
  rw [padicChart_integers_borel (p := p)]
  exact nativeSmoothFiberAtlas_ambient_measurableEmbedding W q

private theorem canonicalPadicSmooth_embedding :
    MeasurableEmbedding (fun P : NativeSmoothDomain W => P.val) := by
  let Goal (m : MeasurableSpace (integers ℚ_[p])) : Prop :=
    letI : MeasurableSpace (integers ℚ_[p]) := m
    MeasurableEmbedding (fun P : NativeSmoothDomain W => P.val)
  change Goal inferInstance
  rw [padicChart_integers_borel (p := p)]
  exact nativeSmoothDomain_ambient_measurableEmbedding W

private def nativeChartAmbientMeasure (q : (W.reduction (integers ℚ_[p])).toAffine.Point) :
    Measure W.toAffine.Point :=
  let f (t : {t : (integers ℚ_[p]) // t ∈ nativeSmoothFiberChartSet W q}) := (nativeSmoothFiberAtlas W q t).val
  Measure.map f (Measure.comap Subtype.val valuationIntegerHaar)

private def nativeSmoothAmbientGauge : Measure W.toAffine.Point :=
  Measure.map (fun P : NativeSmoothDomain W => P.val)
    (nativeSmoothGaugeMeasure W valuationIntegerHaar)

private theorem nativeSmoothAmbientGauge_eq_sum :
    nativeSmoothAmbientGauge W = Measure.sum (nativeChartAmbientMeasure W) := by
  unfold nativeSmoothAmbientGauge nativeSmoothGaugeMeasure
  have hVal := (canonicalPadicSmooth_embedding W).measurable
  rw [Measure.map_sum hVal.aemeasurable]
  congr 1
  funext q
  change Measure.map (fun P : NativeSmoothDomain W => P.val)
      (Measure.map (nativeSmoothResidueChart W q) (Measure.comap Subtype.val valuationIntegerHaar)) =
    nativeChartAmbientMeasure W q
  rw [Measure.map_map hVal (nativeSmoothResidueChart_measurableEmbedding W q).measurable]
  rfl

private theorem nativeChartAmbientMeasure_translate {P : W.toAffine.Point}
    {q : (W.reduction (integers ℚ_[p])).toAffine.Point} (hP : nativeSmoothSpecializes W P q) :
    Measure.map (fun Q : W.toAffine.Point => P + Q) (nativeChartAmbientMeasure W 0) =
      nativeChartAmbientMeasure W q := by
  let e := nativeSmoothChartTransport W hP
  have hE := nativeChart_measurePreserving_of_isometricEquiv valuationIntegerHaar
    valuationIntegerHaar_univ W 0 q e (nativeSmoothChartTransport_isometry W hP)
  let f (t : {t : (integers ℚ_[p]) // t ∈ nativeSmoothFiberChartSet W q}) := (nativeSmoothFiberAtlas W q t).val
  let g (t : {t : (integers ℚ_[p]) // t ∈ nativeSmoothFiberChartSet W 0}) := (nativeSmoothFiberAtlas W 0 t).val
  let T (Q : W.toAffine.Point) := P + Q
  have hmeasT : Measurable T := measurable_nativePointAmbientTranslate W P
  have hmeasF : Measurable f := (canonicalPadicChart_embedding W q).measurable
  have hmeasG : Measurable g := (canonicalPadicChart_embedding W 0).measurable
  have hComp : T ∘ g = f ∘ e := by
    funext t
    exact (nativeSmoothChartTransport_intertwines W hP t).symm
  change Measure.map T (Measure.map g (Measure.comap Subtype.val valuationIntegerHaar)) =
    Measure.map f (Measure.comap Subtype.val valuationIntegerHaar)
  rw [Measure.map_map hmeasT hmeasG,hComp,← Measure.map_map hmeasF hE.measurable,hE.map_eq]

private theorem nativeSmoothAmbientGauge_translate (P : W.toAffine.Point)
    (hP : P ∈ padicNativeSmoothReductionSubgroup W) :
    Measure.map (fun Q : W.toAffine.Point => P + Q) (nativeSmoothAmbientGauge W) =
      nativeSmoothAmbientGauge W := by
  obtain ⟨r,hr⟩ := hP
  let T (Q : W.toAffine.Point) := P + Q
  have hMeas : Measurable T := measurable_nativePointAmbientTranslate W P
  rw [nativeSmoothAmbientGauge_eq_sum,Measure.map_sum hMeas.aemeasurable]
  let e : (W.reduction (integers ℚ_[p])).toAffine.Point ≃ (W.reduction (integers ℚ_[p])).toAffine.Point := Equiv.addLeft r
  have hCharts (q : (W.reduction (integers ℚ_[p])).toAffine.Point) :
      Measure.map T (nativeChartAmbientMeasure W q) = nativeChartAmbientMeasure W (e q) := by
    obtain ⟨Q₀,hQ₀⟩ := (padicNativeSmoothReduction_shortExact W).2.2 q
    let Q := Q₀.val
    have hQ : nativeSmoothSpecializes W Q q :=
      (padicNativeSmoothReductionHom_apply_iff W Q₀ q).mp hQ₀
    have hu := nativeChartAmbientMeasure_translate W hQ
    have hv := nativeChartAmbientMeasure_translate W (padicNativeSmoothSpecializes_add W hr hQ)
    rw [← hu, Measure.map_map hMeas (measurable_nativePointAmbientTranslate W Q)]
    rw [show e q = r+q from rfl, ← hv]
    congr 1
    funext z
    change P + (Q + z) = (P + Q) + z
    exact (add_assoc P Q z).symm
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact (tsum_congr (fun q => congrArg (fun m : Measure W.toAffine.Point => m s) (hCharts q))).trans
    (e.tsum_eq (fun q => nativeChartAmbientMeasure W q s))


/-- The local BSD measure formula for the native minimal Weierstrass model
over every rational p-adic field. The measure is genuinely invariant, agrees
with the given gauge on the smooth locus, and its total mass involves the
actual subgroup index rather than a comparison parameter. -/
theorem padicTamagawaHaarNormalization :
    PadicTamagawaHaarNormalization p W := by
  let H₀ := padicNativeSmoothReductionSubgroup W
  let H₁ := padicNativeFormalDisc p W
  let ν := nativeSmoothAmbientGauge W
  have hE₀ : MeasurableSet (H₀ : Set W.toAffine.Point) := measurableSet_nativeSmoothReduction W
  have hE₁' : MeasurableSet (H₁ : Set W.toAffine.Point) := nativeProjectiveSpecializesInfinity_measurable W
  have hEq₁ : (H₁ : Set W.toAffine.Point) = {P | nativeSmoothSpecializes W P 0} := by
    ext P
    exact (nativeSmoothSpecializes_zero_iff W P).symm
  have hLe : H₁ ≤ H₀ := by
    intro P hP
    exact (padicNativeFormalDisc_inclusion W ⟨P, hP⟩).property
  let : Finite (W.toAffine.Point ⧸ H₁) := padicNativeFormalDisc_finiteQuotient p W
  let : H₁.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  let : H₀.FiniteIndex := AddSubgroup.finiteIndex_of_le hLe
  have hPos : 0 < H₀.index := Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := H₀))
  have hEmb := canonicalPadicSmooth_embedding W
  have hSupp : ν ((H₀ : Set W.toAffine.Point)ᶜ) = 0 := by
    unfold ν nativeSmoothAmbientGauge
    rw [Measure.map_apply hEmb.measurable hE₀.compl]
    have hEmpty : (fun P : NativeSmoothDomain W => P.val) ⁻¹' (H₀ : Set W.toAffine.Point)ᶜ = ∅ := by
      ext P
      constructor
      · intro h
        exact (h P.prop).elim
      · exact False.elim
    rw [hEmpty, measure_empty]
  obtain ⟨μ,hRes,hMass,hInv⟩ :=
    exists_restricting_invariant_coset_measure H₀ ν hE₀ hSupp
      (measurable_nativePointAmbientTranslate W) (nativeSmoothAmbientGauge_translate W)
  have hνMass : ν univ =
      ENNReal.ofReal (((W.localPolynomial (integers ℚ_[p])).eval₂ (Int.castRingHom ℚ)
        ((p : ℚ)⁻¹) : ℚ) : ℝ) := by
    unfold ν nativeSmoothAmbientGauge
    rw [Measure.map_apply hEmb.measurable MeasurableSet.univ, preimage_univ]
    exact padicSmoothGauge_eq_localEuler p W
  have hμ₁ : μ (H₁ : Set W.toAffine.Point) = ENNReal.ofReal ((p : ℝ)⁻¹) := by
    rw [← inter_eq_left.mpr (show (H₁ : Set W.toAffine.Point) ⊆ H₀ from hLe),
      ← Measure.restrict_apply hE₁', hRes]
    unfold ν nativeSmoothAmbientGauge
    rw [Measure.map_apply hEmb.measurable hE₁']
    have he : (fun P : NativeSmoothDomain W => P.val) ⁻¹' (H₁ : Set W.toAffine.Point) =
        {P : NativeSmoothDomain W | nativeSmoothReduction W P = 0} := by
      ext P
      exact (nativeSmoothReduction_eq_zero_iff W P).symm
    rw [he,nativeSmoothGaugeMeasure_fiber_haar,card_res_qp p]
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos), ENNReal.ofReal_natCast]
  have hVol : μ univ = (H₀.index : ℝ≥0∞) *
      ENNReal.ofReal (((W.localPolynomial (integers ℚ_[p])).eval₂ (Int.castRingHom ℚ)
        ((p : ℚ)⁻¹) : ℚ) : ℝ) := by
    rw [hMass,hνMass]
    rfl
  have hFin : μ univ < ∞ := by
    rw [hVol]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  exact ⟨H₀,H₁,μ,rfl,hEq₁,hPos,hE₀,hE₁',hFin,
    fun a => ⟨measurable_nativePointAmbientTranslate W a,hInv a⟩,hμ₁,hEmb,hRes,hVol⟩

end CanonicalPadicMeasures

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
