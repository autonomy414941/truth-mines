module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.TamagawaHaar
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.AffineChartTransition
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FinitePlacePointTopology
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# The local Tamagawa measure formula at finite places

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

variable {K F : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
  [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  [CharZero F]
variable (f : K →+* F) (hfn : ∀ x, ‖f x‖ = ‖x‖)
local notation "O" => integers K
local notation "ρ" => residue O

private def nativeSmoothFiberShift (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P : W.toAffine.Point} {q : (W.reduction O).toAffine.Point}
    (hP : nativeSmoothSpecializes W P q) : NativeSmoothFiber W 0 ≃ NativeSmoothFiber W q := by
  let shift (Q : NativeSmoothFiber W 0) : NativeSmoothFiber W q :=
    ⟨P + Q.val, nativeAddInfinity_preserves_smoothSpecialization f hfn W hP
      ((nativeSmoothSpecializes_zero_iff W _).mp Q.prop)⟩
  refine Equiv.ofBijective shift ⟨?_, ?_⟩
  · intro Q R he
    exact Subtype.ext (add_left_cancel (congrArg Subtype.val he))
  · intro R
    obtain ⟨Q,hQ,he⟩ := nativeSame_smoothSpecialization_translate f hfn W hP R.prop
    exact ⟨⟨Q, (nativeSmoothSpecializes_zero_iff W _).mpr hQ⟩, Subtype.ext he⟩

private def nativeSmoothChartTransport (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P : W.toAffine.Point} {q : (W.reduction O).toAffine.Point}
    (hP : nativeSmoothSpecializes W P q) :
    {t : O // t ∈ nativeSmoothFiberChartSet W 0} ≃ {t : O // t ∈ nativeSmoothFiberChartSet W q} :=
  ((nativeSmoothFiberAtlas W 0).trans (nativeSmoothFiberShift f hfn W hP)).trans
    (nativeSmoothFiberAtlas W q).symm

private theorem nativeSmoothChartTransport_intertwines (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P : W.toAffine.Point} {q : (W.reduction O).toAffine.Point}
    (hP : nativeSmoothSpecializes W P q) (t : {t : O // t ∈ nativeSmoothFiberChartSet W 0}) :
    (nativeSmoothFiberAtlas W q (nativeSmoothChartTransport f hfn W hP t)).val =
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
    (hP : nativeSmoothSpecializes W P q) : Isometry (nativeSmoothChartTransport f hfn W hP) := by
  apply Isometry.of_dist_eq
  intro s t
  let S := nativeSmoothFiberAtlas W 0 s
  let T := nativeSmoothFiberAtlas W 0 t
  let e := nativeSmoothChartTransport f hfn W hP
  have hS := (nativeSmoothSpecializes_zero_iff W S.val).mp S.prop
  have hT := (nativeSmoothSpecializes_zero_iff W T.val).mp T.prop
  change dist ((e s).val : K) ((e t).val : K) = dist (s.val : K) (t.val : K)
  rw [dist_eq_norm,dist_eq_norm,
    nativeSmoothFiberParameter_of_atlas W q (e s), nativeSmoothFiberParameter_of_atlas W q (e t),
    nativeSmoothFiberParameter_of_atlas W 0 s, nativeSmoothFiberParameter_of_atlas W 0 t]
  change ‖nativeSmoothFiberParameter W q (nativeSmoothFiberAtlas W q (nativeSmoothChartTransport f hfn W hP s)).val -
    nativeSmoothFiberParameter W q (nativeSmoothFiberAtlas W q (nativeSmoothChartTransport f hfn W hP t)).val‖ =
      ‖nativeZ W S.val - nativeZ W T.val‖
  rw [nativeSmoothChartTransport_intertwines f hfn W hP s, nativeSmoothChartTransport_intertwines f hfn W hP t]
  cases q with
  | zero =>
    change ‖nativeZ W (P + S.val) - nativeZ W (P + T.val)‖ = ‖nativeZ W S.val - nativeZ W T.val‖
    exact (nativeFormalDisc_add_isometry_of_algClosed f hfn W).2.2 P S.val T.val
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

section CanonicalLocalMeasures
open TopologicalSpace

open MeasureTheory WeierstrassCurve Set IsLocalRing
open scoped Classical Padic ENNReal
open TruthMines.Core.NumberTheory.Arith.Local (integers card_res_qp)

variable {K F : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K]
  [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  [CharZero F]
variable (f : K →+* F) (hfn : ∀ x, ‖f x‖ = ‖x‖)

local notation "O" => integers K
local notation "q₀" => Nat.card (ResidueField O)

variable [MeasurableSpace (integers K)] [BorelSpace (integers K)]
variable (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal (integers K)]

local instance tamagawaLocalAmbientSpace {L : Type*} [Field L] [TopologicalSpace L]
    (E : WeierstrassCurve L) : MeasurableSpace E.toAffine.Point := nativePointAmbientBorel E

omit [ProperSpace K] in
private theorem integers_borel :
    (inferInstance : MeasurableSpace O) = (borel K).comap Subtype.val :=
  (BorelSpace.measurable_eq (α := O)).trans borel_comap

private theorem nativeGaugeChart_embedding (q : (W.reduction O).toAffine.Point) :
    MeasurableEmbedding (fun t : {t : O // t ∈ nativeSmoothFiberChartSet W q} =>
      (nativeSmoothFiberAtlas W q t).val) := by
  let Goal (m : MeasurableSpace O) : Prop :=
    letI : MeasurableSpace O := m
    MeasurableEmbedding (fun t : {t : O // t ∈ nativeSmoothFiberChartSet W q} =>
      (nativeSmoothFiberAtlas W q t).val)
  change Goal inferInstance
  rw [integers_borel (K := K)]
  exact nativeSmoothFiberAtlas_ambient_measurableEmbedding W q

private theorem nativeGaugeDomain_embedding :
    MeasurableEmbedding (fun P : NativeSmoothDomain W => P.val) := by
  let Goal (m : MeasurableSpace O) : Prop :=
    letI : MeasurableSpace O := m
    MeasurableEmbedding (fun P : NativeSmoothDomain W => P.val)
  change Goal inferInstance
  rw [integers_borel (K := K)]
  exact nativeSmoothDomain_ambient_measurableEmbedding W

private def nativeChartAmbientMeasure (q : (W.reduction O).toAffine.Point) :
    Measure W.toAffine.Point :=
  let f (t : {t : O // t ∈ nativeSmoothFiberChartSet W q}) := (nativeSmoothFiberAtlas W q t).val
  Measure.map f (Measure.comap Subtype.val valuationIntegerHaar)

private def nativeSmoothAmbientGauge : Measure W.toAffine.Point :=
  Measure.map (fun P : NativeSmoothDomain W => P.val)
    (nativeSmoothGaugeMeasure W valuationIntegerHaar)

private theorem nativeSmoothAmbientGauge_eq_sum :
    nativeSmoothAmbientGauge W = Measure.sum (nativeChartAmbientMeasure W) := by
  unfold nativeSmoothAmbientGauge nativeSmoothGaugeMeasure
  have hVal := (nativeGaugeDomain_embedding W).measurable
  rw [Measure.map_sum hVal.aemeasurable]
  congr 1
  funext q
  change Measure.map (fun P : NativeSmoothDomain W => P.val)
      (Measure.map (nativeSmoothResidueChart W q) (Measure.comap Subtype.val valuationIntegerHaar)) =
    nativeChartAmbientMeasure W q
  rw [Measure.map_map hVal (nativeSmoothResidueChart_measurableEmbedding W q).measurable]
  rfl

include f hfn in
private theorem nativeChartAmbientMeasure_translate {P : W.toAffine.Point}
    {q : (W.reduction O).toAffine.Point} (hP : nativeSmoothSpecializes W P q) :
    Measure.map (fun Q : W.toAffine.Point => P + Q) (nativeChartAmbientMeasure W 0) =
      nativeChartAmbientMeasure W q := by
  let e := nativeSmoothChartTransport f hfn W hP
  have hE := nativeChart_measurePreserving_of_isometricEquiv valuationIntegerHaar
    valuationIntegerHaar_univ W 0 q e (nativeSmoothChartTransport_isometry f hfn W hP)
  let target (t : {t : O // t ∈ nativeSmoothFiberChartSet W q}) := (nativeSmoothFiberAtlas W q t).val
  let g (t : {t : O // t ∈ nativeSmoothFiberChartSet W 0}) := (nativeSmoothFiberAtlas W 0 t).val
  let T (Q : W.toAffine.Point) := P + Q
  have hmeasT : Measurable T := measurable_nativePointAmbientTranslate W P
  have hmeasF : Measurable target := (nativeGaugeChart_embedding W q).measurable
  have hmeasG : Measurable g := (nativeGaugeChart_embedding W 0).measurable
  have hComp : T ∘ g = target ∘ e := by
    funext t
    exact (nativeSmoothChartTransport_intertwines f hfn W hP t).symm
  change Measure.map T (Measure.map g (Measure.comap Subtype.val valuationIntegerHaar)) =
    Measure.map target (Measure.comap Subtype.val valuationIntegerHaar)
  rw [Measure.map_map hmeasT hmeasG,hComp,← Measure.map_map hmeasF hE.measurable,hE.map_eq]

include f hfn in
private theorem nativeSmoothAmbientGauge_translate
    (lift : ∀ q : (W.reduction O).toAffine.Point, ∃ Q, nativeSmoothSpecializes W Q q)
    (addSpecializes : ∀ {P Q : W.toAffine.Point} {r q : (W.reduction O).toAffine.Point},
      nativeSmoothSpecializes W P r → nativeSmoothSpecializes W Q q →
        nativeSmoothSpecializes W (P + Q) (r + q))
    (P : W.toAffine.Point) (hP : ∃ r, nativeSmoothSpecializes W P r) :
    Measure.map (fun Q : W.toAffine.Point => P + Q) (nativeSmoothAmbientGauge W) =
      nativeSmoothAmbientGauge W := by
  obtain ⟨r,hr⟩ := hP
  let T (Q : W.toAffine.Point) := P + Q
  have hMeas : Measurable T := measurable_nativePointAmbientTranslate W P
  rw [nativeSmoothAmbientGauge_eq_sum,Measure.map_sum hMeas.aemeasurable]
  let e : (W.reduction O).toAffine.Point ≃ (W.reduction O).toAffine.Point := Equiv.addLeft r
  have hCharts (q : (W.reduction O).toAffine.Point) :
      Measure.map T (nativeChartAmbientMeasure W q) = nativeChartAmbientMeasure W (e q) := by
    obtain ⟨Q, hQ⟩ := lift q
    have hu := nativeChartAmbientMeasure_translate f hfn W hQ
    have hv := nativeChartAmbientMeasure_translate f hfn W (addSpecializes hr hQ)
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

include f hfn in
private theorem exists_nativeTamagawaAmbientGauge
    (H₀ H₁ : AddSubgroup W.toAffine.Point)
    (h₀ : (H₀ : Set W.toAffine.Point) = {P | ∃ q, nativeSmoothSpecializes W P q})
    (h₁ : (H₁ : Set W.toAffine.Point) = {P | nativeProjectiveSpecializesInfinity W P})
    (hLe : H₁ ≤ H₀) (hIndex : Finite (W.toAffine.Point ⧸ H₁))
    (lift : ∀ q : (W.reduction O).toAffine.Point, ∃ Q, nativeSmoothSpecializes W Q q)
    (addSpecializes : ∀ {P Q : W.toAffine.Point} {r q : (W.reduction O).toAffine.Point},
      nativeSmoothSpecializes W P r → nativeSmoothSpecializes W Q q →
        nativeSmoothSpecializes W (P + Q) (r + q)) :
    ∃ μ : Measure W.toAffine.Point,
      0 < H₀.index ∧
      MeasurableSet (H₀ : Set W.toAffine.Point) ∧
      MeasurableSet (H₁ : Set W.toAffine.Point) ∧
      μ Set.univ < ∞ ∧
      (∀ P, Measurable (fun Q ↦ P + Q) ∧ Measure.map (fun Q ↦ P + Q) μ = μ) ∧
      μ (H₁ : Set W.toAffine.Point) = ENNReal.ofReal ((q₀ : ℝ)⁻¹) ∧
      MeasurableEmbedding (fun P : NativeSmoothDomain W ↦ P.val) ∧
      μ.restrict (H₀ : Set W.toAffine.Point) =
        Measure.map (fun P : NativeSmoothDomain W ↦ P.val)
          (nativeSmoothGaugeMeasure W valuationIntegerHaar) ∧
      μ Set.univ = (H₀.index : ℝ≥0∞) *
        ENNReal.ofReal (((W.localPolynomial O).eval₂ (Int.castRingHom ℚ)
          ((q₀ : ℚ)⁻¹) : ℚ) : ℝ) := by
  let ν := nativeSmoothAmbientGauge W
  have hE₀ : MeasurableSet (H₀ : Set W.toAffine.Point) := by
    rw [h₀]
    exact measurableSet_nativeSmoothReduction W
  have hE₁ : MeasurableSet (H₁ : Set W.toAffine.Point) := by
    rw [h₁]
    exact nativeProjectiveSpecializesInfinity_measurable W
  let : Finite (W.toAffine.Point ⧸ H₁) := hIndex
  let : H₁.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  let : H₀.FiniteIndex := AddSubgroup.finiteIndex_of_le hLe
  have hPos : 0 < H₀.index := Nat.pos_of_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero (H := H₀))
  have hEmb := nativeGaugeDomain_embedding W
  have hSupp : ν ((H₀ : Set W.toAffine.Point)ᶜ) = 0 := by
    unfold ν nativeSmoothAmbientGauge
    rw [Measure.map_apply hEmb.measurable hE₀.compl]
    have hEmpty : (fun P : NativeSmoothDomain W => P.val) ⁻¹' (H₀ : Set W.toAffine.Point)ᶜ = ∅ := by
      ext P
      constructor
      · intro h
        have hm : P.val ∈ (H₀ : Set W.toAffine.Point) := by
          rw [h₀]
          exact P.prop
        exact (h hm).elim
      · exact False.elim
    rw [hEmpty, measure_empty]
  obtain ⟨μ,hRes,hMass,hInv⟩ :=
    exists_restricting_invariant_coset_measure H₀ ν hE₀ hSupp
      (measurable_nativePointAmbientTranslate W) (by
        intro P hP
        change P ∈ (H₀ : Set W.toAffine.Point) at hP
        rw [h₀] at hP
        exact nativeSmoothAmbientGauge_translate f hfn W lift
          (fun hQ hR ↦ addSpecializes hQ hR) P hP)
  have hνMass : ν univ =
      ENNReal.ofReal (((W.localPolynomial (integers K)).eval₂ (Int.castRingHom ℚ)
        ((q₀ : ℚ)⁻¹) : ℚ) : ℝ) := by
    unfold ν nativeSmoothAmbientGauge
    rw [Measure.map_apply hEmb.measurable MeasurableSet.univ, preimage_univ]
    exact nativeSmoothGaugeMeasure_eq_localEuler_haar W
  have hμ₁ : μ (H₁ : Set W.toAffine.Point) = ENNReal.ofReal ((q₀ : ℝ)⁻¹) := by
    rw [← inter_eq_left.mpr (show (H₁ : Set W.toAffine.Point) ⊆ H₀ from hLe),
      ← Measure.restrict_apply hE₁, hRes]
    unfold ν nativeSmoothAmbientGauge
    rw [Measure.map_apply hEmb.measurable hE₁]
    have he : (fun P : NativeSmoothDomain W => P.val) ⁻¹' (H₁ : Set W.toAffine.Point) =
        {P : NativeSmoothDomain W | nativeSmoothReduction W P = 0} := by
      ext P
      change P.val ∈ (H₁ : Set W.toAffine.Point) ↔ nativeSmoothReduction W P = 0
      rw [h₁]
      exact (nativeSmoothReduction_eq_zero_iff W P).symm
    rw [he,nativeSmoothGaugeMeasure_fiber_haar]
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast (Nat.card_pos (α := ResidueField O))), ENNReal.ofReal_natCast]
  have hVol : μ univ = (H₀.index : ℝ≥0∞) *
      ENNReal.ofReal (((W.localPolynomial (integers K)).eval₂ (Int.castRingHom ℚ)
        ((q₀ : ℚ)⁻¹) : ℚ) : ℝ) := by
    rw [hMass,hνMass]
    rfl
  have hFin : μ univ < ∞ := by
    rw [hVol]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
  exact ⟨μ,hPos,hE₀,hE₁,hFin,
    fun a => ⟨measurable_nativePointAmbientTranslate W a,hInv a⟩,hμ₁,hEmb,hRes,hVol⟩

end CanonicalLocalMeasures

section RationalPadic
open MeasureTheory WeierstrassCurve Set
open scoped Classical Padic ENNReal
open TruthMines.Core.NumberTheory.Arith.Local (integers card_res_qp)

variable {p : ℕ} [Fact p.Prime]
variable (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] [W.IsMinimal (integers ℚ_[p])]

/-- The local BSD measure formula for the native minimal Weierstrass model
over every rational p-adic field, with the proven residue cardinality p. -/
theorem padicTamagawaHaarNormalization :
    PadicTamagawaHaarNormalization p W := by
  let H₀ := padicNativeSmoothReductionSubgroup W
  let H₁ := padicNativeFormalDisc p W
  have hLe : H₁ ≤ H₀ := fun P hP ↦ (padicNativeFormalDisc_inclusion W ⟨P, hP⟩).property
  have lift (q : (W.reduction (integers ℚ_[p])).toAffine.Point) :
      ∃ Q, nativeSmoothSpecializes W Q q := by
    obtain ⟨P, hP⟩ := (padicNativeSmoothReduction_shortExact W).2.2 q
    exact ⟨P.val, (padicNativeSmoothReductionHom_apply_iff W P q).mp hP⟩
  obtain ⟨μ, hPos, hE₀, hE₁, hFin, hInv, hμ₁, hEmb, hRes, hVol⟩ :=
    exists_nativeTamagawaAmbientGauge (algebraMap ℚ_[p] ℂ_[p]) (PadicComplex.norm_extends' p)
      W H₀ H₁ rfl rfl hLe (padicNativeFormalDisc_finiteQuotient p W) lift
      (fun hP hQ ↦ padicNativeSmoothSpecializes_add W hP hQ)
  rw [card_res_qp p] at hμ₁ hVol
  exact ⟨H₀, H₁, μ, rfl, Set.ext fun P ↦ (nativeSmoothSpecializes_zero_iff W P).symm,
    hPos, hE₀, hE₁, hFin, hInv, hμ₁, hEmb, hRes, hVol⟩

end RationalPadic

section NumberField
open MeasureTheory WeierstrassCurve Set IsLocalRing
open scoped Classical Padic ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers)

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "K" => v.place.Completion
local notation "O" => integers K
local notation "q₀" => Nat.card (ResidueField O)

local instance finitePlaceIntegersMeasurable : MeasurableSpace O := borel O
local instance finitePlaceIntegersBorel : BorelSpace O := ⟨rfl⟩

/-- Tate's local Tamagawa measure formula for the actual elliptic point group
at every finite place of every number field, with the minimal differential.
Here the index is that of the existing smooth reduction subgroup and the
residue cardinality is that of this completion, not necessarily p. The measure
is Haar for the genuine compact point topology, and its restriction on the
smooth subgroup is the existing normalized Weierstrass gauge measure. -/
theorem finitePlaceTamagawaHaarNormalization (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] :
    letI : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    ∃ μ : Measure W.toAffine.Point,
      μ.IsAddHaarMeasure ∧ 0 < (placeNativeSmoothReductionSubgroup v W).index ∧
      μ (placeNativeFormalDisc v W : Set W.toAffine.Point) = ENNReal.ofReal ((q₀ : ℝ)⁻¹) ∧
      μ.restrict (placeNativeSmoothReductionSubgroup v W : Set W.toAffine.Point) =
        Measure.map (fun P : NativeSmoothDomain W ↦ P.val)
          (nativeSmoothGaugeMeasure W valuationIntegerHaar) ∧
      μ Set.univ = ((placeNativeSmoothReductionSubgroup v W).index : ℝ≥0∞) *
        ENNReal.ofReal (((W.localPolynomial O).eval₂ (Int.castRingHom ℚ)
          ((q₀ : ℚ)⁻¹) : ℚ) : ℝ) := by
  let : MetricSpace W.toAffine.Point := finitePlacePointMetric v W
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let : BorelSpace W.toAffine.Point := ⟨(finitePlacePointMetric_borel_eq_ambient v W).symm⟩
  let : IsTopologicalAddGroup W.toAffine.Point := finitePlacePointMetric_topologicalGroup v W
  let : CompactSpace W.toAffine.Point := finitePlacePointMetric_compact v W
  let H₀ := placeNativeSmoothReductionSubgroup v W
  let H₁ := placeNativeFormalDisc v W
  have hLe : H₁ ≤ H₀ := fun P hP ↦ (placeNativeFormalDisc_inclusion v W ⟨P, hP⟩).property
  have hIndex : Finite (W.toAffine.Point ⧸ H₁) :=
    nativeInftyCoset_finiteQuotient W H₁ fun _ h ↦ h
  have lift (q : (W.reduction O).toAffine.Point) : ∃ Q, nativeSmoothSpecializes W Q q := by
    obtain ⟨P, hP⟩ := (placeNativeSmoothReduction_shortExact v W).2.2 q
    have hSpec : nativeSmoothSpecializes W P.val (placeNativeSmoothReductionHom v W P) :=
      (⟨P.val, P.property⟩ : NativeSmoothDomain W).property.choose_spec
    exact ⟨P.val, hP ▸ hSpec⟩
  let τ : K →ₐ[ℚ_[p]] ℂ_[p] := IsAlgClosed.lift
  obtain ⟨μ, hPos, _, _, hFin, hInv, hμ₁, _, hRes, hVol⟩ :=
    exists_nativeTamagawaAmbientGauge τ.toRingHom (v.norm_algHom τ)
      W H₀ H₁ rfl rfl hLe hIndex lift
      (fun hP hQ ↦ nativeSmoothSpecializes_add_of_algClosed τ.toRingHom (v.norm_algHom τ) W hP hQ)
  let : μ.IsAddLeftInvariant := ⟨fun a ↦ (hInv a).2⟩
  have hq : (0 : ℝ) < q₀ := by exact_mod_cast (Nat.card_pos (α := ResidueField O))
  have hμ₁_pos : 0 < μ (H₁ : Set W.toAffine.Point) := by
    rw [hμ₁]
    exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hq)
  have hμ : μ Set.univ ≠ 0 := ne_of_gt (lt_of_lt_of_le hμ₁_pos (measure_mono (subset_univ _)))
  have hHaar := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ Set.univ
    isCompact_univ (by simp) hμ hFin.ne
  exact ⟨μ, hHaar, hPos, hμ₁, hRes, hVol⟩

end NumberField
end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
