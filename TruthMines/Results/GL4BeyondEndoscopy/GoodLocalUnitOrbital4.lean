-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CofiniteGoodReduction4
public import TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer
public import TruthMines.Core.MeasureTheory.WeilTransport

/-! # Exact unit orbital mass at good finite places

All integral conjugates lie in a single integral conjugacy class, and the
actual centralizer Haar is normalized on its hyperspecial stabilizer. The
genuine quotient mass is therefore one, not just a formal Euler factor. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Filter Set MeasureTheory MeasureTheory.Measure Topology
open scoped Classical Matrix BigOperators Polynomial ENNReal Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- The zero determinant-order shell is exactly the actual hyperspecial. -/
theorem detShellMatrixIndicator4_zero (v : FinPlace ℚ) (g : FinitePlaceGL 4 v) :
    detShellMatrixIndicator4 v 0 g = if g ∈ Hyperspecial 4 v then 1 else 0 := by
  have he : g ∈ GodementJacquet.integralMatrixTest v ∧
      v.ord (Matrix.GeneralLinearGroup.det g) = (0:ℤ) ↔ g ∈ Hyperspecial 4 v := by
    constructor
    · rintro ⟨hg,ho⟩
      apply mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one v g hg
      change ‖((Matrix.GeneralLinearGroup.det g : (Place.fin v).Completionˣ) : (Place.fin v).Completion)‖ = 1
      rw [v.norm_eq,ho,neg_zero,zpow_zero]
    · intro hg
      exact ⟨finitePlaceIntegralEntryNorm v hg,GodementJacquet.determinant_order_eq_zero_of_integral v g hg⟩
  rw [detShellMatrixIndicator4]
  simp only [Nat.cast_zero,he]

private theorem gl4_charpoly_conj {F : Type*} [Field F]
    (a x : Matrix.GeneralLinearGroup (Fin 4) F) :
    a.val.charpoly = (x⁻¹*a*x).val.charpoly := by
  change a.val.charpoly = (x.inv*a.val*x.val).charpoly
  rw [show x.inv = x.val⁻¹ from Matrix.coe_units_inv x]
  exact (Matrix.charpoly_units_conj' x a.val).symm

/-- At a good place, every integral conjugate is conjugate by an actual
element of the hyperspecial subgroup. -/
theorem goodQuartic_integralConjugacy4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hv : IsGoodQuarticPlace4 v γ) (x : FinitePlaceGL 4 v)
    (hx : x⁻¹*embedFinitePlaceGL4 v γ*x ∈ Hyperspecial 4 v) :
    ∃ k : Hyperspecial 4 v, x⁻¹*embedFinitePlaceGL4 v γ*x =
      k.val⁻¹*embedFinitePlaceGL4 v γ*k.val := by
  obtain ⟨hA,hK,hsep⟩ := hv
  let F := (Place.fin v).Completion
  let O := integers F
  let φ := O.toSubring.subtype
  let a := embedFinitePlaceGL4 v γ
  let b := x⁻¹*a*x
  let A := localMatrixLift4 F a.val hA
  let B := localMatrixLift4 F b.val (finitePlaceIntegralEntryNorm v hx)
  have hpoly : A.charpoly = B.charpoly := by
    apply Polynomial.map_injective φ (show Function.Injective φ from Subtype.val_injective)
    rw [← Matrix.charpoly_map,← Matrix.charpoly_map]
    change a.val.charpoly = b.val.charpoly
    exact gl4_charpoly_conj (F := F) a x
  obtain ⟨y,hy⟩ := exists_integralConj_of_charpoly_eq4 F A B hpoly hsep
  let z := Matrix.GeneralLinearGroup.map φ y
  let k : Hyperspecial 4 v := ⟨z⁻¹,Subgroup.inv_mem _ ⟨y,rfl⟩⟩
  have h : z*a = b*z := by
    apply Units.ext
    have hh := congrArg (fun M : Matrix (Fin 4) (Fin 4) O => M.map φ) hy
    rw [Matrix.map_mul,Matrix.map_mul,show A.map φ = a.val from rfl,
      show B.map φ = b.val from rfl] at hh
    change y.val.map φ * a.val = b.val * y.val.map φ
    exact hh
  refine ⟨k,?_⟩
  change b = (z⁻¹)⁻¹*a*z⁻¹
  rw [inv_inv,h,mul_inv_cancel_right]

theorem localCentralizerClosed4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    IsClosed (localCentralizerGL4 v γ : Set (FinitePlaceGL 4 v)) :=
  Set.isClosed_centralizer _

/-- The frozen normalized centralizer measure is a genuine Haar measure
at every place, regardless of the normalization branch. -/
theorem localCentralizerHaar4_isHaar (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) :
    IsHaarMeasure (localCentralizerHaar4 v γ) := by
  let G := FinitePlaceGL 4 v
  let C := localCentralizerGL4 v γ
  let : LocallyCompactSpace G := (finitePlaceIntegralPositiveCompact 4 v).locallyCompactSpace_of_group
  let : LocallyCompactSpace C := (localCentralizerClosed4 v γ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : BorelSpace C := Subtype.borelSpace _
  let μ : Measure C := Measure.haar
  change IsHaarMeasure (ENNReal.ofReal (Place.positiveOrOne (μ.real (integralCentralizerUnits4 v γ))⁻¹) • μ)
  exact IsHaarMeasure.smul μ (ENNReal.ofReal_pos.mpr (Place.positiveOrOne_pos _)).ne' ENNReal.ofReal_ne_top

theorem localCentralizerHaar4_unitMass_compactOpen (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hc : IsCompact (integralCentralizerUnits4 v γ)) (ho : IsOpen (integralCentralizerUnits4 v γ))
    (hn : (integralCentralizerUnits4 v γ).Nonempty) :
    localCentralizerHaar4 v γ (integralCentralizerUnits4 v γ) = 1 := by
  let G := FinitePlaceGL 4 v
  let C := localCentralizerGL4 v γ
  let : LocallyCompactSpace G := (finitePlaceIntegralPositiveCompact 4 v).locallyCompactSpace_of_group
  let : LocallyCompactSpace C := (localCentralizerClosed4 v γ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : BorelSpace C := Subtype.borelSpace _
  let μ : Measure C := Measure.haar
  let S := integralCentralizerUnits4 v γ
  have hp : 0 < μ S := measure_pos_of_nonempty_interior μ (by rw [ho.interior_eq]; exact hn)
  have hfin : μ S ≠ ∞ := hc.measure_ne_top
  have hr : 0 < μ.real S := ENNReal.toReal_pos hp.ne' hfin
  change (ENNReal.ofReal (Place.positiveOrOne (μ.real S)⁻¹) • μ) S = 1
  rw [Measure.smul_apply,smul_eq_mul,Place.positiveOrOne,ite_eq_left (inv_pos.mpr hr)]
  calc
    _ = ENNReal.ofReal ((μ.real S)⁻¹) * ENNReal.ofReal (μ.real S) := by rw [Measure.real_def,ENNReal.ofReal_toReal hfin]
    _ = ENNReal.ofReal ((μ.real S)⁻¹*μ.real S) := (ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)).symm
    _ = _ := by rw [inv_mul_cancel₀ hr.ne',ENNReal.ofReal_one]

/-- Exact unit Haar mass on the true compact-open stabilizer at a good place. -/
theorem goodQuartic_centralizerMass4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hv : IsGoodQuarticPlace4 v γ) :
    localCentralizerHaar4 v γ ((Hyperspecial 4 v).comap (localCentralizerGL4 v γ).subtype : Set (localCentralizerGL4 v γ)) = 1 := by
  obtain ⟨hA,hK,hsep⟩ := hv
  let C := localCentralizerGL4 v γ
  let H := Hyperspecial 4 v
  have hS : integralCentralizerUnits4 v γ = (H.comap C.subtype : Set C) :=
    integralCentralizerUnits4_eq_hyperspecial v γ hA hsep
  have hCo : IsOpen (H.comap C.subtype : Set C) :=
    (finitePlaceIntegralSubgroup_isOpen 4 v).preimage continuous_subtype_val
  have hCc : IsCompact (H.comap C.subtype : Set C) :=
    (localCentralizerClosed4 v γ).isClosedEmbedding_subtypeVal.isCompact_preimage
      (finitePlaceIntegralSubgroup_isCompact 4 v)
  have hCn : (H.comap C.subtype : Set C).Nonempty := ⟨1,by exact H.one_mem⟩
  rw [← hS] at hCc hCo hCn ⊢
  exact localCentralizerHaar4_unitMass_compactOpen v γ hCc hCo hCn

/-- Exact local orbital integral of the hyperspecial indicator. -/
theorem goodQuartic_unitOrbital4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hg : IsRegularEllipticGL4Q γ) (hv : IsGoodQuarticPlace4 v γ) :
    padicOrbitalIntegral4 v γ (fun g => if g ∈ Hyperspecial 4 v then 1 else 0) = 1 := by
  let G := FinitePlaceGL 4 v
  let C := localCentralizerGL4 v γ
  let H := Hyperspecial 4 v
  let a := embedFinitePlaceGL4 v γ
  let η := localCentralizerHaar4 v γ
  let μ := finitePlaceSphericalHaar 4 v
  let : LocallyCompactSpace G := (finitePlaceIntegralPositiveCompact 4 v).locallyCompactSpace_of_group
  let : SecondCountableTopology G := generalLinearGroup_secondCountable 4
  let : LocallyCompactSpace C := (localCentralizerClosed4 v γ).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology C := (localCentralizerClosed4 v γ).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : BorelSpace C := Subtype.borelSpace _
  let : IsHaarMeasure η := localCentralizerHaar4_isHaar v γ
  have hreg : a.val.charpoly.Separable := by
    change (γ.val.map (algebraMap ℚ (Place.fin v).Completion)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hg.separable.map
  let : IsMulRightInvariant η := by
    have hcomm (c d : C) : c*d = d*c := by
      apply Subtype.ext
      apply Units.ext
      change c.val.val*d.val.val = d.val.val*c.val.val
      exact (commute_matrix_of_charpoly_separable a.val c.val.val d.val.val hreg
        (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp c.property))
        (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp d.property))).eq
    constructor
    intro c
    rw [show (fun d : C => d*c) = (fun d : C => c*d) from funext fun d => hcomm d c,
      map_mul_left_eq_self]
  have hH : IsOpen (H : Set G) := finitePlaceIntegralSubgroup_isOpen 4 v
  have hHc : IsCompact (H : Set G) := finitePlaceIntegralSubgroup_isCompact 4 v
  let Q := inverseCoset C '' (H : Set G)
  have hQ : MeasurableSet Q := by
    change MeasurableSet ((QuotientGroup.mk : G → G ⧸ C) ⁻¹' Q)
    exact ((isOpenMap_inverseCoset C _ hH).preimage
      (QuotientGroup.continuous_mk (N := C))).measurableSet
  have hη : η (H.comap C.subtype : Set C) = 1 := goodQuartic_centralizerMass4 v γ hv
  have hμ : μ H = 1 := finitePlaceSphericalHaar_unitMass (n := 4) v
  have hrestrict := quotientMeasure_restrict_image μ η (localCentralizerClosed4 v γ) hH hHc hη
  have hmass : localOrbitalQuotientMeasure4 v γ Q = 1 := by
    have h := congrArg (fun m : Measure (G ⧸ C) => m Set.univ) hrestrict
    change (localOrbitalQuotientMeasure4 v γ).restrict Q Set.univ =
      ((μ.restrict H).map (inverseCoset C)) Set.univ at h
    rw [Measure.restrict_apply_univ,Measure.map_apply (measurable_inverseCoset C) MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ,hμ] at h
    exact h
  let f (g : G) : ℂ := if g⁻¹*a*g ∈ H then 1 else 0
  have hi (c : C) (x : G) : f (c.val*x) = f x := by
    have hc : Commute c.val a := Subgroup.mem_centralizer_singleton_iff.mp c.property
    have h : (c.val*x)⁻¹*a*(c.val*x) = x⁻¹*a*x := by
      calc
        _ = x⁻¹*(c.val⁻¹*(a*c.val))*x := by rw [_root_.mul_inv_rev]; simp only [mul_assoc]
        _ = x⁻¹*(c.val⁻¹*(c.val*a))*x := by rw [hc.eq]
        _ = _ := by simp
    simp only [f,h]
  change (∫ q, descend C f hi q ∂localOrbitalQuotientMeasure4 v γ) = _
  have hpoint (q : G ⧸ C) : descend C f hi q = Q.indicator (fun _ => (1:ℂ)) q := by
    by_cases hq : q ∈ Q
    · obtain ⟨g,hg,rfl⟩ := hq
      have ha : a ∈ H := hv.choose_spec.1
      rw [descend_inverseCoset,Set.indicator_of_mem (show inverseCoset C g ∈ Q from ⟨g,hg,rfl⟩)]
      exact ite_eq_left (H.mul_mem (H.mul_mem (H.inv_mem hg) ha) hg)
    · obtain ⟨g,rfl⟩ := inverseCoset_surj C q
      rw [descend_inverseCoset,Set.indicator_of_notMem hq]
      apply ite_eq_right
      intro hg
      obtain ⟨k,hk⟩ := goodQuartic_integralConjugacy4 v γ hv g hg
      have hc : g*k.val⁻¹ ∈ C := by
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        calc
          g*k.val⁻¹*a = g*(k.val⁻¹*a*k.val)*k.val⁻¹ := by group
          _ = g*(g⁻¹*a*g)*k.val⁻¹ := by rw [←hk]
          _ = a*(g*k.val⁻¹) := by group
      let c : C := ⟨g*k.val⁻¹,hc⟩
      have hmember : inverseCoset C g = inverseCoset C k.val := by
        rw [show g = c.val*k.val by change g = g*k.val⁻¹*k.val; group,
          inverseCoset_subgroup_mul]
      exact hq ⟨k.val,k.property,hmember.symm⟩
  simp_rw [hpoint]
  rw [integral_indicator hQ,setIntegral_const,Measure.real_def,hmass,ENNReal.toReal_one,one_smul]

/-- The actual local test is the unit indicator away from its specified prime.
Together with the cofinite good-place property this gives the frozen
cofinite-one assertion. -/
theorem eventual_padicOrbitalIntegral4_one (p : ℕ) (hp : p.Prime) (k : ℕ)
    (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) (hg : IsRegularEllipticGL4Q γ) :
    ∀ᶠ v : FinPlace ℚ in cofinite,
      padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v) = 1 := by
  have hne : ∀ᶠ v : FinPlace ℚ in cofinite, v ≠ ratPlaceOfPrime p hp := by
    rw [Filter.eventually_cofinite]
    rw [show {x : FinPlace ℚ | ¬ x ≠ ratPlaceOfPrime p hp} = {ratPlaceOfPrime p hp} by ext x; simp]
    exact Set.finite_singleton _
  filter_upwards [eventually_isGoodQuarticPlace4 γ hg,hne] with v hv hn
  have he : beLocalTestFunction4 p hp k v = fun g => if g ∈ Hyperspecial 4 v then 1 else 0 := by
    funext g
    rw [beLocalTestFunction4,ite_eq_right hn,detShellMatrixIndicator4_zero]
  rw [he]
  exact goodQuartic_unitOrbital4 v γ hg hv

theorem multipliable_padicOrbitalIntegral4 (p : ℕ) (hp : p.Prime) (k : ℕ)
    (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) (hg : IsRegularEllipticGL4Q γ) :
    Multipliable (fun v : FinPlace ℚ => padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v)) :=
  multipliable_of_hasFiniteMulSupport (Filter.eventually_cofinite.mp (eventual_padicOrbitalIntegral4_one p hp k γ hg))

end TruthMines.Results.GL4BeyondEndoscopy
