/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.NativeLocalChart
public import TruthMines.Core.MeasureTheory.NonarchimedeanHaar.ChartMeasureTransport

@[expose] public section
noncomputable section

open Set Matrix NumberField MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open scoped Matrix.Norms.Operator ENNReal Classical

open TruthMines.Core.MeasureTheory.NonarchimedeanHaar

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
variable {E : Type*} [NontriviallyNormedField E] [NormedAlgebra v.place.Completion E]
  [CompleteSpace E] [FiniteDimensional v.place.Completion E] [IsGalois v.place.Completion E]
variable {n : ℕ}
local notation "F" => v.place.Completion
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

variable [MeasurableSpace (GeneralLinearGroup (Fin n) E)] [BorelSpace (GeneralLinearGroup (Fin n) E)] [SecondCountableTopology (GeneralLinearGroup (Fin n) E)]

def patchLift (σ : Gal(E/F)) (u : B) (p : NormPatch σ u) (t : rationalTorus u) : G :=
  if h : t∈p.dom then p.lift ⟨t,h⟩ else 1

def patchOrbit (σ : Gal(E/F)) (u : B) (p : NormPatch σ u) (H : Subgroup G)
    (x : rationalTorus u × (G⧸H)) : G :=
  twistedOrbitValue σ (patchLift v σ u p x.1) x.2.out

omit [CompleteSpace E] [FiniteDimensional v.place.Completion E] [IsGalois v.place.Completion E] [MeasurableSpace (GeneralLinearGroup (Fin n) E)] [BorelSpace (GeneralLinearGroup (Fin n) E)] [SecondCountableTopology (GeneralLinearGroup (Fin n) E)] in
theorem patchOrbit_mk (σ : Gal(E/F)) (u : B) (p : NormPatch σ u) (H : Subgroup G)
    (t : rationalTorus u) (g : G) (ht : twistedCentralizer σ n (patchLift v σ u p t)=H) :
    patchOrbit v σ u p H (t,(g:G⧸H))=twistedOrbitValue σ (patchLift v σ u p t) g := by
  apply (twistedOrbitValue_eq_iff σ _ _ _).mpr
  rw [ht,← QuotientGroup.eq]
  exact Quotient.out_eq' _

def retargetEquiv {X : Type*} [Group X] [TopologicalSpace X] {H H' : Subgroup B}
    (h : H=H') (e : X≃ₜ* H) : X≃ₜ* H' := h ▸ e

@[simp] theorem retargetEquiv_val {X : Type*} [Group X] [TopologicalSpace X] {H H' : Subgroup B}
    (h : H=H') (e : X≃ₜ* H) (x : X) : (retargetEquiv v h e x).val=(e x).val := by subst H'; rfl

/-- Transport the identity chart to every actual (regular norm, coset)
point of a chosen norm patch. -/
theorem patchOrbit_localChart (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤) (u : B)
    (hu : u.val.charpoly.Separable) (p : NormPatch σ u)
    (H K₀ : Subgroup G) [BorelSpace (G⧸H)] [SecondCountableTopology (G⧸H)]
    (hclosed : IsClosed (H:Set G)) (hKo : IsOpen (K₀:Set G)) (hKc : IsCompact (K₀:Set G))
    (hC : ∀ (t : rationalTorus u), t.val.val.charpoly.Separable → ∀ δ : G,
      cyclicNorm σ n δ=φ t.val → twistedCentralizer σ n δ=H)
    [MeasurableSpace (rationalTorus u)] [BorelSpace (rationalTorus u)] [SecondCountableTopology (rationalTorus u)]
    (eC : rationalTorus u≃ₜ* H) (heC : ∀ t, (eC t).val=φ t.val)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [SigmaFinite μ]
    (τ : Measure (rationalTorus u)) [τ.IsHaarMeasure] [τ.IsMulRightInvariant] [SigmaFinite τ]
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant] [SigmaFinite η] (hη : η=τ.map eC)
    (t : rationalTorus u) (ht : t∈p.dom) (hreg : t.val.val.charpoly.Separable) (q : G⧸H) :
    ∃ U : Set (rationalTorus u × (G⧸H)), IsOpen U ∧ (t,q)∈U ∧
      ∃ Y : Set G, IsOpen Y ∧
        ∃ c : U≃ₜ Y, (∀ x : U, (c x).val=patchOrbit v σ u p H x.val) ∧
          μ.restrict Y = ENNReal.ofReal (v.place.moduleCharacter (ordinaryWeylDiscriminant t.val)) •
            (((τ.prod (quotientMeasure H K₀ μ η)).restrict U).map (patchOrbit v σ u p H)) := by
  let : IsClosed (H : Set G) := hclosed
  let δ := p.lift ⟨t,ht⟩
  have hδ : cyclicNorm σ n δ=φ t.val := p.exactNorm ⟨t,ht⟩
  have hC₀ : twistedCentralizer σ n δ=H := hC t hreg δ hδ
  let g₀ := q.out
  let eT := retargetEquiv v (rationalTorus_eq_of_mem hu hreg t.prop) (torusAlgebraUnitsHomeomorph t.val)
  let θ := eT.trans eC
  have heT (a : (torusAlgebra t.val)ˣ) : (eT a).val=(torusAlgebraUnitsEquiv t.val a).val :=
    retargetEquiv_val v _ _ _
  have hθ (a : (torusAlgebra t.val)ˣ) : (θ a).val=φ (torusAlgebraUnitsEquiv t.val a).val := by
    change (eC (eT a)).val=_
    rw [heC,heT]
  let : MeasurableSpace (torusAlgebra t.val)ˣ := borel _
  let : BorelSpace (torusAlgebra t.val)ˣ := ⟨rfl⟩
  let : SecondCountableTopology (torusAlgebra t.val)ˣ := eT.toHomeomorph.secondCountableTopology
  let τA := τ.map eT.symm
  let : IsHaarMeasure τA := eT.symm.isHaarMeasure_map τ
  let : SigmaFinite τA := eT.symm.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have hηA : η=τA.map θ := by
    rw [hη,show τA=τ.map eT.symm from rfl,
      Measure.map_map (show Measurable (θ : (torusAlgebra t.val)ˣ→H) from θ.continuous.measurable)
        (show Measurable (eT.symm : rationalTorus u→(torusAlgebra t.val)ˣ) from eT.symm.continuous.measurable)]
    congr 1
    funext x
    exact (congrArg eC (eT.apply_symm_apply x)).symm
  obtain ⟨S,hS,hS1,hpow⟩ := p.localPower ⟨t,ht⟩
  let S' := S ∩ (fun a : rationalTorus u => (t*a^(orderOf σ)).val) ⁻¹' {b : B | b.val.charpoly.Separable}
  have hS' : IsOpen S' := hS.inter
    ((show IsOpen {x:B | x.val.charpoly.Separable} from isOpen_GL_regular).preimage
      (continuous_subtype_val.comp (continuous_const.mul (continuous_pow _))))
  have hS'1 : (1:rationalTorus u)∈S' := ⟨hS1,by simp [S',hreg]⟩
  let dT := eT.toHomeomorph.trans (Homeomorph.mulLeft t)
  let dQ := Homeomorph.smul (α:=G⧸H) g₀
  let d := dT.prodCongr dQ
  let b := (Homeomorph.mulLeft g₀).trans (Homeomorph.mulRight (δ*glCoefficients n σ g₀⁻¹))
  let L := b.symm ∘ patchOrbit v σ u p H ∘ d
  have hL (a : (torusAlgebra t.val)ˣ) (ha : a∈eT ⁻¹' S') (g : G) :
      L (a^(orderOf σ),(g:G⧸H)) =
        twistedOrbitValue σ (δ*φ (torusAlgebraUnitsEquiv t.val a).val) g*δ⁻¹ := by
    obtain ⟨ha',he⟩ := hpow (eT a) ha.1
    have hreg' : (t*(eT a)^(orderOf σ)).val.val.charpoly.Separable := ha.2
    have hNorm := p.exactNorm ⟨t*(eT a)^(orderOf σ),ha'⟩
    have hC' : twistedCentralizer σ n (patchLift v σ u p (t*(eT a)^(orderOf σ)))=H := by
      rw [patchLift,dite_eq_left ha']; exact hC _ hreg' _ hNorm
    apply b.injective
    change b (b.symm (patchOrbit v σ u p H (t*eT (a^orderOf σ), (g₀*g:G))))=_
    rw [b.apply_symm_apply,map_pow,patchOrbit_mk v σ u p H _ _ hC',
      patchLift,dite_eq_left ha',he,heT]
    change twistedOrbitValue σ (δ*φ (torusAlgebraUnitsEquiv t.val a).val) (g₀*g)=
      g₀*(twistedOrbitValue σ (δ*φ (torusAlgebraUnitsEquiv t.val a).val) g*δ⁻¹)*
        (δ*glCoefficients n σ g₀⁻¹)
    simp [twistedOrbitValue,_root_.mul_inv_rev,map_mul,mul_assoc]
  obtain ⟨U,hU,hU1,Y,hY,hY1,c,hc,hm⟩ :=
    exists_nativeLocalWeylChart v σ hσ δ t.val hreg hδ H K₀ hC₀.symm hclosed hKo hKc
      θ hθ μ τA η hηA (eT ⁻¹' S') (hS'.preimage eT.continuous) (by simpa using hS'1) L hL
  have hdT : τA.map dT=τ := by
    rw [show τA=τ.map eT.symm from rfl,Measure.map_map dT.continuous.measurable
      (show Measurable (eT.symm : rationalTorus u→(torusAlgebra t.val)ˣ) from eT.symm.continuous.measurable)]
    have he : (dT ∘ eT.symm)=(t * ·) := by funext x; exact congrArg (t * ·) (eT.apply_symm_apply x)
    rw [he,map_mul_left_eq_self τ t]
  have hdQ : (quotientMeasure H K₀ μ η).map dQ=quotientMeasure H K₀ μ η := by
    change (quotientMeasure H K₀ μ η).map (fun x => g₀ • x)=_
    simpa only [inv_inv] using quotientMeasure_rightTranslation μ η hclosed hKo hKc g₀⁻¹
  let : SFinite (quotientMeasure H K₀ μ η) := by unfold quotientMeasure; infer_instance
  have hd : (τA.prod (quotientMeasure H K₀ μ η)).map d=τ.prod (quotientMeasure H K₀ μ η) := by
    change (τA.prod _).map (Prod.map dT dQ)=_
    rw [← Measure.map_prod_map _ _ dT.continuous.measurable dQ.continuous.measurable,hdT,hdQ]
  have hb : μ.map b=μ := by
    change μ.map (Homeomorph.mulRight (δ*glCoefficients n σ g₀⁻¹) ∘ Homeomorph.mulLeft g₀)=μ
    rw [← Measure.map_map (Homeomorph.mulRight _).continuous.measurable (Homeomorph.mulLeft _).continuous.measurable]
    exact (congrArg (Measure.map (Homeomorph.mulRight _)) (map_mul_left_eq_self μ g₀)).trans (map_mul_right_eq_self μ _)
  obtain ⟨c',hc',hm'⟩ := transport_measureChart hU hY c L hc d b (patchOrbit v σ u p H)
    (fun x => (b.apply_symm_apply _).symm) _ _ μ _ hd hb hm
  refine ⟨d '' U,d.isOpenMap _ hU,⟨(1,inverseCoset H 1),hU1,?_⟩,
    b '' Y,b.isOpenMap _ hY,c',hc',hm'⟩
  change (t*eT 1,(g₀:G) • inverseCoset H 1)=(t,q)
  rw [map_one,mul_one]
  congr 1
  change (g₀ : G) • (QuotientGroup.mk ((1:G)⁻¹) : G⧸H)=q
  rw [inv_one]
  change (QuotientGroup.mk (g₀*1) : G⧸H)=q
  rw [mul_one]
  exact Quotient.out_eq' q

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
