/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.DiscriminantTopology
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.PatchOrbitChart
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.OrbitFiberTransfer
public import TruthMines.Core.MeasureTheory.NonarchimedeanHaar.CountableChartGlue
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

open Set Matrix NumberField MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open scoped Matrix.Norms.Operator ENNReal Classical Function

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

variable [MeasurableSpace (GeneralLinearGroup (Fin n) E)] [BorelSpace (GeneralLinearGroup (Fin n) E)]
  [SecondCountableTopology (GeneralLinearGroup (Fin n) E)]

/-- The ordinary Haar discriminant on a rational centralizer torus. -/
def weylWeight (u : B) (t : rationalTorus u) : ℝ≥0∞ :=
  ENNReal.ofReal (v.place.moduleCharacter (fixedTorusDiscriminant u t.val))

theorem weylWeight_eq (u : B) (hu : u.val.charpoly.Separable) (t : rationalTorus u)
    (ht : t.val.val.charpoly.Separable) :
    weylWeight v u t = ENNReal.ofReal (v.place.moduleCharacter (ordinaryWeylDiscriminant t.val)) := by
  rw [weylWeight,fixedTorusDiscriminant_eq hu ht t.prop]

theorem measurable_weylWeight (u : B) [MeasurableSpace (rationalTorus u)] [BorelSpace (rationalTorus u)] :
    Measurable (weylWeight v u) := by
  have h : Continuous (fun t : rationalTorus u => ‖fixedTorusDiscriminant u t.val‖ ^ v.place.deg) :=
    (((continuous_fixedTorusDiscriminant u).comp continuous_subtype_val).norm.pow _)
  change Measurable (fun t : rationalTorus u => ENNReal.ofReal (‖fixedTorusDiscriminant u t.val‖ ^ v.place.deg))
  exact h.measurable.ennreal_ofReal

set_option maxHeartbeats 1000000 in
/-- A Borel exact norm section for the actual norm points in one torus,
whose orbit pushforward has precisely the Weyl group multiplicity. -/
theorem classWeyl_measure (σ : Gal(E/F)) (hσ : Subgroup.zpowers σ=⊤) (u : B)
    (hu : u.val.charpoly.Separable) (K₀ : Subgroup G)
    [BorelSpace (G⧸((rationalTorus u).map φ))] [SecondCountableTopology (G⧸((rationalTorus u).map φ))]
    (hclosed : IsClosed (((rationalTorus u).map φ):Set G)) (hKo : IsOpen (K₀:Set G)) (hKc : IsCompact (K₀:Set G))
    (hC : ∀ (t : NormTorus σ u) (δ : G), cyclicNorm σ n δ=φ t.val.val →
      twistedCentralizer σ n δ=((rationalTorus u).map φ))
    [MeasurableSpace (rationalTorus u)] [BorelSpace (rationalTorus u)]
    [SecondCountableTopology (rationalTorus u)]
    (eC : rationalTorus u≃ₜ* ((rationalTorus u).map φ)) (heC : ∀ t, (eC t).val=φ t.val)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [SigmaFinite μ]
    (τ : Measure (rationalTorus u)) [τ.IsHaarMeasure] [τ.IsMulRightInvariant] [SigmaFinite τ]
    (η : Measure (((rationalTorus u).map φ))) [η.IsHaarMeasure] [η.IsMulRightInvariant] [SigmaFinite η] (hη : η=τ.map eC) :
    ∃ l : rationalTorus u→G, Measurable l ∧
      (∀ t∈torusNormSet σ u, cyclicNorm σ n (l t)=φ t.val) ∧
      ∃ f : rationalTorus u × (G⧸((rationalTorus u).map φ))→G, Measurable f ∧
        (∀ x, x.1∈torusNormSet σ u → f x=twistedOrbitValue σ (l x.1) x.2.out) ∧
        f '' (torusNormSet σ u ×ˢ univ)=range (normOrbitMap σ u) ∧
        IsOpen (range (normOrbitMap σ u)) ∧
        Measure.map f (Measure.restrict ((τ.prod (quotientMeasure ((rationalTorus u).map φ) K₀ μ η)).withDensity
          (weylWeight v u ∘ Prod.fst)) (torusNormSet σ u ×ˢ univ)) =
          (Nat.card (rationalWeylGroup u):ℝ≥0∞) • μ.restrict (range (normOrbitMap σ u)) := by
  let : IsClosed (((rationalTorus u).map φ):Set G) := hclosed
  let T := rationalTorus u
  let Q := G⧸((rationalTorus u).map φ)
  let Ω := torusNormSet σ u
  have hΩ : IsOpen Ω := isOpen_torusNormSet σ u hu
  let : SecondCountableTopology B := TruthMines.Core.NumberTheory.Automorphic.generalLinearGroup_secondCountable n
  obtain ⟨p,hp⟩ := exists_countable_normPatches σ u hu
  let A (i : ℕ) := Ω ∩ (p i).dom
  have hAo (i : ℕ) : IsOpen (A i) := hΩ.inter (p i).isOpen_dom
  have hA : ⋃ i,A i=Ω := by
    ext t
    constructor
    · intro h; obtain ⟨i,hi⟩ := mem_iUnion.mp h; exact hi.1
    · intro h; obtain ⟨i,hi⟩ := hp ⟨t,h⟩; exact mem_iUnion.mpr ⟨i,h,hi⟩
  let R := disjointed A
  have hR : ⋃ i,R i=Ω := by rw [show R=disjointed A from rfl,iUnion_disjointed,hA]
  have hRm (i : ℕ) : MeasurableSet (R i) := MeasurableSet.disjointed (fun i=>(hAo i).measurableSet) i
  have hRA (i : ℕ) : R i⊆A i := disjointed_le A i
  have hdis : Pairwise (Disjoint on R) := disjoint_disjointed A
  have hi (t : T) (ht : t∈Ω) : ∃ i,t∈R i := by rw [← hR] at ht; exact mem_iUnion.mp ht
  let l (t : T) := if ht : t∈Ω then patchLift v σ u (p (hi t ht).choose) t else 1
  have hlR (i : ℕ) (t : T) (ht : t∈R i) : l t=patchLift v σ u (p i) t := by
    have h : t∈Ω := (hRA i ht).1
    have he : (hi t h).choose=i := by
      by_contra hn
      exact (Set.disjoint_left.mp (hdis hn)) (hi t h).choose_spec ht
    simp only [l,dite_eq_left h,he]
  have hl (t : T) (ht : t∈Ω) : cyclicNorm σ n (l t)=φ t.val := by
    obtain ⟨i,hr⟩ := hi t ht
    rw [hlR i t hr,patchLift,dite_eq_left (hRA i hr).2]
    exact (p i).exactNorm ⟨t,(hRA i hr).2⟩
  have hlm : Measurable l := by
    let g (i : ℕ) := patchLift v σ u (p i)
    have hg (i : ℕ) : Measurable (g i) :=
      (p i).continuous_lift.measurable.dite measurable_const ((p i).isOpen_dom.measurableSet)
    have heq : Pairwise (fun i j => EqOn (g i) (g j) (R i∩R j)) := by
      intro i j hij t ht
      exact (hlR i t ht.1).symm.trans (hlR j t ht.2)
    obtain ⟨l',hl',hEq⟩ := exists_measurable_piecewise R hRm g hg heq
    have he : l=Ω.piecewise l' (fun _=>1) := by
      funext t
      by_cases ht : t∈Ω
      · obtain ⟨i,hr⟩ := hi t ht
        rw [piecewise_eq_of_mem _ _ _ ht,hlR i t hr]
        exact (hEq i hr).symm
      · simp [l,ht]
    rw [he]
    exact hl'.piecewise hΩ.measurableSet measurable_const
  let D : Set (T×Q) := Ω ×ˢ univ
  let f (x : T×Q) := if x.1∈Ω then twistedOrbitValue σ (l x.1) x.2.out else 1
  have hf (x : T×Q) (hx : x.1∈Ω) : f x=twistedOrbitValue σ (l x.1) x.2.out := ite_eq_left hx
  let g (i : ℕ) := patchOrbit v σ u (p i) (((rationalTorus u).map φ))
  let P (i : ℕ) : Set (T×Q) := A i ×ˢ univ
  let V (i : ℕ) : Set (T×Q) := R i ×ˢ univ
  have hV : ⋃ i,V i=D := by
    ext x; simp only [V,D,mem_iUnion,mem_prod,mem_univ,and_true]
    rw [← hR]; exact mem_iUnion.symm
  let m := τ.prod (quotientMeasure (((rationalTorus u).map φ)) K₀ μ η)
  let mw := m.withDensity (weylWeight v u ∘ Prod.fst)
  have hlocal (i : ℕ) (x : T×Q) (hx : x∈P i) : ∃ U : Set (T×Q), IsOpen U ∧ x∈U ∧
      InjOn (g i) U ∧ ContinuousOn (g i) U ∧
      ∀ S : Set (T×Q), MeasurableSet S → S⊆U →
        MeasurableSet (g i '' S) ∧ (mw.restrict S).map (g i)=μ.restrict (g i '' S) := by
    have ht : x.1∈Ω := hx.1.1
    have hreg : x.1.val.val.charpoly.Separable := ht.1
    obtain ⟨U,hU,hxU,Y,hY,c,hc,hm⟩ := patchOrbit_localChart v σ hσ u hu (p i) (((rationalTorus u).map φ)) K₀
      hclosed hKo hKc (fun a ha δ hδ=>hC ⟨a,ha,δ,hδ⟩ δ hδ) eC heC μ τ η hη
      x.1 hx.1.2 hreg x.2
    obtain ⟨W,hW,hxW,hconst⟩ := discriminantModule_local v u hu x.1 hreg
    let Z : Set (T×Q) := U∩((Ω∩W)×ˢ univ)
    have hsub : Z⊆U := inter_subset_left
    have hcont := continuousOn_of_chart c (g i) hc
    refine ⟨Z,hU.inter ((hΩ.inter hW).prod isOpen_univ),⟨hxU,⟨ht,hxW⟩,mem_univ _⟩,?_,hcont.mono hsub,?_⟩
    · intro a ha b hb he
      exact congrArg Subtype.val (c.injective (Subtype.ext ((hc ⟨a,hsub ha⟩).trans
        (he.trans (hc ⟨b,hsub hb⟩).symm))))
    · intro S hS hSZ
      let w := ENNReal.ofReal (v.place.moduleCharacter (ordinaryWeylDiscriminant x.1.val))
      have hweight (y : T×Q) (hy : y∈S) : weylWeight v u y.1=w := by
        have h' := (hSZ hy).2.1
        rw [weylWeight_eq v u hu y.1 h'.1.1,hconst y.1 h'.2 h'.1.1]
      have hae : (weylWeight v u ∘ Prod.fst) =ᵐ[m.restrict S] (fun _=>w) :=
        (ae_restrict_mem hS).mono hweight
      have hmW : mw.restrict S = w • m.restrict S := by
        rw [show mw=m.withDensity (weylWeight v u ∘ Prod.fst) from rfl,restrict_withDensity hS,
          withDensity_congr_ae hae,withDensity_const]
      obtain ⟨hM,hmap⟩ := restrict_measureChart hU hY c (g i) hc m μ w hm S hS (hSZ.trans hsub)
      exact ⟨hM,by rw [hmW,Measure.map_smul _ ((hcont.mono (hSZ.trans hsub)).aemeasurable hS),← hmap]⟩
  obtain ⟨himage,hfiber⟩ := orbitFibersOfExactSection σ u l hl hC f hf
  let : Finite (rationalWeylGroup u) := finite_rationalWeylGroup u hu
  let : Fintype (rationalWeylGroup u) := Fintype.ofFinite _
  have hN (y : G) (hy : y∈f '' D) :
      Nonempty ({x : T×Q // x∈D ∧ f x=y} ≃ Fin (Nat.card (rationalWeylGroup u))) := by
    obtain ⟨e⟩ := hfiber y
    rw [show f '' D=f '' (torusNormSet σ u×ˢ(univ:Set Q)) from rfl,himage] at hy
    obtain ⟨x,hx⟩ := hy
    subst y
    rw [Nat.card_eq_fintype_card]
    exact ⟨e.trans ((normOrbitFiberEquiv σ u hu
      (fun t=>hC ((normTorusEquiv σ u).symm t) _ (normLift_spec t)) x).trans (Fintype.equivFin _))⟩
  obtain ⟨hfm,hm⟩ := finiteSheet_of_localCharts mw μ D P V f g 1
    (fun i=>Set.prod_mono (hRA i) Subset.rfl) (fun i=>(hRm i).prod MeasurableSet.univ) hV
    (fun i x hx=>by rw [hf x (hRA i hx.1).1,hlR i x.1 hx.1]; rfl)
    (fun x hx=>ite_eq_right (fun h=>hx ⟨h,mem_univ _⟩)) hlocal _ hN
  rw [show f '' D=f '' (torusNormSet σ u×ˢ(univ:Set Q)) from rfl,himage] at hm
  have hpatchRange (i : ℕ) (x : T×Q) (hx : x∈P i) : g i x∈range (normOrbitMap σ u) := by
    let l' (a : T) := if a∈(p i).dom then patchLift v σ u (p i) a else l a
    have hl' (a : T) (ha : a∈Ω) : cyclicNorm σ n (l' a)=φ a.val := by
      by_cases h : a∈(p i).dom
      · simp only [l',ite_eq_left h,patchLift,dite_eq_left h]
        exact (p i).exactNorm ⟨a,h⟩
      · simpa only [l',ite_eq_right h] using hl a ha
    let f' (z : T×Q) := twistedOrbitValue σ (l' z.1) z.2.out
    obtain ⟨he,_⟩ := orbitFibersOfExactSection σ u l' hl' hC f' (fun _ _=>rfl)
    rw [← he]
    refine ⟨x,⟨hx.1.1,mem_univ _⟩,?_⟩
    simp only [f',l',ite_eq_left hx.1.2,g,patchOrbit]
  have hOpen : IsOpen (range (normOrbitMap σ u)) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨x,hx,hxy⟩ : y∈f '' D := himage.symm ▸ hy
    obtain ⟨i,hr⟩ := hi x.1 hx.1
    have hp' : x∈P i := ⟨hRA i hr,mem_univ _⟩
    have hfg : f x=g i x := by rw [hf x hx.1,hlR i x.1 hr]; rfl
    obtain ⟨U,hU,hxU,Y,hY,c,hc,hm⟩ := patchOrbit_localChart v σ hσ u hu (p i) ((rationalTorus u).map φ) K₀
      hclosed hKo hKc (fun a ha δ hδ=>hC ⟨a,ha,δ,hδ⟩ δ hδ) eC heC μ τ η hη
      x.1 hp'.1.2 hx.1.1 x.2
    let S : Set U := Subtype.val ⁻¹' P i
    let Y' : Set G := Subtype.val '' (c '' S)
    have hS : IsOpen S := ((hAo i).prod isOpen_univ).preimage continuous_subtype_val
    have hY' : IsOpen Y' := hY.isOpenMap_subtype_val _ (c.isOpenMap _ hS)
    refine Filter.mem_of_superset (hY'.mem_nhds ?_) ?_
    · exact ⟨c ⟨x,hxU⟩,⟨⟨x,hxU⟩,hp',rfl⟩,
        (hc ⟨x,hxU⟩).trans (hfg.symm.trans hxy)⟩
    · rintro z ⟨q,⟨a,ha,rfl⟩,rfl⟩
      rw [hc a]
      exact hpatchRange i a.val ha
  exact ⟨l,hlm,hl,f,hfm,hf,himage,hOpen,hm⟩

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
