/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnitOrbital
public import TruthMines.Core.MeasureTheory.WeilTransport
public import TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.SemisimpleOrbital
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.CompletionEllipticNorm

/-!
Kottwitz (1986), base change for unit elements, and Arthur--Clozel I
section 4: matching of the unit Hecke test for an unramified cyclic
extension of actual local completions, on regular semisimple norms.

Arbitrary regular semisimple norm representatives, compatible centralizer Haar, and the nonnorm vanishing clause are treated together.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal
open Matrix NumberField Set Function MulAction Topology MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedLattice TruthMines.Core.NumberTheory.Automorphic.IntegralLattice TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence TruthMines.Core.MeasureTheory.Weil TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
variable {k : Type*} [Field k] {n : ℕ}

theorem conj_coeffEval (g : GeneralLinearGroup (Fin n) k) (M : Matrix (Fin n) (Fin n) k)
    (c : Fin n → k) :
    g.val * coeffEval n M c * g.inv = coeffEval n (g.val*M*g.inv) c := by
  let e := MulSemiringAction.toAlgEquiv (G:=ConjAct (Matrix (Fin n) (Fin n) k)ˣ)
    k (Matrix (Fin n) (Fin n) k) (ConjAct.toConjAct g)
  change e (coeffEval n M c) = coeffEval n (e M) c
  simp only [coeffEval,_root_.map_sum,map_smul,map_pow]

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
variable (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
local notation "D" => MulAction.stabilizer Gal(L/K) (Place.fin w)
local notation "F" => v.place.Completion
local notation "E" => w.place.Completion
local notation "R" => integers F
local notation "W" => integers E
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "H" => integralSubgroup n (ValuationSubring.toSubring (integers E))
local notation "H₀" => integralSubgroup n (ValuationSubring.toSubring (integers F))
local notation "φ" => GeneralLinearGroup.map (Place.map (algebraMap K L) hw)

/-- Integral-conjugate existence, with no restriction on the initially
chosen rational representative, supplies the actual polynomial norm root. -/
theorem exists_polynomialRoot_of_integral_conj (he : w.relE (algebraMap K L) = 1)
    (s : D) (hs : Subgroup.zpowers s=⊤) (u : B)
    (hu : ∃ a : B, a⁻¹*u*a∈H₀) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let σ := Place.stabilizerEquiv hw s
    ∃ δ : G, cyclicNorm σ n δ=φ u ∧
      (∃ c : Fin n → W, δ.val = coeffEval n (φ u).val (fun i => (c i:E))) ∧
      (∃ c : Fin n → W, δ.inv = coeffEval n (φ u).val (fun i => (c i:E))) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  obtain ⟨a,ha⟩ := hu
  let u₀ := a⁻¹*u*a
  let g := φ a
  obtain ⟨δ₀,hN₀,⟨c,hc⟩,⟨b,hb⟩⟩ := exists_integralPolynomialNormRoot hw he s hs u₀ ha
  have hN₀' : cyclicNorm σ n δ₀ = φ u₀ := hN₀
  let δ := g*δ₀*g⁻¹
  have hφ (a : B) : glCoefficients n σ (φ a)=φ a := baseGLAction_fixed hw s a
  have hU : g*(φ u₀)*g⁻¹ = φ u := by
    dsimp only [g,u₀]
    rw [map_mul,map_mul,map_inv]
    group
  have hUv : g.val * (φ u₀).val * g.inv = (φ u).val := congrArg Units.val hU
  refine ⟨δ,?_,⟨c,?_⟩,⟨b,?_⟩⟩
  · have heq : δ=g⁻¹⁻¹*δ₀*glCoefficients n σ g⁻¹ := by
      dsimp only [δ,g]
      rw [←map_inv φ,hφ, map_inv,inv_inv]
    change cyclicNorm σ n δ = _
    rw [heq,cyclicNorm,orderedNorm_twisted_conjugate,←map_pow,pow_orderOf_eq_one,map_one,
      MulAut.one_apply,inv_inv]
    change g * cyclicNorm σ n δ₀ * g⁻¹ = _
    rw [hN₀',hU]
  · change g.val*δ₀.val*g.inv = _
    rw [hc,conj_coeffEval]
    exact congrArg (fun M => coeffEval n M (fun i => (c i:E))) hUv
  · have heq : δ⁻¹=g*δ₀⁻¹*g⁻¹ := by dsimp only [δ]; group
    change (δ⁻¹).val = _
    rw [heq]
    change g.val*δ₀.inv*g.inv = _
    rw [hb,conj_coeffEval]
    exact congrArg (fun M => coeffEval n M (fun i => (b i:E))) hUv

/-- A rational class with no integral conjugate has zero spherical unit
orbital integral for any centralizer measure. -/
theorem ordinaryUnitOrbital_zero (u : B) (η : Measure (Subgroup.centralizer ({u}:Set B)))
    (h : ¬∃ a : B, a⁻¹*u*a∈H₀) : ordinaryUnitOrbital u η=0 := by
  unfold ordinaryUnitOrbital
  have hz (a : B) : a⁻¹*u*a∉H₀ := fun ha => h ⟨a,ha⟩
  simp only [hz,ite_false,lintegral_zero]

/-- Empty norm-side unit support implies empty actual twisted unit support.
The base lattice descent supplies the inverse implication without a
rational-canonical-form case split. -/
theorem twistedUnitOrbital_zero_of_no_integral_conj
    (he : w.relE (algebraMap K L) = 1) (s : D) (u : B) (δ : G)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
       IsConj (cyclicNorm (Place.stabilizerEquiv hw s) n δ) (φ u))
    (η : letI := Place.mapAlgebra (algebraMap K L) hw
         Measure (twistedCentralizer (Place.stabilizerEquiv hw s) n δ))
    (h : ¬∃ a : B, a⁻¹*u*a∈H₀) : twistedUnitOrbital hw s δ η=0 := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  obtain ⟨t,ht⟩ := isConj_iff.mp hN
  change t*cyclicNorm σ n δ*t⁻¹ = φ u at ht
  have hz (g : G) : g⁻¹*δ*localGLAction hw s g∉H := by
    intro hg
    have hn := norm_support_integral hw s δ g hg
    change g⁻¹*cyclicNorm σ n δ*g∈H at hn
    have ht' : (t*g)⁻¹*(φ u)*(t*g)=g⁻¹*cyclicNorm σ n δ*g := by rw [←ht]; group
    exact h (exists_integral_conjugate_of_extension hw he u (t*g) (ht'.symm ▸ hn))
  unfold twistedUnitOrbital
  simp only [hz,ite_false,lintegral_zero]

/-- The nonnorm case of the unramified unit transfer: any class with
nonempty unit support would have the actual polynomial norm lift. -/
theorem ordinaryUnitOrbital_zero_of_not_norm (he : w.relE (algebraMap K L) = 1)
    (s : D) (hs : Subgroup.zpowers s=⊤) (u : B)
    (η : Measure (Subgroup.centralizer ({u}:Set B)))
    (h : letI := Place.mapAlgebra (algebraMap K L) hw
         ¬∃ δ : G, IsConj (cyclicNorm (Place.stabilizerEquiv hw s) n δ) (φ u)) :
    ordinaryUnitOrbital u η=0 := by
  let := Place.mapAlgebra (algebraMap K L) hw
  apply ordinaryUnitOrbital_zero
  intro hu
  obtain ⟨δ,hδ,_,_⟩ := exists_polynomialRoot_of_integral_conj hw he s hs u hu
  exact h ⟨δ,hδ ▸ IsConj.refl _⟩

theorem twistedCentralizer_isClosed (s : D) (δ : G) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    IsClosed (twistedCentralizer (Place.stabilizerEquiv hw s) n δ : Set G) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  exact SemisimpleOrbital.isClosed_matrix_twistedCentralizer _ _
    (Place.map_isometry s.val.toRingHom (Place.stabilizer_comap s)).continuous δ

theorem twistedCentralizer_conj_mem (s : D) (δ δ₀ t : G)
    (ht : t⁻¹*δ*localGLAction hw s t=δ₀) (g : G) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    g ∈ twistedCentralizer (Place.stabilizerEquiv hw s) n δ₀ ↔
      t*g*t⁻¹ ∈ twistedCentralizer (Place.stabilizerEquiv hw s) n δ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let α := glCoefficients n (Place.stabilizerEquiv hw s)
  have ht' : t⁻¹*δ*α t=δ₀ := ht
  rw [mem_twistedCentralizer_iff,mem_twistedCentralizer_iff]
  change (δ₀*α g=g*δ₀) ↔ δ*α (t*g*t⁻¹)=(t*g*t⁻¹)*δ
  have h₁ : δ*α (t*g*t⁻¹)=t*(δ₀*α g)*(α t)⁻¹ := by
    rw [←ht',map_mul,map_mul,map_inv]
    group
  have h₂ : (t*g*t⁻¹)*δ=t*(g*δ₀)*(α t)⁻¹ := by rw [←ht']; group
  rw [h₁,h₂]
  exact ⟨fun h => by rw [h],fun h => mul_left_cancel (mul_right_cancel h)⟩

/-- Conjugate twisted centralizers are related by their actual continuous
conjugation, supplying the compatible Haar transport. -/
def twistedConjugateTransport (s : D) (δ δ₀ t : G)
    (ht : t⁻¹*δ*localGLAction hw s t=δ₀) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    twistedCentralizer (Place.stabilizerEquiv hw s) n δ₀ ≃ₜ*
      twistedCentralizer (Place.stabilizerEquiv hw s) n δ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let e : G ≃ₜ* G := {
    toMulEquiv := MulAut.conj t
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  exact restrictedTransport e (twistedCentralizer_conj_mem hw s δ δ₀ t ht)


private theorem norm_eq_conj_of_twisted (s : D) (δ δ₀ t : G)
    (ht : t⁻¹*δ*localGLAction hw s t=δ₀) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    cyclicNorm (Place.stabilizerEquiv hw s) n δ =
      t * cyclicNorm (Place.stabilizerEquiv hw s) n δ₀ * t⁻¹ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  have h := orderedNorm_twisted_conjugate (glCoefficients n σ) t δ (orderOf σ)
  rw [show t⁻¹*δ*glCoefficients n σ t=δ₀ from ht,
    ←map_pow,pow_orderOf_eq_one,map_one,MulAut.one_apply] at h
  change cyclicNorm σ n δ₀ = t⁻¹ * cyclicNorm σ n δ * t at h
  change cyclicNorm σ n δ = t * cyclicNorm σ n δ₀ * t⁻¹
  rw [h]
  group

private theorem twistedUnitTest_leftInvariant (s : D) (δ : G) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ∀ (c : twistedCentralizer (Place.stabilizerEquiv hw s) n δ) (g : G),
      (if ((c:G)*g)⁻¹*δ*localGLAction hw s ((c:G)*g)∈H then 1 else 0 : ℝ≥0∞) =
      (if g⁻¹*δ*localGLAction hw s g∈H then 1 else 0) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  intro c g
  have hc : δ*localGLAction hw s c.val=c.val*δ :=
    mem_twistedCentralizer_iff.mp c.prop
  have heq : ((c:G)*g)⁻¹*δ*localGLAction hw s ((c:G)*g) =
      g⁻¹*δ*localGLAction hw s g := by
    rw [_root_.mul_inv_rev,localGLAction_mul]
    calc
      _ = g⁻¹*c.val⁻¹*(δ*localGLAction hw s c.val)*localGLAction hw s g := by group
      _ = _ := by rw [hc]; group
  rw [heq]

/-- The centralizer-compatible orbital integral is invariant under
actual twisted conjugation, with no assumption on its value or support. -/
theorem twistedUnitOrbital_conj (s : D) (δ δ₀ t : G)
    (ht : t⁻¹*δ*localGLAction hw s t=δ₀)
    (η₀ : letI := Place.mapAlgebra (algebraMap K L) hw
      Measure (twistedCentralizer (Place.stabilizerEquiv hw s) n δ₀)) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ∀ [IsHaarMeasure η₀] [IsMulRightInvariant η₀],
    twistedUnitOrbital hw s δ₀ η₀ =
      twistedUnitOrbital hw s δ (η₀.map (twistedConjugateTransport hw s δ δ₀ t ht)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  intro _ _
  let C₀ := twistedCentralizer (Place.stabilizerEquiv hw s) n δ₀
  let C := twistedCentralizer (Place.stabilizerEquiv hw s) n δ
  let e := twistedConjugateTransport hw s δ δ₀ t ht
  have he (c : C₀) : (e c : G)=t*c.val*t⁻¹ := by
    exact restrictedTransport_apply _ (twistedCentralizer_conj_mem hw s δ δ₀ t ht) c
  let η := η₀.map e
  let μ := finitePlaceSphericalHaar n w
  have hC₀ : IsClosed (C₀ : Set G) := twistedCentralizer_isClosed hw s δ₀
  have hC : IsClosed (C : Set G) := twistedCentralizer_isClosed hw s δ
  have ho : IsOpen (H : Set G) := finitePlaceIntegralSubgroup_isOpen n w
  have hc : IsCompact (H : Set G) := finitePlaceIntegralSubgroup_isCompact n w
  let : LocallyCompactSpace G := (finitePlaceIntegralPositiveCompact n w).locallyCompactSpace_of_group
  let : SecondCountableTopology G := generalLinearGroup_secondCountable n
  let : LocallyCompactSpace C₀ := hC₀.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace C := hC.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology C₀ :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : C₀ → G)).secondCountableTopology
  let : SecondCountableTopology C :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : C → G)).secondCountableTopology
  let : IsHaarMeasure η := e.isHaarMeasure_map η₀
  let : IsMulRightInvariant η := map_isMulRightInvariant e η₀
  have hη : MeasurePreserving e η₀ η := ⟨e.continuous.measurable,rfl⟩
  have hν := map_quotientMeasure_leftTranslate t e he μ η₀ η hη hC₀ hC ho hc
  let f₀ (g : G) : ℝ≥0∞ := if g⁻¹*δ₀*localGLAction hw s g∈H then 1 else 0
  let f (g : G) : ℝ≥0∞ := if g⁻¹*δ*localGLAction hw s g∈H then 1 else 0
  have hf : Measurable f := measurable_const.indicator
    (ho.preimage ((continuous_inv.mul continuous_const).mul (localGLAction_continuous hw s))).measurableSet
  have hl := twistedUnitTest_leftInvariant hw s δ
  have hl₀ := twistedUnitTest_leftInvariant hw s δ₀
  let ff := descend C f hl
  let ff₀ := descend C₀ f₀ hl₀
  have hF : Measurable ff := measurable_descend C hf hl
  have hFf : ff = fun q : G ⧸ C => f q.out⁻¹ := by
    funext q
    have h := descend_inverseCoset C f hl q.out⁻¹
    rw [inverseCoset_out_inv C q] at h
    exact h
  have hF₀f : ff₀ = fun q : G ⧸ C₀ => f₀ q.out⁻¹ := by
    funext q
    have h := descend_inverseCoset C₀ f₀ hl₀ q.out⁻¹
    rw [inverseCoset_out_inv C₀ q] at h
    exact h
  have hcomp : ff ∘ translateQuotient t e he = ff₀ := by
    funext q
    obtain ⟨g,rfl⟩ := inverseCoset_surj C₀ q
    change descend C f hl (translateQuotient t e he (inverseCoset C₀ g)) =
        descend C₀ f₀ hl₀ (inverseCoset C₀ g)
    rw [translateQuotient_inverseCoset,descend_inverseCoset,descend_inverseCoset]
    dsimp only [f,f₀]
    have heq : (t*g)⁻¹*δ*localGLAction hw s (t*g) = g⁻¹*δ₀*localGLAction hw s g := by
      rw [←ht,_root_.mul_inv_rev,localGLAction_mul]
      group
    rw [heq]
  change (∫⁻ q, f₀ q.out⁻¹ ∂quotientMeasure C₀ H μ η₀) =
      ∫⁻ q, f q.out⁻¹ ∂quotientMeasure C H μ η
  rw [←hFf,←hF₀f,←hν,lintegral_map hF (measurable_translateQuotient t e he)]
  change _ = ∫⁻ q, (ff ∘ translateQuotient t e he) q ∂quotientMeasure C₀ H μ η₀
  rw [hcomp]

/-- For a regular semisimple exact norm, the genuine twisted
centralizer is the scalar-extended base centralizer, even if no
integral conjugate exists. -/
theorem regularCentralizer_eq_baseMap (s : D) (hs : Subgroup.zpowers s=⊤)
    (u : B) (δ : G) (hreg : u.val.charpoly.Separable)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
      cyclicNorm (Place.stabilizerEquiv hw s) n δ=φ u) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    twistedCentralizer (Place.stabilizerEquiv hw s) n δ =
      (Subgroup.centralizer ({u}:Set B)).map φ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  let U := φ u
  have hN' : cyclicNorm σ n δ=U := hN
  have hReg : U.val.charpoly.Separable := by
    change (u.val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hreg.map
  have hδ : Commute δ U := Subgroup.mem_centralizer_singleton_iff.mp (mem_rationalNorm_centralizer hN')
  have hcom (g : G) (hg : Commute g U) : Commute g δ := by
    apply Units.ext
    exact (commute_matrix_of_charpoly_separable U.val g.val δ.val hReg
      (congrArg Units.val hg.eq) (congrArg Units.val hδ.eq)).eq
  exact twistedCentralizer_eq_baseMap_of_commutes hw s hs u δ hN hcom

/-- Haar of a regular centralizer is bi-invariant, because the actual
matrix centralizer is a commutative group. -/
theorem regularCentralizer_haar_rightInvariant (u : B) (hreg : u.val.charpoly.Separable)
    (η : Measure (Subgroup.centralizer ({u}:Set B))) [IsHaarMeasure η] :
    IsMulRightInvariant η := by
  let C := Subgroup.centralizer ({u}:Set B)
  have hc (a b : C) : a*b=b*a := by
    apply Subtype.ext
    apply Units.ext
    exact (commute_matrix_of_charpoly_separable u.val a.val.val b.val.val hreg
      (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp a.prop))
      (congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp b.prop))).eq
  constructor
  intro g
  rw [show (fun c : C => c*g) = (fun c : C => g*c) from funext fun c => hc c g,
    map_mul_left_eq_self]

/-- The regular norm centralizer map is independent of the norm conjugator.
Thus compatibility of centralizer Haar does not depend on a choice of
norm representative in its ordinary conjugacy class. -/
theorem normConjugators_on_centralizer_eq (s : D) (u : B) (δ t t' : G)
    (hreg : u.val.charpoly.Separable)
    (ht : letI := Place.mapAlgebra (algebraMap K L) hw
      cyclicNorm (Place.stabilizerEquiv hw s) n δ = t * φ u * t⁻¹)
    (ht' : letI := Place.mapAlgebra (algebraMap K L) hw
      cyclicNorm (Place.stabilizerEquiv hw s) n δ = t' * φ u * t'⁻¹)
    (c : Subgroup.centralizer ({u}:Set B)) :
    t * φ c.val * t⁻¹ = t' * φ c.val * t'⁻¹ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let U := φ u
  have hReg : U.val.charpoly.Separable := by
    change (u.val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hreg.map
  have ha : Commute (t⁻¹*t') U := by
    change (t⁻¹*t')*U=U*(t⁻¹*t')
    calc
      _ = t⁻¹*(t'*U*t'⁻¹)*t' := by group
      _ = t⁻¹*(t*U*t⁻¹)*t' := by
        have h : t'*U*t'⁻¹ = t*U*t⁻¹ := ht'.symm.trans ht
        rw [h]
      _ = _ := by group
  have hb : Commute (φ c.val) U :=
    (show Commute c.val u from Subgroup.mem_centralizer_singleton_iff.mp c.prop).map φ
  have hab : Commute (t⁻¹*t') (φ c.val) := by
    apply Units.ext
    exact (commute_matrix_of_charpoly_separable U.val _ _ hReg
      (congrArg Units.val ha.eq) (congrArg Units.val hb.eq)).eq
  calc
    _ = t * (φ c.val * (t⁻¹*t')) * (t⁻¹*t')⁻¹ * t⁻¹ := by group
    _ = _ := by rw [←hab.eq]; group

/-- Full regular unramified unit fundamental lemma, including arbitrary
norm representatives. The compatible Haar is the actual scalar-extension
centralizer map followed by the actual twisted-conjugation transport.

Together with ordinaryUnitOrbital_zero_of_not_norm this gives both
clauses of the unit Hecke test's matching relation. -/
theorem unit_fundamental_lemma_of_norm (he : w.relE (algebraMap K L) = 1)
    (s : D) (hs : Subgroup.zpowers s=⊤)
    (u : B) (δ : G) (hreg : u.val.charpoly.Separable)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
      IsConj (cyclicNorm (Place.stabilizerEquiv hw s) n δ) (φ u))
    (η₀ : Measure (Subgroup.centralizer ({u}:Set B))) [IsHaarMeasure η₀] :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ∃ (t : G) (e : (Subgroup.centralizer ({u}:Set B)) ≃ₜ* twistedCentralizer (Place.stabilizerEquiv hw s) n δ),
      cyclicNorm (Place.stabilizerEquiv hw s) n δ = t * φ u * t⁻¹ ∧
      (∀ c, (e c : G) = t * φ c.val * t⁻¹) ∧
      ordinaryUnitOrbital u η₀ = twistedUnitOrbital hw s δ (η₀.map e) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : FiniteDimensional F E := Place.mapAlgebra_finite _ hw
  let σ := Place.stabilizerEquiv hw s
  let C₀ := Subgroup.centralizer ({u}:Set B)
  let : IsMulRightInvariant η₀ := regularCentralizer_haar_rightInvariant u hreg η₀
  by_cases hu : ∃ a : B, a⁻¹*u*a∈H₀
  · obtain ⟨δ₀,hN₀,hpol,hpolInv⟩ := exists_polynomialRoot_of_integral_conj hw he s hs u hu
    have hN₀' : cyclicNorm σ n δ₀ = φ u := hN₀
    have hmatch : IsConj (cyclicNorm σ n δ) (cyclicNorm σ n δ₀) := by rw [hN₀']; exact hN
    obtain ⟨t,ht⟩ := (cyclicNorm_isConj_iff_twistedConj σ n δ δ₀).mp hmatch
    let e₀ := polynomialCentralizerTransport hw s hs u δ₀ hN₀ hpol
    let e₁ := twistedConjugateTransport hw s δ δ₀ t ht
    let η₁ := η₀.map e₀
    let : IsHaarMeasure η₁ := e₀.isHaarMeasure_map η₀
    let : IsMulRightInvariant η₁ := map_isMulRightInvariant e₀ η₀
    refine ⟨t,e₀.trans e₁,?_,?_,?_⟩
    · exact (norm_eq_conj_of_twisted hw s δ δ₀ t ht).trans (by rw [hN₀'])
    · intro c
      change t * (e₀ c : G) * t⁻¹ = _
      rw [polynomialCentralizerTransport_apply hw s hs u δ₀ hN₀ hpol c]
    calc
      _ = twistedUnitOrbital hw s δ₀ η₁ :=
        unitOrbital_eq_for_polynomialRoot hw he s hs u δ₀ hN₀ hpol hpolInv η₀
      _ = twistedUnitOrbital hw s δ (η₁.map e₁) := twistedUnitOrbital_conj hw s δ δ₀ t ht η₁
      _ = _ := by
        congr 1
        have hm₀ : Measurable e₀ := e₀.continuous.measurable
        have hm₁ : Measurable e₁ := e₁.continuous.measurable
        exact Measure.map_map hm₁ hm₀
  · obtain ⟨t,ht⟩ := isConj_iff.mp hN
    let z := t⁻¹
    let δ₀ := z⁻¹*δ*localGLAction hw s z
    have ht₀ : z⁻¹*δ*localGLAction hw s z=δ₀ := rfl
    have hN₀ : cyclicNorm σ n δ₀=φ u := by
      change cyclicNorm σ n (z⁻¹*δ*glCoefficients n σ z)=_
      rw [cyclicNorm,orderedNorm_twisted_conjugate,←map_pow,pow_orderOf_eq_one,map_one,MulAut.one_apply]
      change t⁻¹⁻¹ * cyclicNorm σ n δ * t⁻¹ = _
      simpa only [inv_inv] using ht
    have heq := regularCentralizer_eq_baseMap hw s hs u δ₀ hreg hN₀
    let e₀ : C₀ ≃ₜ* twistedCentralizer σ n δ₀ :=
      heq.symm ▸ subgroupImageContinuousMulEquiv φ (baseGLMap_isEmbedding hw) C₀
    let e₁ := twistedConjugateTransport hw s δ δ₀ z ht₀
    refine ⟨z,e₀.trans e₁,?_,?_,?_⟩
    · exact (norm_eq_conj_of_twisted hw s δ δ₀ z ht₀).trans (by rw [hN₀])
    · intro c
      change z * (e₀ c : G) * z⁻¹ = _
      exact congrArg (fun g => z*g*z⁻¹) (subgroupImageContinuousMulEquiv_cast_apply φ
        (baseGLMap_isEmbedding hw) _ C₀ heq.symm c)
    rw [ordinaryUnitOrbital_zero u η₀ hu,twistedUnitOrbital_zero_of_no_integral_conj hw he s u δ hN _ hu]


section Convergence

open SemisimpleOrbital

/-- Compact-open unit tests have absolutely convergent orbital integrals
on the genuine twisted centralizer quotient, by closedness of the
semisimple orbit and the exact compact-open/general Weil comparison. -/
private theorem integrable_compactOpenTwistedUnit {F₁ E₁ : Type*} [Field F₁]
    [NormedField E₁] [Algebra F₁ E₁] [FiniteDimensional F₁ E₁] [Infinite F₁]
    {n : ℕ} (σ : Gal(E₁/F₁)) (hσ : Continuous σ)
    [LocallyCompactSpace (GeneralLinearGroup (Fin n) E₁)]
    [SecondCountableTopology (GeneralLinearGroup (Fin n) E₁)]
    [MeasurableSpace (GeneralLinearGroup (Fin n) E₁)]
    [BorelSpace (GeneralLinearGroup (Fin n) E₁)]
    (δ : GeneralLinearGroup (Fin n) E₁) (hreg : (cyclicNorm σ n δ).val.charpoly.Separable)
    (H₁ C : Subgroup (GeneralLinearGroup (Fin n) E₁))
    (hH : IsOpen (H₁ : Set (GeneralLinearGroup (Fin n) E₁)))
    (hHc : IsCompact (H₁ : Set (GeneralLinearGroup (Fin n) E₁)))
    (hC : twistedCentralizer σ n δ = C)
    (μ : Measure (GeneralLinearGroup (Fin n) E₁)) [IsHaarMeasure μ]
    (η : Measure C) [IsHaarMeasure η] [IsMulRightInvariant η] :
    Integrable (fun q : GeneralLinearGroup (Fin n) E₁ ⧸ C =>
      if q.out⁻¹⁻¹ * δ * glCoefficients n σ q.out⁻¹ ∈ H₁ then (1 : ℂ) else 0)
      (quotientMeasure C H₁ μ η) := by
  subst C
  let C := twistedCentralizer σ n δ
  have hC : IsClosed (C : Set (GeneralLinearGroup (Fin n) E₁)) :=
    isClosed_matrix_twistedCentralizer σ n hσ δ
  let : LocallyCompactSpace C := hC.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology C :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing
      (Subtype.val : C → GeneralLinearGroup (Fin n) E₁)).secondCountableTopology
  let f : GeneralLinearGroup (Fin n) E₁ → ℂ := (H₁ : Set _).indicator (fun _ => 1)
  have hc : IsClopen (H₁ : Set (GeneralLinearGroup (Fin n) E₁)) := ⟨hHc.isClosed,hH⟩
  have hf : Continuous f := by
    dsimp only [f]
    exact hc.continuous_indicator (continuous_const : Continuous
      (fun _ : GeneralLinearGroup (Fin n) E₁ => (1 : ℂ)))
  have hfs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hHc (by
    intro g hg
    by_contra h
    exact hg (Set.indicator_of_notMem h _))
  have hi := integrable_semisimple_matrixTwistedOrbital σ n hσ δ _ hreg
    (Matrix.aeval_self_charpoly _) μ η hf hfs
  rw [quotientMeasureLCSC_eq_compactOpen C H₁ μ η hC hH hHc] at hi
  convert hi using 1
  funext q
  have he := matrixTwistedOrbitMap_inverseCoset σ n δ q.out⁻¹
  rw [inverseCoset_out_inv C q] at he
  simp only [Function.comp_apply,he,f,Set.indicator_apply]
  rfl

/-- The ordinary normalized hyperspecial orbital integral is absolutely
convergent at each regular semisimple matrix. -/
theorem ordinaryUnitOrbital_integrable (u : B) (hreg : u.val.charpoly.Separable)
    (η : Measure (Subgroup.centralizer ({u} : Set B))) [IsHaarMeasure η] :
    Integrable (fun q : B ⧸ Subgroup.centralizer ({u} : Set B) =>
      if q.out⁻¹⁻¹*u*q.out⁻¹∈H₀ then (1:ℂ) else 0)
      (quotientMeasure _ H₀ (finitePlaceSphericalHaar n v) η) := by
  let : LocallyCompactSpace B := (finitePlaceIntegralPositiveCompact n v).locallyCompactSpace_of_group
  let : SecondCountableTopology B := generalLinearGroup_secondCountable n
  let : IsMulRightInvariant η := regularCentralizer_haar_rightInvariant u hreg η
  let σ : Gal(F/F) := 1
  have hσ : Continuous σ := continuous_id
  have hC : twistedCentralizer σ n u = Subgroup.centralizer ({u} : Set B) := by
    ext g
    rw [mem_twistedCentralizer_iff,Subgroup.mem_centralizer_singleton_iff]
    simp [σ,eq_comm]
  have hn : cyclicNorm σ n u=u := by simp [σ,cyclicNorm,twistedNorm]
  have hi := integrable_compactOpenTwistedUnit σ hσ u (hn.symm ▸ hreg) H₀ _
    (finitePlaceIntegralSubgroup_isOpen n v) (finitePlaceIntegralSubgroup_isCompact n v)
    hC (finitePlaceSphericalHaar n v) η
  simpa [σ] using hi

/-- The actual twisted unit test is absolutely integrable whenever the
norm is regular semisimple and the Haar on the actual stabilizer is
unimodular. -/
theorem twistedUnitOrbital_integrable (s : D) (δ : G)
    (hreg : letI := Place.mapAlgebra (algebraMap K L) hw
      (cyclicNorm (Place.stabilizerEquiv hw s) n δ).val.charpoly.Separable)
    (η : letI := Place.mapAlgebra (algebraMap K L) hw
      Measure (twistedCentralizer (Place.stabilizerEquiv hw s) n δ)) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ∀ [IsHaarMeasure η] [IsMulRightInvariant η],
    Integrable (fun q : G ⧸ twistedCentralizer (Place.stabilizerEquiv hw s) n δ =>
      if q.out⁻¹⁻¹*δ*localGLAction hw s q.out⁻¹∈H then (1:ℂ) else 0)
      (quotientMeasure _ H (finitePlaceSphericalHaar n w) η) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  intro _ _
  let : FiniteDimensional F E := Place.mapAlgebra_finite _ hw
  let : LocallyCompactSpace G := (finitePlaceIntegralPositiveCompact n w).locallyCompactSpace_of_group
  let : SecondCountableTopology G := generalLinearGroup_secondCountable n
  exact integrable_compactOpenTwistedUnit _
    (Place.map_isometry s.val.toRingHom (Place.stabilizer_comap s)).continuous δ hreg H _
    (finitePlaceIntegralSubgroup_isOpen n w) (finitePlaceIntegralSubgroup_isCompact n w)
    rfl (finitePlaceSphericalHaar n w) η

private theorem unitTest_integral_eq_lintegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (P : X → Prop) [DecidablePred P]
    (hi : Integrable (fun x => if P x then (1 : ℂ) else 0) μ) :
    (∫ x, (if P x then (1 : ℂ) else 0) ∂μ) =
      ((∫⁻ x, (if P x then 1 else 0 : ℝ≥0∞) ∂μ).toReal : ℂ) := by
  have hr : Integrable (fun x => if P x then (1 : ℝ) else 0) μ := by
    convert hi.norm using 1
    funext x
    split <;> simp_all
  have hnn : 0 ≤ᵐ[μ] fun x => if P x then (1 : ℝ) else 0 :=
    Filter.Eventually.of_forall fun x => by
      change 0 ≤ (if P x then (1 : ℝ) else 0)
      split <;> norm_num
  let r : X → ℝ := fun x => if P x then 1 else 0
  have he : (fun x => if P x then (1 : ℂ) else 0) =
      fun x => Complex.ofReal (r x) := by funext x; dsimp only [r]; split <;> simp_all
  calc
    _ = ∫ x, Complex.ofReal (r x) ∂μ := congrArg (fun f : X → ℂ => ∫ x, f x ∂μ) he
    _ = Complex.ofReal (∫ x, r x ∂μ) := integral_complex_ofReal (f := r) (μ := μ)
    _ = _ := by
      apply congrArg Complex.ofReal
      rw [show (∫ x, r x ∂μ) = ∫ x, (if P x then (1:ℝ) else 0) ∂μ from rfl,
        integral_eq_lintegral_of_nonneg_ae hnn hr.aestronglyMeasurable]
      congr 1
      apply lintegral_congr
      intro x
      split <;> simp_all

/-- The normalized unit matching is an equality of absolutely convergent
Bochner orbital integrals, not merely a formal identity of possibly
infinite nonnegative integrals. The Haar transport is the actual
continuous centralizer isomorphism. -/
theorem unit_fundamental_lemma_complex (he : w.relE (algebraMap K L) = 1)
    (s : D) (hs : Subgroup.zpowers s=⊤) (u : B) (δ : G) (hreg : u.val.charpoly.Separable)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
      IsConj (cyclicNorm (Place.stabilizerEquiv hw s) n δ) (φ u))
    (η₀ : Measure (Subgroup.centralizer ({u} : Set B))) [IsHaarMeasure η₀] :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ∃ (t : G) (e : (Subgroup.centralizer ({u}:Set B)) ≃ₜ* twistedCentralizer (Place.stabilizerEquiv hw s) n δ),
      cyclicNorm (Place.stabilizerEquiv hw s) n δ = t * φ u * t⁻¹ ∧
      (∀ c, (e c : G) = t * φ c.val * t⁻¹) ∧
      (let f := fun q : B ⧸ Subgroup.centralizer ({u} : Set B) =>
        if q.out⁻¹⁻¹*u*q.out⁻¹∈H₀ then (1:ℂ) else 0
       let g := fun q : G ⧸ twistedCentralizer (Place.stabilizerEquiv hw s) n δ =>
        if q.out⁻¹⁻¹*δ*localGLAction hw s q.out⁻¹∈H then (1:ℂ) else 0
       let μ := quotientMeasure _ H₀ (finitePlaceSphericalHaar n v) η₀
       let ν := quotientMeasure _ H (finitePlaceSphericalHaar n w) (η₀.map e)
       Integrable f μ ∧ Integrable g ν ∧ (∫ q, f q ∂μ) = ∫ q, g q ∂ν) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  have hrc : (cyclicNorm σ n δ).val.charpoly.Separable := by
    obtain ⟨t,ht⟩ := isConj_iff.mp hN
    have hchar : (cyclicNorm σ n δ).val.charpoly=(φ u).val.charpoly := by
      rw [←ht]
      simpa only [Units.val_mul,GeneralLinearGroup.coe_inv] using
        (Matrix.charpoly_units_conj t (cyclicNorm σ n δ).val).symm
    rw [hchar]
    change (u.val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hreg.map
  obtain ⟨t,e,ht,hcompat,h⟩ := unit_fundamental_lemma_of_norm hw he s hs u δ hreg hN η₀
  let : IsMulRightInvariant η₀ := regularCentralizer_haar_rightInvariant u hreg η₀
  let : IsHaarMeasure (η₀.map e) := e.isHaarMeasure_map η₀
  let : IsMulRightInvariant (η₀.map e) := map_isMulRightInvariant e η₀
  have hf := ordinaryUnitOrbital_integrable u hreg η₀
  have hg := twistedUnitOrbital_integrable hw s δ hrc (η₀.map e)
  refine ⟨t,e,ht,hcompat,hf,hg,?_⟩
  rw [unitTest_integral_eq_lintegral _ _ hf,unitTest_integral_eq_lintegral _ _ hg]
  exact congrArg (fun x : ℝ≥0∞ => (x.toReal : ℂ)) h

/-- The matching identity holds for every compatible continuous centralizer
isomorphism, not just the one constructed in the existence proof. -/
theorem unit_fundamental_lemma_complex_for_compatible_transport
    (he : w.relE (algebraMap K L) = 1) (s : D) (hs : Subgroup.zpowers s=⊤)
    (u : B) (δ t : G) (hreg : u.val.charpoly.Separable)
    (ht : letI := Place.mapAlgebra (algebraMap K L) hw
      cyclicNorm (Place.stabilizerEquiv hw s) n δ = t * φ u * t⁻¹)
    (e : letI := Place.mapAlgebra (algebraMap K L) hw
      (Subgroup.centralizer ({u}:Set B)) ≃ₜ* twistedCentralizer (Place.stabilizerEquiv hw s) n δ)
    (hcompat : letI := Place.mapAlgebra (algebraMap K L) hw
      ∀ c, (e c : G) = t * φ c.val * t⁻¹)
    (η₀ : Measure (Subgroup.centralizer ({u} : Set B))) [IsHaarMeasure η₀] :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let f := fun q : B ⧸ Subgroup.centralizer ({u} : Set B) =>
      if q.out⁻¹⁻¹*u*q.out⁻¹∈H₀ then (1:ℂ) else 0
    let g := fun q : G ⧸ twistedCentralizer (Place.stabilizerEquiv hw s) n δ =>
      if q.out⁻¹⁻¹*δ*localGLAction hw s q.out⁻¹∈H then (1:ℂ) else 0
    let μ := quotientMeasure _ H₀ (finitePlaceSphericalHaar n v) η₀
    let ν := quotientMeasure _ H (finitePlaceSphericalHaar n w) (η₀.map e)
    Integrable f μ ∧ Integrable g ν ∧ (∫ q, f q ∂μ) = ∫ q, g q ∂ν := by
  let := Place.mapAlgebra (algebraMap K L) hw
  have hN : IsConj (cyclicNorm (Place.stabilizerEquiv hw s) n δ) (φ u) :=
    isConj_iff.mpr ⟨t⁻¹, by rw [ht]; group⟩
  obtain ⟨t',e',ht',hcompat',hh⟩ := unit_fundamental_lemma_complex hw he s hs u δ hreg hN η₀
  have heq : e=e' := by
    apply ContinuousMulEquiv.ext
    intro c
    apply Subtype.ext
    rw [hcompat c,hcompat' c]
    exact normConjugators_on_centralizer_eq hw s u δ t t' hreg ht ht' c
  rw [heq]
  exact hh

/-- The twisted-element-first form of regular unit matching: an actual
regular norm admits a rational representative, and its normalized
orbital matching holds for every Haar on that representative's
ordinary centralizer. -/
theorem unit_fundamental_lemma_for_regular_twisted (he : w.relE (algebraMap K L) = 1)
    (s : D) (hs : Subgroup.zpowers s=⊤) (δ : G)
    (hreg : letI := Place.mapAlgebra (algebraMap K L) hw
      (cyclicNorm (Place.stabilizerEquiv hw s) n δ).val.charpoly.Separable) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ∃ u : B, u.val.charpoly.Separable ∧
      IsConj (cyclicNorm (Place.stabilizerEquiv hw s) n δ) (φ u) ∧
      ∀ (η₀ : Measure (Subgroup.centralizer ({u} : Set B))) [IsHaarMeasure η₀],
      ∃ (t : G) (e : (Subgroup.centralizer ({u}:Set B)) ≃ₜ* twistedCentralizer (Place.stabilizerEquiv hw s) n δ),
        cyclicNorm (Place.stabilizerEquiv hw s) n δ = t * φ u * t⁻¹ ∧
        (∀ c, (e c : G) = t * φ c.val * t⁻¹) ∧
        (let f := fun q : B ⧸ Subgroup.centralizer ({u} : Set B) =>
          if q.out⁻¹⁻¹*u*q.out⁻¹∈H₀ then (1:ℂ) else 0
         let g := fun q : G ⧸ twistedCentralizer (Place.stabilizerEquiv hw s) n δ =>
          if q.out⁻¹⁻¹*δ*localGLAction hw s q.out⁻¹∈H then (1:ℂ) else 0
         let μ := quotientMeasure _ H₀ (finitePlaceSphericalHaar n v) η₀
         let ν := quotientMeasure _ H (finitePlaceSphericalHaar n w) (η₀.map e)
         Integrable f μ ∧ Integrable g ν ∧ (∫ q, f q ∂μ) = ∫ q, g q ∂ν) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let := Place.mapAlgebra_isGalois hw
  let : FiniteDimensional F E := Place.mapAlgebra_finite _ hw
  let σ := Place.stabilizerEquiv hw s
  obtain ⟨u,hN⟩ := cyclicNorm_exists_rationalConj σ (completionGenerator hw s hs) n δ
  change IsConj (cyclicNorm σ n δ) (φ u) at hN
  obtain ⟨t,ht⟩ := isConj_iff.mp hN
  have hchar : (cyclicNorm σ n δ).val.charpoly=(φ u).val.charpoly := by
    rw [←ht]
    simpa only [Units.val_mul,GeneralLinearGroup.coe_inv] using
      (Matrix.charpoly_units_conj t (cyclicNorm σ n δ).val).symm
  have hu : u.val.charpoly.Separable := by
    have hh := hchar ▸ hreg
    change (u.val.map (algebraMap F E)).charpoly.Separable at hh
    rwa [Matrix.charpoly_map,Polynomial.separable_map] at hh
  exact ⟨u,hu,hN,fun η₀ _ => unit_fundamental_lemma_complex hw he s hs u δ hu hN η₀⟩

/-- The other matching clause, absolute convergence and zero ordinary
Bochner orbital integral for any regular semisimple nonnorm. -/
theorem ordinaryUnitOrbital_complex_zero_of_not_norm (he : w.relE (algebraMap K L) = 1)
    (s : D) (hs : Subgroup.zpowers s=⊤) (u : B) (hreg : u.val.charpoly.Separable)
    (η : Measure (Subgroup.centralizer ({u} : Set B))) [IsHaarMeasure η]
    (h : letI := Place.mapAlgebra (algebraMap K L) hw
      ¬∃ δ : G, IsConj (cyclicNorm (Place.stabilizerEquiv hw s) n δ) (φ u)) :
    let f := fun q : B ⧸ Subgroup.centralizer ({u} : Set B) =>
      if q.out⁻¹⁻¹*u*q.out⁻¹∈H₀ then (1:ℂ) else 0
    let μ := quotientMeasure _ H₀ (finitePlaceSphericalHaar n v) η
    Integrable f μ ∧ (∫ q, f q ∂μ) = 0 := by
  have hi := ordinaryUnitOrbital_integrable u hreg η
  refine ⟨hi,?_⟩
  rw [unitTest_integral_eq_lintegral _ _ hi]
  change Complex.ofReal (ordinaryUnitOrbital u η).toReal = 0
  rw [ordinaryUnitOrbital_zero_of_not_norm hw he s hs u η h]
  simp

end Convergence

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
