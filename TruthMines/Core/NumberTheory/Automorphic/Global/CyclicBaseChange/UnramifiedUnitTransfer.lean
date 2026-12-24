/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnitOrbital
public import TruthMines.Core.MeasureTheory.WeilTransport
public import TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.SemisimpleOrbital

/-!
Arthur--Clozel I section 4: matching of the unit Hecke test for an unramified cyclic extension of actual local completions.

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
  have he (c : C₀) : (e c : G)=t*c.val*t⁻¹ := rfl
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
  have hinj : Function.Injective (φ : B → G) := (baseGLMap_isEmbedding hw).injective
  apply Subgroup.ext
  intro g
  rw [mem_twistedCentralizer_iff,Subgroup.mem_map]
  change (δ*glCoefficients n σ g=g*δ) ↔ _
  constructor
  · intro hg
    have ht : g⁻¹*δ*glCoefficients n σ g=δ := by rw [mul_assoc,hg,←mul_assoc,inv_mul_cancel,one_mul]
    have hn := orderedNorm_twisted_conjugate (glCoefficients n σ) g δ (orderOf σ)
    rw [ht,←map_pow,pow_orderOf_eq_one,map_one,MulAut.one_apply] at hn
    change cyclicNorm σ n δ=g⁻¹*cyclicNorm σ n δ*g at hn
    rw [hN'] at hn
    have hgU : Commute g U := by
      change g*U=U*g
      calc
        g*U = g*(g⁻¹*U*g) := congrArg (g*·) hn
        _ = _ := by group
    have hgd := hcom g hgU
    have hfix : localGLAction hw s g=g := mul_left_cancel (hg.trans hgd.eq)
    obtain ⟨a,ha⟩ := fixedGL_descends hw s hs g hfix
    refine ⟨a,Subgroup.mem_centralizer_singleton_iff.mpr ?_,ha⟩
    apply hinj
    rw [map_mul,map_mul,ha]
    exact hgU.eq
  · rintro ⟨a,ha,rfl⟩
    have hgU : Commute (φ a) U := (show Commute a u from Subgroup.mem_centralizer_singleton_iff.mp ha).map φ
    have hf : glCoefficients n σ (φ a)=φ a := baseGLAction_fixed hw s a
    rw [hf]
    exact (hcom _ hgU).eq.symm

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
    ∃ e : (Subgroup.centralizer ({u}:Set B)) ≃ₜ* twistedCentralizer (Place.stabilizerEquiv hw s) n δ,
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
    refine ⟨e₀.trans e₁,?_⟩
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
    refine ⟨e₀.trans e₁,?_⟩
    rw [ordinaryUnitOrbital_zero u η₀ hu,twistedUnitOrbital_zero_of_no_integral_conj hw he s u δ hN _ hu]

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
