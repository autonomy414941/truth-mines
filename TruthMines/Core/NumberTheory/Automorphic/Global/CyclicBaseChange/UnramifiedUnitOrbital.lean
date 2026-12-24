/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnitSupport
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.SemisimpleOrbital
public import TruthMines.Core.MeasureTheory.WeilDoubleCoset
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WeilQuotient
public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure

/-!
Exact normalized hyperspecial unit orbital integrals for polynomial norm roots.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open Matrix NumberField Set Function MulAction Topology MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedLattice TruthMines.Core.NumberTheory.Automorphic.IntegralLattice TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
open TruthMines.Core.MeasureTheory.Weil TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit

section TopologicalImage
variable {B G : Type*} [Group B] [Group G] [TopologicalSpace B] [TopologicalSpace G]

/-- The actual image subgroup is homeomorphic to its source
when the ambient homomorphism is a topological embedding. -/
def subgroupImageContinuousMulEquiv (φ : B →* G) (hφ : IsEmbedding φ) (C : Subgroup B) :
    C ≃ₜ* C.map φ := by
  let e := C.equivMapOfInjective φ hφ.injective
  have he : IsEmbedding e := (IsEmbedding.subtypeVal.of_comp_iff).mp (hφ.comp IsEmbedding.subtypeVal)
  refine {toMulEquiv := e, continuous_toFun := he.continuous, continuous_invFun := ?_}
  apply he.continuous_iff.mpr
  convert continuous_id using 1
  funext c
  exact e.apply_symm_apply c

@[simp] theorem subgroupImageContinuousMulEquiv_apply (φ : B →* G) (hφ : IsEmbedding φ)
    (C : Subgroup B) (c : C) :
    ((subgroupImageContinuousMulEquiv φ hφ C) c : G) = φ c.val := rfl

/-- Transporting an image subgroup along its actual equality does not
change the ambient embedding. -/
theorem subgroupImageContinuousMulEquiv_cast_apply (φ : B →* G) (hφ : IsEmbedding φ)
    (C' : Subgroup G) (D : Subgroup B) (hC : D.map φ = C')
    (d : D) :
    ((show D ≃ₜ* C' from hC ▸ subgroupImageContinuousMulEquiv φ hφ D) d : G) = φ d.val := by
  subst C'
  rfl

end TopologicalImage

section Transport
variable {B G : Type*} [Group B] [Group G] [TopologicalSpace B] [TopologicalSpace G]
  [IsTopologicalGroup B] [IsTopologicalGroup G] [MeasurableSpace B] [MeasurableSpace G]
  [BorelSpace B] [BorelSpace G]

theorem map_isMulRightInvariant (e : B ≃ₜ* G) (μ : Measure B) [IsMulRightInvariant μ] :
    IsMulRightInvariant (μ.map e) := by
  constructor
  intro g
  have hm : Measurable (e : B→G) := e.continuous.measurable
  rw [Measure.map_map (measurable_mul_const _) hm]
  have he : (fun h => h*g) ∘ e = e ∘ (fun h => h*e.symm g) := by
    funext b
    simp [map_mul]
  rw [he,←Measure.map_map hm (measurable_mul_const _),map_mul_right_eq_self]

omit [IsTopologicalGroup B] [IsTopologicalGroup G] [BorelSpace B] [BorelSpace G] in
/-- Equality of actual subgroups transports the same quotient integral. -/
private theorem integral_subgroup_cast {C₁ C₂ : Subgroup G} (h : C₁=C₂)
    (e : B ≃ₜ* C₁) (η : Measure B) (H : Subgroup G) (μ : Measure G) (P : G→Prop) :
    (∫⁻ q : G ⧸ C₂, (if P q.out⁻¹ then 1 else 0 : ℝ≥0∞)
      ∂quotientMeasure C₂ H μ (η.map (show B ≃ₜ* C₂ from h ▸ e))) =
      ∫⁻ q : G ⧸ C₁, (if P q.out⁻¹ then 1 else 0 : ℝ≥0∞)
      ∂quotientMeasure C₁ H μ (η.map e) := by
  subst C₂
  rfl

end Transport

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
variable (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
local notation "D" => MulAction.stabilizer Gal(L/K) (Place.fin w)
local notation "F" => v.place.Completion
local notation "E" => w.place.Completion
local notation "R" => integers F
local notation "W" => integers E
variable {n : ℕ}
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "H" => integralSubgroup n (ValuationSubring.toSubring (integers E))
local notation "H₀" => integralSubgroup n (ValuationSubring.toSubring (integers F))
local notation "φ" => GeneralLinearGroup.map (Place.map (algebraMap K L) hw)

omit [IsGalois K L] in
theorem baseGLMap_isEmbedding : IsEmbedding (φ : B→G) := by
  have hvE : IsEmbedding (fun g : G => g.val) := generalLinearGroup_val_isEmbedding n
  have hvF : IsEmbedding (fun g : B => g.val) := generalLinearGroup_val_isEmbedding n
  apply hvE.of_comp_iff.mp
  exact (Place.map_isometry (algebraMap K L) hw).isEmbedding.matrix_map.comp hvF

theorem localGLAction_continuous (s : D) : Continuous (localGLAction hw s : G→G) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  have hσ : Continuous σ := (Place.map_isometry s.val.toRingHom (Place.stabilizer_comap s)).continuous
  change Continuous (glCoefficients n σ : G → G)
  exact SemisimpleOrbital.continuous_glCoefficients σ n hσ

omit [IsGalois K L] in
theorem baseGLMap_integral_comap : (H).comap φ = H₀ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  apply Subgroup.ext
  intro b
  exact baseChange_integralSubgroup_iff b

/-- The normalized spherical unit orbital integral for a rational
element of the actual p-adic GL group. -/
def ordinaryUnitOrbital (u : B) (η : Measure (Subgroup.centralizer ({u}:Set B))) : ℝ≥0∞ :=
  ∫⁻ (q : B ⧸ Subgroup.centralizer ({u}:Set B)),
    (if q.out⁻¹⁻¹*u*q.out⁻¹∈H₀ then 1 else 0 : ℝ≥0∞) ∂
    quotientMeasure _ H₀ (finitePlaceSphericalHaar n v) η

/-- The twisted unit orbital integral on the actual stabilizer quotient.
This is the same native Weil quotient and normalized hyperspecial Haar. -/
def twistedUnitOrbital (s : D) (δ : G)
    (η : letI := Place.mapAlgebra (algebraMap K L) hw
         Measure (twistedCentralizer (Place.stabilizerEquiv hw s) n δ)) : ℝ≥0∞ :=
  letI := Place.mapAlgebra (algebraMap K L) hw
  ∫⁻ (q : G ⧸ twistedCentralizer (Place.stabilizerEquiv hw s) n δ),
    (if q.out⁻¹⁻¹*δ*localGLAction hw s q.out⁻¹∈H then 1 else 0 : ℝ≥0∞) ∂
    quotientMeasure _ H (finitePlaceSphericalHaar n w) η

/-- Canonical actual centralizer Haar transport for a polynomial norm root,
via its genuine rational scalar-extension group isomorphism. -/
def polynomialCentralizerTransport (s : D) (hs : Subgroup.zpowers s=⊤)
    (u : B) (δ : G)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
      cyclicNorm (Place.stabilizerEquiv hw s) n δ=GeneralLinearGroup.map (algebraMap F E) u)
    (hpol : ∃ c : Fin n → W, δ.val = coeffEval n (φ u).val (fun i => (c i:E))) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    (Subgroup.centralizer ({u}:Set B)) ≃ₜ* twistedCentralizer (Place.stabilizerEquiv hw s) n δ := by
  let := Place.mapAlgebra (algebraMap K L) hw
  have hc := twistedCentralizer_eq_baseMap hw s hs u δ hN hpol
  change twistedCentralizer (Place.stabilizerEquiv hw s) n δ =
    (Subgroup.centralizer ({u}:Set B)).map φ at hc
  exact hc.symm ▸ subgroupImageContinuousMulEquiv φ (baseGLMap_isEmbedding hw) _

@[simp] theorem polynomialCentralizerTransport_apply (s : D) (hs : Subgroup.zpowers s=⊤)
    (u : B) (δ : G)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
      cyclicNorm (Place.stabilizerEquiv hw s) n δ=GeneralLinearGroup.map (algebraMap F E) u)
    (hpol : ∃ c : Fin n → W, δ.val = coeffEval n (φ u).val (fun i => (c i:E)))
    (c : Subgroup.centralizer ({u}:Set B)) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ((polynomialCentralizerTransport hw s hs u δ hN hpol) c : G) = φ c.val := by
  let := Place.mapAlgebra (algebraMap K L) hw
  exact subgroupImageContinuousMulEquiv_cast_apply φ (baseGLMap_isEmbedding hw) _ _
    (twistedCentralizer_eq_baseMap hw s hs u δ hN hpol).symm c

/-- The actual unramified hyperspecial unit identity for a polynomial
norm root, including the full sum over the ambient centralizer quotient
with the standard matched Haar normalization. -/
theorem unitOrbital_eq_for_polynomialRoot (he : w.relE (algebraMap K L) = 1)
    (s : D) (hs : Subgroup.zpowers s=⊤)
    (u : B) (δ : G)
    (hN : letI := Place.mapAlgebra (algebraMap K L) hw
      cyclicNorm (Place.stabilizerEquiv hw s) n δ=GeneralLinearGroup.map (algebraMap F E) u)
    (hpol : ∃ c : Fin n → W, δ.val = coeffEval n (φ u).val (fun i => (c i:E)))
    (hpolInv : ∃ c : Fin n → W, δ.inv = coeffEval n (φ u).val (fun i => (c i:E)))
    (η₀ : Measure (Subgroup.centralizer ({u}:Set B)))
    [IsMulLeftInvariant η₀] [IsMulRightInvariant η₀] :
    ordinaryUnitOrbital u η₀ =
      twistedUnitOrbital hw s δ (η₀.map (polynomialCentralizerTransport hw s hs u δ hN hpol)) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let σ := Place.stabilizerEquiv hw s
  let C := Subgroup.centralizer ({u}:Set B)
  let C' := twistedCentralizer σ n δ
  let : SecondCountableTopology B := generalLinearGroup_secondCountable n
  let : SecondCountableTopology G := generalLinearGroup_secondCountable n
  have hCeq : C' = C.map φ := twistedCentralizer_eq_baseMap hw s hs u δ hN hpol
  let e := subgroupImageContinuousMulEquiv φ (baseGLMap_isEmbedding hw) C
  let η := η₀.map e
  have hH₀eq : (H).comap φ = H₀ := baseGLMap_integral_comap hw
  have hHo : IsOpen (H : Set G) := finitePlaceIntegralSubgroup_isOpen n w
  have hH₀o : IsOpen ((H).comap φ : Set B) := hHo.preimage (baseGLMap_isEmbedding hw).continuous
  let P (a : B) : Prop := a⁻¹*u*a ∈ (H).comap φ
  let Q (g : G) : Prop := g⁻¹*δ*localGLAction hw s g ∈ H
  have hC0 (c : B) (hc : c∈C) : c⁻¹*u*(1:MulAut B) c=u := by
    rw [MulAut.one_apply,mul_assoc,←Subgroup.mem_centralizer_singleton_iff.mp hc,←mul_assoc,inv_mul_cancel,one_mul]
  have hP (a b : B) (h : DoubleCoset.mk C ((H).comap φ) a=DoubleCoset.mk C ((H).comap φ) b) : P a ↔ P b := by
    have hh := doubleCoset_support_iff (1:MulAut B) u a b hC0
      (fun k hk => by simpa using hk) h
    simpa only [MulAut.one_apply] using hh
  have hC1 (c : G) (hc : c∈C.map φ) : c⁻¹*δ*glCoefficients n σ c=δ := by
    have hc' : c∈C' := hCeq.symm ▸ hc
    rw [mul_assoc,(mem_twistedCentralizer_iff.mp hc'),←mul_assoc,inv_mul_cancel,one_mul]
  have hQ (a b : G) (h : DoubleCoset.mk (C.map φ) H a=DoubleCoset.mk (C.map φ) H b) : Q a ↔ Q b := by
    exact doubleCoset_support_iff (glCoefficients n σ) δ a b hC1
      (fun k hk => (localGLAction_integral_iff hw s k).mpr hk) h
  have hPQ (a : B) : Q (φ a) ↔ P a := by
    change (φ a)⁻¹ * δ * localGLAction hw s (φ a)∈H ↔ _
    change _ ↔ a⁻¹*u*a∈(H).comap φ
    rw [hH₀eq]
    exact baseMap_support_iff hw s u a δ hN hpol hpolInv
  have hsur (g : G) (hg : Q g) : ∃ a : B, g⁻¹*φ a∈H := by
    have ⟨_,hfix⟩ := (twisted_support_iff hw s (φ u) δ g hN hpol hpolInv).mp hg
    exact exists_base_of_fixed_coset hw he g (fixed_coset_all_of_generator hw s hs g hfix)
  have hmP : MeasurableSet {a | P a} :=
    (hH₀o.preimage ((continuous_inv.mul continuous_const).mul continuous_id)).measurableSet
  have hmQ : MeasurableSet {g | Q g} :=
    (hHo.preimage ((continuous_inv.mul continuous_const).mul (localGLAction_continuous hw s))).measurableSet
  let : IsMulLeftInvariant η := isMulLeftInvariant_map e.toMulEquiv.toMulHom e.continuous.measurable e.surjective
  let : IsMulRightInvariant η := map_isMulRightInvariant e η₀
  have hη : MeasurePreserving e η₀ η := ⟨e.continuous.measurable,rfl⟩
  have hμ₀ : finitePlaceSphericalHaar n v ((H).comap φ)=1 := by
    rw [hH₀eq]
    exact finitePlaceSphericalHaar_unitMass (n:=n) v
  have hμ : finitePlaceSphericalHaar n w H=1 := finitePlaceSphericalHaar_unitMass (n:=n) w
  have h := matched_lintegral φ C H e (subgroupImageContinuousMulEquiv_apply _ _ _)
      (finitePlaceSphericalHaar n v) (finitePlaceSphericalHaar n w) hμ₀ hμ η₀ η hη
      hH₀o hHo P Q hmP hmQ hP hQ hPQ hsur
  have htransport : polynomialCentralizerTransport hw s hs u δ hN hpol =
      (show C ≃ₜ* C' from hCeq.symm ▸ e) := by rfl
  have hright := integral_subgroup_cast hCeq.symm e η₀ H
    (finitePlaceSphericalHaar n w) Q
  calc
    ordinaryUnitOrbital u η₀ =
        ∫⁻ q : B ⧸ C, (if P q.out⁻¹ then 1 else 0 : ℝ≥0∞)
          ∂quotientMeasure C ((H).comap φ) (finitePlaceSphericalHaar n v) η₀ := by
      change (∫⁻ q : B ⧸ C, (if q.out⁻¹⁻¹*u*q.out⁻¹∈H₀ then 1 else 0 : ℝ≥0∞)
          ∂quotientMeasure C H₀ (finitePlaceSphericalHaar n v) η₀) =
        ∫⁻ q : B ⧸ C, (if q.out⁻¹⁻¹*u*q.out⁻¹∈(H).comap φ then 1 else 0 : ℝ≥0∞)
          ∂quotientMeasure C ((H).comap φ) (finitePlaceSphericalHaar n v) η₀
      rw [hH₀eq]
    _ = ∫⁻ q : G ⧸ C.map φ, (if Q q.out⁻¹ then 1 else 0 : ℝ≥0∞)
        ∂quotientMeasure (C.map φ) H (finitePlaceSphericalHaar n w) η := h
    _ = twistedUnitOrbital hw s δ (η₀.map (polynomialCentralizerTransport hw s hs u δ hN hpol)) := by
      rw [htransport]
      exact hright.symm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnit
