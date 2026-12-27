module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.EllipticPermutationEuler
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticCorrectedContinuation
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.AnalyticGerm
public import TruthMines.Core.NumberTheory.EllipticArithmetic.BSD.QuadraticIntegralPresentation

/-! # Actual elliptic Euler formalism for permutation-character relations

An identity of induced trivial permutation characters gives an identity of
the Hasse–Weil L-series of the actual intermediate fields, up to a finite
Euler product that is a unit at the central point.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
open NumberField WeierstrassCurve
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist
open TruthMines.Core.NumberTheory.EllipticArithmetic.BSD
open TruthMines.Core.NumberTheory.Arith.Thesis
open Filter Set Topology
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The actual Hasse–Weil function of the indicated field base change. -/
def fieldLSeries {F : IntermediateField ℚ ℂ} [NumberField F] (h : K≤F)
    (W : WeierstrassCurve K) (z : ℂ) : ℂ :=
  letI := incAlg h
  (W.baseChange F).LSeries z

/-- The product of the actual local Euler factors over a finite place under the specified field inclusion. -/
def fieldFiber {F : IntermediateField ℚ ℂ} [NumberField F] (h : K≤F)
    (W : WeierstrassCurve K) (v : FinPlace K) (z : ℂ) : ℂ :=
  letI := incAlg h
  letI : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  localFiberEulerProduct (L := F) W v z

private theorem fieldFiber_eq {F : IntermediateField ℚ ℂ} [NumberField F] (h : K≤F)
    (W : WeierstrassCurve K) (v : FinPlace K) (z : ℂ) :
    fieldFiber h W v z = ∏ w ∈ Artin.above h v,
      (letI := incAlg h; numberFieldEulerFactor (W.baseChange F) z w) := by
  letI := incAlg h
  letI : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  let e : FinPlace.Above (algebraMap K F) v ≃ ↥(Artin.above h v) :=
    Equiv.subtypeEquivRight (fun w => (Artin.mem_above h v).symm)
  unfold fieldFiber localFiberEulerProduct
  rw [← Finset.prod_attach (s := Artin.above h v)]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

private theorem fieldFiber_hasProd {F : IntermediateField ℚ ℂ} [NumberField F] (h : K≤F)
    (W : WeierstrassCurve K) {z : ℂ} (hz : (3:ℝ)/2 < z.re) :
    HasProd (fun v => fieldFiber h W v z) (fieldLSeries h W z) := by
  letI := incAlg h
  letI : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  exact hasProd_localFiberEulerProduct (L:=F) W hz

private theorem fieldFiber_unit {F : IntermediateField ℚ ℂ} [NumberField F] (h : K≤F)
    (W : WeierstrassCurve K) (v : FinPlace K) :
    Meromorphic (fieldFiber h W v) ∧
    ∀ z : ℂ, (1:ℝ)/2 < z.re → AnalyticAt ℂ (fieldFiber h W v) z ∧ fieldFiber h W v z ≠ 0 := by
  letI := incAlg h
  letI : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  exact localFiberEulerProduct_unit (L:=F) W v

private theorem hasProd_fieldFamily
    {ι : Type*} (s : Finset ι) (F : ι → IntermediateField ℚ ℂ)
    [∀ i, NumberField (F i)] (h : ∀ i,K≤F i)
    (W : WeierstrassCurve K) {z : ℂ} (hz : (3:ℝ)/2 < z.re) :
    HasProd (fun v => ∏ i ∈ s,fieldFiber (h i) W v z)
      (∏ i ∈ s,fieldLSeries (h i) W z) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (fieldFiber_hasProd (h i) W hz).mul ih

private theorem meromorphic_unit_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ)
    (hf : ∀ i, Meromorphic (f i) ∧ ∀ z : ℂ, (1:ℝ)/2 < z.re →
      AnalyticAt ℂ (f i) z ∧ f i z ≠ 0) :
    Meromorphic (fun z => ∏ i ∈ s,f i z) ∧
      ∀ z : ℂ, (1:ℝ)/2 < z.re →
        AnalyticAt ℂ (fun z => ∏ i ∈ s,f i z) z ∧ (∏ i ∈ s,f i z) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨fun _ => analyticAt_const.meromorphicAt,fun _ _ => ⟨analyticAt_const,one_ne_zero⟩⟩
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ⟨(hf i).1.mul ih.1,fun z hz =>
      ⟨((hf i).2 z hz).1.mul (ih.2 z hz).1,mul_ne_zero ((hf i).2 z hz).2 (ih.2 z hz).2⟩⟩

/-- Finite correction for two families of actual field Euler products. -/
def permutationCorrection
    {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (F : ι → IntermediateField ℚ ℂ) (G : κ → IntermediateField ℚ ℂ)
    [∀ i, NumberField (F i)] [∀ j, NumberField (G j)]
    (hF : ∀ i,K≤F i) (hG : ∀ j,K≤G j)
    (W : WeierstrassCurve K) (S : Finset (FinPlace K)) (z : ℂ) : ℂ :=
  (∏ v ∈ S, ∏ i ∈ s, fieldFiber (hF i) W v z) /
    (∏ v ∈ S, ∏ j ∈ t, fieldFiber (hG j) W v z)

/-- Actual global identity, including all bad factors as a central-unit
correction; the only identity assumed is one of genuine characters. -/
private theorem fieldLSeries_permutation_correction
    {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (F : ι → IntermediateField ℚ ℂ) (G : κ → IntermediateField ℚ ℂ)
    [∀ i, NumberField (F i)] [∀ j, NumberField (G j)]
    (hF : ∀ i,K≤F i) (hG : ∀ j,K≤G j)
    (h : (∑ i ∈ s, ((Artin.triv qbar (GK (F i))).ind (hF i)).character) =
      ∑ j ∈ t, ((Artin.triv qbar (GK (G j))).ind (hG j)).character)
    (I : WeierstrassCurve (𝓞 K)) (hΔ : I.Δ ≠ 0) :
    let W := I.baseChange K
    ∃ Q : ℂ → ℂ,
      Q = permutationCorrection s t F G hF hG W (finitePlaceDivisors I.Δ hΔ) ∧
      Meromorphic Q ∧
      (∀ z : ℂ, (1:ℝ)/2 < z.re → AnalyticAt ℂ Q z ∧ Q z ≠ 0) ∧
      ∀ z : ℂ, (3:ℝ)/2 < z.re →
      (∏ i ∈ s,fieldLSeries (hF i) W z) =
         Q z * ∏ j ∈ t,fieldLSeries (hG j) W z := by
  let W := I.baseChange K
  let S := finitePlaceDivisors I.Δ hΔ
  let a := fun v z => ∏ i ∈ s,fieldFiber (hF i) W v z
  let b := fun v z => ∏ j ∈ t,fieldFiber (hG j) W v z
  let A : ℂ → ℂ := fun z => ∏ v ∈ S,a v z
  let B : ℂ → ℂ := fun z => ∏ v ∈ S,b v z
  have huA : Meromorphic A ∧ ∀ z : ℂ, (1:ℝ)/2 < z.re → AnalyticAt ℂ A z ∧ A z ≠ 0 :=
    meromorphic_unit_finset S a fun v => meromorphic_unit_finset s _ fun i => fieldFiber_unit (hF i) W v
  have huB : Meromorphic B ∧ ∀ z : ℂ, (1:ℝ)/2 < z.re → AnalyticAt ℂ B z ∧ B z ≠ 0 :=
    meromorphic_unit_finset S b fun v => meromorphic_unit_finset t _ fun j => fieldFiber_unit (hG j) W v
  refine ⟨A/B,rfl,huA.1.div huB.1,fun z hz =>
    ⟨(huA.2 z hz).1.div (huB.2 z hz).1 (huB.2 z hz).2,
      div_ne_zero (huA.2 z hz).2 (huB.2 z hz).2⟩,?_⟩
  intro z hz
  have heq (v : FinPlace K) (hv : v ∉ S) : a v z = b v z := by
    have hgood := elliptic_localEuler_of_permutation_character s t F G hF hG h I v
      (fun hp => hv ((mem_finitePlaceDivisors_iff _ _ v).mpr hp)) z
    simpa only [a,b,W,fieldFiber_eq] using hgood
  have ha := hasProd_fieldFamily s F hF W hz
  have hb := hasProd_fieldFamily t G hG W hz
  have hprod := hasProd_mul_finset_eq_of_eq_off S ha hb heq
  change (∏ i ∈ s,fieldLSeries (hF i) W z) =
    A z / B z * (∏ j ∈ t,fieldLSeries (hG j) W z)
  field_simp [(huB.2 z (by linarith)).2]
  linear_combination hprod

/-- The actual permutation Euler relation for an arbitrary elliptic
Weierstrass equation, exposing the integral representative and the finite
correction determined by its discriminant. -/
theorem fieldLSeries_permutation_correction_general
    {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (F : ι → IntermediateField ℚ ℂ) (G : κ → IntermediateField ℚ ℂ)
    [∀ i, NumberField (F i)] [∀ j, NumberField (G j)]
    (hF : ∀ i,K≤F i) (hG : ∀ j,K≤G j)
    (h : (∑ i ∈ s, ((Artin.triv qbar (GK (F i))).ind (hF i)).character) =
      ∑ j ∈ t, ((Artin.triv qbar (GK (G j))).ind (hG j)).character)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ (I : WeierstrassCurve (𝓞 K)) (C : VariableChange K) (hΔ : I.Δ ≠ 0)
      (Q : ℂ → ℂ),
      C • W = I.baseChange K ∧
      Q = permutationCorrection s t F G hF hG (I.baseChange K) (finitePlaceDivisors I.Δ hΔ) ∧
      Meromorphic Q ∧
      (∀ z : ℂ, (1:ℝ)/2 < z.re → AnalyticAt ℂ Q z ∧ Q z ≠ 0) ∧
      ∀ z : ℂ, (3:ℝ)/2 < z.re →
      (∏ i ∈ s,fieldLSeries (hF i) W z) =
        Q z * ∏ j ∈ t,fieldLSeries (hG j) W z := by
  obtain ⟨C,A,B,hm⟩ := exists_short_model W
  obtain ⟨u,A₀,B₀,hA₀,hB₀⟩ := exists_integral_short_scale A B
  let D : VariableChange K := ⟨u⁻¹,0,0,0⟩
  let I := shortWeierstrassCurve A₀ B₀
  have hWI : (D*C) • W = I.baseChange K := by
    rw [mul_smul,hm]
    change ((⟨u⁻¹,0,0,0⟩:VariableChange K) • shortWeierstrassCurve A B) = I.baseChange K
    rw [short_scale_change,← hA₀,← hB₀]
    exact (TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist.shortWeierstrassCurve_map_ringHom
      (algebraMap (𝓞 K) K) A₀ B₀).symm
  have hΔ : I.Δ ≠ 0 := by
    intro he
    apply ((D*C) • W).isUnit_Δ.ne_zero
    rw [hWI]
    change (I.map (algebraMap (𝓞 K) K)).Δ=0
    rw [WeierstrassCurve.map_Δ,he,map_zero]
  have heq {T : IntermediateField ℚ ℂ} [NumberField T] (hT : K≤T) (z : ℂ) :
      fieldLSeries hT (I.baseChange K) z = fieldLSeries hT W z := by
    letI := incAlg hT
    have hb := TruthMines.Core.NumberTheory.EllipticArithmetic.QuadraticTwist.model_baseChange
      (L:=T) (D*C) hWI
    change ((I.baseChange K).baseChange T).LSeries z = (W.baseChange T).LSeries z
    rw [← hb,LSeries_variableChange]
  obtain ⟨Q,hQform,hQm,hQa,hQ⟩ := fieldLSeries_permutation_correction s t F G hF hG h I hΔ
  refine ⟨I,D*C,hΔ,Q,hWI,hQform,hQm,hQa,?_⟩
  intro z hz
  simpa only [heq] using hQ z hz

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction
