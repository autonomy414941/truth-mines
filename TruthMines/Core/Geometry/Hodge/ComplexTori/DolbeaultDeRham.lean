module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Dolbeault
public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeDecomposition
public import TruthMines.Core.Geometry.Hodge.HodgeCovectorWedge
import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultHomotopy
import TruthMines.Core.Geometry.Hodge.ComplexTori.TopIntegration
import TruthMines.Core.Geometry.Hodge.ChernWeil.WedgeLeibniz

/-!
# Dolbeault–de Rham Hodge comparison and bigraded Dolbeault wedge on compact complex tori

On a compact complex torus `ComplexTorus L = E ⧸ L`, this module connects the smooth Dolbeault
cohomology `TorusDolbeaultCohomology L p q` to the smooth de Rham Hodge subspaces
`torusPureClasses L p ≤ TorusDeRhamCohomology L (p + q)` and descends the smooth exterior product
to a bigraded product on `TorusDolbeaultCohomology`:

1. `torusClosedPure_mem_exact_iff_dolbeaultExact`: a `d`-closed smooth pure `(p, q)`-form on
   `ComplexTorus L` is `d`-exact if and only if it is `∂̄`-exact.
2. `torusDolbeaultDeRhamEquiv`: the canonical `ℂ`-linear isomorphism
   `TorusDolbeaultCohomology L p q ≃ₗ[ℂ] ↥(torusPureClasses (k := p + q) L p)`, characterized
   directly on smooth forms (`torusDolbeaultDeRhamEquiv_mkQ_of_closed`) without any lattice-basis
   choice: every `d`-closed smooth `(p, q)`-form represents matching Dolbeault and de Rham classes.
3. `torusDolbeaultHodgeDecomposition`: the canonical direct-sum Hodge decomposition
   `(⨁ p : Fin (k + 1), TorusDolbeaultCohomology L p.val (k - p.val)) ≃ₗ[ℂ] TorusDeRhamCohomology L k`.
4. `TorusDolbeault.dTypeMinus_wedge` and `torusDolbeaultWedge`: the `∂̄`-Leibniz rule on actual
   smooth pure forms and the resulting bigraded `ℂ`-bilinear product on `TorusDolbeaultCohomology`.

Scope note:
This module works strictly with smooth complex-valued differential forms on a compact complex
torus `E ⧸ L`; no coherent-sheaf, singular-cohomology, or general compact Kähler comparison is
asserted here.

References:
- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., §1.3–§1.4.
- D. Mumford, *Abelian Varieties*, Ch. I, §1(E).
- P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Ch. 0, §6–§7.
-/

namespace TruthMines.Core.Geometry.Hodge

open TorusHodge TorusHodge.Spectral TorusHodgeRiemann
open scoped DirectSum ContDiff

noncomputable section

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]
variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- Every `d`-closed smooth pure `(p, q)`-form on `ComplexTorus L` is `∂̄`-closed. -/
public theorem torusClosedPure_mem_dolbeaultClosed (p q : ℕ) (η : TorusSmoothForm L (p + q))
    (hpure : η ∈ torusPureForms L p)
    (hclosed : TorusSmoothForm.exteriorD L (p + q) η = 0) :
    η ∈ torusDolbeaultClosed L p q :=
  (mem_torusDolbeaultClosed_iff L p q η).2
    ⟨hpure, by
      rw [TorusDolbeault.dTypeMinus_eq_projection, hclosed, TorusDolbeault.formWeightPart_zero]⟩

/-- Package a `d`-closed smooth pure `(p, q)`-form on `ComplexTorus L` as a `∂̄`-closed cycle. -/
@[expose]
public def torusClosedPureToDolbeault (p q : ℕ) (η : TorusSmoothForm L (p + q))
    (hpure : η ∈ torusPureForms L p)
    (hclosed : TorusSmoothForm.exteriorD L (p + q) η = 0) :
    torusDolbeaultClosed L p q :=
  ⟨η, torusClosedPure_mem_dolbeaultClosed L p q η hpure hclosed⟩

/-- Constant pure covectors give `∂̄`-closed constant smooth forms. -/
public theorem constant_pureCovector_mem_dolbeaultClosed (p q : ℕ)
    (c : torusPureCovectors (E := E) p q) :
    TorusSmoothForm.constant L (p + q) c.val ∈ torusDolbeaultClosed L p q :=
  torusClosedPure_mem_dolbeaultClosed L p q (TorusSmoothForm.constant L (p + q) c.val)
    ((mem_torusPureForms_iff L p _).2 fun x => by
      rw [TorusSmoothForm.lift_constant]
      exact (mem_torusPureCovectors_iff p q c.val).1 c.property)
    (TorusSmoothForm.exteriorD_constant L c.val)

variable [FiniteDimensional ℝ E] [IsZLattice ℝ L]

private theorem formCoeff_exteriorD_zero {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L)
    {k : ℕ} (a : TorusSmoothForm L k) :
    TorusFourierSynthesis.formCoeff L b (TorusSmoothForm.exteriorD L k a) (0 : ι → ℤ) = 0 := by
  rw [TorusIntegration.exteriorD_formCoeff, TorusFourierSynthesis.modeLinear_zero]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [TorusDolbeaultSymbols.leftWedge_apply]
  simp only [_root_.zero_apply, zero_mul, zsmul_eq_mul, mul_zero, Finset.sum_const_zero]
  rfl

private theorem formCoeff_dolbeaultExact_zero {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L)
    (p q : ℕ) (a : torusDolbeaultClosed L p q) (ha : a ∈ torusDolbeaultExact L p q) :
    TorusFourierSynthesis.formCoeff L b a.val (0 : ι → ℤ) = 0 := by
  cases q with
  | zero =>
    rw [torusDolbeaultExact_zero] at ha
    have h0 : a = 0 := (Submodule.mem_bot ℂ).1 ha
    rw [h0]
    exact TorusDolbeaultFourier.formCoeff_zero L b 0
  | succ q =>
    obtain ⟨β, hβ⟩ := (mem_torusDolbeaultExact_succ_iff L p q a).1 ha
    rw [← hβ,
      TorusDolbeaultFourier.coeff_dbar L b p (Nat.le_add_right p q) β.val β.property,
      TorusDolbeaultModes.etaMode_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    rw [TorusDolbeaultSymbols.leftWedge_apply]
    simp only [_root_.zero_apply, zero_mul, zsmul_eq_mul, mul_zero, Finset.sum_const_zero]
    rfl

local instance : MeasureTheory.MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : MeasureTheory.IsProbabilityMeasure
    (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  inferInstanceAs (MeasureTheory.IsProbabilityMeasure AddCircle.haarAddCircle)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem formCoeff_mean_zero {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L)
    {k : ℕ} (a : TorusSmoothForm L k) :
    TorusFourierSynthesis.formCoeff L b a (0 : ι → ℤ) =
      ∫ x : UnitAddTorus ι,
        (TorusFourierSynthesis.smoothCoverCoeff L a).toFun
          ((TorusFourierCoordinates.fourierCoordinateEquiv L b).symm x) := by
  change UnitAddTorus.mFourierCoeff
    (fun q => (TorusFourierSynthesis.smoothCoverCoeff L a).toFun
      ((TorusFourierCoordinates.fourierCoordinateEquiv L b).symm q)) 0 = _
  unfold UnitAddTorus.mFourierCoeff
  rw [show (NormedSpace.complexToReal : NormedSpace ℝ (Alt k E)) =
    (inferInstance : NormedSpace ℝ (Alt k E)) from NormedSpace.restrictScalars_eq ℝ ℂ]
  simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem formCoeff_sub_zero {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L)
    {k : ℕ} (a c : TorusSmoothForm L k) :
    TorusFourierSynthesis.formCoeff L b (a - c) (0 : ι → ℤ) =
      TorusFourierSynthesis.formCoeff L b a (0 : ι → ℤ) -
        TorusFourierSynthesis.formCoeff L b c (0 : ι → ℤ) := by
  let e := TorusFourierCoordinates.fourierCoordinateEquiv L b
  have hc (d : TorusSmoothForm L k) :
      Continuous (fun x : UnitAddTorus ι =>
        (TorusFourierSynthesis.smoothCoverCoeff L d).toFun (e.symm x)) :=
    (TorusDirectional.original_continuous L _
      ((TorusFourierSynthesis.smoothCoverCoeff L d).smooth.of_le (by simp))).comp
      (TorusFourierCoefficients.continuous_equiv_symm L b)
  have hint (d : TorusSmoothForm L k) :
      MeasureTheory.Integrable (fun x : UnitAddTorus ι =>
        (TorusFourierSynthesis.smoothCoverCoeff L d).toFun (e.symm x)) MeasureTheory.volume :=
    (hc d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [formCoeff_mean_zero, formCoeff_mean_zero, formCoeff_mean_zero,
    ← MeasureTheory.integral_sub (hint a) (hint c)]
  congr 1

private theorem torusDeRhamEquiv_symm_eq_formCoeff_zero
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) {k : ℕ} (a : torusClosedForms L k) :
    (torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a) =
      TorusFourierSynthesis.formCoeff L b a.val (0 : ι → ℤ) := by
  let c := (torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a)
  let c_closed : torusClosedForms L k :=
    ⟨TorusSmoothForm.constant L k c,
      (LinearMap.mem_ker).2 (TorusSmoothForm.exteriorD_constant L c)⟩
  have hdiff : a - c_closed ∈ torusExactForms L k := by
    apply (Submodule.Quotient.mk_eq_zero (torusExactForms L k)).1
    change (torusExactForms L k).mkQ (a - c_closed) = 0
    rw [LinearMap.map_sub]
    have hc : (torusExactForms L k).mkQ c_closed = torusDeRhamEquiv L k c := by
      rw [torusDeRhamEquiv_apply, torusDeRhamClass_eq_mkQ_constant]
    rw [hc, LinearEquiv.apply_symm_apply, sub_self]
  cases k with
  | zero =>
    rw [torusExactForms_zero] at hdiff
    have h0 : a - c_closed = 0 := (Submodule.mem_bot ℂ).1 hdiff
    have ha : a.val = TorusSmoothForm.constant L 0 c := congrArg Subtype.val (sub_eq_zero.1 h0)
    rw [ha, TorusDolbeaultFourier.formCoeff_constant_zero]
  | succ k =>
    obtain ⟨γ, hγ⟩ := (mem_torusExactForms_succ_iff L (a - c_closed)).1 hdiff
    have hval : TorusSmoothForm.exteriorD L k γ = a.val - TorusSmoothForm.constant L (k + 1) c :=
      hγ
    have hf := formCoeff_exteriorD_zero L b γ
    rw [hval, formCoeff_sub_zero, TorusDolbeaultFourier.formCoeff_constant_zero] at hf
    exact (sub_eq_zero.1 hf).symm

private theorem torusDolbeaultEquiv_symm_eq_formCoeff_zero
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) (p q : ℕ)
    (a : torusDolbeaultClosed L p q) :
    ((torusDolbeaultEquiv L p q).symm ((torusDolbeaultExact L p q).mkQ a)).val =
      TorusFourierSynthesis.formCoeff L b a.val (0 : ι → ℤ) := by
  let c := (torusDolbeaultEquiv L p q).symm ((torusDolbeaultExact L p q).mkQ a)
  have hc_mem := constant_pureCovector_mem_dolbeaultClosed L p q c
  let c_closed : torusDolbeaultClosed L p q := ⟨TorusSmoothForm.constant L (p + q) c.val, hc_mem⟩
  have hdiff : a - c_closed ∈ torusDolbeaultExact L p q := by
    apply (Submodule.Quotient.mk_eq_zero (torusDolbeaultExact L p q)).1
    change (torusDolbeaultExact L p q).mkQ (a - c_closed) = 0
    rw [LinearMap.map_sub]
    have hc : (torusDolbeaultExact L p q).mkQ c_closed = torusDolbeaultEquiv L p q c := by
      rw [torusDolbeaultEquiv_apply, torusDolbeaultClass_eq_mkQ_constant L p q c hc_mem]
    rw [hc, LinearEquiv.apply_symm_apply, sub_self]
  have hf := formCoeff_dolbeaultExact_zero L b p q (a - c_closed) hdiff
  have hsub_val : (a - c_closed).val = a.val - TorusSmoothForm.constant L (p + q) c.val := rfl
  rw [hsub_val, formCoeff_sub_zero, TorusDolbeaultFourier.formCoeff_constant_zero] at hf
  exact (sub_eq_zero.1 hf).symm

/-- **Pure exactness equivalence on compact complex tori**: a `d`-closed smooth pure `(p, q)`-form
`η` on `ComplexTorus L` is `d`-exact if and only if it is `∂̄`-exact. -/
public theorem torusClosedPure_mem_exact_iff_dolbeaultExact (p q : ℕ)
    (η : TorusSmoothForm L (p + q)) (hpure : η ∈ torusPureForms L p)
    (hclosed : TorusSmoothForm.exteriorD L (p + q) η = 0) :
    (⟨η, (LinearMap.mem_ker).2 hclosed⟩ : torusClosedForms L (p + q)) ∈
        torusExactForms L (p + q) ↔
      torusClosedPureToDolbeault L p q η hpure hclosed ∈ torusDolbeaultExact L p q := by
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.finBasis ℤ L
  let a_dR : torusClosedForms L (p + q) := ⟨η, (LinearMap.mem_ker).2 hclosed⟩
  let a_dolb := torusClosedPureToDolbeault L p q η hpure hclosed
  rw [← Submodule.Quotient.mk_eq_zero (torusExactForms L (p + q)),
    ← Submodule.Quotient.mk_eq_zero (torusDolbeaultExact L p q)]
  change (torusExactForms L (p + q)).mkQ a_dR = 0 ↔
    (torusDolbeaultExact L p q).mkQ a_dolb = 0
  rw [← LinearEquiv.map_eq_zero_iff (torusDeRhamEquiv L (p + q)).symm,
    ← LinearEquiv.map_eq_zero_iff (torusDolbeaultEquiv L p q).symm,
    ← Subtype.coe_inj, Submodule.coe_zero,
    torusDeRhamEquiv_symm_eq_formCoeff_zero L b a_dR,
    torusDolbeaultEquiv_symm_eq_formCoeff_zero L b p q a_dolb]
  rfl

private theorem pureCovector_mem_pureClasses (p q : ℕ)
    (c : torusPureCovectors (E := E) p q) :
    torusDeRhamEquiv L (p + q) c.val ∈ torusPureClasses (k := p + q) L p := by
  let p_fin : Fin ((p + q) + 1) := ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩
  apply (torusDeRham_type_iff_constant L p_fin _).2
  rw [LinearEquiv.symm_apply_apply]
  exact (mem_torusPureCovectors_iff p q c.val).1 c.property

/-- **Canonical Dolbeault–de Rham `(p, q)`-Hodge isomorphism** on a compact complex torus
`ComplexTorus L = E ⧸ L`: `H^{p, q}_{\bar\partial}(E ⧸ L) ≃ₗ[ℂ] H^{p, q}_{\mathrm{dR}}(E ⧸ L)`. -/
public def torusDolbeaultDeRhamEquiv (p q : ℕ) :
    TorusDolbeaultCohomology L p q ≃ₗ[ℂ] ↥(torusPureClasses (k := p + q) L p) where
  toFun α :=
    let c := (torusDolbeaultEquiv L p q).symm α
    ⟨torusDeRhamEquiv L (p + q) c.val, pureCovector_mem_pureClasses L p q c⟩
  map_add' α β := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
  map_smul' z α := by
    apply Subtype.ext
    simp only [map_smul, Submodule.coe_smul, RingHom.id_apply]
  invFun β :=
    let p_fin : Fin ((p + q) + 1) := ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩
    let c : Alt (p + q) E := (torusDeRhamEquiv L (p + q)).symm β.val
    have hc : c ∈ torusPureCovectors (E := E) p q :=
      (mem_torusPureCovectors_iff p q c).2
        ((torusDeRham_type_iff_constant L p_fin β.val).1 β.property)
    torusDolbeaultEquiv L p q ⟨c, hc⟩
  left_inv α := by
    dsimp only
    let p_fin : Fin ((p + q) + 1) := ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩
    have hc : (torusDeRhamEquiv L (p + q)).symm
        (torusDeRhamEquiv L (p + q) ((torusDolbeaultEquiv L p q).symm α).val) ∈
        torusPureCovectors (E := E) p q := by
      rw [LinearEquiv.symm_apply_apply]
      exact ((torusDolbeaultEquiv L p q).symm α).property
    have hsub :
        (⟨(torusDeRhamEquiv L (p + q)).symm
          (torusDeRhamEquiv L (p + q) ((torusDolbeaultEquiv L p q).symm α).val), hc⟩ :
            torusPureCovectors (E := E) p q) =
          (torusDolbeaultEquiv L p q).symm α := by
      apply Subtype.ext
      exact (torusDeRhamEquiv L (p + q)).symm_apply_apply _
    exact (congrArg (torusDolbeaultEquiv L p q) hsub).trans
      ((torusDolbeaultEquiv L p q).apply_symm_apply α)
  right_inv β := by
    apply Subtype.ext
    dsimp only
    rw [LinearEquiv.symm_apply_apply]
    exact (torusDeRhamEquiv L (p + q)).apply_symm_apply β.val

@[simp]
public theorem torusDolbeaultDeRhamEquiv_class (p q : ℕ) (c : torusPureCovectors (E := E) p q) :
    (torusDolbeaultDeRhamEquiv L p q (torusDolbeaultClass L p q c)).val =
      torusDeRhamEquiv L (p + q) c.val := by
  rw [← torusDolbeaultEquiv_apply]
  change torusDeRhamEquiv L (p + q)
    ((torusDolbeaultEquiv L p q).symm (torusDolbeaultEquiv L p q c)).val = _
  rw [LinearEquiv.symm_apply_apply]

/-- **Basis-free smooth-form characterization of `torusDolbeaultDeRhamEquiv`**: for every actual
`d`-closed smooth pure `(p, q)`-form `η` on `ComplexTorus L`, `torusDolbeaultDeRhamEquiv` sends
the Dolbeault class `[η]_{∂̄}` directly to the de Rham class `[η]_{\mathrm{dR}}`. -/
public theorem torusDolbeaultDeRhamEquiv_mkQ_of_closed (p q : ℕ)
    (η : TorusSmoothForm L (p + q)) (hpure : η ∈ torusPureForms L p)
    (hclosed : TorusSmoothForm.exteriorD L (p + q) η = 0) :
    (torusDolbeaultDeRhamEquiv L p q
      ((torusDolbeaultExact L p q).mkQ (torusClosedPureToDolbeault L p q η hpure hclosed))).val =
      (torusExactForms L (p + q)).mkQ ⟨η, (LinearMap.mem_ker).2 hclosed⟩ := by
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.finBasis ℤ L
  apply (torusDeRhamEquiv L (p + q)).symm.injective
  change (torusDeRhamEquiv L (p + q)).symm
      (torusDeRhamEquiv L (p + q)
        ((torusDolbeaultEquiv L p q).symm
          ((torusDolbeaultExact L p q).mkQ
            (torusClosedPureToDolbeault L p q η hpure hclosed))).val) =
    (torusDeRhamEquiv L (p + q)).symm
      ((torusExactForms L (p + q)).mkQ ⟨η, (LinearMap.mem_ker).2 hclosed⟩)
  rw [LinearEquiv.symm_apply_apply,
    torusDolbeaultEquiv_symm_eq_formCoeff_zero L b p q,
    torusDeRhamEquiv_symm_eq_formCoeff_zero L b ⟨η, (LinearMap.mem_ker).2 hclosed⟩]
  rfl

/-- Degree-equality transport on `torusPureClasses`. -/
public def pureClassesCastEquiv {k₁ k₂ : ℕ} (hk : k₁ = k₂) (p : ℕ) :
    ↥(torusPureClasses (k := k₁) L p) ≃ₗ[ℂ] ↥(torusPureClasses (k := k₂) L p) := by
  subst hk
  exact LinearEquiv.refl ℂ _

private def directSumCongrEquiv {ι : Type*} [DecidableEq ι]
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module ℂ (N i)]
    (e : ∀ i, M i ≃ₗ[ℂ] N i) : (⨁ i, M i) ≃ₗ[ℂ] (⨁ i, N i) :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule ℂ ι (⨁ i, N i) fun i => (DirectSum.lof ℂ ι N i).comp (e i).toLinearMap)
    (DirectSum.toModule ℂ ι (⨁ i, M i) fun i =>
      (DirectSum.lof ℂ ι M i).comp (e i).symm.toLinearMap)
    (by
      apply DirectSum.linearMap_ext ℂ
      intro i
      ext x
      simp)
    (by
      apply DirectSum.linearMap_ext ℂ
      intro i
      ext x
      simp)

/-- **All-bidegree Dolbeault–de Rham Hodge decomposition** on a compact complex torus
`ComplexTorus L = E ⧸ L`:
`⨁_{p = 0}^k H^{p, k - p}_{\bar\partial}(E ⧸ L) ≃ₗ[ℂ] H^k_{\mathrm{dR}}(E ⧸ L)`. -/
public def torusDolbeaultHodgeDecomposition (k : ℕ) :
    (⨁ p : Fin (k + 1), TorusDolbeaultCohomology L p.val (k - p.val)) ≃ₗ[ℂ]
      TorusDeRhamCohomology L k :=
  (directSumCongrEquiv fun p : Fin (k + 1) =>
    (torusDolbeaultDeRhamEquiv L p.val (k - p.val)).trans
      (pureClassesCastEquiv L (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) p.val)).trans
    (torusHodgeDecomposition L k)

end Comparison

section BigradedWedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]
variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- Degree-equality transport on `TorusSmoothForm L`. -/
public def TorusSmoothForm.castForm {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    TorusSmoothForm L k₁ →ₗ[ℂ] TorusSmoothForm L k₂ := by
  subst h
  exact LinearMap.id

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem TorusSmoothForm.lift_castForm_apply {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (a : TorusSmoothForm L k₁) (x : E) (v : Fin k₂ → E) :
    (TorusSmoothForm.castForm L h a).lift x v = a.lift x (v ∘ finCongr h) := by
  cases h
  rfl

public theorem TorusSmoothForm.formWeightPart_castForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (p : ℕ)
    (a : TorusSmoothForm L k₁) :
    TorusDolbeault.formWeightPart p (TorusSmoothForm.castForm L h a) =
      TorusSmoothForm.castForm L h (TorusDolbeault.formWeightPart p a) := by
  cases h
  rfl

public theorem TorusSmoothForm.castForm_mem_pure {k₁ k₂ p : ℕ} (h : k₁ = k₂)
    {a : TorusSmoothForm L k₁} (ha : a ∈ torusPureForms L p) :
    TorusSmoothForm.castForm L h a ∈ torusPureForms L p := by
  cases h
  exact ha

public theorem TorusSmoothForm.dTypeMinus_castForm {k₁ k₂ : ℕ} (h : k₁ = k₂) (p : ℕ)
    (a : TorusSmoothForm L k₁) :
    TorusDolbeault.dTypeMinus p (TorusSmoothForm.castForm L h a) =
      TorusSmoothForm.castForm L (congrArg (· + 1) h) (TorusDolbeault.dTypeMinus p a) := by
  cases h
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem wedgeCovector_complex_smul_left {k l : ℕ} (z : ℂ) (a : Alt k E) (b : Alt l E) :
    wedgeCovector (z • a) b = z • wedgeCovector a b := by
  classical
  apply ContinuousAlternatingMap.ext
  intro v
  change wedgeAlt (z • a) b v = z * wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply]
    change (Equiv.Perm.sign σ : ℤ) •
        ((z * a (fun i => v (finSumFinEquiv (σ (Sum.inl i))))) *
          b (fun i => v (finSumFinEquiv (σ (Sum.inr i))))) =
      z * ((Equiv.Perm.sign σ : ℤ) •
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          b (fun i => v (finSumFinEquiv (σ (Sum.inr i))))))
    simp only [zsmul_eq_mul]
    ring

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem wedgeCovector_complex_smul_right {k l : ℕ} (z : ℂ) (a : Alt k E) (b : Alt l E) :
    wedgeCovector a (z • b) = z • wedgeCovector a b := by
  classical
  apply ContinuousAlternatingMap.ext
  intro v
  change wedgeAlt a (z • b) v = z * wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply]
    change (Equiv.Perm.sign σ : ℤ) •
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          (z * b (fun i => v (finSumFinEquiv (σ (Sum.inr i)))))) =
      z * ((Equiv.Perm.sign σ : ℤ) •
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
          b (fun i => v (finSumFinEquiv (σ (Sum.inr i))))))
    simp only [zsmul_eq_mul]
    ring

public theorem wedgeCovector_mem_pureCovectors {p₁ q₁ p₂ q₂ : ℕ}
    {a : Alt (p₁ + q₁) E} {b : Alt (p₂ + q₂) E}
    (ha : K a = weight (p₁ + q₁) p₁ • a) (hb : K b = weight (p₂ + q₂) p₂ • b) :
    K (wedgeCovector a b) = weight ((p₁ + q₁) + (p₂ + q₂)) (p₁ + p₂) • wedgeCovector a b := by
  apply (hodgeWeight_iff_rotationCharacter _ (p₁ + p₂)).2
  intro v t
  have hw : weight ((p₁ + q₁) + (p₂ + q₂)) (p₁ + p₂) =
      weight (p₁ + q₁) p₁ + weight (p₂ + q₂) p₂ := by
    simp only [weight, Nat.cast_add]
    ring
  rw [hw, smul_add, Complex.exp_add]
  exact wedgeCovector_rotation a b t _ _
    (fun w => (hodgeWeight_iff_rotationCharacter a p₁).1 ha w t)
    (fun w => (hodgeWeight_iff_rotationCharacter b p₂).1 hb w t) v

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem alt_cast_eval {k l : ℕ} (h : k = l) (a : Alt k E) (v : Fin l → E) :
    (cast (congrArg (fun n => Alt n E) h) a) v = a (v ∘ finCongr h) := by
  cases h
  rfl

private theorem K_cast {k l : ℕ} (h : k = l) (p : ℕ) (a : Alt k E)
    (ha : K a = weight k p • a) :
    K (cast (congrArg (fun n => Alt n E) h) a) =
      weight l p • cast (congrArg (fun n => Alt n E) h) a := by
  cases h
  exact ha

/-- Degree-reindexed pure covector wedge
`torusPureCovectors p₁ q₁ → torusPureCovectors p₂ q₂ → torusPureCovectors (p₁ + p₂) (q₁ + q₂)`. -/
public def pureCovectorWedge (p₁ q₁ p₂ q₂ : ℕ)
    (c₁ : torusPureCovectors (E := E) p₁ q₁) (c₂ : torusPureCovectors (E := E) p₂ q₂) :
    torusPureCovectors (E := E) (p₁ + p₂) (q₁ + q₂) :=
  ⟨cast (congrArg (fun n => Alt n E) (Nat.add_add_add_comm p₁ q₁ p₂ q₂))
      (wedgeCovector c₁.val c₂.val),
    (mem_torusPureCovectors_iff (p₁ + p₂) (q₁ + q₂) _).2
      (K_cast (Nat.add_add_add_comm p₁ q₁ p₂ q₂) (p₁ + p₂) (wedgeCovector c₁.val c₂.val)
        (wedgeCovector_mem_pureCovectors
          ((mem_torusPureCovectors_iff p₁ q₁ c₁.val).1 c₁.property)
          ((mem_torusPureCovectors_iff p₂ q₂ c₂.val).1 c₂.property)))⟩

@[simp]
public theorem pureCovectorWedge_apply (p₁ q₁ p₂ q₂ : ℕ)
    (c₁ : torusPureCovectors (E := E) p₁ q₁) (c₂ : torusPureCovectors (E := E) p₂ q₂)
    (v : Fin ((p₁ + p₂) + (q₁ + q₂)) → E) :
    (pureCovectorWedge p₁ q₁ p₂ q₂ c₁ c₂).val v =
      wedgeCovector c₁.val c₂.val (v ∘ finCongr (Nat.add_add_add_comm p₁ q₁ p₂ q₂)) :=
  alt_cast_eval (Nat.add_add_add_comm p₁ q₁ p₂ q₂) (wedgeCovector c₁.val c₂.val) v

section FiniteDimWedge

variable [FiniteDimensional ℝ E]

/-- Smooth exterior multiplication on `TorusSmoothForm L`, descended from `wedgeCovector` via
`TorusSmoothForm.ofPeriodic` and `contDiff_wedgeCovector`. -/
public def TorusSmoothForm.wedge {k l : ℕ} (a : TorusSmoothForm L k) (b : TorusSmoothForm L l) :
    TorusSmoothForm L (k + l) :=
  TorusSmoothForm.ofPeriodic
    ((fun p : (E [⋀^Fin k]→L[ℝ] ℂ) × (E [⋀^Fin l]→L[ℝ] ℂ) => wedgeCovector p.1 p.2) ∘
      fun x => (a.lift x, b.lift x))
    ((contDiff_wedgeCovector (E := E) k l).comp (a.lift_contDiff.prodMk b.lift_contDiff))
    (fun v hv x => by
      dsimp only [Function.comp_apply]
      rw [a.period v hv x, b.period v hv x])

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem TorusSmoothForm.lift_wedge {k l : ℕ}
    (a : TorusSmoothForm L k) (b : TorusSmoothForm L l) (x : E) :
    (TorusSmoothForm.wedge L a b).lift x = wedgeCovector (a.lift x) (b.lift x) := by
  unfold TorusSmoothForm.wedge
  exact congrFun (TorusSmoothForm.lift_ofPeriodic _ _ _) x

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem TorusSmoothForm.wedge_constant {k l : ℕ} (a : Alt k E) (b : Alt l E) :
    TorusSmoothForm.wedge L (TorusSmoothForm.constant L k a) (TorusSmoothForm.constant L l b) =
      TorusSmoothForm.constant L (k + l) (wedgeCovector a b) := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [TorusSmoothForm.lift_wedge, TorusSmoothForm.lift_constant,
    TorusSmoothForm.lift_constant, TorusSmoothForm.lift_constant]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem TorusSmoothForm.wedge_add_left {k l : ℕ} (a₁ a₂ : TorusSmoothForm L k)
    (b : TorusSmoothForm L l) :
    TorusSmoothForm.wedge L (a₁ + a₂) b =
      TorusSmoothForm.wedge L a₁ b + TorusSmoothForm.wedge L a₂ b := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  simp only [TorusSmoothForm.lift_wedge, TorusSmoothForm.lift_add, Pi.add_apply,
    wedgeCovector_add_left]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem TorusSmoothForm.wedge_add_right {k l : ℕ} (a : TorusSmoothForm L k)
    (b₁ b₂ : TorusSmoothForm L l) :
    TorusSmoothForm.wedge L a (b₁ + b₂) =
      TorusSmoothForm.wedge L a b₁ + TorusSmoothForm.wedge L a b₂ := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  simp only [TorusSmoothForm.lift_wedge, TorusSmoothForm.lift_add, Pi.add_apply,
    wedgeCovector_add_right]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem TorusSmoothForm.wedge_smul_left {k l : ℕ} (z : ℂ) (a : TorusSmoothForm L k)
    (b : TorusSmoothForm L l) :
    TorusSmoothForm.wedge L (z • a) b = z • TorusSmoothForm.wedge L a b := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  simp only [TorusSmoothForm.lift_wedge, TorusSmoothForm.lift_smul, Pi.smul_apply,
    wedgeCovector_complex_smul_left]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem TorusSmoothForm.wedge_smul_right {k l : ℕ} (z : ℂ) (a : TorusSmoothForm L k)
    (b : TorusSmoothForm L l) :
    TorusSmoothForm.wedge L a (z • b) = z • TorusSmoothForm.wedge L a b := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  simp only [TorusSmoothForm.lift_wedge, TorusSmoothForm.lift_smul, Pi.smul_apply,
    wedgeCovector_complex_smul_right]

public theorem TorusSmoothForm.wedge_mem_pure {k₁ k₂ p₁ p₂ : ℕ}
    {a : TorusSmoothForm L k₁} {b : TorusSmoothForm L k₂}
    (ha : a ∈ torusPureForms L p₁) (hb : b ∈ torusPureForms L p₂) :
    TorusSmoothForm.wedge L a b ∈ torusPureForms L (p₁ + p₂) := by
  rw [mem_torusPureForms_iff] at ha hb ⊢
  intro x
  rw [TorusSmoothForm.lift_wedge]
  apply (hodgeWeight_iff_rotationCharacter _ (p₁ + p₂)).2
  intro v t
  have hw : weight (k₁ + k₂) (p₁ + p₂) = weight k₁ p₁ + weight k₂ p₂ := by
    simp only [weight, Nat.cast_add]
    ring
  rw [hw, smul_add, Complex.exp_add]
  exact wedgeCovector_rotation (a.lift x) (b.lift x) t _ _
    (fun w => (hodgeWeight_iff_rotationCharacter _ p₁).1 (ha x) w t)
    (fun w => (hodgeWeight_iff_rotationCharacter _ p₂).1 (hb x) w t) v

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Graded `d`-Leibniz rule on `TorusSmoothForm L`, using `extDeriv_wedgeCovector_apply`. -/
public theorem TorusSmoothForm.exteriorD_wedge {k l : ℕ}
    (a : TorusSmoothForm L k) (b : TorusSmoothForm L l) :
    TorusSmoothForm.exteriorD L (k + l) (TorusSmoothForm.wedge L a b) =
      TorusSmoothForm.castForm L (Nat.add_right_comm k 1 l)
        (TorusSmoothForm.wedge L (TorusSmoothForm.exteriorD L k a) b) +
      ((-1 : ℂ) ^ k) • TorusSmoothForm.castForm L (Nat.add_assoc k l 1).symm
        (TorusSmoothForm.wedge L a (TorusSmoothForm.exteriorD L l b)) := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have ha : DifferentiableAt ℝ a.lift x := a.lift_contDiff.differentiable (by simp) x
  have hb : DifferentiableAt ℝ b.lift x := b.lift_contDiff.differentiable (by simp) x
  have he := extDeriv_wedgeCovector_apply ha hb v
  have hlift : (TorusSmoothForm.wedge L a b).lift =
      fun z => wedgeCovector (a.lift z) (b.lift z) :=
    funext (TorusSmoothForm.lift_wedge L a b)
  simp only [TorusSmoothForm.lift_exteriorD, hlift, TorusSmoothForm.lift_add,
    TorusSmoothForm.lift_smul, TorusSmoothForm.lift_castForm_apply, TorusSmoothForm.lift_wedge,
    Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [he, Complex.real_smul]
  push_cast
  rfl

/-- **Graded `∂̄`-Leibniz rule on actual smooth pure forms** on `ComplexTorus L`. -/
public theorem TorusDolbeault.dTypeMinus_wedge {k₁ k₂ p₁ p₂ : ℕ} (hp₁ : p₁ ≤ k₁) (hp₂ : p₂ ≤ k₂)
    (a : TorusSmoothForm L k₁) (ha : a ∈ torusPureForms L p₁)
    (b : TorusSmoothForm L k₂) (hb : b ∈ torusPureForms L p₂) :
    TorusDolbeault.dTypeMinus (p₁ + p₂) (TorusSmoothForm.wedge L a b) =
      TorusSmoothForm.castForm L (Nat.add_right_comm k₁ 1 k₂)
        (TorusSmoothForm.wedge L (TorusDolbeault.dTypeMinus p₁ a) b) +
      ((-1 : ℂ) ^ k₁) • TorusSmoothForm.castForm L (Nat.add_assoc k₁ k₂ 1).symm
        (TorusSmoothForm.wedge L a (TorusDolbeault.dTypeMinus p₂ b)) := by
  rw [TorusDolbeault.dTypeMinus_eq_projection, TorusSmoothForm.exteriorD_wedge,
    TorusDolbeault.formWeightPart_add, TorusDolbeault.formWeightPart_smul,
    TorusSmoothForm.formWeightPart_castForm, TorusSmoothForm.formWeightPart_castForm]
  have hsplit_a : TorusSmoothForm.exteriorD L k₁ a =
      TorusDolbeault.dTypeMinus p₁ a + TorusDolbeault.dTypePlus p₁ a :=
    TorusDolbeault.exteriorD_split p₁ hp₁ ⟨a, ha⟩
  have hsplit_b : TorusSmoothForm.exteriorD L k₂ b =
      TorusDolbeault.dTypeMinus p₂ b + TorusDolbeault.dTypePlus p₂ b :=
    TorusDolbeault.exteriorD_split p₂ hp₂ ⟨b, hb⟩
  rw [hsplit_a, hsplit_b, TorusSmoothForm.wedge_add_left, TorusSmoothForm.wedge_add_right,
    TorusDolbeault.formWeightPart_add, TorusDolbeault.formWeightPart_add]
  have hma : TorusSmoothForm.wedge L (TorusDolbeault.dTypeMinus p₁ a) b ∈
      torusPureForms L (p₁ + p₂) :=
    TorusSmoothForm.wedge_mem_pure L
      ((mem_torusPureForms_iff L p₁ _).2 (TorusDolbeault.dTypeMinus_weight p₁ a)) hb
  have hpa : TorusSmoothForm.wedge L (TorusDolbeault.dTypePlus p₁ a) b ∈
      torusPureForms L ((p₁ + 1) + p₂) :=
    TorusSmoothForm.wedge_mem_pure L
      ((mem_torusPureForms_iff L (p₁ + 1) _).2 (TorusDolbeault.dTypePlus_weight p₁ a)) hb
  have hmb : TorusSmoothForm.wedge L a (TorusDolbeault.dTypeMinus p₂ b) ∈
      torusPureForms L (p₁ + p₂) :=
    TorusSmoothForm.wedge_mem_pure L ha
      ((mem_torusPureForms_iff L p₂ _).2 (TorusDolbeault.dTypeMinus_weight p₂ b))
  have hpb : TorusSmoothForm.wedge L a (TorusDolbeault.dTypePlus p₂ b) ∈
      torusPureForms L (p₁ + (p₂ + 1)) :=
    TorusSmoothForm.wedge_mem_pure L ha
      ((mem_torusPureForms_iff L (p₂ + 1) _).2 (TorusDolbeault.dTypePlus_weight p₂ b))
  rw [TorusDolbeault.formWeightPart_of_weight (p₁ + p₂) (p₁ + p₂) (by omega) _
      ((mem_torusPureForms_iff L _ _).1 hma),
    TorusDolbeault.formWeightPart_of_weight (p₁ + p₂) ((p₁ + 1) + p₂) (by omega) _
      ((mem_torusPureForms_iff L _ _).1 hpa),
    TorusDolbeault.formWeightPart_of_weight (p₁ + p₂) (p₁ + p₂) (by omega) _
      ((mem_torusPureForms_iff L _ _).1 hmb),
    TorusDolbeault.formWeightPart_of_weight (p₁ + p₂) (p₁ + (p₂ + 1)) (by omega) _
      ((mem_torusPureForms_iff L _ _).1 hpb)]
  simp

/-- Smooth wedge on `torusDolbeaultClosed`, reindexed along
`(p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂)`. -/
public def torusDolbeaultClosedWedge (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁) (b : torusDolbeaultClosed L p₂ q₂) :
    torusDolbeaultClosed L (p₁ + p₂) (q₁ + q₂) := by
  obtain ⟨ha_pure, ha_dbar⟩ := (mem_torusDolbeaultClosed_iff L p₁ q₁ a.val).1 a.property
  obtain ⟨hb_pure, hb_dbar⟩ := (mem_torusDolbeaultClosed_iff L p₂ q₂ b.val).1 b.property
  let hdeg : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂) := Nat.add_add_add_comm p₁ q₁ p₂ q₂
  refine ⟨TorusSmoothForm.castForm L hdeg (TorusSmoothForm.wedge L a.val b.val),
    (mem_torusDolbeaultClosed_iff L (p₁ + p₂) (q₁ + q₂) _).2 ⟨?_, ?_⟩⟩
  · exact TorusSmoothForm.castForm_mem_pure L hdeg
      (TorusSmoothForm.wedge_mem_pure L ha_pure hb_pure)
  · rw [TorusSmoothForm.dTypeMinus_castForm,
      TorusDolbeault.dTypeMinus_wedge L (Nat.le_add_right p₁ q₁) (Nat.le_add_right p₂ q₂)
        a.val ha_pure b.val hb_pure,
      ha_dbar, hb_dbar]
    have h0a : TorusSmoothForm.wedge L (0 : TorusSmoothForm L (p₁ + q₁ + 1)) b.val = 0 := by
      simpa using TorusSmoothForm.wedge_smul_left L (0 : ℂ) (0 : TorusSmoothForm L (p₁ + q₁ + 1)) b.val
    have h0b : TorusSmoothForm.wedge L a.val (0 : TorusSmoothForm L (p₂ + q₂ + 1)) = 0 := by
      simpa using TorusSmoothForm.wedge_smul_right L (0 : ℂ) a.val (0 : TorusSmoothForm L (p₂ + q₂ + 1))
    rw [h0a, h0b, map_zero, map_zero, smul_zero, add_zero, map_zero]

omit [FiniteDimensional ℝ E] in
private theorem mem_dolbeaultExact_of_succ_eq {p q u : ℕ} (h : u = q + 1)
    (w : torusDolbeaultClosed L p u)
    (γ : TorusSmoothForm L (p + q)) (hγ : γ ∈ torusPureForms L p)
    (h_eq : TorusSmoothForm.castForm L (congrArg (p + ·) h.symm)
        (TorusDolbeault.dTypeMinus p γ) = w.val) :
    w ∈ torusDolbeaultExact L p u := by
  subst h
  apply (mem_torusDolbeaultExact_succ_iff L p q w).2
  refine ⟨⟨γ, hγ⟩, ?_⟩
  simpa [TorusSmoothForm.castForm] using h_eq

private theorem torusDolbeaultClosedWedge_mem_exact_left (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁) (ha : a ∈ torusDolbeaultExact L p₁ q₁)
    (b : torusDolbeaultClosed L p₂ q₂) :
    torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b ∈
      torusDolbeaultExact L (p₁ + p₂) (q₁ + q₂) := by
  obtain ⟨hb_pure, hb_dbar⟩ := (mem_torusDolbeaultClosed_iff L p₂ q₂ b.val).1 b.property
  cases q₁ with
  | zero =>
    rw [torusDolbeaultExact_zero] at ha
    have ha0 : a = 0 := (Submodule.mem_bot ℂ).1 ha
    subst ha0
    have hw0 : torusDolbeaultClosedWedge L p₁ 0 p₂ q₂ 0 b = 0 := by
      apply Subtype.ext
      change TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L 0 b.val) = 0
      have h0 : TorusSmoothForm.wedge L (0 : TorusSmoothForm L (p₁ + 0)) b.val = 0 := by
        simpa using TorusSmoothForm.wedge_smul_left L (0 : ℂ) (0 : TorusSmoothForm L (p₁ + 0)) b.val
      rw [h0, map_zero]
    rw [hw0]
    exact Submodule.zero_mem _
  | succ q₁ =>
    obtain ⟨α, hα_val⟩ := (mem_torusDolbeaultExact_succ_iff L p₁ q₁ a).1 ha
    let hdeg₀ : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂) :=
      Nat.add_add_add_comm p₁ q₁ p₂ q₂
    let hq : q₁ + 1 + q₂ = (q₁ + q₂) + 1 := by omega
    let β_form : TorusSmoothForm L ((p₁ + p₂) + (q₁ + q₂)) :=
      TorusSmoothForm.castForm L hdeg₀ (TorusSmoothForm.wedge L α.val b.val)
    have hβ_pure : β_form ∈ torusPureForms L (p₁ + p₂) :=
      TorusSmoothForm.castForm_mem_pure L hdeg₀
        (TorusSmoothForm.wedge_mem_pure L α.property hb_pure)
    refine mem_dolbeaultExact_of_succ_eq L hq
      (torusDolbeaultClosedWedge L p₁ (q₁ + 1) p₂ q₂ a b) β_form hβ_pure ?_
    dsimp only [β_form, torusDolbeaultClosedWedge]
    rw [TorusSmoothForm.dTypeMinus_castForm,
      TorusDolbeault.dTypeMinus_wedge L (Nat.le_add_right p₁ q₁) (Nat.le_add_right p₂ q₂)
        α.val α.property b.val hb_pure,
      hα_val, hb_dbar]
    have h0b : TorusSmoothForm.wedge L α.val (0 : TorusSmoothForm L (p₂ + q₂ + 1)) = 0 := by
      simpa using TorusSmoothForm.wedge_smul_right L (0 : ℂ) α.val
        (0 : TorusSmoothForm L (p₂ + q₂ + 1))
    rw [h0b, map_zero, smul_zero, add_zero]
    apply TorusSmoothForm.ext_of_lift
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [TorusSmoothForm.lift_castForm_apply]
    rfl

private theorem torusDolbeaultClosedWedge_mem_exact_right (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁)
    (b : torusDolbeaultClosed L p₂ q₂) (hb : b ∈ torusDolbeaultExact L p₂ q₂) :
    torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b ∈
      torusDolbeaultExact L (p₁ + p₂) (q₁ + q₂) := by
  obtain ⟨ha_pure, ha_dbar⟩ := (mem_torusDolbeaultClosed_iff L p₁ q₁ a.val).1 a.property
  cases q₂ with
  | zero =>
    rw [torusDolbeaultExact_zero] at hb
    have hb0 : b = 0 := (Submodule.mem_bot ℂ).1 hb
    subst hb0
    have hw0 : torusDolbeaultClosedWedge L p₁ q₁ p₂ 0 a 0 = 0 := by
      apply Subtype.ext
      change TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a.val 0) = 0
      have h0 : TorusSmoothForm.wedge L a.val (0 : TorusSmoothForm L (p₂ + 0)) = 0 := by
        simpa using TorusSmoothForm.wedge_smul_right L (0 : ℂ) a.val (0 : TorusSmoothForm L (p₂ + 0))
      rw [h0, map_zero]
    rw [hw0]
    exact Submodule.zero_mem _
  | succ q₂ =>
    obtain ⟨β, hβ_val⟩ := (mem_torusDolbeaultExact_succ_iff L p₂ q₂ b).1 hb
    let hdeg₀ : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂) :=
      Nat.add_add_add_comm p₁ q₁ p₂ q₂
    let γ_form : TorusSmoothForm L ((p₁ + p₂) + (q₁ + q₂)) :=
      ((-1 : ℂ) ^ (p₁ + q₁)) •
        TorusSmoothForm.castForm L hdeg₀ (TorusSmoothForm.wedge L a.val β.val)
    have hγ_pure : γ_form ∈ torusPureForms L (p₁ + p₂) :=
      (torusPureForms L (p₁ + p₂)).smul_mem _
        (TorusSmoothForm.castForm_mem_pure L hdeg₀
          (TorusSmoothForm.wedge_mem_pure L ha_pure β.property))
    apply (mem_torusDolbeaultExact_succ_iff L (p₁ + p₂) (q₁ + q₂) _).2
    refine ⟨⟨γ_form, hγ_pure⟩, ?_⟩
    dsimp only [γ_form, torusDolbeaultClosedWedge]
    have hlin : TorusDolbeault.dTypeMinus (p₁ + p₂)
        (((-1 : ℂ) ^ (p₁ + q₁)) •
          TorusSmoothForm.castForm L hdeg₀ (TorusSmoothForm.wedge L a.val β.val)) =
      ((-1 : ℂ) ^ (p₁ + q₁)) •
        TorusDolbeault.dTypeMinus (p₁ + p₂)
          (TorusSmoothForm.castForm L hdeg₀ (TorusSmoothForm.wedge L a.val β.val)) := by
      simpa only [TorusDolbeault.differentialOnForms_apply] using
        (TorusDolbeault.differentialOnForms (p₁ + p₂)).map_smul ((-1 : ℂ) ^ (p₁ + q₁))
          (TorusSmoothForm.castForm L hdeg₀ (TorusSmoothForm.wedge L a.val β.val))
    rw [hlin, TorusSmoothForm.dTypeMinus_castForm,
      TorusDolbeault.dTypeMinus_wedge L (Nat.le_add_right p₁ q₁) (Nat.le_add_right p₂ q₂)
        a.val ha_pure β.val β.property,
      ha_dbar, hβ_val]
    have h0a : TorusSmoothForm.wedge L (0 : TorusSmoothForm L (p₁ + q₁ + 1)) β.val = 0 := by
      simpa using TorusSmoothForm.wedge_smul_left L (0 : ℂ) (0 : TorusSmoothForm L (p₁ + q₁ + 1)) β.val
    rw [h0a, map_zero, zero_add, map_smul, smul_smul]
    have hsign : ((-1 : ℂ) ^ (p₁ + q₁)) * ((-1 : ℂ) ^ (p₁ + q₁)) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hsign, one_smul]
    apply TorusSmoothForm.ext_of_lift
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [TorusSmoothForm.lift_castForm_apply]
    rfl

private theorem torusDolbeaultClosedWedge_add_left (p₁ q₁ p₂ q₂ : ℕ)
    (a₁ a₂ : torusDolbeaultClosed L p₁ q₁) (b : torusDolbeaultClosed L p₂ q₂) :
    torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ (a₁ + a₂) b =
      torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a₁ b +
        torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a₂ b := by
  apply Subtype.ext
  change TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L (a₁.val + a₂.val) b.val) =
    TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a₁.val b.val) +
      TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a₂.val b.val)
  rw [TorusSmoothForm.wedge_add_left, map_add]

private theorem torusDolbeaultClosedWedge_add_right (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁) (b₁ b₂ : torusDolbeaultClosed L p₂ q₂) :
    torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a (b₁ + b₂) =
      torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b₁ +
        torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b₂ := by
  apply Subtype.ext
  change TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a.val (b₁.val + b₂.val)) =
    TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a.val b₁.val) +
      TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a.val b₂.val)
  rw [TorusSmoothForm.wedge_add_right, map_add]

private theorem torusDolbeaultClosedWedge_smul_left (p₁ q₁ p₂ q₂ : ℕ)
    (z : ℂ) (a : torusDolbeaultClosed L p₁ q₁) (b : torusDolbeaultClosed L p₂ q₂) :
    torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ (z • a) b =
      z • torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b := by
  apply Subtype.ext
  change TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L (z • a.val) b.val) =
    z • TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a.val b.val)
  rw [TorusSmoothForm.wedge_smul_left, map_smul]

private theorem torusDolbeaultClosedWedge_smul_right (p₁ q₁ p₂ q₂ : ℕ)
    (z : ℂ) (a : torusDolbeaultClosed L p₁ q₁) (b : torusDolbeaultClosed L p₂ q₂) :
    torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a (z • b) =
      z • torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b := by
  apply Subtype.ext
  change TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a.val (z • b.val)) =
    z • TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L a.val b.val)
  rw [TorusSmoothForm.wedge_smul_right, map_smul]

private def torusDolbeaultClosedWedgeRaw (p₁ q₁ p₂ q₂ : ℕ) :
    torusDolbeaultClosed L p₁ q₁ →ₗ[ℂ]
      torusDolbeaultClosed L p₂ q₂ →ₗ[ℂ]
        TorusDolbeaultCohomology L (p₁ + p₂) (q₁ + q₂) :=
  LinearMap.mk₂ ℂ
    (fun a b =>
      (torusDolbeaultExact L (p₁ + p₂) (q₁ + q₂)).mkQ
        (torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b))
    (fun a₁ a₂ b => by rw [torusDolbeaultClosedWedge_add_left, LinearMap.map_add])
    (fun z a b => by rw [torusDolbeaultClosedWedge_smul_left, LinearMap.map_smul])
    (fun a b₁ b₂ => by rw [torusDolbeaultClosedWedge_add_right, LinearMap.map_add])
    (fun z a b => by rw [torusDolbeaultClosedWedge_smul_right, LinearMap.map_smul])

private theorem torusDolbeaultWedgeRight_ker (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁) :
    torusDolbeaultExact L p₂ q₂ ≤ (torusDolbeaultClosedWedgeRaw L p₁ q₁ p₂ q₂ a).ker := by
  intro b hb
  rw [LinearMap.mem_ker]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (torusDolbeaultClosedWedge_mem_exact_right L p₁ q₁ p₂ q₂ a b hb)

private def torusDolbeaultWedgeRightFn (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁) :
    TorusDolbeaultCohomology L p₂ q₂ →ₗ[ℂ]
      TorusDolbeaultCohomology L (p₁ + p₂) (q₁ + q₂) :=
  Submodule.liftQ (torusDolbeaultExact L p₂ q₂)
    (torusDolbeaultClosedWedgeRaw L p₁ q₁ p₂ q₂ a)
    (torusDolbeaultWedgeRight_ker L p₁ q₁ p₂ q₂ a)

private theorem torusDolbeaultWedgeRightFn_mkQ (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁) (b : torusDolbeaultClosed L p₂ q₂) :
    torusDolbeaultWedgeRightFn L p₁ q₁ p₂ q₂ a ((torusDolbeaultExact L p₂ q₂).mkQ b) =
      (torusDolbeaultExact L (p₁ + p₂) (q₁ + q₂)).mkQ
        (torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b) := by
  unfold torusDolbeaultWedgeRightFn
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  rfl

private def torusDolbeaultWedgeRight (p₁ q₁ p₂ q₂ : ℕ) :
    torusDolbeaultClosed L p₁ q₁ →ₗ[ℂ]
      TorusDolbeaultCohomology L p₂ q₂ →ₗ[ℂ]
        TorusDolbeaultCohomology L (p₁ + p₂) (q₁ + q₂) where
  toFun := torusDolbeaultWedgeRightFn L p₁ q₁ p₂ q₂
  map_add' a₁ a₂ := by
    apply LinearMap.ext
    intro x
    obtain ⟨b, rfl⟩ := (torusDolbeaultExact L p₂ q₂).mkQ_surjective x
    rw [LinearMap.add_apply, torusDolbeaultWedgeRightFn_mkQ,
      torusDolbeaultWedgeRightFn_mkQ, torusDolbeaultWedgeRightFn_mkQ,
      torusDolbeaultClosedWedge_add_left, LinearMap.map_add]
  map_smul' z a := by
    apply LinearMap.ext
    intro x
    obtain ⟨b, rfl⟩ := (torusDolbeaultExact L p₂ q₂).mkQ_surjective x
    rw [LinearMap.smul_apply, RingHom.id_apply, torusDolbeaultWedgeRightFn_mkQ,
      torusDolbeaultWedgeRightFn_mkQ, torusDolbeaultClosedWedge_smul_left, LinearMap.map_smul]

private theorem torusDolbeaultWedge_ker (p₁ q₁ p₂ q₂ : ℕ) :
    torusDolbeaultExact L p₁ q₁ ≤ (torusDolbeaultWedgeRight L p₁ q₁ p₂ q₂).ker := by
  intro a ha
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro x
  obtain ⟨b, rfl⟩ := (torusDolbeaultExact L p₂ q₂).mkQ_surjective x
  change torusDolbeaultWedgeRightFn L p₁ q₁ p₂ q₂ a
      ((torusDolbeaultExact L p₂ q₂).mkQ b) = 0
  rw [torusDolbeaultWedgeRightFn_mkQ]
  exact (Submodule.Quotient.mk_eq_zero _).2
    (torusDolbeaultClosedWedge_mem_exact_left L p₁ q₁ p₂ q₂ a ha b)

/-- **Bigraded smooth Dolbeault exterior product** on `TorusDolbeaultCohomology L`, induced directly
from actual smooth differential forms via `TorusDolbeault.dTypeMinus_wedge`. -/
public def torusDolbeaultWedge (p₁ q₁ p₂ q₂ : ℕ) :
    TorusDolbeaultCohomology L p₁ q₁ →ₗ[ℂ]
      TorusDolbeaultCohomology L p₂ q₂ →ₗ[ℂ]
        TorusDolbeaultCohomology L (p₁ + p₂) (q₁ + q₂) :=
  Submodule.liftQ (torusDolbeaultExact L p₁ q₁)
    (torusDolbeaultWedgeRight L p₁ q₁ p₂ q₂)
    (torusDolbeaultWedge_ker L p₁ q₁ p₂ q₂)

@[simp]
public theorem torusDolbeaultWedge_mkQ (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁) (b : torusDolbeaultClosed L p₂ q₂) :
    torusDolbeaultWedge L p₁ q₁ p₂ q₂
        ((torusDolbeaultExact L p₁ q₁).mkQ a) ((torusDolbeaultExact L p₂ q₂).mkQ b) =
      (torusDolbeaultExact L (p₁ + p₂) (q₁ + q₂)).mkQ
        (torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b) := by
  unfold torusDolbeaultWedge
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  exact torusDolbeaultWedgeRightFn_mkQ L p₁ q₁ p₂ q₂ a b

/-- `torusDolbeaultWedge` agrees on translation-invariant classes with `pureCovectorWedge`. -/
@[simp]
public theorem torusDolbeaultWedge_class (p₁ q₁ p₂ q₂ : ℕ)
    (c₁ : torusPureCovectors (E := E) p₁ q₁) (c₂ : torusPureCovectors (E := E) p₂ q₂) :
    torusDolbeaultWedge L p₁ q₁ p₂ q₂
        (torusDolbeaultClass L p₁ q₁ c₁) (torusDolbeaultClass L p₂ q₂ c₂) =
      torusDolbeaultClass L (p₁ + p₂) (q₁ + q₂) (pureCovectorWedge p₁ q₁ p₂ q₂ c₁ c₂) := by
  rw [torusDolbeaultClass_eq_mkQ_constant L p₁ q₁ c₁
      (constant_pureCovector_mem_dolbeaultClosed L p₁ q₁ c₁),
    torusDolbeaultClass_eq_mkQ_constant L p₂ q₂ c₂
      (constant_pureCovector_mem_dolbeaultClosed L p₂ q₂ c₂),
    torusDolbeaultClass_eq_mkQ_constant L (p₁ + p₂) (q₁ + q₂) _
      (constant_pureCovector_mem_dolbeaultClosed L (p₁ + p₂) (q₁ + q₂)
        (pureCovectorWedge p₁ q₁ p₂ q₂ c₁ c₂)),
    torusDolbeaultWedge_mkQ]
  congr 1
  apply Subtype.ext
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change (TorusSmoothForm.castForm L _ (TorusSmoothForm.wedge L
      (TorusSmoothForm.constant L _ c₁.val) (TorusSmoothForm.constant L _ c₂.val))).lift x v =
    (TorusSmoothForm.constant L _ (pureCovectorWedge p₁ q₁ p₂ q₂ c₁ c₂).val).lift x v
  rw [TorusSmoothForm.lift_castForm_apply, TorusSmoothForm.wedge_constant,
    TorusSmoothForm.lift_constant, TorusSmoothForm.lift_constant, pureCovectorWedge_apply]

end FiniteDimWedge
end BigradedWedge

end
end TruthMines.Core.Geometry.Hodge
