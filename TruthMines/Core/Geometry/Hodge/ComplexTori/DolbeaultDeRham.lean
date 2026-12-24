module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Dolbeault
public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeDecomposition
public import TruthMines.Core.Geometry.Hodge.HodgeCovectorWedge
public import TruthMines.Core.Geometry.Hodge.Semiregularity.TorusComparison
public import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRhamCup
import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultHomotopy
import TruthMines.Core.Geometry.Hodge.ComplexTori.TopIntegration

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
  rw [hsub_val, TorusIntegration.formCoeff_mean_sub, TorusDolbeaultFourier.formCoeff_constant_zero] at hf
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
    ← TorusIntegration.mean_mkQ_eq_invariant L b a_dR,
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
    ← TorusIntegration.mean_mkQ_eq_invariant L b ⟨η, (LinearMap.mem_ker).2 hclosed⟩]
  rfl

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
/-- Degree-equality transport on `torusPureClasses`. -/
@[expose]
public def pureClassesCastEquiv {k₁ k₂ : ℕ} (hk : k₁ = k₂) (p : ℕ) :
    ↥(torusPureClasses (k := k₁) L p) ≃ₗ[ℂ] ↥(torusPureClasses (k := k₂) L p) := by
  subst hk
  exact LinearEquiv.refl ℂ _

omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
@[simp]
public theorem pureClassesCastEquiv_val {k₁ k₂ : ℕ} (hk : k₁ = k₂) (p : ℕ)
    (x : ↥(torusPureClasses (k := k₁) L p)) :
    (pureClassesCastEquiv L hk p x).val = cast (congrArg (TorusDeRhamCohomology L) hk) x.val := by
  subst hk
  rfl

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

/-- Evaluation of `torusDolbeaultHodgeDecomposition` on a single `(p, k - p)` summand. -/
@[simp]
public theorem torusDolbeaultHodgeDecomposition_lof (k : ℕ) (p : Fin (k + 1))
    (α : TorusDolbeaultCohomology L p.val (k - p.val)) :
    torusDolbeaultHodgeDecomposition L k
        (DirectSum.lof ℂ (Fin (k + 1))
          (fun i : Fin (k + 1) => TorusDolbeaultCohomology L i.val (k - i.val)) p α) =
      (pureClassesCastEquiv L (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) p.val
        (torusDolbeaultDeRhamEquiv L p.val (k - p.val) α)).val := by
  unfold torusDolbeaultHodgeDecomposition
  change (torusHodgeDecomposition L k)
    ((DirectSum.toModule ℂ (Fin (k + 1))
      (⨁ i : Fin (k + 1), ↥(torusPureClasses (k := k) L i.val)) fun i =>
        (DirectSum.lof ℂ (Fin (k + 1))
          (fun j : Fin (k + 1) => ↥(torusPureClasses (k := k) L j.val)) i).comp
          ((torusDolbeaultDeRhamEquiv L i.val (k - i.val)).trans
            (pureClassesCastEquiv L (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)) i.val)).toLinearMap)
      (DirectSum.lof ℂ (Fin (k + 1))
        (fun j : Fin (k + 1) => TorusDolbeaultCohomology L j.val (k - j.val)) p α)) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact torusHodgeDecomposition_lof L k p _

/-- Evaluation of `torusDolbeaultHodgeDecomposition` directly on a `d`-closed smooth pure
`(p, k - p)`-form `η : TorusSmoothForm L (p.val + (k - p.val))`. -/
public theorem torusDolbeaultHodgeDecomposition_lof_of_closed (k : ℕ) (p : Fin (k + 1))
    (η : TorusSmoothForm L (p.val + (k - p.val))) (hpure : η ∈ torusPureForms L p.val)
    (hclosed : TorusSmoothForm.exteriorD L (p.val + (k - p.val)) η = 0) :
    torusDolbeaultHodgeDecomposition L k
        (DirectSum.lof ℂ (Fin (k + 1))
          (fun i : Fin (k + 1) => TorusDolbeaultCohomology L i.val (k - i.val)) p
          ((torusDolbeaultExact L p.val (k - p.val)).mkQ
            (torusClosedPureToDolbeault L p.val (k - p.val) η hpure hclosed))) =
      cast (congrArg (TorusDeRhamCohomology L) (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)))
        ((torusExactForms L (p.val + (k - p.val))).mkQ ⟨η, (LinearMap.mem_ker).2 hclosed⟩) := by
  rw [torusDolbeaultHodgeDecomposition_lof, pureClassesCastEquiv_val,
    torusDolbeaultDeRhamEquiv_mkQ_of_closed L p.val (k - p.val) η hpure hclosed]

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

section SmoothEquivBridge

attribute [local instance] torusChartedSpace torus_isRealManifold

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- `Semiregularity.Torus.smoothEquiv` intertwines `SmoothForm.wedge` with
`TorusSmoothForm.wedge`. -/
public theorem TorusSmoothForm.smoothEquiv_wedge {k l : ℕ}
    (a : SmoothForm E (ComplexTorus L) k) (b : SmoothForm E (ComplexTorus L) l) :
    Semiregularity.Torus.smoothEquiv L (k + l) (a.wedge b) =
      TorusSmoothForm.wedge L
        (Semiregularity.Torus.smoothEquiv L k a)
        (Semiregularity.Torus.smoothEquiv L l b) := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  rw [TorusSmoothForm.lift_wedge, TorusSmoothForm.lift_apply,
    TorusSmoothForm.lift_apply, TorusSmoothForm.lift_apply]
  exact SmoothForm.wedge_field a b (QuotientAddGroup.mk x)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Inverse form of `TorusSmoothForm.smoothEquiv_wedge`. -/
public theorem TorusSmoothForm.smoothEquiv_symm_wedge {k l : ℕ}
    (a : TorusSmoothForm L k) (b : TorusSmoothForm L l) :
    ((Semiregularity.Torus.smoothEquiv L k).symm a).wedge
        ((Semiregularity.Torus.smoothEquiv L l).symm b) =
      (Semiregularity.Torus.smoothEquiv L (k + l)).symm (TorusSmoothForm.wedge L a b) := by
  apply (Semiregularity.Torus.smoothEquiv L (k + l)).injective
  rw [AddEquiv.apply_symm_apply, TorusSmoothForm.smoothEquiv_wedge,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end SmoothEquivBridge

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Associativity of `TorusSmoothForm.wedge`. -/
public theorem TorusSmoothForm.wedge_assoc {k l m : ℕ}
    (a : TorusSmoothForm L k) (b : TorusSmoothForm L l) (c : TorusSmoothForm L m) :
    TorusSmoothForm.castForm L (Nat.add_assoc k l m)
        (TorusSmoothForm.wedge L (TorusSmoothForm.wedge L a b) c) =
      TorusSmoothForm.wedge L a (TorusSmoothForm.wedge L b c) := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [TorusSmoothForm.lift_castForm_apply, TorusSmoothForm.lift_wedge]
  exact wedgeCovector_assoc_eval (a.lift x) (b.lift x) (c.lift x) v

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Graded commutativity of `TorusSmoothForm.wedge`. -/
public theorem TorusSmoothForm.wedge_swap {k l : ℕ}
    (a : TorusSmoothForm L k) (b : TorusSmoothForm L l) :
    TorusSmoothForm.castForm L (Nat.add_comm l k) (TorusSmoothForm.wedge L b a) =
      ((-1 : ℂ) ^ (k * l)) • TorusSmoothForm.wedge L a b := by
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [TorusSmoothForm.lift_castForm_apply, TorusSmoothForm.lift_wedge,
    TorusSmoothForm.lift_smul, Pi.smul_apply]
  rw [wedgeCovector_swap_eval (a.lift x) (b.lift x) v, Complex.real_smul]
  push_cast
  rfl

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
@[expose]
public def torusDolbeaultClosedWedge (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁) (b : torusDolbeaultClosed L p₂ q₂) :
    torusDolbeaultClosed L (p₁ + p₂) (q₁ + q₂) :=
  ⟨TorusSmoothForm.castForm L (Nat.add_add_add_comm p₁ q₁ p₂ q₂)
      (TorusSmoothForm.wedge L a.val b.val), by
    obtain ⟨ha_pure, ha_dbar⟩ := (mem_torusDolbeaultClosed_iff L p₁ q₁ a.val).1 a.property
    obtain ⟨hb_pure, hb_dbar⟩ := (mem_torusDolbeaultClosed_iff L p₂ q₂ b.val).1 b.property
    let hdeg : (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂) :=
      Nat.add_add_add_comm p₁ q₁ p₂ q₂
    refine (mem_torusDolbeaultClosed_iff L (p₁ + p₂) (q₁ + q₂) _).2 ⟨?_, ?_⟩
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
      rw [h0a, h0b, map_zero, map_zero, smul_zero, add_zero, map_zero]⟩

/-- Underlying smooth form of `torusDolbeaultClosedWedge`. -/
@[simp]
public theorem torusDolbeaultClosedWedge_val (p₁ q₁ p₂ q₂ : ℕ)
    (a : torusDolbeaultClosed L p₁ q₁) (b : torusDolbeaultClosed L p₂ q₂) :
    (torusDolbeaultClosedWedge L p₁ q₁ p₂ q₂ a b).val =
      TorusSmoothForm.castForm L (Nat.add_add_add_comm p₁ q₁ p₂ q₂)
        (TorusSmoothForm.wedge L a.val b.val) :=
  rfl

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

/-- Bidegree-equality transport on `TorusDolbeaultCohomology L`. -/
@[expose]
public def torusDolbeaultCastEquiv {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    TorusDolbeaultCohomology L p₁ q₁ ≃ₗ[ℂ] TorusDolbeaultCohomology L p₂ q₂ := by
  subst hp; subst hq
  exact LinearEquiv.refl ℂ _

omit [FiniteDimensional ℝ E] in
public theorem torusDolbeaultCastEquiv_mkQ {p₁ p₂ q₁ q₂ : ℕ} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (a : torusDolbeaultClosed L p₁ q₁) :
    torusDolbeaultCastEquiv L hp hq ((torusDolbeaultExact L p₁ q₁).mkQ a) =
      (torusDolbeaultExact L p₂ q₂).mkQ
        ⟨TorusSmoothForm.castForm L (by omega) a.val, by
          subst hp; subst hq
          exact a.property⟩ := by
  subst hp; subst hq
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem wedgeCovector_lift_castForm_left {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    (u : TorusSmoothForm L m₁) (w : TorusSmoothForm L n) (x : E) (z : Fin (m₂ + n) → E) :
    wedgeCovector ((TorusSmoothForm.castForm L h u).lift x) (w.lift x) z =
      wedgeCovector (u.lift x) (w.lift x) (z ∘ finCongr (congrArg (· + n) h)) := by
  cases h
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem wedgeCovector_lift_castForm_right {m n₁ n₂ : ℕ} (h : n₁ = n₂)
    (u : TorusSmoothForm L m) (w : TorusSmoothForm L n₁) (x : E) (z : Fin (m + n₂) → E) :
    wedgeCovector (u.lift x) ((TorusSmoothForm.castForm L h w).lift x) z =
      wedgeCovector (u.lift x) (w.lift x) (z ∘ finCongr (congrArg (m + ·) h)) := by
  cases h
  rfl

/-- Associativity of `torusDolbeaultWedge` on `TorusDolbeaultCohomology L`. -/
public theorem torusDolbeaultWedge_assoc (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ)
    (α : TorusDolbeaultCohomology L p₁ q₁)
    (β : TorusDolbeaultCohomology L p₂ q₂)
    (γ : TorusDolbeaultCohomology L p₃ q₃) :
    torusDolbeaultCastEquiv L (Nat.add_assoc p₁ p₂ p₃) (Nat.add_assoc q₁ q₂ q₃)
        (torusDolbeaultWedge L (p₁ + p₂) (q₁ + q₂) p₃ q₃
          (torusDolbeaultWedge L p₁ q₁ p₂ q₂ α β) γ) =
      torusDolbeaultWedge L p₁ q₁ (p₂ + p₃) (q₂ + q₃)
        α (torusDolbeaultWedge L p₂ q₂ p₃ q₃ β γ) := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p₁ q₁).mkQ_surjective α
  obtain ⟨b, rfl⟩ := (torusDolbeaultExact L p₂ q₂).mkQ_surjective β
  obtain ⟨c, rfl⟩ := (torusDolbeaultExact L p₃ q₃).mkQ_surjective γ
  rw [torusDolbeaultWedge_mkQ, torusDolbeaultWedge_mkQ, torusDolbeaultWedge_mkQ,
    torusDolbeaultWedge_mkQ, torusDolbeaultCastEquiv_mkQ]
  congr 1
  apply Subtype.ext
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [torusDolbeaultClosedWedge_val, TorusSmoothForm.lift_castForm_apply,
    TorusSmoothForm.lift_wedge,
    wedgeCovector_lift_castForm_left, wedgeCovector_lift_castForm_right]
  have hassoc := wedgeCovector_assoc_eval (a.val.lift x) (b.val.lift x) (c.val.lift x)
    (v ∘ finCongr (by omega : (p₁ + q₁) + ((p₂ + q₂) + (p₃ + q₃)) =
      p₁ + (p₂ + p₃) + (q₁ + (q₂ + q₃))))
  have hv₁ :
      (((v ∘ finCongr (by omega : ((p₁ + p₂) + p₃) + ((q₁ + q₂) + q₃) =
          p₁ + (p₂ + p₃) + (q₁ + (q₂ + q₃)))) ∘
        finCongr (Nat.add_add_add_comm (p₁ + p₂) (q₁ + q₂) p₃ q₃)) ∘
        finCongr (congrArg (· + (p₃ + q₃)) (Nat.add_add_add_comm p₁ q₁ p₂ q₂))) =
      (v ∘ finCongr (by omega : (p₁ + q₁) + ((p₂ + q₂) + (p₃ + q₃)) =
          p₁ + (p₂ + p₃) + (q₁ + (q₂ + q₃)))) ∘
        finCongr (Nat.add_assoc (p₁ + q₁) (p₂ + q₂) (p₃ + q₃)) := by
    funext i; apply congrArg v; ext; rfl
  have hv₂ :
      ((v ∘ finCongr (Nat.add_add_add_comm p₁ q₁ (p₂ + p₃) (q₂ + q₃))) ∘
        finCongr (congrArg ((p₁ + q₁) + ·) (Nat.add_add_add_comm p₂ q₂ p₃ q₃))) =
      v ∘ finCongr (by omega : (p₁ + q₁) + ((p₂ + q₂) + (p₃ + q₃)) =
          p₁ + (p₂ + p₃) + (q₁ + (q₂ + q₃))) := by
    funext i; apply congrArg v; ext; rfl
  rw [hv₁, hv₂]
  exact hassoc

/-- Graded commutativity of `torusDolbeaultWedge` on `TorusDolbeaultCohomology L`. -/
public theorem torusDolbeaultWedge_swap (p₁ q₁ p₂ q₂ : ℕ)
    (α : TorusDolbeaultCohomology L p₁ q₁)
    (β : TorusDolbeaultCohomology L p₂ q₂) :
    torusDolbeaultCastEquiv L (Nat.add_comm p₂ p₁) (Nat.add_comm q₂ q₁)
        (torusDolbeaultWedge L p₂ q₂ p₁ q₁ β α) =
      ((-1 : ℂ) ^ ((p₁ + q₁) * (p₂ + q₂))) • torusDolbeaultWedge L p₁ q₁ p₂ q₂ α β := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p₁ q₁).mkQ_surjective α
  obtain ⟨b, rfl⟩ := (torusDolbeaultExact L p₂ q₂).mkQ_surjective β
  rw [torusDolbeaultWedge_mkQ, torusDolbeaultWedge_mkQ, torusDolbeaultCastEquiv_mkQ,
    ← LinearMap.map_smul]
  congr 1
  apply Subtype.ext
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [torusDolbeaultClosedWedge_val, Submodule.coe_smul, TorusSmoothForm.lift_castForm_apply,
    TorusSmoothForm.lift_wedge, TorusSmoothForm.lift_smul, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hswap := wedgeCovector_swap_eval (a.val.lift x) (b.val.lift x)
    (v ∘ finCongr (Nat.add_add_add_comm p₁ q₁ p₂ q₂))
  have hv :
      ((v ∘ finCongr (by omega : p₂ + p₁ + (q₂ + q₁) = p₁ + p₂ + (q₁ + q₂))) ∘
        finCongr (Nat.add_add_add_comm p₂ q₂ p₁ q₁)) =
      (v ∘ finCongr (Nat.add_add_add_comm p₁ q₁ p₂ q₂)) ∘
        finCongr (Nat.add_comm (p₂ + q₂) (p₁ + q₁)) := by
    funext i
    apply congrArg v
    ext
    rfl
  rw [hv, hswap, Complex.real_smul]
  push_cast
  rfl

/-- Constant unit `(0, 0)` covector `1` in `torusPureCovectors 0 0`. -/
@[expose]
public def torusPureUnitCovector : torusPureCovectors (E := E) 0 0 :=
  ⟨ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ), by
    rw [mem_torusPureCovectors_iff]
    ext v
    rw [K_apply]
    simp [weight]⟩

/-- Unit `(0, 0)` Dolbeault cohomology class `[1]_{∂̄}`. -/
@[expose]
public def torusDolbeaultUnit : TorusDolbeaultCohomology L 0 0 :=
  torusDolbeaultClass L 0 0 torusPureUnitCovector

/-- Left unit law for `torusDolbeaultWedge`. -/
public theorem torusDolbeaultWedge_one_left (p q : ℕ)
    (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultCastEquiv L (Nat.zero_add p) (Nat.zero_add q)
        (torusDolbeaultWedge L 0 0 p q (torusDolbeaultUnit L) α) = α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultUnit,
    torusDolbeaultClass_eq_mkQ_constant L 0 0 torusPureUnitCovector
      (constant_pureCovector_mem_dolbeaultClosed L 0 0 torusPureUnitCovector),
    torusDolbeaultWedge_mkQ, torusDolbeaultCastEquiv_mkQ]
  congr 1
  apply Subtype.ext
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [torusDolbeaultClosedWedge_val, TorusSmoothForm.lift_castForm_apply,
    TorusSmoothForm.lift_wedge, TorusSmoothForm.lift_constant]
  have h1 := wedgeCovector_degreeZero_eval torusPureUnitCovector.val (a.val.lift x) v
  have hv : ((v ∘ finCongr (by omega : 0 + p + (0 + q) = p + q)) ∘
      finCongr (Nat.add_add_add_comm 0 0 p q)) =
      v ∘ finCongr (Nat.zero_add (p + q)) := by
    funext i
    apply congrArg v
    ext
    rfl
  rw [hv, h1]
  change (1 : ℂ) * a.val.lift x v = a.val.lift x v
  exact one_mul _

/-- Right unit law for `torusDolbeaultWedge`. -/
public theorem torusDolbeaultWedge_one_right (p q : ℕ)
    (α : TorusDolbeaultCohomology L p q) :
    torusDolbeaultWedge L p q 0 0 α (torusDolbeaultUnit L) = α := by
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective α
  rw [torusDolbeaultUnit,
    torusDolbeaultClass_eq_mkQ_constant L 0 0 torusPureUnitCovector
      (constant_pureCovector_mem_dolbeaultClosed L 0 0 torusPureUnitCovector),
    torusDolbeaultWedge_mkQ]
  congr 1
  apply Subtype.ext
  apply TorusSmoothForm.ext_of_lift
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [torusDolbeaultClosedWedge_val, TorusSmoothForm.lift_castForm_apply,
    TorusSmoothForm.lift_wedge, TorusSmoothForm.lift_constant]
  have hswap := wedgeCovector_swap_eval torusPureUnitCovector.val (a.val.lift x)
    (v ∘ finCongr (Nat.zero_add (p + q)))
  have hv :
      (v ∘ finCongr (Nat.add_add_add_comm p q 0 0)) =
        (v ∘ finCongr (Nat.zero_add (p + q))) ∘ finCongr (Nat.add_comm (p + q) 0) := by
    funext i; apply congrArg v; ext; rfl
  rw [hv, hswap, Nat.zero_mul, pow_zero, one_smul, wedgeCovector_degreeZero_eval]
  change (1 : ℂ) * a.val.lift x v = a.val.lift x v
  exact one_mul _

section TorusDeRhamCup

/-- Closed smooth de Rham wedge on `torusClosedForms L`. -/
@[expose]
public def torusClosedWedge (k l : ℕ)
    (a : torusClosedForms L k) (b : torusClosedForms L l) :
    torusClosedForms L (k + l) :=
  ⟨TorusSmoothForm.wedge L a.val b.val, (LinearMap.mem_ker).2 (by
    have ha : TorusSmoothForm.exteriorD L k a.val = 0 := a.property
    have hb : TorusSmoothForm.exteriorD L l b.val = 0 := b.property
    rw [TorusSmoothForm.exteriorD_wedge, ha, hb]
    have h0a : TorusSmoothForm.wedge L (0 : TorusSmoothForm L (k + 1)) b.val = 0 := by
      simpa using TorusSmoothForm.wedge_smul_left L (0 : ℂ) (0 : TorusSmoothForm L (k + 1)) b.val
    have h0b : TorusSmoothForm.wedge L a.val (0 : TorusSmoothForm L (l + 1)) = 0 := by
      simpa using TorusSmoothForm.wedge_smul_right L (0 : ℂ) a.val (0 : TorusSmoothForm L (l + 1))
    rw [h0a, h0b, map_zero, map_zero, smul_zero, add_zero])⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusClosedWedge_val (k l : ℕ)
    (a : torusClosedForms L k) (b : torusClosedForms L l) :
    (torusClosedWedge L k l a b).val = TorusSmoothForm.wedge L a.val b.val :=
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem mem_torusExactForms_of_cast {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (a : torusClosedForms L k₁) :
    (⟨TorusSmoothForm.castForm L h a.val, by
      subst h; exact a.property⟩ : torusClosedForms L k₂) ∈
      torusExactForms L k₂ ↔ a ∈ torusExactForms L k₁ := by
  subst h
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem torusClosedWedge_mem_exact_left (k l : ℕ)
    (a : torusClosedForms L k) (ha : a ∈ torusExactForms L k)
    (b : torusClosedForms L l) :
    torusClosedWedge L k l a b ∈ torusExactForms L (k + l) := by
  have hb : TorusSmoothForm.exteriorD L l b.val = 0 := b.property
  cases k with
  | zero =>
    rw [torusExactForms_zero] at ha
    have ha0 : a = 0 := (Submodule.mem_bot ℂ).1 ha
    subst ha0
    have hw0 : torusClosedWedge L 0 l 0 b = 0 := by
      apply Subtype.ext
      change TorusSmoothForm.wedge L 0 b.val = 0
      simpa using TorusSmoothForm.wedge_smul_left L (0 : ℂ) (0 : TorusSmoothForm L 0) b.val
    rw [hw0]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨u, hu⟩ := (mem_torusExactForms_succ_iff L a).1 ha
    let hdeg : (k + 1) + l = (k + l) + 1 := Nat.add_right_comm k 1 l
    apply (mem_torusExactForms_of_cast L hdeg (torusClosedWedge L (k + 1) l a b)).1
    apply (mem_torusExactForms_succ_iff L _).2
    refine ⟨TorusSmoothForm.wedge L u b.val, ?_⟩
    rw [TorusSmoothForm.exteriorD_wedge, hu, hb]
    have h0b : TorusSmoothForm.wedge L u (0 : TorusSmoothForm L (l + 1)) = 0 := by
      simpa using TorusSmoothForm.wedge_smul_right L (0 : ℂ) u (0 : TorusSmoothForm L (l + 1))
    rw [h0b, map_zero, smul_zero, add_zero]
    rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem torusClosedWedge_mem_exact_right (k l : ℕ)
    (a : torusClosedForms L k)
    (b : torusClosedForms L l) (hb : b ∈ torusExactForms L l) :
    torusClosedWedge L k l a b ∈ torusExactForms L (k + l) := by
  have ha : TorusSmoothForm.exteriorD L k a.val = 0 := a.property
  cases l with
  | zero =>
    rw [torusExactForms_zero] at hb
    have hb0 : b = 0 := (Submodule.mem_bot ℂ).1 hb
    subst hb0
    have hw0 : torusClosedWedge L k 0 a 0 = 0 := by
      apply Subtype.ext
      change TorusSmoothForm.wedge L a.val 0 = 0
      simpa using TorusSmoothForm.wedge_smul_right L (0 : ℂ) a.val (0 : TorusSmoothForm L 0)
    rw [hw0]
    exact Submodule.zero_mem _
  | succ l =>
    obtain ⟨u, hu⟩ := (mem_torusExactForms_succ_iff L b).1 hb
    apply (mem_torusExactForms_succ_iff L (torusClosedWedge L k (l + 1) a b)).2
    refine ⟨((-1 : ℂ) ^ k) • TorusSmoothForm.wedge L a.val u, ?_⟩
    change TorusSmoothForm.exteriorD L (k + l) (((-1 : ℂ) ^ k) • TorusSmoothForm.wedge L a.val u) = _
    rw [map_smul, TorusSmoothForm.exteriorD_wedge, ha, hu]
    have h0a : TorusSmoothForm.wedge L (0 : TorusSmoothForm L (k + 1)) u = 0 := by
      simpa using TorusSmoothForm.wedge_smul_left L (0 : ℂ) (0 : TorusSmoothForm L (k + 1)) u
    rw [h0a, map_zero, zero_add, smul_smul]
    have hsign : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hsign, one_smul]
    apply TorusSmoothForm.ext_of_lift
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [torusClosedWedge_val, TorusSmoothForm.lift_castForm_apply]
    rfl

private def torusClosedWedgeRaw (k l : ℕ) :
    torusClosedForms L k →ₗ[ℂ] torusClosedForms L l →ₗ[ℂ] TorusDeRhamCohomology L (k + l) :=
  LinearMap.mk₂ ℂ
    (fun a b => (torusExactForms L (k + l)).mkQ (torusClosedWedge L k l a b))
    (fun a₁ a₂ b => by
      rw [← LinearMap.map_add]; congr 1; apply Subtype.ext; exact TorusSmoothForm.wedge_add_left L _ _ _)
    (fun z a b => by
      rw [← LinearMap.map_smul]; congr 1; apply Subtype.ext; exact TorusSmoothForm.wedge_smul_left L _ _ _)
    (fun a b₁ b₂ => by
      rw [← LinearMap.map_add]; congr 1; apply Subtype.ext; exact TorusSmoothForm.wedge_add_right L _ _ _)
    (fun z a b => by
      rw [← LinearMap.map_smul]; congr 1; apply Subtype.ext; exact TorusSmoothForm.wedge_smul_right L _ _ _)

private def torusDeRhamCupRightFn (k l : ℕ) (a : torusClosedForms L k) :
    TorusDeRhamCohomology L l →ₗ[ℂ] TorusDeRhamCohomology L (k + l) :=
  Submodule.liftQ (torusExactForms L l) (torusClosedWedgeRaw L k l a) fun b hb =>
    (LinearMap.mem_ker).2 ((Submodule.Quotient.mk_eq_zero _).2
      (torusClosedWedge_mem_exact_right L k l a b hb))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem torusDeRhamCupRightFn_mkQ (k l : ℕ)
    (a : torusClosedForms L k) (b : torusClosedForms L l) :
    torusDeRhamCupRightFn L k l a ((torusExactForms L l).mkQ b) =
      (torusExactForms L (k + l)).mkQ (torusClosedWedge L k l a b) := by
  unfold torusDeRhamCupRightFn
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  rfl

private def torusDeRhamCupRight (k l : ℕ) :
    torusClosedForms L k →ₗ[ℂ] TorusDeRhamCohomology L l →ₗ[ℂ] TorusDeRhamCohomology L (k + l) where
  toFun := torusDeRhamCupRightFn L k l
  map_add' a₁ a₂ := by
    apply LinearMap.ext; intro y
    obtain ⟨b, rfl⟩ := (torusExactForms L l).mkQ_surjective y
    rw [LinearMap.add_apply, torusDeRhamCupRightFn_mkQ,
      torusDeRhamCupRightFn_mkQ, torusDeRhamCupRightFn_mkQ, ← LinearMap.map_add]
    congr 1; apply Subtype.ext; exact TorusSmoothForm.wedge_add_left L _ _ _
  map_smul' z a := by
    apply LinearMap.ext; intro y
    obtain ⟨b, rfl⟩ := (torusExactForms L l).mkQ_surjective y
    rw [LinearMap.smul_apply, RingHom.id_apply, torusDeRhamCupRightFn_mkQ,
      torusDeRhamCupRightFn_mkQ, ← LinearMap.map_smul]
    congr 1; apply Subtype.ext; exact TorusSmoothForm.wedge_smul_left L _ _ _

/-- **`ℂ`-linear de Rham cup product** on `TorusDeRhamCohomology L`, descended directly from
`TorusSmoothForm.wedge`. -/
public def torusDeRhamCup (k l : ℕ) :
    TorusDeRhamCohomology L k →ₗ[ℂ]
      TorusDeRhamCohomology L l →ₗ[ℂ]
        TorusDeRhamCohomology L (k + l) :=
  Submodule.liftQ (torusExactForms L k) (torusDeRhamCupRight L k l) fun a ha => by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro y
    obtain ⟨b, rfl⟩ := (torusExactForms L l).mkQ_surjective y
    change torusDeRhamCupRightFn L k l a ((torusExactForms L l).mkQ b) = 0
    rw [torusDeRhamCupRightFn_mkQ]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (torusClosedWedge_mem_exact_left L k l a ha b)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusDeRhamCup_mkQ (k l : ℕ)
    (a : torusClosedForms L k) (b : torusClosedForms L l) :
    torusDeRhamCup L k l ((torusExactForms L k).mkQ a) ((torusExactForms L l).mkQ b) =
      (torusExactForms L (k + l)).mkQ (torusClosedWedge L k l a b) := by
  unfold torusDeRhamCup
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  exact torusDeRhamCupRightFn_mkQ L k l a b

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
@[simp]
public theorem torusDeRhamCup_class (k l : ℕ) (c₁ : Alt k E) (c₂ : Alt l E) :
    torusDeRhamCup L k l (torusDeRhamClass L k c₁) (torusDeRhamClass L l c₂) =
      torusDeRhamClass L (k + l) (wedgeCovector c₁ c₂) := by
  rw [torusDeRhamClass_eq_mkQ_constant, torusDeRhamClass_eq_mkQ_constant,
    torusDeRhamClass_eq_mkQ_constant, torusDeRhamCup_mkQ]
  congr 1
  apply Subtype.ext
  exact TorusSmoothForm.wedge_constant L c₁ c₂

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
@[simp]
public theorem cast_torusDeRhamClass {k₁ k₂ : ℕ} (hk : k₁ = k₂) (c : Alt k₁ E) :
    cast (congrArg (TorusDeRhamCohomology L) hk) (torusDeRhamClass L k₁ c) =
      torusDeRhamClass L k₂ (cast (congrArg (fun n => Alt n E) hk) c) := by
  cases hk
  rfl

/-- **`torusDolbeaultDeRhamEquiv` intertwines `torusDolbeaultWedge` with `torusDeRhamCup`**. -/
public theorem torusDolbeaultDeRhamEquiv_wedge [IsZLattice ℝ L] (p₁ q₁ p₂ q₂ : ℕ)
    (α : TorusDolbeaultCohomology L p₁ q₁) (β : TorusDolbeaultCohomology L p₂ q₂) :
    (torusDolbeaultDeRhamEquiv L (p₁ + p₂) (q₁ + q₂)
        (torusDolbeaultWedge L p₁ q₁ p₂ q₂ α β)).val =
      cast (congrArg (TorusDeRhamCohomology L) (Nat.add_add_add_comm p₁ q₁ p₂ q₂))
        (torusDeRhamCup L (p₁ + q₁) (p₂ + q₂)
          (torusDolbeaultDeRhamEquiv L p₁ q₁ α).val
          (torusDolbeaultDeRhamEquiv L p₂ q₂ β).val) := by
  obtain ⟨c₁, rfl⟩ := (torusDolbeaultEquiv L p₁ q₁).surjective α
  obtain ⟨c₂, rfl⟩ := (torusDolbeaultEquiv L p₂ q₂).surjective β
  have h₁ : torusDolbeaultEquiv L p₁ q₁ c₁ = torusDolbeaultClass L p₁ q₁ c₁ :=
    torusDolbeaultEquiv_apply L p₁ q₁ c₁
  have h₂ : torusDolbeaultEquiv L p₂ q₂ c₂ = torusDolbeaultClass L p₂ q₂ c₂ :=
    torusDolbeaultEquiv_apply L p₂ q₂ c₂
  rw [h₁, h₂,
    torusDolbeaultWedge_class,
    torusDolbeaultDeRhamEquiv_class,
    torusDolbeaultDeRhamEquiv_class,
    torusDolbeaultDeRhamEquiv_class,
    torusDeRhamEquiv_apply, torusDeRhamEquiv_apply, torusDeRhamEquiv_apply,
    torusDeRhamCup_class, cast_torusDeRhamClass L (Nat.add_add_add_comm p₁ q₁ p₂ q₂)]
  rfl

end TorusDeRhamCup

end FiniteDimWedge
end BigradedWedge

end
end TruthMines.Core.Geometry.Hodge
