module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultDifferential
public import TruthMines.Core.Geometry.Hodge.ComplexTori.FourierSynthesis
import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultHomotopy
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Smooth Dolbeault cohomology of a compact complex torus

For a full discrete lattice the classical theorem, e.g. Mumford, *Abelian
Varieties*, Ch. I §1(E), computes the cohomology of the native smooth
Dolbeault complex by invariant forms. This module defines the actual
quotient, exhibits the constant representative of every class by a smooth
Fourier contraction, and proves that these representatives are unique.
No singular, sheaf, or algebraic comparison is asserted.
-/

namespace TruthMines.Core.Geometry.Hodge

open TorusHodge TorusHodge.Spectral

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]
variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- Smooth Dolbeault cycles: actual pure forms annihilated by the projected derivative.
The intersection lives directly in the smooth forms, as does the de Rham kernel. -/
@[expose]
public def torusDolbeaultClosed (p q : ℕ) : Submodule ℂ (TorusSmoothForm L (p+q)) :=
  torusPureForms L p ⊓ (TorusDolbeault.differentialOnForms p).ker

/-- The natural additive group of cycles, using the group of actual smooth forms. -/
public instance torusDolbeaultClosedAddCommGroup (p q : ℕ) :
    AddCommGroup (torusDolbeaultClosed L p q) :=
  letI : AddCommGroup (TorusSmoothForm L (p+q)) := (torusSmoothForms L (p+q)).addCommGroup
  Submodule.addCommGroup (torusDolbeaultClosed L p q)

/-- Native characterization of a closed form in the smooth Dolbeault complex. -/
public theorem mem_torusDolbeaultClosed_iff (p q : ℕ) (a : TorusSmoothForm L (p+q)) :
    a ∈ torusDolbeaultClosed L p q ↔ a ∈ torusPureForms L p ∧ TorusDolbeault.dTypeMinus p a = 0 := by
  unfold torusDolbeaultClosed
  rw [Submodule.mem_inf, LinearMap.mem_ker, TorusDolbeault.differentialOnForms_apply]

@[expose]
public def dolbeaultIncoming (p q : ℕ) :
    torusPureForms (k := p+q) L p →ₗ[ℂ] torusDolbeaultClosed L p (q+1) :=
  ((torusPureForms L p).subtype.comp (TorusDolbeault.differential p q)).codRestrict _
    (fun a => (mem_torusDolbeaultClosed_iff L p (q+1) _).2
      ⟨(TorusDolbeault.differential p q a).property, by
        have h := congrArg Subtype.val (TorusDolbeault.differential_squared p q a)
        rw [TorusDolbeault.differential_val] at h
        exact h⟩)

/-- Smooth Dolbeault boundaries: zero in antiholomorphic degree zero and
the image of the preceding differential in positive antiholomorphic degree. -/
public def torusDolbeaultExact (p : ℕ) : (q : ℕ) → Submodule ℂ (torusDolbeaultClosed L p q)
  | 0 => ⊥
  | q+1 => LinearMap.range (dolbeaultIncoming L p q)

/-- There are no nonzero Dolbeault boundaries in antiholomorphic degree zero. -/
@[simp]
public theorem torusDolbeaultExact_zero (p : ℕ) : torusDolbeaultExact L p 0 = ⊥ := by
  unfold torusDolbeaultExact
  rfl

@[simp]
public theorem torusDolbeaultExact_succ (p q : ℕ) :
    torusDolbeaultExact L p (q + 1) = LinearMap.range (dolbeaultIncoming L p q) := by
  unfold torusDolbeaultExact
  rfl

/-- A `∂̄`-closed pure `(p, q + 1)`-form is `∂̄`-exact precisely when it has a smooth pure
`(p, q)`-primitive under `TorusDolbeault.dTypeMinus p`. -/
public theorem mem_torusDolbeaultExact_succ_iff (p q : ℕ)
    (a : torusDolbeaultClosed L p (q+1)) :
    a ∈ torusDolbeaultExact L p (q+1) ↔
      ∃ b : torusPureForms (k := p+q) L p, TorusDolbeault.dTypeMinus p b.val = a.val := by
  change (∃ b, dolbeaultIncoming L p q b = a) ↔ _
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have hval : (TorusDolbeault.differential p q b).val = a.val := congrArg Subtype.val hb
    rwa [TorusDolbeault.differential_val] at hval
  · rintro ⟨b, hb⟩
    refine ⟨b, Subtype.ext ?_⟩
    change (TorusDolbeault.differential p q b).val = a.val
    rwa [TorusDolbeault.differential_val]

/-- The genuine smooth Dolbeault cohomology of the complex torus quotient. -/
public abbrev TorusDolbeaultCohomology (p q : ℕ) :=
  (↥(torusDolbeaultClosed L p q)) ⧸ (torusDolbeaultExact L p q)

/-- Pure translation-invariant alternating covectors in bidegree `(p,q)`. -/
public def torusPureCovectors (p q : ℕ) : Submodule ℂ (Alt (p+q) E) :=
  (K - weight (p+q) p • LinearMap.id).ker

omit [IsScalarTower ℝ ℂ E] in
/-- The natural additive group of pure translation-invariant covectors. -/
public instance torusPureCovectorsAddCommGroup (p q : ℕ) :
    AddCommGroup (torusPureCovectors (E := E) p q) :=
  (torusPureCovectors (E := E) p q).addCommGroup

/-- The constant covector condition uses the previously defined Hodge weight. -/
public theorem mem_torusPureCovectors_iff (p q : ℕ) (c : Alt (p+q) E) :
    c ∈ torusPureCovectors p q ↔ K c = weight (p+q) p • c := by
  rw [torusPureCovectors, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- Constant pure covectors give `∂̄`-closed constant smooth forms on `ComplexTorus L`. -/
@[expose]
public def dolbeaultConstantClosed (p q : ℕ) :
    torusPureCovectors (E := E) p q →ₗ[ℂ] torusDolbeaultClosed L p q where
  toFun c := ⟨TorusSmoothForm.constant L (p+q) c.val, (mem_torusDolbeaultClosed_iff L p q _).2
    ⟨(mem_torusPureForms_iff L p _).2 (by
      intro x
      rw [TorusSmoothForm.lift_constant]
      exact (mem_torusPureCovectors_iff p q c.val).1 c.property),
    TorusDolbeault.dTypeMinus_constant p c.val⟩⟩
  map_add' a b := by
    apply Subtype.ext
    change TorusSmoothForm.constant L _ (a.val + b.val) =
      TorusSmoothForm.constant L _ a.val + TorusSmoothForm.constant L _ b.val
    exact map_add _ _ _
  map_smul' z a := by
    apply Subtype.ext
    change TorusSmoothForm.constant L _ (z • a.val) = z • TorusSmoothForm.constant L _ a.val
    exact map_smul _ _ _

/-- Include a constant pure covector and then pass to its Dolbeault class. -/
public def torusDolbeaultClass (p q : ℕ) :
    torusPureCovectors (E := E) p q →ₗ[ℂ] TorusDolbeaultCohomology L p q :=
  (torusDolbeaultExact L p q).mkQ.comp (dolbeaultConstantClosed L p q)

/-- `torusDolbeaultClass` is the quotient projection of `dolbeaultConstantClosed`. -/
public theorem torusDolbeaultClass_eq_mkQ_dolbeaultConstantClosed (p q : ℕ)
    (c : torusPureCovectors (E := E) p q) :
    torusDolbeaultClass L p q c =
      (torusDolbeaultExact L p q).mkQ (dolbeaultConstantClosed L p q c) := by
  rfl

@[simp]
public theorem dolbeaultConstantClosed_val (p q : ℕ)
    (c : torusPureCovectors (E := E) p q) :
    (dolbeaultConstantClosed L p q c).val = TorusSmoothForm.constant L (p + q) c.val := by
  rfl

/-- The Dolbeault class of a constant pure covector is the quotient class of its constant form. -/
public theorem torusDolbeaultClass_eq_mkQ_constant (p q : ℕ)
    (c : torusPureCovectors (E := E) p q)
    (h : TorusSmoothForm.constant L (p+q) c.val ∈ torusDolbeaultClosed L p q) :
    torusDolbeaultClass L p q c =
      (torusDolbeaultExact L p q).mkQ ⟨TorusSmoothForm.constant L (p+q) c.val, h⟩ := by
  unfold torusDolbeaultClass
  rw [LinearMap.comp_apply]
  congr 1

section CompactTorus

open TorusDolbeaultFourier TorusFourierSynthesis TorusDolbeaultModes TorusDolbeaultSymbols

variable [FiniteDimensional ℝ E] [IsZLattice ℝ L]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] in
private theorem wedge_zero_frequency {k : ℕ} (c : Alt k E) :
    leftWedge (0 : E →L[ℝ] ℂ) c = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [leftWedge_apply]
  simp only [_root_.zero_apply, zero_mul, zsmul_eq_mul, mul_zero,
    Finset.sum_const_zero]
  rfl

public theorem exact_zero_coefficient {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L)
    (p q : ℕ) (a : torusDolbeaultClosed L p q) (ha : a ∈ torusDolbeaultExact L p q) :
    formCoeff L b a.val 0 = 0 := by
  cases q with
  | zero =>
    have h : a = 0 := (Submodule.mem_bot ℂ).1 ha
    rw [h]
    exact formCoeff_zero L b 0
  | succ q =>
    change a ∈ LinearMap.range (dolbeaultIncoming L p q) at ha
    obtain ⟨β, rfl⟩ := ha
    change formCoeff L b (TorusDolbeault.differential p q β).val 0 = 0
    rw [TorusDolbeault.differential_val,
      coeff_dbar L b p (Nat.le_add_right p q) β.val β.property, etaMode_zero]
    exact wedge_zero_frequency _

private theorem constant_no_exact (p q : ℕ) (c : torusPureCovectors (E := E) p q)
    (hc : dolbeaultConstantClosed L p q c ∈ torusDolbeaultExact L p q) :
    c = 0 := by
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.finBasis ℤ L
  have h := exact_zero_coefficient L b p q _ hc
  change formCoeff L b (TorusSmoothForm.constant L _ c.val) 0 = 0 at h
  rw [formCoeff_constant_zero] at h
  exact Subtype.ext h

private theorem pure_represents_const {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L)
    (p q : ℕ) (a : torusDolbeaultClosed L p q) :
    ∃ c : torusPureCovectors (E := E) p q,
      a - dolbeaultConstantClosed L p q c ∈ torusDolbeaultExact L p q := by
  obtain ⟨ha, hd⟩ := (mem_torusDolbeaultClosed_iff L p q a.val).1 a.property
  let c : torusPureCovectors (E := E) p q :=
    ⟨formCoeff L b a.val 0, (mem_torusPureCovectors_iff p q _).2 (coeff_pure L b p a.val ha 0)⟩
  refine ⟨c, ?_⟩
  cases q with
  | zero =>
    have h := dolbeault_homotopy_boundary L b p a.val ha
    rw [hd, contractForm_zero, zero_add] at h
    change a - dolbeaultConstantClosed L p 0 c ∈ (⊥ : Submodule ℂ (torusDolbeaultClosed L p 0))
    apply (Submodule.mem_bot ℂ).2
    apply sub_eq_zero.2
    apply Subtype.ext
    exact h.symm
  | succ q =>
    have hp : p ≤ p+q := Nat.le_add_right p q
    have h := dolbeault_homotopy L b p hp a.val ha
    rw [hd, contractForm_zero, add_zero] at h
    change a - dolbeaultConstantClosed L p (q+1) c ∈ LinearMap.range (dolbeaultIncoming L p q)
    refine ⟨⟨contractForm L b a.val, contractForm_pure L b p a.val ha⟩, ?_⟩
    apply Subtype.ext
    change (TorusDolbeault.differential p q _).val = a.val - TorusSmoothForm.constant L _ c.val
    rw [TorusDolbeault.differential_val]
    let _ : AddCommGroup (TorusSmoothForm L (p+q+1)) := (torusSmoothForms L (p+q+1)).addCommGroup
    exact eq_sub_of_add_eq h

private theorem class_injective (p q : ℕ) :
    Function.Injective (torusDolbeaultClass L p q) := by
  intro c d h
  apply sub_eq_zero.1
  apply constant_no_exact L p q
  apply (Submodule.Quotient.mk_eq_zero _).1
  change torusDolbeaultClass L p q (c-d) = 0
  calc
    torusDolbeaultClass L p q (c-d) = torusDolbeaultClass L p q c - torusDolbeaultClass L p q d := by
      let _ : AddCommGroup (torusPureCovectors (E := E) p q) :=
        Submodule.addCommGroup (torusPureCovectors (E := E) p q)
      exact map_sub (torusDolbeaultClass L p q) c d
    _ = 0 := sub_eq_zero.2 h

private theorem class_surjective (p q : ℕ) :
    Function.Surjective (torusDolbeaultClass L p q) := by
  intro x
  obtain ⟨a, rfl⟩ := (torusDolbeaultExact L p q).mkQ_surjective x
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.finBasis ℤ L
  obtain ⟨c, hc⟩ := pure_represents_const L b p q a
  refine ⟨c, ?_⟩
  symm
  change (torusDolbeaultExact L p q).mkQ a =
    (torusDolbeaultExact L p q).mkQ (dolbeaultConstantClosed L p q c)
  apply sub_eq_zero.1
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).2 hc

/-- In every bidegree each smooth Dolbeault class on a compact complex torus
has exactly one translation-invariant representative. The map is canonical:
the choice of a lattice basis is only used to prove bijectivity. -/
public theorem torusDolbeaultClass_bijective (p q : ℕ) :
    Function.Bijective (torusDolbeaultClass L p q) :=
  ⟨class_injective L p q, class_surjective L p q⟩

/-- The constant-form computation of smooth Dolbeault cohomology of compact complex tori. -/
public def torusDolbeaultEquiv (p q : ℕ) :
    torusPureCovectors (E := E) p q ≃ₗ[ℂ] TorusDolbeaultCohomology L p q :=
  LinearEquiv.ofBijective (torusDolbeaultClass L p q) (torusDolbeaultClass_bijective L p q)

/-- The isomorphism sends a constant pure covector to its actual Dolbeault class. -/
@[simp]
public theorem torusDolbeaultEquiv_apply (p q : ℕ) (c : torusPureCovectors (E := E) p q) :
    torusDolbeaultEquiv L p q c = torusDolbeaultClass L p q c := by
  unfold torusDolbeaultEquiv
  rfl

end CompactTorus


end
end TruthMines.Core.Geometry.Hodge
