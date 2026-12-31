module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRham
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.HodgeWeights
public import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The Hodge decomposition of a compact complex torus

The usual `(p,q)` summands of complex-valued smooth de Rham cohomology
are subspaces of classes admitting a closed smooth representative of that
pointwise type. The invariant representative respects this criterion because
period averaging commutes with a fixed continuous linear map on covectors.
The finite Hodge weight decomposition and ordinary conjugation then give
the de Rham Hodge decomposition and Hodge symmetry in all degrees.

This is the compact complex torus case of the de Rham statement in
Kaloghiros, *Hodge Theory Lecture Notes*, Theorem 0.1 and §4.2; see also
Birkenhake–Lange, *Complex Abelian Varieties*, second edition, §1.4.
This file makes no singular, Dolbeault, sheaf, or algebraic comparison.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open TorusHodge TorusHodge.Spectral
open scoped DirectSum

noncomputable section

section Types

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {k : ℕ}

/-- A smooth form on the genuine quotient has type (p,k-p) exactly when
its real tangent covectors have the corresponding complex-structure weight. -/
public def torusPureForms (L : Submodule ℤ E) [DiscreteTopology L] (p : ℕ) :
    Submodule ℂ (TorusSmoothForm L k) where
  carrier := {a | ∀ x, K (a.lift x) = weight k p • a.lift x}
  zero_mem' := by
    intro x
    simp only [TorusSmoothForm.lift_zero, Pi.zero_apply, _root_.map_zero]
    have hz : weight k p • (0 : Alt k E) = 0 := by
      ext v
      change weight k p * (0 : ℂ) = 0
      exact mul_zero _
    exact hz.symm
  add_mem' := by
    intro a b ha hb x
    change K ((a + b).lift x) = weight k p • (a + b).lift x
    rw [TorusSmoothForm.lift_add, Pi.add_apply, map_add, ha x, hb x, smul_add]
  smul_mem' := by
    intro c a ha x
    change K ((c • a).lift x) = weight k p • (c • a).lift x
    rw [TorusSmoothForm.lift_smul, Pi.smul_apply, map_smul, ha x, smul_comm c (weight k p)]

/-- Criterion for membership in the pure submodule in terms of the actual smooth lift. -/
public theorem mem_torusPureForms_iff (L : Submodule ℤ E) [DiscreteTopology L] (p : ℕ)
    (a : TorusSmoothForm L k) :
    a ∈ torusPureForms L p ↔ ∀ x, K (a.lift x) = weight k p • a.lift x := by
  unfold torusPureForms
  rfl

/-- On an actual smooth form, type `(p,k-p)` is equivalently the usual
`i(2p-k)` scalar-rotation character on the real tangent cover. -/
public theorem torusPureForm_iff_rotationCharacter (L : Submodule ℤ E) [DiscreteTopology L]
    (p : ℕ) (a : TorusSmoothForm L k) :
    a ∈ torusPureForms L p ↔ ∀ (x : E) (v : Fin k → E) (t : ℝ),
      a.lift x (rotateSlots v t) = Complex.exp (t • weight k p) * a.lift x v := by
  change (∀ x, K (a.lift x) = weight k p • a.lift x) ↔ _
  exact ⟨fun h x => (hodgeWeight_iff_rotationCharacter (a.lift x) p).1 (h x),
    fun h x => (hodgeWeight_iff_rotationCharacter (a.lift x) p).2 (h x)⟩

/-- The de Rham classes admitting actual closed representatives of pure type. -/
public def torusPureClasses (L : Submodule ℤ E) [DiscreteTopology L] (p : ℕ) :
    Submodule ℂ (TorusDeRhamCohomology L k) :=
  ((torusPureForms L p).comap (torusClosedForms L k).subtype).map (torusExactForms L k).mkQ

public theorem torusPureClass_iff (L : Submodule ℤ E) [DiscreteTopology L] (p : ℕ)
    (q : TorusDeRhamCohomology L k) :
    q ∈ torusPureClasses L p ↔ ∃ a : torusClosedForms L k,
      (∀ x, K (a.val.lift x) = weight k p • a.val.lift x) ∧ (torusExactForms L k).mkQ a = q :=
  Iff.rfl

private theorem pure_direct_sum (L : Submodule ℤ E) [DiscreteTopology L]
    [FiniteDimensional ℝ E] [IsZLattice ℝ L]
    (hrep : ∀ (p : Fin (k+1)) (q : TorusDeRhamCohomology L k),
      q ∈ torusPureClasses L p.val ↔
        K ((torusDeRhamEquiv L k).symm q) = weight k p.val • (torusDeRhamEquiv L k).symm q)
    (q : TorusDeRhamCohomology L k) :
    ∃! pieces : Fin (k+1) → TorusDeRhamCohomology L k,
      (∀ p, pieces p ∈ torusPureClasses L p.val) ∧ ∑ p, pieces p = q := by
  let e := torusDeRhamEquiv L k
  let c := e.symm q
  let P (p : Fin (k+1)) (y : TorusDeRhamCohomology L k) :=
    e (isolateWeight K k p.val (e.symm y))
  have hs := K_split c
  refine ⟨fun p => P p q, ⟨?_, ?_⟩, ?_⟩
  · intro p
    apply (hrep p (P p q)).2
    change K (e.symm (e (isolateWeight K k p.val c))) =
      weight k p.val • e.symm (e (isolateWeight K k p.val c))
    rw [e.symm_apply_apply]
    exact hs.2 p.val
  · change (∑ p : Fin (k+1), e (isolateWeight K k p.val c)) = q
    rw [← _root_.map_sum]
    have hfin : (∑ p : Fin (k+1), isolateWeight K k p.val c) =
        ∑ p ∈ Finset.range (k+1), isolateWeight K k p c :=
      Fin.sum_univ_eq_sum_range (fun p : ℕ => isolateWeight K k p c) (k+1)
    rw [hfin, hs.1, e.apply_symm_apply]
  · intro g hg
    funext p
    apply e.symm.injective
    change e.symm (g p) = e.symm (e (isolateWeight K k p.val c))
    rw [e.symm_apply_apply]
    have hgs : (∑ j, e.symm (g j)) = c := by
      rw [← _root_.map_sum, hg.2]
    have heig (j : Fin (k+1)) : K (e.symm (g j)) = weight k j.val • e.symm (g j) :=
      (hrep j (g j)).1 (hg.1 j)
    symm
    rw [← hgs, _root_.map_sum, Finset.sum_eq_single p]
    · rw [isolateWeight_eq_of_eigen K k p.val p.val (Nat.le_of_lt_succ p.isLt) (heig p),
        ite_eq_left rfl]
    · intro j hj hne
      have hv : j.val ≠ p.val := fun h => hne (Fin.ext h)
      rw [isolateWeight_eq_of_eigen K k p.val j.val (Nat.le_of_lt_succ j.isLt) (heig j),
        ite_eq_right hv]
    · simp

end Types

section Decomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] {k : ℕ}
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- A class has pure type exactly when its invariant representative does. -/
public theorem torusDeRham_type_iff_constant (p : Fin (k+1)) (q : TorusDeRhamCohomology L k) :
    q ∈ torusPureClasses L p.val ↔
      K ((torusDeRhamEquiv L k).symm q) = weight k p.val • (torusDeRhamEquiv L k).symm q := by
  let e := torusDeRhamEquiv L k
  constructor
  · intro h
    obtain ⟨a, ha, hq⟩ := (torusPureClass_iff L p.val q).1 h
    let C : Alt k E →L[ℝ] Alt k E :=
      (KCLM (E := E) (k := k)).restrictScalars ℝ
    let U : Alt k E →L[ℝ] Alt k E :=
      (weight k p.val • ContinuousLinearMap.id ℂ (Alt k E)).restrictScalars ℝ
    have hAB (x : E) : C (a.val.lift x) = U (a.val.lift x) := by
      simpa only [C, U, ContinuousLinearMap.coe_restrictScalars', KCLM_apply,
        smul_apply, ContinuousLinearMap.id_apply] using ha x
    rw [← hq]
    simpa only [C, U, ContinuousLinearMap.coe_restrictScalars', KCLM_apply,
      smul_apply, ContinuousLinearMap.id_apply] using
      torusDeRhamEquiv_symm_linear_relation L a C U hAB
  · intro h
    let c := e.symm q
    apply (torusPureClass_iff L p.val q).2
    refine ⟨⟨TorusSmoothForm.constant L k c, TorusSmoothForm.exteriorD_constant L c⟩,
      fun x => ?_, ?_⟩
    · change K ((TorusSmoothForm.constant L k c).lift x) =
        weight k p.val • (TorusSmoothForm.constant L k c).lift x
      rw [TorusSmoothForm.lift_constant]
      exact h
    · rw [← torusDeRhamClass_eq_mkQ_constant, ← torusDeRhamEquiv_apply]
      exact e.apply_symm_apply q

/-- All degrees of the smooth de Rham cohomology split uniquely into pure types. -/
public theorem torusDeRham_hodge_decomposition (q : TorusDeRhamCohomology L k) :
    ∃! pieces : Fin (k+1) → TorusDeRhamCohomology L k,
      (∀ p, pieces p ∈ torusPureClasses L p.val) ∧ ∑ p, pieces p = q :=
  pure_direct_sum L (torusDeRham_type_iff_constant L) q


omit [FiniteDimensional ℝ E] [IsZLattice ℝ L] in
private def sumPureClasses (k : ℕ) :
    ((p : Fin (k+1)) → torusPureClasses (k := k) L p.val) →ₗ[ℂ] TorusDeRhamCohomology L k where
  toFun z := ∑ p, (z p).val
  map_add' z w := by simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
  map_smul' r z := by
    simp only [Pi.smul_apply, Submodule.coe_smul, Finset.smul_sum, RingHom.id_apply]

private theorem sumPureClasses_bijective (k : ℕ) :
    Function.Bijective (sumPureClasses L k) := by
  constructor
  · intro z w h
    obtain ⟨_, _, hu⟩ := torusDeRham_hodge_decomposition L (sumPureClasses L k z)
    have hz := hu (fun p => (z p).val) ⟨fun p => (z p).property, rfl⟩
    have hw := hu (fun p => (w p).val) ⟨fun p => (w p).property, h.symm⟩
    funext p
    exact Subtype.ext (congrFun (hz.trans hw.symm) p)
  · intro c
    obtain ⟨z, hz, _⟩ := torusDeRham_hodge_decomposition L c
    exact ⟨fun p => ⟨z p, hz.1 p⟩, hz.2⟩

/-- The pure-type subspaces form an internal direct sum in the actual smooth
de Rham cohomology, in the sense of Mathlib's `DirectSum.IsInternal`. -/
public theorem torusDeRham_isInternal (k : ℕ) :
    DirectSum.IsInternal (fun p : Fin (k+1) => torusPureClasses (k := k) L p.val) := by
  let A : Fin (k+1) → Submodule ℂ (TorusDeRhamCohomology L k) :=
    fun p => torusPureClasses L p.val
  let e := DirectSum.linearEquivFunOnFintype ℂ (Fin (k+1)) (fun p => ↥(A p))
  have H : DirectSum.coeLinearMap A = (sumPureClasses L k).comp e.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro p
    ext z : 1
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearEquiv.coe_coe,
      e, DirectSum.linearEquivFunOnFintype_lof]
    change (z : TorusDeRhamCohomology L k) = ∑ i, ((Pi.single p z : ∀ j : Fin (k+1), ↥(A j)) i).val
    rw [Finset.sum_eq_single p]
    · simp
    · intro i _ hi
      simp only [Pi.single_eq_of_ne hi, Submodule.coe_zero]
    · simp
  change Function.Bijective (DirectSum.coeLinearMap A)
  rw [H]
  exact (sumPureClasses_bijective L k).comp e.bijective

/-- The canonical complex-linear direct-sum equivalence, induced by addition of the inclusions
of the pure-type subspaces. -/
public def torusHodgeDecomposition (k : ℕ) :
    (⨁ p : Fin (k+1), ↥(torusPureClasses (k := k) L p.val)) ≃ₗ[ℂ] TorusDeRhamCohomology L k :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun p : Fin (k+1) =>
    torusPureClasses (k := k) L p.val)) (torusDeRham_isInternal L k)

@[simp]
public theorem torusHodgeDecomposition_lof (k : ℕ) (p : Fin (k + 1))
    (z : ↥(torusPureClasses (k := k) L p.val)) :
    torusHodgeDecomposition L k
        (DirectSum.lof ℂ (Fin (k + 1))
          (fun j : Fin (k + 1) => ↥(torusPureClasses (k := k) L j.val)) p z) =
      z.val :=
  DirectSum.coeLinearMap_lof (R := ℂ)
    (fun j : Fin (k + 1) => torusPureClasses (k := k) L j.val) p z

end Decomposition

section Conjugation

open ContinuousAlternatingMap
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {k : ℕ}

public def conjCoeff : Alt k E →L[ℝ] Alt k E :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin k)
    Complex.conjCLE.toContinuousLinearMap

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem conjCoeff_apply (a : Alt k E) (v : Fin k → E) :
    conjCoeff a v = (starRingEnd ℂ) (a v) := by rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
public theorem conjCoeff_smul (z : ℂ) (a : Alt k E) :
    conjCoeff (z • a) = (starRingEnd ℂ) z • conjCoeff a := by
  ext v
  simp only [conjCoeff_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, map_mul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem conjCoeff_involutive (a : Alt k E) : conjCoeff (conjCoeff a) = a := by
  ext v
  rw [conjCoeff_apply, conjCoeff_apply]
  exact star_star _

public theorem conjCoeff_K (a : Alt k E) : conjCoeff (K a) = K (conjCoeff a) := by
  ext v
  simp only [conjCoeff_apply, K_apply, _root_.map_sum]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem conjCoeff_extDeriv (f : E → Alt k E) (hf : Differentiable ℝ f) :
    extDeriv (conjCoeff ∘ f) = conjCoeff ∘ extDeriv f := by
  funext x
  have hd : fderiv ℝ (conjCoeff ∘ f) x = conjCoeff.comp (fderiv ℝ f x) :=
    (conjCoeff.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  ext v
  simp only [Function.comp_apply, conjCoeff_apply, extDeriv, alternatizeUncurryFin_apply, hd,
    ContinuousLinearMap.comp_apply, _root_.map_sum, map_zsmul]

variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- Coefficientwise complex conjugation on actual smooth quotient forms. -/
public def torusConjForm : TorusSmoothForm L k →ₛₗ[starRingEnd ℂ] TorusSmoothForm L k := by
  let C (a : TorusSmoothForm L k) : TorusSmoothForm L k :=
    TorusSmoothForm.ofPeriodic (conjCoeff ∘ a.lift) (conjCoeff.contDiff.comp a.lift_contDiff)
      (fun v hv x => congrArg (fun z => conjCoeff z) (a.period v hv x))
  have hC (a : TorusSmoothForm L k) : (C a).lift = conjCoeff ∘ a.lift :=
    TorusSmoothForm.lift_ofPeriodic _ _ _
  refine ⟨⟨C, ?_⟩, ?_⟩
  · intro a b
    apply TorusSmoothForm.ext_of_lift
    rw [hC, TorusSmoothForm.lift_add, TorusSmoothForm.lift_add, hC, hC]
    funext x
    exact conjCoeff.map_add (a.lift x) (b.lift x)
  · intro z a
    apply TorusSmoothForm.ext_of_lift
    rw [hC, TorusSmoothForm.lift_smul, TorusSmoothForm.lift_smul, hC]
    funext x
    exact conjCoeff_smul z (a.lift x)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem lift_conjForm (a : TorusSmoothForm L k) :
    (torusConjForm L a).lift = conjCoeff ∘ a.lift := TorusSmoothForm.lift_ofPeriodic _ _ _

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem conjForm_involutive (a : TorusSmoothForm L k) : torusConjForm L (torusConjForm L a) = a := by
  apply TorusSmoothForm.ext_of_lift
  rw [lift_conjForm, lift_conjForm]
  exact funext fun x => conjCoeff_involutive (a.lift x)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem exteriorD_conjForm (a : TorusSmoothForm L k) :
    TorusSmoothForm.exteriorD L k (torusConjForm L a) =
      torusConjForm L (TorusSmoothForm.exteriorD L k a) := by
  apply TorusSmoothForm.ext_of_lift
  rw [TorusSmoothForm.lift_exteriorD, lift_conjForm, lift_conjForm, TorusSmoothForm.lift_exteriorD]
  exact conjCoeff_extDeriv a.lift (a.lift_contDiff.differentiable (by simp))

def conjClosed : torusClosedForms L k →ₛₗ[starRingEnd ℂ] torusClosedForms L k :=
  LinearMap.codRestrict _ ((torusConjForm L).comp (torusClosedForms L k).subtype)
    (fun a => by
      change TorusSmoothForm.exteriorD L k (torusConjForm L a.val) = 0
      rw [exteriorD_conjForm]
      have ha : TorusSmoothForm.exteriorD L k a.val = 0 := a.property
      rw [ha, _root_.map_zero])

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem conjClosed_exact (k : ℕ) :
    torusExactForms L k ≤ (torusExactForms L k).comap (conjClosed L) := by
  intro a ha
  change conjClosed L a ∈ torusExactForms L k
  cases k with
  | zero =>
      have he : a = 0 := by simpa only [torusExactForms_zero, Submodule.mem_bot] using ha
      rw [he, _root_.map_zero]
      exact (torusExactForms L 0).zero_mem
  | succ k =>
      obtain ⟨b, hb⟩ := (mem_torusExactForms_succ_iff L a).1 ha
      exact (mem_torusExactForms_succ_iff L (conjClosed L a)).2
        ⟨torusConjForm L b, (exteriorD_conjForm L b).trans (congrArg (fun z => torusConjForm L z) hb)⟩

/-- The conjugate-semilinear map descending from smooth-form conjugation. -/
public def torusConjCohom :
    TorusDeRhamCohomology L k →ₛₗ[starRingEnd ℂ] TorusDeRhamCohomology L k :=
  (torusExactForms L k).mapQ (torusExactForms L k) (conjClosed L) (conjClosed_exact L k)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem conjCohom_mkQ (a : torusClosedForms L k) :
    torusConjCohom L ((torusExactForms L k).mkQ a) = (torusExactForms L k).mkQ (conjClosed L a) := rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- On cohomology, conjugating twice is the identity. -/
public theorem torusConjCohom_involutive (q : TorusDeRhamCohomology L k) :
    torusConjCohom L (torusConjCohom L q) = q := by
  obtain ⟨a, rfl⟩ := (torusExactForms L k).mkQ_surjective q
  rw [conjCohom_mkQ, conjCohom_mkQ]
  apply congrArg ((torusExactForms L k).mkQ)
  apply Subtype.ext
  exact conjForm_involutive L a.val

section ConstantRepresentative

variable [FiniteDimensional ℝ E] [IsZLattice ℝ L]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- Complex conjugation of a class conjugates its invariant covector coefficientwise. -/
public theorem torusDeRhamEquiv_symm_conj_apply (q : TorusDeRhamCohomology L k)
    (v : Fin k → E) :
    ((torusDeRhamEquiv L k).symm (torusConjCohom L q)) v =
      (starRingEnd ℂ) (((torusDeRhamEquiv L k).symm q) v) := by
  let c := (torusDeRhamEquiv L k).symm q
  have hq : torusDeRhamClass L k c = q := by
    rw [← torusDeRhamEquiv_apply]
    exact (torusDeRhamEquiv L k).apply_symm_apply q
  have hc : torusConjCohom L (torusDeRhamClass L k c) = torusDeRhamClass L k (conjCoeff c) := by
    rw [torusDeRhamClass_eq_mkQ_constant, torusDeRhamClass_eq_mkQ_constant, conjCohom_mkQ]
    apply congrArg ((torusExactForms L k).mkQ)
    apply Subtype.ext
    change torusConjForm L (TorusSmoothForm.constant L k c) =
      TorusSmoothForm.constant L k (conjCoeff c)
    apply TorusSmoothForm.ext_of_lift
    rw [lift_conjForm, TorusSmoothForm.lift_constant, TorusSmoothForm.lift_constant]
    rfl
  change ((torusDeRhamEquiv L k).symm (torusConjCohom L q)) v = (starRingEnd ℂ) (c v)
  rw [← hq, hc, ← torusDeRhamEquiv_apply, LinearEquiv.symm_apply_apply, conjCoeff_apply]

end ConstantRepresentative

public theorem conj_weight {p : ℕ} (hp : p ≤ k) :
    (starRingEnd ℂ) (weight k p) = weight k (k-p) := by
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
  simp [weight, Nat.cast_sub hp, h2]
  ring

theorem conjugate_pureClass {p : ℕ} (hp : p ≤ k) {q : TorusDeRhamCohomology L k}
    (hq : q ∈ torusPureClasses L p) :
    torusConjCohom L q ∈ torusPureClasses L (k-p) := by
  obtain ⟨a, ha, rfl⟩ := (torusPureClass_iff L p q).1 hq
  apply (torusPureClass_iff L (k-p) _).2
  refine ⟨conjClosed L a, fun x => ?_, (conjCohom_mkQ L a).symm⟩
  change K ((torusConjForm L a.val).lift x) = weight k (k-p) • (torusConjForm L a.val).lift x
  rw [lift_conjForm, Function.comp_apply, ← conjCoeff_K, ha x, conjCoeff_smul, conj_weight hp]

/-- Hodge symmetry on the actual smooth de Rham quotient: conjugation exchanges the two degrees. -/
public theorem torusConjCohom_pure_iff {p : ℕ} (hp : p ≤ k) (q : TorusDeRhamCohomology L k) :
    torusConjCohom L q ∈ torusPureClasses L (k-p) ↔ q ∈ torusPureClasses L p := by
  refine ⟨fun h => ?_, conjugate_pureClass L hp⟩
  have h' := conjugate_pureClass L (Nat.sub_le k p) h
  rwa [torusConjCohom_involutive, Nat.sub_sub_self hp] at h'


end Conjugation

end
end TruthMines.Core.AlgebraicGeometry.Hodge
