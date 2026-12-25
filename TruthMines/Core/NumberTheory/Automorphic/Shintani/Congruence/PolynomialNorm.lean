module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.MatrixHilbert90
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.CyclicUnits
public import TruthMines.Core.Algebra.Polynomial.CoefficientAction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Norms in the characteristic-polynomial algebra

Cayley–Hamilton evaluates a norm preimage at the original base matrix.
Because it comes from that polynomial algebra, it commutes with every
matrix that centralizes the base matrix, even after reduction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

export TruthMines.Core.Algebra.PolynomialCoefficient
  (adjoinRoot_map_mk monicScalarMap monicScalarMap_repr monicCoefficientAut
   monicCoefficientAut_mk monicScalarMap_root monicCoefficientAut_of
   monicCoefficientAut_scalarMap monicCoefficientAut_iterate_mk map_monicBase_fixed
   monicCoefficientAut_apply_base monicUnitAut monicUnitMap)


section NilpotentLifting

variable {S L : Type*} [CommRing S] [Field L]

theorem monicScalarMap_surjective (q : S →+* L) (hq : Function.Surjective q)
    (p : S[X]) : Function.Surjective (monicScalarMap q p) := by
  intro x
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨g, hg⟩ := Polynomial.map_surjective q hq f
  refine ⟨AdjoinRoot.mk p g, ?_⟩
  rw [monicScalarMap, adjoinRoot_map_mk, hg]

theorem monicScalarMap_nilpotent_ker (q : S →+* L) (hker : ∀ z, q z = 0 → IsNilpotent z)
    {p : S[X]} (hp : p.Monic) (x : AdjoinRoot p) (hx : monicScalarMap q p x = 0) :
    IsNilpotent x := by
  let f := AdjoinRoot.modByMonicHom hp x
  have hf : f.map q = 0 := by
    change (AdjoinRoot.modByMonicHom hp x).map q = 0
    rw [← monicScalarMap_repr, hx, map_zero]
  have hc (j : ℕ) : IsNilpotent (f.coeff j) := by
    apply hker
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congrArg (fun p : L[X] => p.coeff j) hf
  have hfNil : IsNilpotent f := by
    rw [f.as_sum_support]
    apply isNilpotent_sum
    intro j _
    rw [← C_mul_X_pow_eq_monomial]
    exact (Commute.all _ _).isNilpotent_mul_right ((hc j).map Polynomial.C)
  exact (AdjoinRoot.mk_leftInverse hp x) ▸ hfNil.map (AdjoinRoot.mk p)

private theorem monicCoefficientAut_period (σ : S ≃+* S) (p : S[X])
    (hσp : p.map σ.toRingHom = p) (d : ℕ) (hσ : σ ^ d = 1) :
    monicCoefficientAut σ p hσp ^ d = 1 := by
  apply RingEquiv.ext
  intro x
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [RingAut.coe_pow, monicCoefficientAut_iterate_mk, hσ]
  change AdjoinRoot.mk p (f.map (RingHom.id S)) = AdjoinRoot.mk p f
  rw [Polynomial.map_id]

/-- For a cyclic lift of finite-field Frobenius with trace-one descent,
all fixed units in the genuine monic quotient are cyclic norms. -/
theorem monicNilpotentNorm_surjective {k : Type*} [Field k] [Fintype k] [Finite L] [Algebra k L]
    [Finite S] (q : S →+* L) (hq : Function.Surjective q)
    (hker : ∀ x, q x = 0 → IsNilpotent x)
    (σ : S ≃+* S) (hσ : σ ^ Module.finrank k L = 1)
    (hres : ∀ z : S, q (σ z) = FiniteField.frobeniusAlgEquivOfAlgebraic k L (q z))
    (t : S) (ht : ∑ j ∈ Finset.range (Module.finrank k L), (σ ^ j) t = 1)
    (p : S[X]) (hp : p.Monic) (hσp : p.map σ.toRingHom = p)
    (u : (AdjoinRoot p)ˣ) (hu : monicUnitAut σ p hσp u = u) :
    ∃ b : (AdjoinRoot p)ˣ, twistedNorm (monicUnitAut σ p hσp) (Module.finrank k L) b = u := by
  let A := AdjoinRoot p
  let B := AdjoinRoot (p.map q)
  let d := Module.finrank k L
  let τ := (FiniteField.frobeniusAlgEquivOfAlgebraic k L).toRingEquiv
  have hτ : τ ^ d = 1 := by
    have hpow := pow_orderOf_eq_one (FiniteField.frobeniusAlgEquivOfAlgebraic k L)
    rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at hpow
    apply RingEquiv.ext
    intro z
    have h := DFunLike.congr_fun hpow z
    rw [RingAut.coe_pow]
    rw [AlgEquiv.coe_pow] at h
    exact h
  have hcomp : τ.toRingHom.comp q = q.comp σ.toRingHom := RingHom.ext fun z => (hres z).symm
  have hτp : (p.map q).map τ.toRingHom = p.map q := by
    rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, hσp]
  let f := monicScalarMap q p
  let F := monicCoefficientAut σ p hσp
  let E := monicCoefficientAut τ (p.map q) hτp
  have hF : F ^ d = 1 := monicCoefficientAut_period σ p hσp d hσ
  have hE : E ^ d = 1 := monicCoefficientAut_period τ (p.map q) hτp d hτ
  have hf (x : A) : f (F x) = E (f x) :=
    (monicCoefficientAut_scalarMap q σ τ p hσp hτp hcomp x).symm
  have htPow (j : ℕ) : (F ^ j) (AdjoinRoot.of p t) = AdjoinRoot.of p ((σ ^ j) t) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih]
      exact monicCoefficientAut_of σ p hσp _
  have htF : ∑ j ∈ Finset.range d, (F ^ j) (AdjoinRoot.of p t) = 1 := by
    simp_rw [htPow]
    rw [← map_sum, ht, map_one]
  let : Module.Finite S A := Module.Finite.of_basis (AdjoinRoot.powerBasis' hp).basis
  let : Finite A := Module.finite_of_finite S
  let : Finite Aˣ := Finite.of_injective Units.val Units.val_injective
  let : Module.Finite L B := Module.Finite.of_basis (AdjoinRoot.powerBasis' (hp.map q)).basis
  let : Finite B := Module.finite_of_finite L
  refine cyclicNorm_surjective_of_hilbert90 (coeffUnitsAut F) d (coeffUnitsAut_period F d hF)
    (fun a ha => ?_) u hu
  let a' := Units.map f.toMonoidHom a
  have hMap (x : Aˣ) : Units.map f.toMonoidHom (coeffUnitsAut F x) =
      coeffUnitsAut E (Units.map f.toMonoidHom x) := Units.ext (hf x.val)
  have ha' : twistedNorm (coeffUnitsAut E) d a' = 1 := by
    rw [← twistedNorm_map_intertwining _ _ _ hMap, ha, map_one]
  have hs (z : L) : E (algebraMap L B z) = algebraMap L B (τ z) :=
    monicCoefficientAut_of τ (p.map q) hτp z
  obtain ⟨c,hc⟩ := finiteAlgebra_hilbert90 (k := k) E a' hE ha' hs
  obtain ⟨b,hb⟩ := lift_weighted_hilbert90 f (monicScalarMap_surjective q hq p)
    (monicScalarMap_nilpotent_ker q hker hp) F E hf d hF (AdjoinRoot.of p t) htF a ha a' rfl c hc
  exact ⟨b, Units.ext (hb.trans (mul_comm _ _))⟩

end NilpotentLifting

section MatrixEvaluation

variable {R : Type*} [CommRing R]

/-- If the constant coefficient is invertible, the root class itself
is a unit, whether or not the polynomial is separable. -/
theorem isUnit_adjoinRoot_of_coeff_zero (p : R[X]) (h : IsUnit (p.coeff 0)) :
    IsUnit (AdjoinRoot.root p) := by
  have hsum : AdjoinRoot.root p * AdjoinRoot.mk p p.divX + AdjoinRoot.of p (p.coeff 0) = 0 := by
    change AdjoinRoot.mk p X * AdjoinRoot.mk p p.divX + AdjoinRoot.mk p (C (p.coeff 0)) = 0
    rw [← map_mul, ← map_add, X_mul_divX_add, AdjoinRoot.mk_self]
  have hprod : AdjoinRoot.root p * AdjoinRoot.mk p p.divX =
      -AdjoinRoot.of p (p.coeff 0) := eq_neg_of_add_eq_zero_left hsum
  exact isUnit_of_mul_isUnit_left (hprod ▸ (h.map (AdjoinRoot.of p)).neg)

/-- The class of the characteristic-polynomial variable for an actual
invertible matrix is consequently a unit. -/
theorem isUnit_adjoinRoot_of_charpoly_gl {n : ℕ} (γ : GeneralLinearGroup (Fin n) R) :
    IsUnit (AdjoinRoot.root (γ : Matrix (Fin n) (Fin n) R).charpoly) := by
  apply isUnit_adjoinRoot_of_coeff_zero
  apply isUnit_of_mul_isUnit_right (x := ((-1 : R) ^ Fintype.card (Fin n)))
  rw [← Matrix.det_eq_sign_charpoly_coeff]
  exact (GeneralLinearGroup.det γ).isUnit

variable {S : Type*} [CommRing S] [Algebra R S]

/-- Evaluate the monic quotient in any algebra in which its polynomial annihilates the argument. -/
def polynomialEvalOfAnnihilator {B : Type*} [Ring B] [Algebra S B] (Y : B)
    (p : S[X]) (hp : aeval Y p = 0) : AdjoinRoot p →+* B :=
  let C := Algebra.adjoin S ({Y} : Set (B))
  letI : CommRing C := Algebra.instCommRingAdjoinSingleton Y
  let r : C := ⟨Y, Algebra.subset_adjoin (Set.mem_singleton Y)⟩
  C.val.toRingHom.comp (AdjoinRoot.lift (algebraMap S C) r (by
    rw [← Polynomial.aeval_def]
    apply Subtype.ext
    change ((aeval r p : C) : B) = 0
    rw [Polynomial.aeval_subalgebra_coe]
    exact hp))

@[simp] theorem polynomialEvalOfAnnihilator_mk {B : Type*} [Ring B] [Algebra S B] (Y : B)
    (p : S[X]) (hp : aeval Y p = 0) (q : S[X]) :
    polynomialEvalOfAnnihilator Y p hp (AdjoinRoot.mk p q) = aeval Y q := by
  rw [polynomialEvalOfAnnihilator, RingHom.comp_apply, AdjoinRoot.lift_mk, ← Polynomial.aeval_def]
  exact Polynomial.aeval_subalgebra_coe q _ _

@[simp] theorem polynomialEvalOfAnnihilator_root {B : Type*} [Ring B] [Algebra S B] (Y : B)
    (p : S[X]) (hp : aeval Y p = 0) :
    polynomialEvalOfAnnihilator Y p hp (AdjoinRoot.root p) = Y := by
  rw [AdjoinRoot.root, polynomialEvalOfAnnihilator_mk, Polynomial.aeval_X]

end MatrixEvaluation

section PowerBasisEvaluation
variable {R : Type*} [CommRing R] (n : ℕ)

/-- Evaluation with the actual power-basis coefficients, in the
centralizing polynomial algebra of a given matrix. -/
def coeffEval (M : Matrix (Fin n) (Fin n) R) (c : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  ∑ i : Fin n, c i • M^i.val


variable {S : Type*} [CommRing S]

theorem map_coeffEval (q : R →+* S) (M : Matrix (Fin n) (Fin n) R)
    (c : Fin n → R) :
    (coeffEval n M c).map q = coeffEval n (M.map q) (q ∘ c) := by
  change q.mapMatrix (∑ i : Fin n,c i • M^i.val) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (c i • M^i.val).map q = _
  rw [Matrix.map_smul' _ _ _ (map_mul q)]
  change q (c i) • q.mapMatrix (M^i.val) = _
  rw [map_pow]
  rfl


end PowerBasisEvaluation

section PolynomialCommutativity
variable {A : Type*} [CommRing A] {n : ℕ}

/-- A matrix commuting with the generating matrix commutes with
each actual polynomial in its powers. -/
theorem commute_coeffEval_right (M C : Matrix (Fin n) (Fin n) A)
    (c : Fin n → A) (h : Commute C M) : Commute C (coeffEval n M c) :=
  Commute.sum_right _ _ _ (fun i _ => (h.pow_right i.val).smul_right (c i))

theorem commute_coeffEval (M : Matrix (Fin n) (Fin n) A) (c b : Fin n → A) :
    Commute (coeffEval n M c) (coeffEval n M b) :=
  commute_coeffEval_right M _ b (commute_coeffEval_right M M c (Commute.refl M)).symm


end PolynomialCommutativity

section FiniteNormCoefficients
open Polynomial
variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] [Nontrivial T]

/-- The finite-depth norm preimage and its inverse have controlled
power-basis coefficients. This is the actual construction behind the
existing central polynomial norm lemma. -/
theorem normRoot_with_coefficients (n : ℕ) (σ : T ≃ₐ[S] T) (d : ℕ)
    (hN : ∀ (p : T[X]), p.Monic → ∀ (hp : p.map σ.toRingHom = p) (u : (AdjoinRoot p)ˣ),
      monicUnitAut σ.toRingEquiv p hp u = u →
      ∃ b : (AdjoinRoot p)ˣ, twistedNorm (monicUnitAut σ.toRingEquiv p hp) d b = u)
    (A : GeneralLinearGroup (Fin n) S) :
    ∃ B : GeneralLinearGroup (Fin n) T,
      twistedNorm (glCoefficients n σ) d B = GeneralLinearGroup.map (algebraMap S T) A ∧
      (∃ c : Fin n → T, B.val = coeffEval n (A.val.map (algebraMap S T)) c) ∧
      (∃ b : Fin n → T, B.inv = coeffEval n (A.val.map (algebraMap S T)) b) := by
  let p₀ := A.val.charpoly
  let p := p₀.map (algebraMap S T)
  have hσp : p.map σ.toRingHom = p :=
    map_monicBase_fixed (algebraMap S T) σ.toRingEquiv σ.commutes p₀
  let Y := GeneralLinearGroup.map (algebraMap S T) A
  let M : Matrix (Fin n) (Fin n) T := Y.val
  have hM : aeval M p = 0 := by
    change aeval (A.val.map (algebraMap S T)) p = 0
    dsimp only [p,p₀]
    rw [← Matrix.charpoly_map A.val (algebraMap S T)]
    exact Matrix.aeval_self_charpoly _
  let eval := polynomialEvalOfAnnihilator M p hM
  let e := Units.map eval.toMonoidHom
  have hMfix : σ.toRingHom.mapMatrix M = M := by
    ext i j
    exact σ.commutes (A i j)
  have he (z : (AdjoinRoot p)ˣ) : e (monicUnitAut σ.toRingEquiv p hσp z) =
      glCoefficients n σ (e z) := by
    apply Units.ext
    change eval (monicCoefficientAut σ.toRingEquiv p hσp z.val) = σ.toRingHom.mapMatrix (eval z.val)
    obtain ⟨q,hq⟩ := AdjoinRoot.mk_surjective z.val
    rw [←hq,monicCoefficientAut_mk,polynomialEvalOfAnnihilator_mk,
      polynomialEvalOfAnnihilator_mk,Polynomial.map_aeval_eq_aeval_map
        (matrixScalar_aut_comp (n:=n) σ.toRingEquiv),hMfix]
  let hU := isUnit_adjoinRoot_of_charpoly_gl A
  let u := monicUnitMap (algebraMap S T) p₀ hU.unit
  have hu : monicUnitAut σ.toRingEquiv p hσp u = u := by
    apply Units.ext
    exact monicCoefficientAut_apply_base (algebraMap S T) σ.toRingEquiv σ.commutes p₀ hU.unit.val
  have heU : e u = Y := by
    apply Units.ext
    change eval (monicScalarMap (algebraMap S T) p₀ hU.unit.val) = M
    rw [hU.unit_spec,monicScalarMap_root,polynomialEvalOfAnnihilator_root]
  have hp : p.Monic := (Matrix.charpoly_monic A.val).map _
  obtain ⟨b,hb⟩ := hN p hp hσp u hu
  have hdeg : p.natDegree=n := by
    change (A.val.charpoly.map (algebraMap S T)).natDegree=n
    rw [←Matrix.charpoly_map A.val (algebraMap S T),Matrix.charpoly_natDegree_eq_dim]
    simp
  have hEval (z : AdjoinRoot p) : ∃ c : Fin n → T, eval z = coeffEval n M c := by
    let pb := AdjoinRoot.powerBasis' hp
    let B := pb.basis.reindex (finCongr hdeg)
    let c : Fin n → T := fun i => B.repr z i
    refine ⟨c,?_⟩
    have hB (i : Fin n) : B i = (AdjoinRoot.root p)^i.val := by
      rw [Module.Basis.reindex_apply,pb.basis_eq_pow]
      rfl
    have hs := congrArg eval (B.sum_repr z)
    rw [map_sum] at hs
    rw [←hs]
    unfold coeffEval
    apply Finset.sum_congr rfl
    intro i _
    rw [hB,Algebra.smul_def]
    change eval (algebraMap T (AdjoinRoot p) (c i) * (AdjoinRoot.root p)^i.val) = _
    rw [map_mul,map_pow,polynomialEvalOfAnnihilator_root]
    have hscalar : eval (algebraMap T (AdjoinRoot p) (c i)) = algebraMap T _ (c i) := by
      change eval (AdjoinRoot.mk p (Polynomial.C (c i))) = _
      rw [polynomialEvalOfAnnihilator_mk,Polynomial.aeval_C]
    rw [hscalar,Algebra.smul_def]
  refine ⟨e b,?_,hEval b.val,hEval b.inv⟩
  rw [←twistedNorm_map_intertwining e _ _ he,hb,heU]

end FiniteNormCoefficients

section MatrixEvaluationOriginal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Each base matrix has a genuine norm preimage that is polynomial in
that matrix and hence commutes with its whole ambient centralizer. -/
theorem central_matrix_norm_of_monicNorm {n : ℕ} (σ : S ≃ₐ[R] S) (d : ℕ)
    (hN : ∀ (p : S[X]), p.Monic → ∀ (hp : p.map σ.toRingHom = p) (u : (AdjoinRoot p)ˣ),
      monicUnitAut σ.toRingEquiv p hp u = u →
      ∃ b : (AdjoinRoot p)ˣ, twistedNorm (monicUnitAut σ.toRingEquiv p hp) d b = u)
    (A : GeneralLinearGroup (Fin n) R) :
    ∃ B : GeneralLinearGroup (Fin n) S,
      twistedNorm (glCoefficients n σ) d B = GeneralLinearGroup.map (algebraMap R S) A ∧
      ∀ C : GeneralLinearGroup (Fin n) S,
        Commute (GeneralLinearGroup.map (algebraMap R S) A) C → Commute B C := by
  by_cases h : Nontrivial S
  · let := h
    obtain ⟨B,hB,⟨c,hc⟩,_⟩ := normRoot_with_coefficients n σ d hN A
    refine ⟨B,hB,fun Z hZ => ?_⟩
    apply Units.ext
    change B.val * Z.val = Z.val * B.val
    rw [hc]
    exact (commute_coeffEval_right _ _ _ (congrArg Units.val hZ.eq.symm)).symm.eq
  · let : Subsingleton S := not_nontrivial_iff_subsingleton.mp h
    exact ⟨1,Subsingleton.elim _ _,fun Z _ => Subsingleton.elim _ _⟩

end MatrixEvaluationOriginal


end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
