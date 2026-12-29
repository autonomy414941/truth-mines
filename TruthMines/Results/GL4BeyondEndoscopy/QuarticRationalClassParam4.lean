-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticGlobalEulerFactor4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticEllipticTraceSupport4

/-! # Exact parametrization of regular elliptic rational classes -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial NumberField Set
open scoped Classical Matrix Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Actual rational companion of an integer characteristic polynomial. -/
def quarticRationalCompanion4 (a : Fin 3→ℤ) (c : ℤ) (hc : c≠0) :
    Matrix.GeneralLinearGroup (Fin 4) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (companionMatrix4 (quarticCompanionCoeff4 (fun i => (a i:ℚ)) (c:ℚ))) (by
      rw [companionMatrix4_det]
      change -(-(c:ℚ))≠0
      simpa using hc)

theorem quarticRationalCompanion4_charpoly (a : Fin 3→ℤ) (c : ℤ) (hc : c≠0) :
    (quarticRationalCompanion4 a c hc).val.charpoly =
      (steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ) := by
  change (companionMatrix4 (quarticCompanionCoeff4 (fun i => (a i:ℚ)) (c:ℚ))).charpoly=_
  rw [quarticCompanion_charpoly4,map_steinbergCharPoly4]
  rfl

theorem quarticRationalCompanion4_det (a : Fin 3→ℤ) (c : ℤ) (hc : c≠0) :
    (quarticRationalCompanion4 a c hc).val.det=(c:ℚ) := by
  change (companionMatrix4 (quarticCompanionCoeff4 (fun i => (a i:ℚ)) (c:ℚ))).det=_
  rw [companionMatrix4_det]
  exact neg_neg _

/-- Rational regular elliptic conjugacy classes are determined by the
actual characteristic polynomial, via their genuine cyclic frames. -/
theorem regularElliptic_same_charpoly_conj4 (g k : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hg : IsRegularEllipticGL4Q g) (hk : IsRegularEllipticGL4Q k)
    (he : g.val.charpoly=k.val.charpoly) : IsConj g k := by
  obtain ⟨u,hu⟩ := regularElliptic_conj_companion4 g hg
  obtain ⟨v,hv⟩ := regularElliptic_conj_companion4 k hk
  have hh := steinbergCharPoly4_inj ((matrix_charpoly_eq_steinberg4 g.val).symm.trans
    (he.trans (matrix_charpoly_eq_steinberg4 k.val)))
  have hconj : u⁻¹*g*u=v⁻¹*k*v := by
    apply Units.ext
    rw [hu,hv,hh.1,hh.2]
  apply isConj_iff.mpr
  refine ⟨v*u⁻¹,?_⟩
  calc
    _ = v*(u⁻¹*g*u)*v⁻¹ := by group
    _ = _ := by rw [hconj]; group

def quarticSignSet4 : Finset ℤ := {1,-1}

abbrev QuarticIntegralParam4 (p k : ℕ) :=
  Σ ε : {ε : ℤ // ε∈quarticSignSet4}, {a : Fin 3→ℤ // a∈contributingQuarticLocus (ε.val*(p:ℤ)^k)}

theorem quarticParamConstant_ne_zero4 (p k : ℕ) (hp : p.Prime)
    (ε : ℤ) (hε : ε∈quarticSignSet4) : ε*(p:ℤ)^k≠0 := by
  have he : ε=1∨ε= -1 := by simpa [quarticSignSet4] using hε
  refine mul_ne_zero ?_ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  rcases he with rfl|rfl <;> norm_num

def quarticParamRepresentative4 (p k : ℕ) (hp : p.Prime) (t : QuarticIntegralParam4 p k) :
    Matrix.GeneralLinearGroup (Fin 4) ℚ :=
  quarticRationalCompanion4 t.2.val (t.1.val*(p:ℤ)^k)
    (quarticParamConstant_ne_zero4 p k hp t.1.val t.1.property)

theorem quarticParamRepresentative4_charpoly (p k : ℕ) (hp : p.Prime) (t : QuarticIntegralParam4 p k) :
    (quarticParamRepresentative4 p k hp t).val.charpoly=
      (steinbergCharPoly 4 t.2.val (t.1.val*(p:ℤ)^k)).map (algebraMap ℤ ℚ) :=
  quarticRationalCompanion4_charpoly _ _ _

theorem quarticParamRepresentative4_elliptic (p k : ℕ) (hp : p.Prime) (t : QuarticIntegralParam4 p k) :
    IsRegularEllipticGL4Q (quarticParamRepresentative4 p k hp t) := by
  change Irreducible (quarticParamRepresentative4 p k hp t).val.charpoly
  rw [quarticParamRepresentative4_charpoly]
  exact t.2.property

def quarticParamClass4 (p k : ℕ) (hp : p.Prime) (t : QuarticIntegralParam4 p k) :
    RegularEllipticConjClass4 :=
  ⟨ConjClasses.mk (quarticParamRepresentative4 p k hp t),
    ⟨quarticParamRepresentative4 p k hp t,rfl,quarticParamRepresentative4_elliptic p k hp t⟩⟩

theorem quarticParamClass4_injective (p k : ℕ) (hp : p.Prime) :
    Function.Injective (quarticParamClass4 p k hp) := by
  intro t s h
  have he := congrArg Subtype.val h
  obtain ⟨r,hr⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  have hpoly : (quarticParamRepresentative4 p k hp t).val.charpoly =
      (quarticParamRepresentative4 p k hp s).val.charpoly := by
    rw [←hr,gl4_groupConj_charpoly]
  rw [quarticParamRepresentative4_charpoly,quarticParamRepresentative4_charpoly] at hpoly
  have he' := steinbergCharPoly4_inj (Polynomial.map_injective (algebraMap ℤ ℚ)
    (Int.cast_injective (α := ℚ)) hpoly)
  have hε : t.1=s.1 := by
    apply Subtype.ext
    exact mul_right_cancel₀ (pow_ne_zero k (by exact_mod_cast hp.ne_zero)) he'.2
  cases t with
  | mk ε a =>
    cases s with
    | mk ζ b =>
      dsimp at hε
      subst ζ
      congr 1
      exact Subtype.ext he'.1

/-- Every contributing global elliptic class belongs to the actual
integer coefficient parameterization at determinant ±p^k. -/
theorem quarticClass_nonzero_mem_range4 (p : ℕ) (hp : p.Prime) (k : ℕ)
    (f : RealGL4→ℂ) (cl : RegularEllipticConjClass4)
    (hn : regularEllipticClassTerm4 p hp k f cl≠0) :
    cl∈Set.range (quarticParamClass4 p k hp) := by
  let γ := cl.2.choose
  have hγ : IsRegularEllipticGL4Q γ := cl.2.choose_spec.2
  have hv (v : FinPlace ℚ) : padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v)≠0 := by
    intro h
    apply hn
    rw [regularEllipticClassTerm4_eq_rep p hp k f cl γ cl.2.choose_spec.1 hγ,
      tprod_of_exists_eq_zero ⟨v,h⟩,mul_zero]
  have hlocal (v : FinPlace ℚ) := nonzero_beLocalOrbital4_exists v γ p hp k (hv v)
  have horders (v : FinPlace ℚ) :
      v.ord (Matrix.GeneralLinearGroup.det (embedFinitePlaceGL4 v γ))=
        if v=ratPlaceOfPrime p hp then (k:ℤ) else 0 := (hlocal v).choose_spec.2
  have hI := rationalCharpolyIntegral4 γ (fun v => ⟨(hlocal v).choose,(hlocal v).choose_spec.1⟩)
  obtain ⟨z₀,hz₀⟩ := hI 3
  obtain ⟨z₁,hz₁⟩ := hI 2
  obtain ⟨z₂,hz₂⟩ := hI 1
  let a : Fin 3→ℤ := ![-z₀,z₁,-z₂]
  have ha : matrixQuarticCoeff4 γ.val=(fun i => (a i:ℚ)) := by
    funext i
    fin_cases i <;> simp [matrixQuarticCoeff4,a,hz₀,hz₁,hz₂]
  obtain ⟨ε,hε,hdet⟩ : ∃ ε : ℤ, ε∈quarticSignSet4 ∧ γ.val.det=(ε:ℚ)*(p:ℚ)^k := by
    rcases rationalDetFromShellOrders4 γ p hp k horders with h|h
    · exact ⟨1,by simp [quarticSignSet4],by simpa using h⟩
    · exact ⟨-1,by simp [quarticSignSet4],by simpa using h⟩
  have hpoly : γ.val.charpoly=(steinbergCharPoly 4 a (ε*(p:ℤ)^k)).map (algebraMap ℤ ℚ) := by
    rw [matrix_charpoly_eq_steinberg4,ha,hdet,map_steinbergCharPoly4]
    push_cast
    congr 1
  have hcont : a∈contributingQuarticLocus (ε*(p:ℤ)^k) := by
    change Irreducible ((steinbergCharPoly 4 a (ε*(p:ℤ)^k)).map (algebraMap ℤ ℚ))
    rw [←hpoly]
    exact hγ
  let t : QuarticIntegralParam4 p k := ⟨⟨ε,hε⟩,⟨a,hcont⟩⟩
  refine ⟨t,Subtype.ext ?_⟩
  change ConjClasses.mk (quarticParamRepresentative4 p k hp t)=cl.val
  rw [←cl.2.choose_spec.1]
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  exact regularElliptic_same_charpoly_conj4 _ γ (quarticParamRepresentative4_elliptic p k hp t) hγ
    ((quarticParamRepresentative4_charpoly p k hp t).trans hpoly.symm)

end TruthMines.Results.GL4BeyondEndoscopy
