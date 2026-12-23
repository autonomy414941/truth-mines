/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.NormalizedSatake
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LaurentEvaluation

/-!
# The normalized Satake transform gives the whole spherical character
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke
open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The actual right-coset convolution action on hyperspecial fixed vectors. -/
@[no_expose]
def localHeckeAction (v : FinPlace K) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL n v) V) :
    LocalHecke n v →ₐ[ℂ] Module.End ℂ (sphericalInvariants v ρ) :=
  fixedAction (R := ℂ) (V := V) (Hyperspecial n v) ρ

/-- The local convolution action on the normalized principal series' fixed line. -/
abbrev principalHeckeAction (v : FinPlace K) (α : Fin n → ℂˣ) :=
  localHeckeAction v (V := UnramifiedPrincipalSeriesSpace v α)
    (unramifiedPrincipalSeries v α)

private theorem localHeckeAction_cartan (v : FinPlace K) (ell : AscendingWeight n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (FinitePlaceGL n v) V) :
    localHeckeAction v ρ (cartanOperator v ell) =
      sphericalHeckeOperator v (uniformizerDiagonal v ell.val) ρ :=
  cartanHeckeAction_eq v (uniformizerDiagonal v ell.val) ρ

set_option maxHeartbeats 600000 in
private theorem principalHeckeAction_jump (v : FinPlace K) (α : Fin (n+1) → ℂˣ)
    (i : Fin n) (w : UnramifiedSphericalSpace v α) :
    principalHeckeAction v α (cartanOperator v (jumpCartanWeight i)) w =
      ((satakeNormalizationUnit v i : ℂ) * minusculeEulerCoefficient α (n-i.val)) • w := by
  let I := Finset.univ.filter (fun (j : Fin (n+1)) => (n+1)-(n-i.val) ≤ j.val)
  have hcard : I.card = n-i.val := minusculeTail_card (by omega)
  have hD : uniformizerDiagonal v (jumpCartanWeight i).val = minusculeDiagonal v I := by
    rw [jumpCartanWeight_eq_tail,minusculeTail_diagonal]
  rw [localHeckeAction_cartan,hD,sphericalHeckeOperator_minuscule_apply,hcard,
    satakeNormalizationUnit_val]

private theorem minusculeEulerCoefficient_top (α : Fin n → ℂˣ) :
    minusculeEulerCoefficient α n = ∏ i, (α i : ℂ) := by
  have hp : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [minusculeEulerCoefficient_eq_sum,hp,Finset.sum_singleton]

set_option maxHeartbeats 600000 in
private theorem principalHeckeAction_central_one (v : FinPlace K) (α : Fin n → ℂˣ)
    (w : UnramifiedSphericalSpace v α) :
    principalHeckeAction v α (cartanOperator v (constantCartanWeight n 1)) w =
      (∏ i, (α i : ℂ)) • w := by
  have hD : uniformizerDiagonal v (constantCartanWeight n 1).val =
      minusculeDiagonal v (Finset.univ : Finset (Fin n)) := by
    apply Units.ext
    rw [uniformizerDiagonal_matrix,Minuscule.minusculeDiagonal_matrix]
    simp [constantCartanWeight]
  rw [localHeckeAction_cartan,hD,sphericalHeckeOperator_minuscule_apply]
  simp [minusculeEulerCoefficient_top]

private theorem centralExponent_natPow (n m : ℕ) :
    centralExponentMonomial n (m:ℤ) = centralExponentMonomial n 1 ^ m := by
  induction m with
  | zero => exact centralExponentMonomial_zero n
  | succ m ih =>
    rw [Nat.cast_succ,centralExponentMonomial_add,ih,pow_succ]

private def predictedAction (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (α : Fin (n+1) → ℂˣ) :
    LocalHecke (n+1) v →ₐ[ℂ] Module.End ℂ (UnramifiedSphericalSpace v α) :=
  (Algebra.ofId ℂ (Module.End ℂ (UnramifiedSphericalSpace v α))).comp
    ((evaluateSymmetricLaurent α).comp (normalizedSatake v).toAlgHom)

private theorem localHeckeHom_ext_generators (v : FinPlace K)
    [Fact (HasUniformizerCartan (n+1) v)] {D : Type*} [Semiring D] [Algebra ℂ D]
    (A₀ B₀ : LocalHecke (n+1) v →ₐ[ℂ] D)
    (h₀ : A₀ (cartanOperator v (constantCartanWeight (n+1) 1)) =
      B₀ (cartanOperator v (constantCartanWeight (n+1) 1)))
    (h₁ : ∀ i : Fin n, A₀ (cartanOperator v (jumpCartanWeight i)) =
      B₀ (cartanOperator v (jumpCartanWeight i))) : A₀ = B₀ := by
  let A := A₀.comp (minusculePresentation v).toAlgHom
  let B := B₀.comp (minusculePresentation v).toAlgHom
  have hp : A.comp (polynomialToExponents n) = B.comp (polynomialToExponents n) := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [A,B,AlgHom.comp_apply,polynomialToExponents_X_last]
      change A₀ (minusculePresentation v (AddMonoidAlgebra.single ((0,1) : SatakeExponents n) 1)) =
        B₀ (minusculePresentation v (AddMonoidAlgebra.single ((0,1) : SatakeExponents n) 1))
      rw [minusculePresentation_central]
      exact h₀
    · simp only [A,B,AlgHom.comp_apply,polynomialToExponents_X_castSucc]
      change A₀ (minusculePresentation v (AddMonoidAlgebra.single ((Pi.single i.rev 1,0) : SatakeExponents n) 1)) =
        B₀ (minusculePresentation v (AddMonoidAlgebra.single ((Pi.single i.rev 1,0) : SatakeExponents n) 1))
      rw [minusculePresentation_noncentral]
      exact h₁ i.rev
  have hPoly (p : MvPolynomial (Fin (n+1)) ℂ) : A (polynomialToExponents n p) =
      B (polynomialToExponents n p) :=
    congrArg (fun f : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] D =>
      f p) hp
  have hUnit (m : ℕ) : A (centralExponentMonomial n (m:ℤ)) = B (centralExponentMonomial n (m:ℤ)) := by
    have h := hPoly (MvPolynomial.X (Fin.last n))
    rw [polynomialToExponents_X_last] at h
    rw [centralExponent_natPow,map_pow,map_pow,h]
  have hAB (t : SatakeExponentAlgebra n) : A t = B t := by
    obtain ⟨m,p,hm⟩ := exponentAlgebra_clear t
    have hmul : A (centralExponentMonomial n (m:ℤ)) * A t =
        A (centralExponentMonomial n (m:ℤ)) * B t := by
      calc
        _ = A (polynomialToExponents n p) := by rw [hm,map_mul]
        _ = B (polynomialToExponents n p) := hPoly p
        _ = B (centralExponentMonomial n (m:ℤ)) * B t := by rw [hm,map_mul]
        _ = _ := by rw [hUnit m]
    have hInv : A (centralExponentMonomial n (-(m:ℤ))) *
        A (centralExponentMonomial n (m:ℤ)) = 1 := by
      rw [← map_mul,← centralExponentMonomial_add,neg_add_cancel,centralExponentMonomial_zero,map_one]
    calc
      A t = A (centralExponentMonomial n (-(m:ℤ))) * (A (centralExponentMonomial n (m:ℤ)) * A t) := by
        rw [← mul_assoc,hInv,one_mul]
      _ = A (centralExponentMonomial n (-(m:ℤ))) * (A (centralExponentMonomial n (m:ℤ)) * B t) := by
        rw [hmul]
      _ = B t := by rw [← mul_assoc,hInv,one_mul]
  apply AlgHom.ext
  intro s
  obtain ⟨t,rfl⟩ := (minusculePresentation v).surjective s
  exact hAB t

set_option maxHeartbeats 600000 in
private theorem principalHeckeAction_eq_predicted (v : FinPlace K)
    [Fact (HasUniformizerCartan (n+1) v)] (α : Fin (n+1) → ℂˣ) :
    principalHeckeAction v α = predictedAction v α := by
  apply localHeckeHom_ext_generators v
  · apply LinearMap.ext
    intro w
    change principalHeckeAction v α (cartanOperator v (constantCartanWeight (n+1) 1)) w =
      evaluateSymmetricLaurent α
        (normalizedSatake v (cartanOperator v (constantCartanWeight (n+1) 1))) • w
    rw [principalHeckeAction_central_one,normalizedSatake_central,evaluateSymmetricLaurent_uniform]
    simp [Units.coe_prod]
  · intro i
    apply LinearMap.ext
    intro w
    change principalHeckeAction v α (cartanOperator v (jumpCartanWeight i)) w =
      evaluateSymmetricLaurent α (normalizedSatake v (cartanOperator v (jumpCartanWeight i))) • w
    rw [principalHeckeAction_jump,normalizedSatake_noncentral,
      map_smul,evaluateSymmetricLaurent_elementary]
    rfl

/-- In the actual normalized unramified principal series, every spherical
operator acts by evaluation of its normalized Satake Laurent polynomial. -/
theorem principalHeckeAction_normalizedSatake (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (α : Fin (n+1) → ℂˣ) (t : LocalHecke (n+1) v) (w : UnramifiedSphericalSpace v α) :
    principalHeckeAction v α t w =
      evaluateSymmetricLaurent α (normalizedSatake v t) • w := by
  rw [principalHeckeAction_eq_predicted]
  rfl

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
