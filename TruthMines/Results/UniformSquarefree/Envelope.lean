module

public import TruthMines.Results.SquarefreeBoxes.Clearing
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Radical.Basic

/-!
# A fixed polynomial over the independent parameters

The algebraic coefficients need not vary freely. Over a transcendence
basis of the coefficient ring, take a nonzero polynomial multiple and
discard its repeated factors *before* specializing the parameters.
-/

@[expose] public section

open Polynomial SquarefreeBoxes UniqueFactorizationMonoid
open scoped nonZeroDivisors
noncomputable section
namespace UniformSquarefree

variable {τ : Type}

attribute [local instance] MvPolynomial.algebraMvPolynomial Polynomial.algebra in
lemma certified (p : Poly τ) (hp : Squarefree p) : Certificate p := by
  let A := MvPolynomial τ ℤ
  let S := MvPolynomial τ ℚ
  let M := (ℤ⁰.map (MvPolynomial.C : ℤ →+* A))
  have hi : Function.Injective (algebraMap A S) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
  let _ := Polynomial.isLocalization M S
  exact certificate_integral (localized_squarefree (S := Polynomial S)
    (M.map C) (Polynomial.map_injective _ hi) hp)

lemma envelope {E : Type} [CommRing E] [IsDomain E]
    {z : τ → E} (hz : IsTranscendenceBasis ℤ z)
    {f : E[X]} (hf : f ≠ 0) :
    ∃ (p : Poly τ) (k : ℕ), Certificate p ∧
      f ∣ (p.map (MvPolynomial.aeval z).toRingHom) ^ k := by
  let B := Algebra.adjoin ℤ (Set.range z)
  have : Algebra.IsAlgebraic B E := hz.isAlgebraic
  obtain ⟨g,hg,h⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := B) hf
  let e := hz.1.aevalEquiv
  let q := g.map e.symm.toRingEquiv.toRingHom
  have hq : q ≠ 0 := by
    intro h0
    exact hg (Polynomial.map_injective _ e.symm.injective (h0.trans (Polynomial.map_zero _).symm))
  let : StrongNormalizationMonoid (Poly τ) := UniqueFactorizationMonoid.strongNormalizationMonoid
  obtain ⟨k,hk⟩ := exists_dvd_radical_self_pow hq
  refine ⟨radical q,k,certified _ squarefree_radical,?_⟩
  let φ := (MvPolynomial.aeval (R := ℤ) z).toRingHom
  have he : q.map φ = g.map (algebraMap B E) := by
    unfold q
    rw [map_map]
    congr 1
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  rw [← he] at h
  exact h.trans (by simpa only [Polynomial.map_pow] using Polynomial.map_dvd φ hk)

end UniformSquarefree
