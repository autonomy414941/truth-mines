/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Words
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Joint rationality of the genuine normalized smooth intertwiner

On each open compact level all coordinates have polynomial numerators in the
inducing characters and their inverses, with a common product of simple-root
pole factors. Rationality is in the whole parameter torus, not only along
the one-variable curves used for uniqueness.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

open Matrix Polynomial
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) {i j : Fin n}

local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "q" => v.asIdeal.absNorm
local notation "s" => Equiv.swap i j
local notation "Variable" => Fin n ⊕ Fin n

/-- Polynomial coordinates for an unramified parameter and its inverses. -/
def torusCoordinates (α : Fin n → ℂˣ) : Variable → ℂ :=
  Sum.elim (fun i => (α i : ℂ)) (fun i => (α i : ℂ)⁻¹)

/-- The possible poles of the normalized operator for this Weyl element. -/
def normalizedWeylDenominator (w : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ) : ℂ :=
  ∏ p : WeylInversion w, (1 - (q : ℂ)⁻¹ * inversionRootRatio w α p)

private theorem normalizedWeylDenominator_step (w : Equiv.Perm (Fin n))
    (h : IsSimpleRoot i j) (ha : w.symm i < w.symm j) (α : Fin n → ℂˣ) :
    normalizedWeylDenominator v (s*w) α = normalizedWeylDenominator v w α *
      (1 - (q : ℂ)⁻¹ * ((weylTwist w α i : ℂ) / weylTwist w α j)) :=
  inversionRatio_product_step w h ha α (fun z => 1 - (q : ℂ)⁻¹ * z)

theorem normalizedWeylDenominator_ne_zero (w : Equiv.Perm (Fin n))
    (α : Fin n → ℂˣ) (hα : GenericParameter v α) : normalizedWeylDenominator v w α ≠ 0 := by
  unfold normalizedWeylDenominator
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  intro h
  have he : 1 = (q : ℂ)⁻¹ * inversionRootRatio w α p := sub_eq_zero.mp h
  apply hα (w.symm p.val.2) (w.symm p.val.1) p.property.2.ne
  change inversionRootRatio w α p = (q : ℂ)
  calc
    inversionRootRatio w α p = (q : ℂ) * ((q : ℂ)⁻¹ * inversionRootRatio w α p) := by
      rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    _ = q := by rw [← he,mul_one]

private def substituteRatio (p : ℂ[X]) (a b : Fin n) : MvPolynomial Variable ℂ :=
  p.eval₂ MvPolynomial.C (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b))

private theorem eval_substituteRatio (p : ℂ[X]) (α : Fin n → ℂˣ) (a b : Fin n) :
    MvPolynomial.eval (torusCoordinates α) (substituteRatio p a b) =
      p.eval ((α a : ℂ) / α b) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [substituteRatio,eval₂_add,map_add,Polynomial.eval_add] at hp hp' ⊢
    rw [hp,hp']
  | monomial k z =>
    simp [substituteRatio,eval₂_monomial,torusCoordinates,div_eq_mul_inv]

private theorem wordAtLevel_jointRational (U : OpenSubgroup Kv)
    {w : Equiv.Perm (Fin n)} (W : ReducedSimpleWord w) (ψ : rightLevel v U) :
    ∃ P : (Kv ⧸ U.toSubgroup) → MvPolynomial Variable ℂ, ∀ (α : Fin n → ℂˣ) c,
      rightLevelEval v U (wordAtLevel v U α W ψ) c =
        MvPolynomial.eval (torusCoordinates α) (P c) / normalizedWeylDenominator v w α := by
  classical
  have : CompactSpace Kv :=
    isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact n v)
  let fQ : Fintype (Kv ⧸ U.toSubgroup) := Fintype.ofFinite _
  let dQ : DecidableEq (Kv ⧸ U.toSubgroup) := Classical.decEq _
  induction W with
  | one =>
    have := weylInversion_one_isEmpty n
    exact ⟨fun c => MvPolynomial.C (rightLevelEval v U ψ c),fun α c => by
      simp [wordAtLevel,normalizedWeylDenominator]⟩
  | @step w i j h ha P ih =>
    obtain ⟨p,hp⟩ := ih
    let L := rootCutoffLevel v h U
    have hL := rootCutoffLevel_spec v h U
    let T (c : Kv ⧸ U.toSubgroup) := rootNumeratorLinear v h U L hL c.out
    let entry (c a : Kv ⧸ U.toSubgroup) := substituteRatio
      (T c (rightLevelEvalRetraction v U (Pi.single a 1))) (w.symm i) (w.symm j)
    refine ⟨fun c => ∑ a : Kv ⧸ U.toSubgroup, p a * entry c a,?_⟩
    intro α c
    let ψ' := wordAtLevel v U α P ψ
    let z : ℂ := (weylTwist w α i : ℂ) / weylTwist w α j
    rw [wordAtLevel]
    change (T c ψ').eval z / (1-(q : ℂ)⁻¹*z) = _
    rw [rightLevel_coordinate_expansion v U (T c) ψ',Polynomial.eval_finsetSum,
      map_sum,normalizedWeylDenominator_step v w h ha]
    simp only [Polynomial.smul_eq_C_mul,eval_mul,eval_C]
    have he (a : Kv ⧸ U.toSubgroup) :
        MvPolynomial.eval (torusCoordinates α) (entry c a) =
          (T c (rightLevelEvalRetraction v U (Pi.single a 1))).eval z :=
      eval_substituteRatio _ α _ _
    have hp' (a : Kv ⧸ U.toSubgroup) : rightLevelEval v U ψ' a =
        MvPolynomial.eval (torusCoordinates α) (p a) / normalizedWeylDenominator v w α := hp α a
    simp only [map_mul,he,hp',div_mul_eq_mul_div]
    rw [← Finset.sum_div,div_div]

/-- Each open right level of the actual smooth compact picture has a single
joint rational continuation, with the indicated common denominator.
The output is the restriction of the genuine normalized intertwiner. -/
theorem normalizedWeylCompact_jointRational (U : OpenSubgroup Kv)
    (w : Equiv.Perm (Fin n)) (ψ : rightLevel v U) :
    ∃ P : (Kv ⧸ U.toSubgroup) → MvPolynomial Variable ℂ,
      ∀ (α : Fin n → ℂˣ) (hα : GenericParameter v α),
        ∃ f : rightLevel v U, f.val = normalizedWeylCompact v α hα w ψ.val ∧
          ∀ c, rightLevelEval v U f c =
            MvPolynomial.eval (torusCoordinates α) (P c) / normalizedWeylDenominator v w α := by
  obtain ⟨P,hP⟩ := wordAtLevel_jointRational v U (chosenReducedWord w) ψ
  exact ⟨P,fun α hα => ⟨wordAtLevel v U α (chosenReducedWord w) ψ,
    (normalizedWeylCompact_at_level v U α hα w ψ).symm,hP α⟩⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
