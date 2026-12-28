module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.CoreBlock
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.MatchingCodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual, not diagonal-matching, coefficients of the fixed unitary witness. -/

@[expose] public section

open Matrix Polynomial BigOperators

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

noncomputable def padU (q : ℕ) : Matrix (Ix q) (Ix q) ℂ :=
  Matrix.fromBlocks unitCore 0 0 1

theorem padU_mem (q : ℕ) : padU q ∈ Matrix.unitaryGroup (Ix q) ℂ := by
  have hcore := Matrix.mem_unitaryGroup_iff.mp unitCore_mem
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [Matrix.star_eq_conjTranspose] at hcore ⊢
  simp [padU,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,hcore]

noncomputable def repeatedSum (q : ℕ) : ℂ := (q : ℂ) * (c₀ : ℂ)

noncomputable def spectrumA (q : ℕ) (T : ℂ) : Ix q → ℂ :=
  Sum.elim (scaleCore coreA) (fun _ => 49*T)
noncomputable def spectrumB (q : ℕ) (T : ℂ) : Ix q → ℂ :=
  Sum.elim (scaleCore coreB) (fun _ => 49*(repeatedSum q-T))

noncomputable def physical (q : ℕ) (T : ℂ) : Matrix (Ix q) (Ix q) ℂ :=
  Matrix.diagonal (spectrumA q T) + padU q * Matrix.diagonal (spectrumB q T) * star (padU q)

noncomputable def Pcore : ℂ[X] := (-(coreZ.map GaussianInt.toComplex)).charpoly

theorem physical_poly (q : ℕ) (T : ℂ) :
    (-(physical q T)).charpoly = Pcore * (X+C (49*repeatedSum q))^q := by
  have hs (j : Fin q) : 49*T+49*(repeatedSum q-T) = 49*repeatedSum q := by ring
  have hmat : physical q T = Matrix.fromBlocks (coreZ.map GaussianInt.toComplex) 0 0
      (Matrix.diagonal fun _ : Fin q => 49*repeatedSum q) := by
    unfold physical spectrumA spectrumB padU
    rw [← Matrix.fromBlocks_diagonal,← Matrix.fromBlocks_diagonal]
    have hstar : star (Matrix.fromBlocks unitCore (0 : Matrix (Fin 4) (Fin q) ℂ) 0 (1 : Matrix (Fin q) (Fin q) ℂ)) =
        Matrix.fromBlocks (star unitCore) 0 0 1 := by
      simp [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose]
    rw [hstar,Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,zero_add,add_zero]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_one,zero_add,add_zero,
      Matrix.fromBlocks_add,core_identity]
    congr 1
    rw [Matrix.diagonal_add]
    exact congrArg Matrix.diagonal (funext hs)
  rw [hmat,Matrix.fromBlocks_neg]
  simp only [neg_zero,Matrix.charpoly_fromBlocks_zero₂₁,Matrix.diagonal_neg,
    Matrix.charpoly_diagonal,map_neg,sub_neg_eq_add,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

private theorem linear_power (v : ℂ) (k : ℕ) :
    ((X+C v)^k).coeff 0 = v^k ∧ v*((X+C v)^k).coeff 1 = (k : ℂ)*v^k := by
  induction k with
  | zero => simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ,Polynomial.mul_coeff_zero,Polynomial.mul_coeff_one]
    simp [ih.1,Nat.cast_succ,pow_succ]
    linear_combination v*ih.2

theorem c0_ne : (c₀ : ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num [c₀,gi,GaussianInt.toComplex_def'] at he

theorem repeated_ne (q : ℕ) (hq : 0 < q) : repeatedSum q ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hq.ne') c0_ne

/-- The normalizing phase and scale remove all dependence on the number and
placement of spectators from the physical value. -/
theorem normalized_physical (q : ℕ) (hq : 0 < q) (T : ℂ) :
    ((49*(c₀ : ℂ))/(49*repeatedSum q)^q) * nearLast (physical q T) =
      (gi 19380402923833 94160008385212 : ℂ) := by
  let v := 49*repeatedSum q
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hv : v ≠ 0 := mul_ne_zero (by norm_num) (repeated_ne q hq)
  have h₀ := (linear_power v q).1
  have h₁ := (linear_power v q).2
  have hh : (49*(c₀ : ℂ)) * ((X+C v)^q).coeff 1 = v^q := by
    apply mul_left_cancel₀ hq'
    convert h₁ using 1
    dsimp only [v,repeatedSum]
    ring
  rw [nearLast,physical_poly,Polynomial.mul_coeff_one, ← core_combined]
  change 49*(c₀ : ℂ)/v^q * (Pcore.coeff 0 * _ + Pcore.coeff 1 * _) =
    Pcore.coeff 0 + 49*(c₀ : ℂ)*Pcore.coeff 1
  rw [h₀]
  field_simp [hv]
  linear_combination Pcore.coeff 0 * hh

theorem strict_core_gain : (49 : ℝ)^4 * (-309144007) <
    ((eta : ℂ) * (gi 19380402923833 94160008385212 : ℂ)).re := by
  rw [← GaussianInt.toComplex_mul,← GaussianInt.intCast_re]
  have hz : (eta*gi 19380402923833 94160008385212).re = -1780627781331007 := by decide
  rw [hz]
  norm_num

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
