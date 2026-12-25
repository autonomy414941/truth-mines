module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.VirtualCharacters
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # The Schur alternant quotient as a virtual character

Monic division in the integral virtual-character ring produces a
continuous class function at every group element, including repeated
eigenvalues. Multiplication by the genuine Weyl denominator gives the
alternant identity, without dividing by a vanishing determinant.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Polynomial
open Finset Matrix Polynomial
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open SUNWeylIntegration CompactHarmonic
variable {N : ℕ}

/-- The native characteristic coefficient of degree i as an element
of the integral virtual-character ring. -/
def signedExterior (i : Fin N) : virtualCharacterRing N :=
  (-1)^(N-i.val) * ⟨exteriorCharacter N (N-i.val),exteriorCharacter_mem_virtualCharacterRing _ _⟩

/-- The monic characteristic polynomial with coefficients in the
actual integral virtual-character ring. -/
def characteristicVirtual (N : ℕ) : (virtualCharacterRing N)[X] :=
  X^N + ∑ i : Fin N, C (signedExterior i) * X^i.val

theorem characteristicVirtual_monic (N : ℕ) : (characteristicVirtual N).Monic :=
  Polynomial.monic_X_pow_add (degree_sum_fin_lt signedExterior)

theorem characteristicVirtual_degree (N : ℕ) : (characteristicVirtual N).degree = N := by
  unfold characteristicVirtual
  rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),degree_X_pow]

/-- Evaluation of the integral virtual-character ring at an actual
special-unitary element. -/
def virtualEval (g : SUN N) : virtualCharacterRing N →+* ℂ where
  toFun f := f.val g
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem virtualEval_apply (g : SUN N) (f : virtualCharacterRing N) :
    virtualEval g f = f.val g := rfl

private theorem signedExterior_eval (g : SUN N) (i : Fin N) :
    virtualEval g (signedExterior i) = g.val.charpoly.coeff i.val := by
  have h := charpoly_coeff_exteriorCharacter (N-i.val) (Nat.sub_le _ _) g
  rw [Nat.sub_sub_self i.is_lt.le] at h
  symm
  exact h

private theorem coeff_characteristicVirtual (j : ℕ) :
    (characteristicVirtual N).coeff j =
      (if j=N then 1 else 0) + if h : j<N then signedExterior ⟨j,h⟩ else 0 := by
  simp only [characteristicVirtual,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_C_mul_X_pow]
  congr 1
  by_cases hj : j<N
  · rw [dite_eq_left hj,Finset.sum_eq_single ⟨j,hj⟩]
    · simp
    · intro i _ hi
      have hn : j ≠ i.val := fun he => hi (Fin.ext he.symm)
      simp [hn]
    · simp
  · rw [dite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i _
    simp [show j ≠ i.val from fun e => hj (e ▸ i.is_lt)]

/-- Point evaluation recovers the existing matrix characteristic
polynomial, not an independently stipulated model. -/
theorem characteristicVirtual_map (g : SUN N) :
    (characteristicVirtual N).map (virtualEval g) = g.val.charpoly := by
  ext j
  rw [coeff_map,coeff_characteristicVirtual,map_add]
  rcases lt_trichotomy j N with hj|rfl|hj
  · simp only [ite_eq_right (ne_of_lt hj),map_zero,zero_add,dite_eq_left hj,signedExterior_eval]
  · have hn := g.val.charpoly_monic.coeff_natDegree
    rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at hn
    simp [hn]
  · have hn := Polynomial.coeff_eq_zero_of_natDegree_lt
      (p := g.val.charpoly) (n := j) (by simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using hj)
    simp [ne_of_gt hj,not_lt_of_gt hj,hn]

/-- The remainders of monomials modulo the monic virtual
characteristic polynomial. -/
def characterRemainder (N k : ℕ) : (virtualCharacterRing N)[X] :=
  X^k %ₘ characteristicVirtual N

theorem characterRemainder_degree (N k : ℕ) :
    (characterRemainder N k).degree < N := by
  rw [← characteristicVirtual_degree N]
  exact degree_modByMonic_lt _ (characteristicVirtual_monic N)

private theorem torus_root (t : Torus N) (i : Fin N) :
    (t.val.val.charpoly).eval (coord t i) = 0 := by
  rw [matrix_eq_diagonal t,Matrix.charpoly_diagonal,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem characterRemainder_map (g : SUN N) (k : ℕ) :
    (characterRemainder N k).map (virtualEval g) = X^k %ₘ g.val.charpoly := by
  rw [characterRemainder,map_modByMonic _ (characteristicVirtual_monic N),
    characteristicVirtual_map,Polynomial.map_pow,Polynomial.map_X]

/-- The monic remainder of a power evaluates to that power at any root,
using exactly the coefficients below the degree of the divisor. -/
theorem sum_monicRemainder_at_root {R : Type*} [CommRing R] [Nontrivial R]
    (hN : 0<N) (p : R[X]) (hp : p.Monic) (hdeg : p.natDegree=N)
    (z : R) (hz : p.eval z=0) (k : ℕ) :
    (∑ j : Fin N, ((X^k %ₘ p).coeff j.val) * z^j.val) = z^k := by
  let q := X^k %ₘ p
  have hd : q.degree < N := by
    rw [← hdeg, ← degree_eq_natDegree hp.ne_zero]
    exact degree_modByMonic_lt _ hp
  have hn : q.natDegree < N := by
    by_cases he : q = 0
    · simpa [he] using hN
    · exact (natDegree_lt_iff_degree_lt he).mpr hd
  calc
    _ = q.eval z := by
      rw [eval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range]
    _ = _ := by
      have e := congrArg (fun r : R[X] => r.eval z)
        (modByMonic_add_div (X^k) p)
      simpa only [q,eval_add,eval_mul,hz,zero_mul,add_zero,eval_pow,eval_X] using e

/-- The k-th actual diagonal power equals evaluation of its monic
remainder, using only degrees below N. -/
theorem remainder_eval_torus (hN : 0<N) (t : Torus N) (k : ℕ) (i : Fin N) :
    (∑ j : Fin N, virtualEval t.val ((characterRemainder N k).coeff j.val) * coord t i ^ j.val) =
      coord t i ^ k := by
  have h := sum_monicRemainder_at_root hN t.val.val.charpoly
    t.val.val.charpoly_monic (by simp) (coord t i) (torus_root t i) k
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← coeff_map, characterRemainder_map]

/-- The actual signed-exponent alternant on the determinant-one torus. -/
def alternant (k : Fin N → ℤ) : C(Torus N,ℂ) :=
  ⟨fun t => (Matrix.of fun i j : Fin N => coord t i ^ k j).det, by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (continuous_coord i).zpow₀ _ (fun t => Or.inl (coord_ne_zero t i))⟩

/-- The virtual character obtained from the determinant of the monic
remainder coefficient columns. No denominators occur in this
continuous character, including at coincident eigenvalues. -/
def schurVirtual (k : Fin N → ℕ) : virtualCharacterRing N :=
  (Matrix.of fun i j : Fin N => (characterRemainder N (k j)).coeff i.val).det

abbrev schurCharacter (k : Fin N → ℕ) : C(SUN N,ℂ) := (schurVirtual k).val

theorem schurCharacter_mem_virtual (k : Fin N → ℕ) :
    schurCharacter k ∈ virtualCharacterRing N := (schurVirtual k).prop

theorem schurCharacter_central (k : Fin N → ℕ) :
    IsCentral (schurCharacter k) := virtualCharacter_central (schurVirtual k).prop

theorem schurCharacter_apply (k : Fin N → ℕ) (g : SUN N) :
    schurCharacter k g =
      (Matrix.of fun i j : Fin N => virtualEval g ((characterRemainder N (k j)).coeff i.val)).det :=
  (virtualEval g).map_det _

/-- The Schur alternant identity everywhere on the genuine torus,
including collision points. -/
theorem schurCharacter_alternant (hN : 0<N) (k : Fin N → ℕ) (t : Torus N) :
    vandermondeDet N t * schurCharacter k t.val = alternant (fun i => (k i : ℤ)) t := by
  rw [vandermondeDet_apply,schurCharacter_apply,← Matrix.det_mul]
  congr 1
  ext i j
  change (∑ a : Fin N, coord t i ^ a.val *
    virtualEval t.val ((characterRemainder N (k j)).coeff a.val)) = coord t i^(k j:ℤ)
  simp_rw [mul_comm (coord t i ^ _)]
  rw [remainder_eval_torus hN,zpow_natCast]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
