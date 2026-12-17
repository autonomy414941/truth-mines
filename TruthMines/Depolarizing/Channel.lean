import TruthMines.Depolarizing.Pauli

/-!
# Independent Pauli errors

The same formula gives the channel and its adjoint, since each Pauli
conjugation is self-adjoint. The parameter `e` is the total probability
of a nonidentity Pauli, without dividing it by the number of sites.
-/
noncomputable section

namespace TruthMines.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators
open Matrix
open scoped ComplexOrder Matrix

def prob (e : ℝ) (a : Letter) := if a = 0 then 1-e else e/3

def gain (e : ℝ) (a : Letter) := if a = 0 then 1 else 1-4*e/3

theorem one_character {e B : ℝ} (hb : B*(1-4*e/3) = 1) (a b : Letter) :
    (∑ r, prob e r * (localSign a r * localSign b r)) =
      factor B a b * (gain e a * gain e b) := by
  have hh : B^2 * ((1-4*e/3)*(1-4*e/3)) = 1 := by
    rw [← sq, ← mul_pow, hb, one_pow]
  have hj : B * ((1-4*e/3)*(1-4*e/3)) = 1-4*e/3 := by rw [← mul_assoc, hb, one_mul]
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_four, prob, localSign, factor, gain, hh, hj] <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tensor power of the qubit depolarizing channel, with independent
probabilities `(1-e, e/3, e/3, e/3)` at every coordinate. -/
def dep (ι : Type*) [Fintype ι] [DecidableEq ι] (e : ℝ) : Block ι →ₗ[ℂ] Block ι where
  toFun Z := ∑ R : Word ι, ((∏ i, prob e (R i) : ℝ):ℂ) • (pauli R * Z * pauli R)
  map_add' X Y := by simp [mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

def eigenvalue (e : ℝ) (P : Word ι) := ∏ i, gain e (P i)

theorem conjugate_word (R P Q : Word ι) :
    pauli R * (pauli P * pauli Q) * pauli R =
      ((sign P R * sign Q R : ℝ):ℂ) • (pauli P * pauli Q) := by
  rw [← Matrix.mul_assoc, pauli_swap P R, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc (pauli P) (pauli R) (pauli Q), pauli_swap Q R, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, pauli_sq, Matrix.mul_one, smul_smul, Complex.ofReal_mul]

theorem characters {e B : ℝ} (hb : B*(1-4*e/3) = 1) (P Q : Word ι) :
    (∑ R : Word ι, (∏ i, prob e (R i)) * (sign P R * sign Q R)) =
       noise B P Q * (eigenvalue e P * eigenvalue e Q) := by
  unfold sign noise eigenvalue
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Letter)
    (fun i r => prob e r * (localSign (P i) r * localSign (Q i) r))]
  simp only [one_character hb]

theorem dep_pair {e B : ℝ} (hb : B*(1-4*e/3) = 1) (P Q : Word ι) :
    dep ι e (pauli P * pauli Q) =
       ((noise B P Q * (eigenvalue e P * eigenvalue e Q) : ℝ):ℂ) • (pauli P * pauli Q) := by
  rw [← characters hb]
  simp only [dep, LinearMap.coe_mk, AddHom.coe_mk, conjugate_word, smul_smul, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_smul]

omit [DecidableEq ι] in
theorem zero_pauli : pauli (0 : Word ι) = 1 := by
  have he (i j : Bit) : letter 0 i j = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [letter]
  ext i j
  simp only [pauli, Matrix.of_apply, Pi.zero_apply, he, Fintype.prod_boole, Matrix.one_apply,
    funext_iff]

theorem dep_pauli {e B : ℝ} (hb : B*(1-4*e/3) = 1) (P : Word ι) :
    dep ι e (pauli P) = (eigenvalue e P:ℂ) • pauli P := by
  simpa [zero_pauli, noise, factor, eigenvalue, gain] using dep_pair hb P 0

theorem dep_product {e B : ℝ} (hb : B*(1-4*e/3) = 1) (P Q : Word ι) :
    dep ι e (pauli P * pauli Q) =
       (noise B P Q:ℂ) • (dep ι e (pauli P) * dep ι e (pauli Q)) := by
  rw [dep_pair hb, dep_pauli hb, dep_pauli hb, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]

end TruthMines.Depolarizing
