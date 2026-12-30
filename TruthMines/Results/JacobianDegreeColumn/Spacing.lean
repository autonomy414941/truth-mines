module

public import TruthMines.Results.JacobianDegreeColumn.Central
public import TruthMines.Results.JacobianDegreeColumn.Lacunary


/-!
# Degree and lattice information read off a basic power
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {m n : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}

theorem Power.ne (h : Power r s d m P B) (hb : B ≠ 0) : face r s (m*d) P ≠ 0 := by
  obtain ⟨a,ha,hf⟩ := h
  rw [hf]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero m hb)

theorem Power.degree (h : Power r s d m P B) :
    (face r s (m*d) P).natDegree = m * B.natDegree := by
  obtain ⟨a,ha,hf⟩ := h
  rw [hf,Polynomial.natDegree_C_mul ha,Polynomial.natDegree_pow]

theorem Power.mult (h : Power r s d m P B) (hb : B ≠ 0) (z : K) :
    (face r s (m*d) P).rootMultiplicity z = m * B.rootMultiplicity z := by
  obtain ⟨a,ha,hf⟩ := h
  rw [hf,Polynomial.rootMultiplicity_mul
    (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero _ hb)),
    Polynomial.rootMultiplicity_eq_zero (p := Polynomial.C a) (by simp [Polynomial.IsRoot.def,ha]),
    zero_add,mult_power hb]

theorem Power.low (h : Power r s d m P B) (hb : B ≠ 0) :
    (face r s (m*d) P).natTrailingDegree = m * B.rootMultiplicity 0 := by
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',h.mult hb]

private theorem spacing {R : ℕ} (hg : Int.gcd R s = 1)
    {i j : ℕ} (hi : (face R s d P).coeff i ≠ 0)
    (hj : (face R s d P).coeff j ≠ 0) (hl : j ≤ i) : R ∣ i-j := by
  obtain ⟨u,-,hu⟩ := point_of_face_coeff hi
  obtain ⟨v,-,hv⟩ := point_of_face_coeff hj
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub hl]
  exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left
    ⟨v-u, by linear_combination hu - hv⟩

variable {R : ℕ}

theorem Chart.zero_spacing (h : Chart R s d m n P Q B) :
    R ∣ B.natDegree - B.rootMultiplicity 0 := by
  have each {l : ℕ} {U : LaurentPolyY K} (hp : Power R s d l U B) :
      R ∣ l * (B.natDegree - B.rootMultiplicity 0) := by
    rw [Nat.mul_sub,← hp.degree,← hp.low h.hb]
    have hn := hp.ne h.hb
    have ht : (face R s (l*d) U).coeff (face R s (l*d) U).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hn
    exact spacing h.hg ht (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hn)
      (Polynomial.natTrailingDegree_le_of_ne_zero ht)
  have hu := Nat.dvd_gcd (each h.fp) (each h.fq)
  rwa [Nat.gcd_mul_right,h.pair.idx.cop.gcd_eq_one,one_mul] at hu

variable [CharZero K]

theorem Chart.orbit {z : K} (h : Chart R s d m n P Q B) (hz : z ≠ 0) :
    (Polynomial.X ^ R - Polynomial.C (z^R)) ^ (m * B.rootMultiplicity z) ∣
      face R s (m*d) P := by
  rw [← h.fp.mult h.hb]
  apply binomial_dvd (by exact_mod_cast h.hr) hz (h.fp.ne h.hb)
  intro j hj
  exact spacing h.hg hj (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (h.fp.ne h.hb))
    (Polynomial.natTrailingDegree_le_of_ne_zero hj)

theorem Chart.cost {z : K} (h : Chart R s d m n P Q B) (hz : z ≠ 0) :
    R * B.rootMultiplicity z ≤ B.natDegree := by
  have hd := Polynomial.natDegree_le_of_dvd (h.orbit hz) (h.fp.ne h.hb)
  rw [h.fp.degree,Polynomial.natDegree_pow,
    degree_binomial (show 0 < R by exact_mod_cast h.hr),mul_assoc,mul_comm _ R] at hd
  exact le_of_mul_le_mul_left hd (by have := h.pair.idx.lower; omega)

end
end TruthMines.JacobianDegreeColumn
