module

public import TruthMines.Results.JacobianDegreeColumn.Reduced
public import TruthMines.Results.JacobianConjecture.JosephCentralTheorem
public import TruthMines.Results.JacobianDegreeColumn.Euler
public import TruthMines.Results.JacobianF11.Visible


/-!
# Basic faces and the central equation
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {m n : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}

/-- Data preserved under the changes of coordinates. -/
structure Pair (m n : ℕ) (P Q : LaurentPolyY K) : Prop where
  idx : Reduced m n
  unit : ∃ a : K, a ≠ 0 ∧ laurentBracket P Q = C a

/-- A face power after setting x = 1. -/
def Power (r s d : ℤ) (m : ℕ) (P : LaurentPolyY K) (B : Polynomial K) : Prop :=
  ∃ a : K, a ≠ 0 ∧ face r s (m*d) P = Polynomial.C a * B^m

structure Chart (r s d : ℤ) (m n : ℕ) (P Q : LaurentPolyY K) (B : Polynomial K) : Prop where
  pair : Pair m n P Q
  hr : 0 < r
  hg : r.gcd s = 1
  he : 0 < r+s
  hd : 0 < d
  bp : Bound r s (m*d) P
  bq : Bound r s (n*d) Q
  hb : B ≠ 0
  fp : Power r s d m P B
  fq : Power r s d n Q B
  aux : ∃ T c, Euler d (r+s) B T c ∧ r ∣ (T.natDegree : ℤ) - 1

variable [CharZero K]

private theorem cancel_basic {r d e : ℤ} {a : K} {T : Polynomial K}
    (hm : 0 < m) (hr : 0 < r) (hd : 0 < d) (he : 0 < e) (ha : a ≠ 0) (hb : B ≠ 0)
    (h : Polynomial.C (r : K) * (Polynomial.C a * B^m) =
      Polynomial.C (e : K) * T * (Polynomial.C a * B^m).derivative -
      Polynomial.C (((m : ℤ)*d : ℤ) : K) * T.derivative * (Polynomial.C a * B^m)) :
    ∃ c, Euler d e B T c := by
  let c : K := -(r : K) / m
  have hu : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hr.ne')) hu
  have hc' : c * m = -(r : K) := div_mul_cancel₀ _ hu
  have v := congrArg (Polynomial.C : K →+* Polynomial K) hc'
  rw [map_mul,map_neg] at v
  have eq : Polynomial.C (d : K) * B * T.derivative -
      Polynomial.C (e : K) * B.derivative * T = Polynomial.C c * B := by
    rw [Int.cast_mul, Int.cast_natCast, Polynomial.derivative_C_mul, map_mul (Polynomial.C : K →+* Polynomial K)] at h
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
      (Polynomial.C_ne_zero.mpr hu) (Polynomial.C_ne_zero.mpr ha)) (pow_ne_zero m hb))
    linear_combination B * h + Polynomial.C (e : K) * T * Polynomial.C a *
      (derivative_times_power B m) - Polynomial.C a * B^m * B * v
  refine ⟨c, hd, he, hb, ?_, hc, eq⟩
  intro ht
  rw [ht, map_zero, mul_zero, mul_zero, sub_zero] at eq
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hb eq.symm

theorem Pair.chart (h : Pair m n P Q) (hr : 0 < r) (hg : r.gcd s = 1)
    (he : 0 < r+s) (hd : 0 < d) (bp : Bound r s (m*d) P) (bq : Bound r s (n*d) Q)
    (hp : face r s (m*d) P ≠ 0) (hq : face r s (n*d) Q ≠ 0)
    (hgap : r+s < ((m : ℤ)+n)*d) : ∃ B, Chart r s d m n P Q B := by
  obtain ⟨a,ha,hJ⟩ := h.unit
  have h₀ : Bound r s 0 (laurentBracket P Q) := by rw [hJ]; exact bound_C _ _ _
  obtain ⟨B,hB,fp,fq⟩ :=
    h.idx.common hd.ne' hp hq (bp.commutes bq h₀ (by linarith))
  refine ⟨B,h,hr,hg,he,hd,bp,bq,hB,fp,fq,?_⟩
  have hm : 0 < m := by have := h.idx.lower; omega
  have ht : homogPart r s (m*d) P ≠ 0 := by
    intro hw
    exact hp (by rw [face,hw,map_zero])
  obtain ⟨-,hv,hl⟩ := vWeight_eq_of_homogPart_ne_zero bp ht
  have hpos : 0 < vWeight r s P := hv.symm ▸ mul_pos (by exact_mod_cast hm) hd
  obtain ⟨_,_,_,F,_,hf,_,hj,_⟩ := laurent_central_theorem hg he hpos ha hJ
  rw [hl] at hj
  have hu := dehomX_laurentBracket_of_isWeightedHomog hf (homogPart_isWeightedHomog r s (m*d) P)
  obtain ⟨b,hb,fb⟩ := fp
  rw [hj, ← face, fb] at hu
  obtain ⟨c,hc⟩ := cancel_basic hm hr hd he hb hB hu
  refine ⟨dehomX F,c,hc,?_⟩
  have ht' : face r s (r+s) F = dehomX F := by
    rw [face,homogPart_eq_self_of_isWeightedHomog hf]
  have ht₁ : (face r s (r+s) F).coeff (dehomX F).natDegree ≠ 0 := by
    rw [ht',Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hc.ht
  obtain ⟨i,-,hi⟩ := point_of_face_coeff ht₁
  exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left
    ⟨1-i, by linear_combination hi⟩

end
end TruthMines.JacobianDegreeColumn
