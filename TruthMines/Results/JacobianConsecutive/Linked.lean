module

public import TruthMines.Results.JacobianDegreeColumn.Spacing
public import TruthMines.Core.Algebra.Polynomial.Wronskian


/-!
# The initial quotient of a positive discrepancy
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open Polynomial JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- A vanishing logarithmic derivative with a denominator. -/
def Ratio (d h : ℤ) (B F G : K[X]) : Prop :=
  C (d:K) * B * (G*derivative F-F*derivative G) =
    C (h:K) * derivative B * F * G

variable {B F G : K[X]} {d h : ℤ} {m : ℕ} {t : K} [CharZero K]

theorem Ratio.basic (e : Ratio (m*d) h (C t*B^m) F G)
    (ht : t ≠ 0) (hm : 0 < m) (hb : B ≠ 0) :
    Ratio d h B F G := by
  unfold Ratio at *
  rw [Int.cast_mul,Int.cast_natCast,map_mul,derivative_C_mul] at e
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ht)
    (C_ne_zero.mpr (show (m:K) ≠ 0 by exact_mod_cast hm.ne'))) (pow_ne_zero m hb))
  linear_combination B*e + C (h:K)*C t*F*G*(derivative_times_power B m)

theorem Ratio.raise {i j : ℕ} (e : Ratio i j B F G)
    (hb : B ≠ 0) (hf : F ≠ 0) (hg : G ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ F^i = C a * (B^j*G^i) := by
  have hw : derivative (F^i) * (B^j*G^i) = F^i * derivative (B^j*G^i) := by
    rw [derivative_mul]
    apply mul_left_cancel₀ (mul_ne_zero hb (mul_ne_zero hf hg))
    unfold Ratio at e
    simp only [Int.cast_natCast] at e
    linear_combination (F^i * B^j * G^i)*e +
      (B * G * B^j * G^i)*(derivative_times_power F i) -
      (F * G * F^i * G^i)*(derivative_times_power B j) -
      (B * F * F^i * B^j)*(derivative_times_power G i)
  obtain ⟨a,ha⟩ := TruthMines.Core.Algebra.Polynomial.Wronskian.eq_C_mul_of_derivative_wronskian
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero i hg)) hw
  refine ⟨a,?_,ha⟩
  intro h
  rw [h,map_zero,zero_mul] at ha
  exact pow_ne_zero _ hf ha

theorem Ratio.integer {j : ℕ} (e : Ratio d (d*j) B F G)
    (hd : 0 < d) (hb : B ≠ 0) (hf : F ≠ 0) (hg : G ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ F = C a * (B^j*G) := by
  have h : Ratio ((1:ℕ):ℤ) j B F G := by
    unfold Ratio at *
    rw [Int.cast_mul,Int.cast_natCast,map_mul] at e
    rw [Nat.cast_one,Int.cast_one,map_one,Int.cast_natCast]
    apply mul_left_cancel₀ (C_ne_zero.mpr (show (d:K) ≠ 0 by exact_mod_cast hd.ne'))
    linear_combination e
  simpa only [pow_one] using h.raise hb hf hg

theorem Ratio.indices (e : Ratio d h B F G) (hd : 0 < d)
    (hh : 0 < h) (hb : B ≠ 0) (hf : F ≠ 0) (hg : G ≠ 0) (z : K) :
    d * (F.natDegree - (G.natDegree:ℤ)) = h*B.natDegree ∧
    d * (F.rootMultiplicity z - (G.rootMultiplicity z:ℤ)) = h*B.rootMultiplicity z := by
  have he : Ratio (d.toNat:ℤ) (h.toNat:ℤ) B F G := by
    rwa [Int.toNat_of_nonneg hd.le,Int.toNat_of_nonneg hh.le]
  obtain ⟨c,hc,heq⟩ := he.raise hb hf hg
  have hn := mul_ne_zero (pow_ne_zero h.toNat hb) (pow_ne_zero d.toNat hg)
  have h₁ := congrArg (fun P : K[X] => (P.natDegree:ℤ)) heq
  have h₂ := congrArg (fun P : K[X] => (P.rootMultiplicity z:ℤ)) heq
  rw [natDegree_pow,natDegree_C_mul hc,natDegree_mul (pow_ne_zero _ hb) (pow_ne_zero _ hg),
    natDegree_pow,natDegree_pow] at h₁
  rw [mult_power hf,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hn),
    rootMultiplicity_eq_zero (p:=C c) (by simp [IsRoot.def,hc]),
    rootMultiplicity_mul hn,mult_power hb,mult_power hg] at h₂
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_zero,Int.toNat_of_nonneg hd.le,
    Int.toNat_of_nonneg hh.le] at h₁ h₂
  constructor <;> linarith

end
end TruthMines.JacobianConsecutive
