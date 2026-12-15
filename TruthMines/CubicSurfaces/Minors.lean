import TruthMines.CubicSurfaces.Tangent
import Mathlib.Data.Nat.Prime.Int

/-! # Triple divisibility and the size of a minor -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

def minor (x y z : Point) (i j : Fin 4) :=
  x 3 * (y i * z j - z i * y j) - y 3 * (x i * z j - z i * x j) +
    z 3 * (x i * y j - y i * x j)

variable {x y z : Point} {B : ℕ}

lemma minor_bound (hx : Small B x) (hy : Small B y) (hz : Small B z)
    (i j : Fin 4) : (minor x y z i j).natAbs ≤ 6*B^3 := by
  have hb {a b c} (ha : Small B a) (hb : Small B b) (hc : Small B c) :
      (a 3 * (b i * c j - c i * b j)).natAbs ≤ B*(B*B+B*B) := by
    rw [Int.natAbs_mul]
    refine Nat.mul_le_mul (ha _) ((Int.natAbs_sub_le _ _).trans ?_)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hb _) (hc _)) (Nat.mul_le_mul (hc _) (hb _))
  unfold minor
  exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add
    ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hb hx hy hz) (hb hy hx hz)))
    (hb hz hx hy)).trans (by ring_nf; exact le_rfl))

variable {q : ℕ} [Fact q.Prime]

def unitAt (q : ℕ) (x : Point) := (x 3 : ZMod q) ≠ 0

lemma difference (hx : unitAt q x) (hy : unitAt q y)
    (he : frame x (ZMod q) = frame y (ZMod q)) :
    ∃ v : Point, ∀ i, x 3 * y i - y 3 * x i = q * v i := by
  have h (i : Fin 4) : (q : ℤ) ∣ x 3 * y i - y 3 * x i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul,sub_eq_zero]
    have hi := congrFun he i
    unfold frame at hi
    exact (mul_comm _ _).trans (((div_eq_div_iff hx hy).mp hi).symm.trans (mul_comm _ _))
  exact Classical.axiomOfChoice h

lemma minor_zero {v u : Point} (hq : 2*B < q) (hw : unitAt q x)
    (hx : Small B x) (hy : Small B y) (hz : Small B z)
    (hv : ∀ i, x 3 * y i - y 3 * x i = q * v i)
    (hu : ∀ i, x 3 * z i - z 3 * x i = q * u i)
    {i j : Fin 4} (hd : (q : ℤ) ∣ v i * u j - u i * v j) : minor x y z i j = 0 := by
  have hco : IsCoprime (q : ℤ) (x 3) :=
    (Nat.prime_iff_prime_int.mp (Fact.out : q.Prime)).coprime_iff_not_dvd.mpr
      fun h => hw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have he : x 3 * minor x y z i j = (q : ℤ)^2 * (v i * u j - u i * v j) := by
    calc
      _ = (q * v i)*(q * u j) - (q * u i)*(q * v j) := by
        rw [← hv,← hu,← hu,← hv,minor]
        ring
      _ = _ := by ring
  have hc : (q : ℤ)^3 ∣ minor x y z i j := by
    apply hco.pow_left.dvd_of_dvd_mul_left
    rw [he,show (q : ℤ)^3 = (q:ℤ)^2 * q by ring]
    exact mul_dvd_mul_left _ hd
  by_contra hn
  have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hc)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at hlo
  apply not_lt_of_ge (hlo.trans (minor_bound hx hy hz i j))
  calc
    _ ≤ (2*B)^3 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
    _ < q^3 := Nat.pow_lt_pow_left hq (by decide)

end CubicSurfaces
