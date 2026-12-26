module

public import TruthMines.Results.DihedralPoints.Unramified

/-!
# A uniform bound on the content and the bad primes

Any integer dividing both coordinates of a lift divides its fixed
denominator. All common prime factors of the two reconstructed
summands also divide this denominator.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra

namespace DihedralPoints

variable {f : Form} {k d p : ℕ} {F v : O f} {B : ℝ} {x y : ℤ}

lemma pack_primitive {z : ℕ} (h : Point f k x y z) : Primitive (pack f x y) := by
  simp only [Primitive,pack,Int.natAbs_mul,Int.natAbs_natCast]
  have hh := h.prim
  rw [sq,sq] at hh
  exact Nat.Coprime.of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    (Nat.Coprime.of_dvd_left (by rw [← mul_assoc]; exact dvd_mul_right ..) hh)

lemma Primitive.scalar (h : Primitive v) {r : ℕ} (hd : (d : O f) ∣ (r : O f) * v) :
    d ∣ r := by
  have hh := scalar_iff.mp hd
  simp [Int.natAbs_mul] at hh
  have he := Nat.dvd_gcd hh.1 hh.2
  rw [Nat.gcd_mul_left,h.gcd_eq_one,mul_one] at he
  exact he

lemma Lifted.divisor (h : Lifted k B F v) (hk : 0 < k) (hd : (d : O f) ∣ v) :
    d ∣ denom f F := by
  obtain ⟨_,⟨x,y,z,hp,_,rfl⟩,hl⟩ := h
  apply (Nat.pow_dvd_pow_iff hk.ne').mp
  apply (pack_primitive hp).scalar
  rw [Nat.cast_pow,Nat.cast_pow,← (show F * v^k = _ from hl)]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd k) _

lemma denom_mul (F : O f) : f.a * f.b ∣ denom f F :=
  dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma Primitive.bad (h : Primitive v) (hd : d ∣ denom f F)
    (hl : Lift k F ((d : O f) * v) (pack f x y))
    (hp : p.Prime) (hx : p ∣ f.a * x.natAbs^2) (hy : p ∣ f.b * y.natAbs^2) :
    p ∣ denom f F := by
  by_contra he
  have hc := hp.coprime_iff_not_dvd.mpr he
  have ha := Nat.Coprime.of_dvd_right (denom_mul F) hc
  obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp ha
  have hr := hp.dvd_of_dvd_pow (h₁.dvd_of_dvd_mul_left hx)
  have hi := hp.dvd_of_dvd_pow (h₂.dvd_of_dvd_mul_left hy)
  have hpack : (p : O f) ∣ pack f x y := by
    refine scalar_iff.mpr ⟨?_,hi⟩
    simp only [pack,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_of_dvd_right hr _
  obtain ⟨hc₁,hc₂⟩ := Nat.coprime_mul_iff_right.mp hc
  apply h.not_nil (k := k) hp hc₁
  apply (cast_coprime ((Nat.Coprime.of_dvd_right hd hc).pow_right k)).dvd_of_dvd_mul_left
  rw [Nat.cast_pow,← mul_pow]
  apply (cast_coprime hc₂).dvd_of_dvd_mul_left
  rw [N_prod,mul_comm F, mul_assoc,show F * _ = _ from hl]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpack _) _

end DihedralPoints
