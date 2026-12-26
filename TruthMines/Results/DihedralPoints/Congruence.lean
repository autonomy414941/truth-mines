module

public import TruthMines.Results.DihedralPoints.Content

/-!
# Lifting the integral and local conditions through a congruence
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra

namespace DihedralPoints

variable {f : Form} {k d A z : ℕ} {F v w : O f} {x y : ℤ}

def modulus (k : ℕ) (F : O f) := denom f F ^ (k + 2)

lemma modulus_pos (k : ℕ) (h : F ≠ 0) : 0 < modulus k F := pow_pos (denom_pos _ h) _

lemma shift_square (a d : ℕ) (x u : ℤ) :
    a * x.natAbs^2 ≡ a * (x + d*u).natAbs^2 [MOD d] := by
  apply Nat.ModEq.mul_left
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [sq_abs,sq_abs]
  exact ⟨2*x*u+d*u^2, by ring⟩

lemma shift_norm (h : (d : O f) ∣ w - v) (hd : d ∣ A * N f v) :
    d ∣ A * N f w := by
  have he : N f v ≡ N f w [MOD d] := by
    obtain ⟨q,hq⟩ := h
    rw [sub_eq_iff_eq_add'.mp hq]
    simp only [N,re_add,im_add,re_mul,im_mul,re_natCast,im_natCast,zero_mul,mul_zero,
      add_zero]
    exact (by simpa only [one_mul] using shift_square 1 d v.re q.re :
      v.re.natAbs^2 ≡ (v.re + d*q.re).natAbs^2 [MOD d]).add
      (shift_square _ d v.im q.im)
  exact ((he.mul_left A).dvd_iff (dvd_refl _)).mp hd

lemma shift_lift (hl : Lift k F v (pack f x y))
    (h : (modulus k F : O f) ∣ w - v) :
    ∃ (s t : ℤ), Lift k F w (pack f (x + denom f F*s) (y + denom f F*t)) := by
  let D := denom f F
  have ha : f.a ∣ D := dvd_trans (dvd_mul_right ..) (denom_mul F)
  have he : (D^k * D * f.a : O f) ∣ F * w^k - F * v^k := by
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    refine dvd_trans ?_ (h.trans (sub_dvd_pow_sub_pow ..))
    unfold modulus
    rw [Nat.cast_pow,pow_add,sq,← mul_assoc]
    obtain ⟨u,hu⟩ := ha
    have hc : (f.a : O f) ∣ D := ⟨u, by exact_mod_cast hu⟩
    exact mul_dvd_mul_left _ hc
  obtain ⟨q,hq⟩ := he
  refine ⟨q.re,f.a*q.im,?_⟩
  have hpack : pack f (x + D*q.re) (y + D*(f.a*q.im)) =
      pack f x y + (D*f.a : O f) * q := by
    ext <;> simp [pack] <;> ring
  change F * w^k = (D : O f)^k * pack f (x + D*q.re) (y + D*(f.a*q.im))
  rw [hpack,sub_eq_iff_eq_add.mp hq,show F * v^k = _ from hl]
  dsimp [D]
  ring

lemma shift_primitive {u : O f} (hu : Primitive u) (hd : d ∣ denom f F)
    (hp : Point f k x y z) (s t : ℤ)
    (hl : Lift k F ((d : O f)*u) (pack f (x + denom f F*s) (y + denom f F*t))) :
    Nat.Coprime (f.a * (x + denom f F*s).natAbs^2) (f.b * (y + denom f F*t).natAbs^2) := by
  apply Nat.coprime_of_dvd'
  intro p hpr hx hy
  have hm := hu.bad hd hl hpr hx hy
  have hr := ((shift_square _ _ _ _).dvd_iff hm).mpr hx
  have hi := ((shift_square _ _ _ _).dvd_iff hm).mpr hy
  exact (Nat.dvd_gcd hr hi).trans (dvd_of_eq hp.prim)

end DihedralPoints
