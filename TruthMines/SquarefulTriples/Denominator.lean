import TruthMines.SquarefulTriples.Parametrize

/-!
# A uniform divisor of the normalization denominators

The content of a reflected triple divides `2abc Z³`, where `Z` is the
last coordinate of the seed. Both squared parameters can be removed
by Bézout's identity.
-/

namespace SquarefulTriples.Form

def weight (f : Form) := f.a * f.b * f.c

lemma weight_pos (f : Form) : 0 < f.weight := Nat.mul_pos (Nat.mul_pos f.ha f.hb) f.hc

lemma weight_dvd (f : Form) : f.a ∣ f.weight ∧ f.b ∣ f.weight ∧ f.c ∣ f.weight :=
  ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    dvd_mul_left _ _⟩

namespace Seed

variable {f : Form} (s : Seed f) {u : Dir}

def bound : ℕ := 2*f.weight*s.p.z.toNat^3

lemma bound_cast : (s.bound : ℤ) = 2 * f.a * f.b * f.c * s.p.z^3 := by
  simp only [bound,weight,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Int.toNat_of_nonneg s.pos.le]
  ring

lemma bound_pos : 0 < s.bound := Nat.mul_pos (Nat.mul_pos (by decide)
  f.weight_pos) (pow_pos (by have := s.pos; omega) _)

private lemma cancel_pair {x y d k : ℤ} (h : IsCoprime x y) (hx : d ∣ k*x)
    (hy : d ∣ k*y) : d ∣ k := by
  obtain ⟨a,b,he⟩ := h
  have hh : k = a*(k*x)+b*(k*y) := by linear_combination -k * he
  exact hh.symm ▸ dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)

lemma dvd_dot (hu : Canonical u) : ((s.raw u).content : ℤ) ∣ 2*s.p.z*s.dot u := by
  obtain ⟨hx,hy,hz⟩ := (s.raw u).content_dvd
  apply cancel_pair hu.1
  · have he : 2*s.p.z*s.dot u*u.1 = s.p.x*(s.raw u).z - s.p.z*(s.raw u).x := by
      simp only [raw]; ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hx _)
  · have he : 2*s.p.z*s.dot u*u.2 = s.p.y*(s.raw u).z - s.p.z*(s.raw u).y := by
      simp only [raw]; ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hy _)

theorem content_dvd_bound (hu : Canonical u) : (s.raw u).content ∣ s.bound := by
  rw [← Int.natCast_dvd_natCast,s.bound_cast]
  have hz := (s.raw u).content_dvd.2.2
  have hd := s.dvd_dot hu
  have hp := s.isotropic
  unfold value at hp
  apply cancel_pair (hu.1.pow (m := 2) (n := 2))
  · have he : 2*(f.a : ℤ)*f.b*f.c*s.p.z^3*u.1^2 =
        f.b * (f.a*s.p.x*u.1-f.b*s.p.y*u.2) * (2*s.p.z*s.dot u) +
        2*f.b^2*s.p.y^2*(s.raw u).z := by
      simp only [raw,dot,sqDir]
      linear_combination -2*f.a*f.b*s.p.z*u.1^2 * hp
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hz _)
  · have he : 2*(f.a : ℤ)*f.b*f.c*s.p.z^3*u.2^2 =
        f.a * (f.b*s.p.y*u.2-f.a*s.p.x*u.1) * (2*s.p.z*s.dot u) +
        2*f.a^2*s.p.x^2*(s.raw u).z := by
      simp only [raw,dot,sqDir]
      linear_combination -2*f.a*f.b*s.p.z*u.2^2 * hp
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hz _)

end Seed
end SquarefulTriples.Form
