module

public import TruthMines.Results.AbcDensity.Basis

/-!
# Three primitive linear forms in the basis parameters

After dividing each coordinate by its prescribed modulus, every two by
two minor is, in absolute value, the remaining modulus. In particular
each of these three forms has coprime coefficients.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.AbcCounting

namespace TruthMines.Results.AbcDensity

abbrev Pair := ℕ × ℕ

def value (x : Point) (i : Pair) : ℤ := x.1*i.1 + x.2*i.2
def Free (x : Point) := Nat.Coprime x.1.natAbs x.2.natAbs

lemma det_nat {x y : Point} {d : ℕ} (h : |det x y| = d) : (det x y).natAbs = d := by
  exact_mod_cast (Int.natCast_natAbs _).trans h

lemma det_dvd {p : ℕ} {x : Point} (hx : p ∣ x.1.natAbs) (hy : p ∣ x.2.natAbs)
    (y : Point) : p ∣ (det x y).natAbs :=
  Int.natCast_dvd.mp (dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hx) _)
    (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hy) _))

lemma free_of_det {x y z : Point} {b c : ℕ} (hc : |det x y| = c) (hb : |det z x| = b)
    (hbc : Nat.Coprime b c) : Free x := by
  apply Nat.coprime_of_dvd'
  intro p _ hp hq
  rw [← hbc.gcd_eq_one, ← det_nat hc, ← det_nat ((det_flip z x).trans hb)]
  exact Nat.dvd_gcd (det_dvd hp hq z) (det_dvd hp hq y)

lemma first_combination (x y : Point) (i : Pair) :
    value x i * y.2 - value y i * x.2 = det x y * i.1 := by unfold value det; ring

lemma second_combination (x y : Point) (i : Pair) :
    value y i * x.1 - value x i * y.1 = det x y * i.2 := by unfold value det; ring

lemma value_inj {x y : Point} (hd : det x y ≠ 0) {i j : Pair}
    (hx : value x i = value x j) (hy : value y i = value y j) : i = j := by
  apply Prod.ext
  · have h := first_combination x y i
    rw [hx,hy,first_combination] at h
    exact_mod_cast mul_left_cancel₀ hd h.symm
  · have h := second_combination x y i
    rw [hx,hy,second_combination] at h
    exact_mod_cast mul_left_cancel₀ hd h.symm

lemma common_dvd_det {x y : Point} {i : Pair} (hi : Nat.Coprime i.1 i.2)
    {p : ℕ} (hx : (p : ℤ) ∣ value x i) (hy : (p : ℤ) ∣ value y i) :
    p ∣ (det x y).natAbs := by
  have ha := dvd_sub (dvd_mul_of_dvd_left hx y.2) (dvd_mul_of_dvd_left hy x.2)
  have hb := dvd_sub (dvd_mul_of_dvd_left hy x.1) (dvd_mul_of_dvd_left hx y.1)
  rw [first_combination] at ha
  rw [second_combination] at hb
  obtain ⟨r,s,h⟩ := hi.isCoprime
  apply Int.natCast_dvd.mp
  convert dvd_add (dvd_mul_of_dvd_right ha r) (dvd_mul_of_dvd_right hb s) using 1
  linear_combination -(det x y) * h

namespace Level

def row (x y : ℤ) (d : ℕ) : Point := (x / d, y / d)

lemma det_row {r s : Point} {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : (a:ℤ) ∣ r.1) (hy : (a:ℤ) ∣ r.2) (hz : (b:ℤ) ∣ s.1) (hw : (b:ℤ) ∣ s.2)
    (hd : |det r s| = (a:ℤ)*b*c) :
    |det (row r.1 r.2 a) (row s.1 s.2 b)| = (c:ℤ) := by
  have he : (a:ℤ)*b*det (row r.1 r.2 a) (row s.1 s.2 b) = det r s := by
    unfold det row
    dsimp
    calc
      _ = (a*(r.1/a))*(b*(s.2/b)) - (a*(r.2/a))*(b*(s.1/b)) := by ring
      _ = _ := by rw [Int.mul_ediv_cancel' hx, Int.mul_ediv_cancel' hy,
        Int.mul_ediv_cancel' hz, Int.mul_ediv_cancel' hw]
  apply mul_left_cancel₀ (show (a:ℤ)*b ≠ 0 by positivity)
  have he' := congrArg (fun z : ℤ => |z|) he
  rwa [abs_mul, abs_of_nonneg (show (0:ℤ) ≤ a*b by positivity), hd] at he'

structure Forms (M : Level) where
  x : Point
  y : Point
  z : Point
  xy : |det x y| = M.c
  yz : |det y z| = M.a
  zx : |det z x| = M.b

variable {M : Level} {u v : Point}

def Basis.forms (h : M.Basis u v) : M.Forms where
  x := row u.1 v.1 M.a
  y := row u.2 v.2 M.b
  z := row (-(u.1+u.2)) (-(v.1+v.2)) M.c
  xy := det_row (r := (u.1,v.1)) (s := (u.2,v.2)) M.ha M.hb
    h.1.1 h.2.1.1 h.1.2.1 h.2.1.2.1 (by
      rw [show det (u.1,v.1) (u.2,v.2) = det u v by simp [det,mul_comm], h.2.2]
      simp [index])
  yz := det_row (r := (u.2,v.2)) (s := (-(u.1+u.2),-(v.1+v.2))) M.hb M.hc
    h.1.2.1 h.2.1.2.1 h.1.2.2 h.2.1.2.2 (by
      rw [show det (u.2,v.2) (-(u.1+u.2),-(v.1+v.2)) = det u v by unfold det; dsimp; ring,
        h.2.2]
      simp only [index,Nat.cast_mul]; ring)
  zx := det_row (r := (-(u.1+u.2),-(v.1+v.2))) (s := (u.1,v.1)) M.hc M.ha
    h.1.2.2 h.2.1.2.2 h.1.1 h.2.1.1 (by
      rw [show det (-(u.1+u.2),-(v.1+v.2)) (u.1,v.1) = det u v by unfold det; dsimp; ring,
        h.2.2]
      simp only [index,Nat.cast_mul]; ring)

lemma Forms.free (f : M.Forms) : Free f.x ∧ Free f.y ∧ Free f.z :=
  ⟨free_of_det f.xy f.zx M.bc, free_of_det f.yz f.xy M.ca, free_of_det f.zx f.yz M.ab⟩

def Forms.point (f : M.Forms) (i : Pair) : Signed :=
  (M.a * value f.x i, M.b * value f.y i, M.c * value f.z i)

lemma Forms.injective (f : M.Forms) : Function.Injective f.point := by
  have ha := M.ha
  have hb := M.hb
  have hc := M.hc
  intro i j h
  have hd : det f.x f.y ≠ 0 := abs_pos.mp (by rw [f.xy]; positivity)
  exact value_inj hd (mul_left_cancel₀ (show (M.a:ℤ) ≠ 0 by positivity)
    (congrArg Prod.fst h)) (mul_left_cancel₀ (show (M.b:ℤ) ≠ 0 by positivity)
    (congrArg (fun u : Signed => u.2.1) h))

private lemma row_value {x y : ℤ} {d : ℕ} (hx : (d:ℤ) ∣ x) (hy : (d:ℤ) ∣ y) (i : Pair) :
    d * value (row x y d) i = x*i.1 + y*i.2 := by
  unfold row value
  dsimp
  rw [mul_add, ← mul_assoc, ← mul_assoc, Int.mul_ediv_cancel' hx, Int.mul_ediv_cancel' hy]

lemma Basis.point (h : M.Basis u v) (i : Pair) :
    h.forms.point i = (u.1*i.1 + v.1*i.2, u.2*i.1 + v.2*i.2,
      -(u.1*i.1 + v.1*i.2 + (u.2*i.1 + v.2*i.2))) := by
  unfold Forms.point forms
  dsimp
  rw [row_value h.1.1 h.2.1.1, row_value h.1.2.1 h.2.1.2.1, row_value h.1.2.2 h.2.1.2.2]
  congr 2
  ring

end Level
end TruthMines.Results.AbcDensity
