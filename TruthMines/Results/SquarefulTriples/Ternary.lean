module

public import TruthMines.Results.SquarefulTriples.Reflection

/-!
# Integral ternary lattices

The lattice is given in ambient diagonal coordinates. Its determinant
is the product of the three positive diagonal coefficients. Dividing
the restriction of the signed pairing by this index gives determinant
minus one. We also use the positive definite companion pairing.
-/

@[expose] public section

namespace SquarefulTriples

namespace Coord

def lin (p q : Coord) (a b : ℤ) : Coord :=
  ⟨a*p.x + b*q.x, a*p.y + b*q.y, a*p.z + b*q.z⟩

def vol (p q r : Coord) : ℤ :=
  p.x * (q.y*r.z - q.z*r.y) + p.y * (q.z*r.x - q.x*r.z) + p.z * (q.x*r.y - q.y*r.x)

lemma vol_flip (p q r : Coord) : q.vol p r = -p.vol q r := by unfold vol; ring

lemma vol_swap (p q r : Coord) : p.vol r q = -p.vol q r := by unfold vol; ring

lemma vol_roll (p q r : Coord) : r.vol p q = p.vol q r := by unfold vol; ring

lemma vol_lin (p q r u : Coord) (a b : ℤ) :
    p.vol (q.lin u a b) r = a * p.vol q r + b * p.vol u r := by
  unfold vol lin
  ring

lemma vol_pair (p q r : Coord) (a b c d : ℤ) :
    p.vol (q.lin r a b) (q.lin r c d) = (a*d-b*c)*p.vol q r := by
  unfold vol lin
  ring

end Coord

namespace Form

variable (f : Form) (p q r : Coord)

def index : ℤ := f.a * (f.b : ℤ) * f.c

lemma index_pos : 0 < f.index := by
  have := f.ha
  have := f.hb
  have := f.hc
  unfold index
  positivity

def eu (p q : Coord) : ℤ := f.a * p.x*q.x + f.b * p.y*q.y + f.c * p.z*q.z

lemma eu_symm : f.eu p q = f.eu q p := by unfold eu; ring

lemma eu_lin (a b : ℤ) : f.eu p (q.lin r a b) = a * f.eu p q + b * f.eu p r := by
  unfold eu Coord.lin
  ring

lemma eu_quad (a b : ℤ) :
    f.eu (p.lin q a b) (p.lin q a b) = a^2*f.eu p p + 2*a*b*f.eu p q + b^2*f.eu q q := by
  unfold eu Coord.lin
  ring

lemma eu_pos (h : p.vol q r ≠ 0) : 0 < f.eu p p := by
  have ha : (0 : ℤ) < f.a := by exact_mod_cast f.ha
  have hb : (0 : ℤ) < f.b := by exact_mod_cast f.hb
  have hc : (0 : ℤ) < f.c := by exact_mod_cast f.hc
  rw [eu,mul_assoc,mul_assoc (f.b : ℤ),mul_assoc (f.c : ℤ),← sq,← sq,← sq]
  by_cases hx : p.x = 0
  · by_cases hy : p.y = 0
    · have hz : p.z ≠ 0 := by intro hz; apply h; simp [Coord.vol,hx,hy,hz]
      positivity
    positivity
  positivity

lemma pairing_symm : f.pairing p q = f.pairing q p := by unfold pairing; ring

lemma pairing_lin (a b : ℤ) :
    f.pairing p (q.lin r a b) = a * f.pairing p q + b * f.pairing p r := by
  unfold pairing Coord.lin
  ring

lemma pairing_quad (a b : ℤ) :
    f.pairing (p.lin q a b) (p.lin q a b) =
      a^2*f.pairing p p + 2*a*b*f.pairing p q + b^2*f.pairing q q := by
  unfold pairing Coord.lin
  ring

lemma eu_dom : |f.pairing p p| ≤ f.eu p p := by
  have ha := mul_nonneg (Int.natCast_nonneg f.a) (sq_nonneg p.x)
  have hb := mul_nonneg (Int.natCast_nonneg f.b) (sq_nonneg p.y)
  have hc := mul_nonneg (Int.natCast_nonneg f.c) (sq_nonneg p.z)
  unfold pairing eu
  rw [abs_le]
  constructor <;> linarith

end Form

/-- A rank three lattice in the ambient diagonal coordinates, specified
by a membership test and closure under integral linear combinations. -/
structure Ternary (f : Form) where
  mem : Coord → Prop
  combine : ∀ {p q}, mem p → mem q → ∀ a b, mem (p.lin q a b)
  integral : ∀ {p q}, mem p → mem q → f.index ∣ f.pairing p q
  exists_basis : ∃ p q r, mem p ∧ mem q ∧ mem r ∧ p.vol q r ^ 2 = f.index ^ 2

end SquarefulTriples
