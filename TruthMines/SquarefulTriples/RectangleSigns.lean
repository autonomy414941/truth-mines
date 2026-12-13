import TruthMines.SquarefulTriples.PrimeRectangle

/-!
# Local solubility of a monochromatic rectangle

Two primes with equal signs at a third prime multiply to a square modulo
that prime. We use both directions of the Legendre symbol independently.
A common residue of the smaller primes rules out the dyadic obstruction.
-/

open Filter Finset Real

noncomputable section

namespace SquarefulTriples.Rectangles

variable {p q : ℕ} {u v : ℕ × ℕ} {b : Box} {j : Colour}

def sign (p q : ℕ) : Bool := decide (legendre p q = 1)

def colour (p q : ℕ) : Colour := (p,sign p q,sign q p)

lemma sign_value (hp : p.Prime) (hc : p.Coprime q) :
    legendre p q = if sign p q then 1 else -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (↑(q:ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hc
  by_cases he : legendre p q = 1
  · simp [sign,he]
  have hu : legendreSym p q ≠ 1 := by simpa [legendre,hp] using he
  rw [sign,decide_eq_false he]
  simp only [Bool.false_eq_true,↓reduceIte,legendre,dite_eq_left hp]
  exact (legendreSym.eq_neg_one_iff_not_one p hn).mpr hu

lemma good_symbol (hp : p.Prime) (hc : p.Coprime (number v))
    (h : sign p v.1 = sign p v.2) : legendre p (number v) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_right.mp hc
  have hm : legendre p (number v) = legendre p v.1 * legendre p v.2 := by
    simp only [number,Nat.cast_mul,legendre,dite_eq_left hp]
    exact legendreSym.mul p _ _
  rw [hm,sign_value hp ha,sign_value hp hb,h]
  split <;> norm_num

lemma PrimeBox.symbols (h : PrimeBox b) (hm : Mono colour j b) :
    (legendre b.1.1 (number b.2) = 1 ∧ legendre b.1.2 (number b.2) = 1) ∧
    (legendre b.2.1 (number b.1) = 1 ∧ legendre b.2.2 (number b.1) = 1) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hm
  obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp h.prime
  obtain ⟨hc,hd⟩ := Nat.coprime_mul_iff_left.mp h.prime.symm
  exact ⟨⟨good_symbol h.lo.left ha (congrArg (fun z => z.2.1) (h₁.trans h₃.symm)),
    good_symbol h.lo.right hb (congrArg (fun z => z.2.1) (h₂.trans h₄.symm))⟩,
    good_symbol h.hi.left hc (congrArg (fun z => z.2.2) (h₁.trans h₂.symm)),
    good_symbol h.hi.right hd (congrArg (fun z => z.2.2) (h₃.trans h₄.symm))⟩

lemma PrimeBox.dyadic (h : PrimeBox b) (hm : Mono colour j b) :
    h.form.sigmaTwo = 1 := by
  have he : (b.1.1 : ZMod 4) = b.1.2 :=
    congrArg Prod.fst (hm.1.1.trans hm.1.2.symm)
  have hn : ¬ h.form.Obstruction := by
    intro ht
    have hu : (number b.1 : ZMod 4) = -(1:ZMod 4) := by
      simpa only [form,Nat.cast_one] using ht.1.trans ht.2
    rw [number,Nat.cast_mul,he] at hu
    exact (by decide : ∀ a : ZMod 4, a*a ≠ -1) _ hu
  rw [Form.sigmaTwo,ite_eq_right (fun ha => hn ha.2)]
  simp [Form.rawTwo,form,h.lo.odd,h.hi.odd]

end SquarefulTriples.Rectangles
