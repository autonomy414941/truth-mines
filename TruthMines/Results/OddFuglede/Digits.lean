module

public import TruthMines.Results.OddFuglede.Channels

/-!
# Choosing one child per prefix
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

def assemble (x : ZMod m) (t : ZMod p) : ZMod (p*m) :=
  (((x.cast : ℤ) + (t.cast : ℤ)*m : ℤ) : ZMod (p*m))

def parentDigit (p m : ℕ) : ZMod (p*m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left _ _) _

lemma parentDigit_assemble (x : ZMod m) (t : ZMod p) :
    parentDigit p m (assemble x t) = x := by
  simp [assemble]

lemma sib_iff (x y : ZMod (p*m)) :
    siblings m x y ↔ parentDigit p m x = parentDigit p m y := by
  unfold siblings
  rw [same_iff]
  have e (a : ZMod (p*m)) : ((a.cast : ℤ) : ZMod m) = parentDigit p m a := by
    rw [← map_intCast (parentDigit p m), ZMod.intCast_zmod_cast]
  rw [e x, e y]

lemma assembled (x : ZMod m) (t u : ZMod p) : siblings m (assemble x t) (assemble x u) := by
  rw [sib_iff, parentDigit_assemble, parentDigit_assemble]

lemma digit_inj [NeZero m] (x : ZMod m) : Injective (assemble (p := p) x) := by
  intro u v e
  have hd := (same_iff _ _ _).mpr e
  apply cast_sep p
  apply Int.dvd_of_mul_dvd_mul_left (show (m : ℤ) ≠ 0 by exact_mod_cast NeZero.ne m)
  rw [Nat.cast_mul, mul_comm] at hd
  convert hd using 1
  ring

def digits (p m : ℕ) [NeZero p] [NeZero m] : ZMod m × ZMod p ≃ ZMod (p*m) :=
  Equiv.ofBijective (fun q => assemble q.1 q.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, mul_comm]⟩
    rintro ⟨x, t⟩ ⟨y, u⟩ (he : assemble x t = assemble y u)
    obtain rfl : x = y := by simpa only [parentDigit_assemble] using congrArg (parentDigit p m) he
    rw [digit_inj x he])

abbrev Pick (B : J → ℤ) (f : ZMod m → ZMod p) :=
  Σ x : ZMod m, Class (p*m) B (assemble x (f x))

def takeLabel (B : J → ℤ) (f : ZMod m → ZMod p) (j : Pick B f) := B j.2.val

omit [Fintype J] in
lemma take_inj (B : J → ℤ) (f : ZMod m → ZMod p) :
    Injective (fun j : Pick B f => j.2.val) := by
  rintro ⟨x, j⟩ ⟨y, k⟩ (he : j.val = k.val)
  have ex := j.property
  rw [he, k.property] at ex
  obtain rfl : y = x := by simpa only [parentDigit_assemble] using congrArg (parentDigit p m) ex
  rw [Subtype.ext he]

omit [Fintype J] in
lemma take_pre (B : J → ℤ) (f : ZMod m → ZMod p) (j : Pick B f) :
    (takeLabel B f j : ZMod m) = j.1 := by
  rw [takeLabel, ← map_intCast (parentDigit p m), j.2.property, parentDigit_assemble]

lemma sum_children [NeZero m] [NeZero p] {M : Type} [AddCommMonoid M] (B : J → ℤ) (g : J → M) :
    ∑ j, g j = ∑ x : ZMod m, ∑ t : ZMod p, ∑ j : Class (p*m) B (assemble x t), g j.val := by
  rw [← Fintype.sum_fiberwise (fun j => (B j : ZMod (p*m))) g,
    ← Equiv.sum_comp (digits p m), Fintype.sum_prod_type]
  rfl

lemma sum_blocks [NeZero m] [NeZero p] (B : J → ℤ) (d : ℤ) (z : K) :
    ∑ j, z ^ (d * B j) =
      ∑ x : ZMod m, ∑ t : ZMod p, block z (p*m) B (assemble x t) d := by
  rw [sum_children (p := p) (m := m) B]
  simp only [block_sum]

def EvenHigh (p m : ℕ) (B : J → ℤ) : Prop :=
  ∀ (x : ZMod m) (t u : ZMod p), Fintype.card (Class (p*m) B (assemble x t)) =
    Fintype.card (Class (p*m) B (assemble x u))

lemma EvenHigh.count [NeZero p] [NeZero m] (h : EvenHigh p m B) (f : ZMod m → ZMod p) :
    Fintype.card J = p * Fintype.card (Pick B f) := by
  rw [Fintype.card_sigma, mul_sum, show Fintype.card J = ∑ _j : J, (1:ℕ) by simp]
  rw [sum_children (p := p) (m := m) B]
  apply sum_congr rfl
  intro x _
  simp only [sum_const, card_univ, smul_eq_mul, mul_one]
  rw [sum_const_nat (s := (univ : Finset (ZMod p))) (f := fun t =>
    Fintype.card (Class (p*m) B (assemble x t))) (m := Fintype.card (Class (p*m) B (assemble x (f x))))
    (fun t _ => h x t (f x))]
  simp [ZMod.card]

end TruthMines.Results.OddFuglede
