module

public import TruthMines.Results.ModularSwitch.List
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Expansion in additive characters of the bottom residue group
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {K : Type} [Field K] {m N : ℕ} [NeZero m] {ζ : K}

def charVal (ζ : K) (a : ZMod m) : K := ζ^a.val

omit [NeZero m] in
@[simp] theorem char_zero (ζ : K) : charVal ζ (0 : ZMod m) = 1 := by simp [charVal]

omit [NeZero m] in
theorem char_cast (h : IsPrimitiveRoot ζ m) (j : ℕ) :
    charVal ζ (j : ZMod m) = ζ^j := by
  rw [charVal, ZMod.val_natCast]
  calc
    _ = ζ^(j%m + m*(j/m)) := by rw [pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem char_add (h : IsPrimitiveRoot ζ m) (u v : ZMod m) :
    charVal ζ (u+v) = charVal ζ u * charVal ζ v := by
  change charVal ζ (u+v) = ζ^u.val * ζ^v.val
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val, pow_add] using char_cast h (u.val+v.val)

theorem char_sum {ι : Type} (h : IsPrimitiveRoot ζ m) (s : Finset ι) (f : ι → ZMod m) :
    charVal ζ (∑ i ∈ s, f i) = ∏ i ∈ s, charVal ζ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, char_add h, ih]

theorem char_one (h : IsPrimitiveRoot ζ m) (u : ZMod m) : charVal ζ u = 1 ↔ u = 0 := by
  refine ⟨fun hu => ?_, fun e => by rw [e, char_zero]⟩
  have hv : u.val = 0 := h.pow_inj u.val_lt (NeZero.pos m) (hu.trans (pow_zero ζ).symm)
  simpa [hv] using (ZMod.natCast_zmod_val u).symm

theorem char_orthogonal (h : IsPrimitiveRoot ζ m) (u : ZMod m) :
    ∑ v : ZMod m, charVal ζ (v*u) = if u = 0 then (m:K) else 0 := by
  by_cases hu : u = 0
  · simp [hu, ZMod.card]
  · simp only [hu, ↓reduceIte]
    let G := ∑ v : ZMod m, charVal ζ (v*u)
    have he : G * charVal ζ u = G := by
      unfold G
      rw [sum_mul]
      apply Fintype.sum_equiv (Equiv.addRight (1:ZMod m))
      intro v
      change charVal ζ (v*u) * charVal ζ u = charVal ζ ((v+1)*u)
      rw [add_mul, one_mul, char_add h]
    exact (mul_eq_zero.mp (show G * (charVal ζ u - 1) = 0 by
      rw [mul_sub, he, mul_one, sub_self])).resolve_right
      (sub_ne_zero.mpr (mt (char_one h u).mp hu))

abbrev Freq (N m : ℕ) := Fin N → ZMod m

def wave (ζ : K) (u : Freq N m) (x : Point N) : K := charVal ζ (∑ i ∈ x, u i)

omit [NeZero m] in
@[simp] theorem wave_zero (ζ : K) (x : Point N) : wave ζ (0 : Freq N m) x = 1 := by
  simp [wave]

theorem wave_add (h : IsPrimitiveRoot ζ m) (u v : Freq N m) :
    (fun x => wave ζ u x * wave ζ v x) = wave ζ (u+v) := by
  funext x
  simp only [wave, Pi.add_apply, sum_add_distrib, char_add h]


end TruthMines.Results.ModularSwitch
