module

public import TruthMines.Results.SphericalPoints.Signatures
public import TruthMines.Results.SphericalPoints.Witness
public import TruthMines.Results.SphericalPoints.Statement

/-!
# Exhaustion of the ordered spherical signatures

The numerical condition alone implies the existence of the binary-form
data and a positive primitive point. Keeping all three cyclic orders
together handles the distinguished position of the sum.
-/

@[expose] public section

namespace SphericalPoints

variable {p q r k : ℕ}

lemma exponent_rotate (p q r : ℕ) : exponent q r p = exponent p q r := by
  unfold exponent
  ring

def Populated (p q r : ℕ) :=
  Fits p q r ∧ Witness p q r ∧ Witness q r p ∧ Witness r p q

lemma Populated.rotate (h : Populated p q r) : Populated q r p :=
  ⟨h.1.rotate,h.2.2.1,h.2.2.2,h.2.1⟩

lemma double_two (hk : 2 ≤ k) : Populated 2 2 k :=
  ⟨dihedral hk,witness_sum hk,(witness_leg hk).swap,witness_leg hk⟩

lemma two_three (hk : 3 ≤ k) (hk' : k ≤ 5) : Populated 2 3 k ∧ Populated 2 k 3 :=
  ⟨⟨(exceptional hk hk').1,witness_23 hk',witness_3k k,(witness_2k hk').swap⟩,
   ⟨(exceptional hk hk').2,witness_2k hk',(witness_3k k).swap,(witness_23 hk').swap⟩⟩

lemma reciprocal (ha : 0 < p) (h : p ≤ q) : 1/(q:ℝ) ≤ 1/(p:ℝ) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

lemma single_two (hq : 2 ≤ q) (hr : 2 ≤ r) (he : 0 < exponent 2 q r) : Populated 2 q r := by
  by_cases h : q = 2
  · subst q; exact double_two hr
  by_cases h' : r = 2
  · subst r; exact (double_two hq).rotate
  have hq' : 3 ≤ q := by omega
  have hr' : 3 ≤ r := by omega
  unfold exponent at he
  by_cases h₁ : q = 3
  · subst q
    apply (two_three hr' _).1
    by_contra! h₂
    have := reciprocal (by decide : 0 < 6) h₂
    norm_num at he this
    linarith
  have hq4 : 4 ≤ q := by omega
  have hr3 : r = 3 := by
    by_contra hn
    have a := reciprocal (by decide : 0 < 4) hq4
    have b := reciprocal (by decide : 0 < 4) (by omega : 4 ≤ r)
    norm_num at he a b
    linarith
  subst r
  apply (two_three hq' _).2
  by_contra! h₂
  have := reciprocal (by decide : 0 < 6) h₂
  norm_num at he this
  linarith

theorem classify (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (he : 0 < exponent p q r) : Populated p q r := by
  by_cases x : p = 2
  · subst p; exact single_two hq hr he
  by_cases y : q = 2
  · subst q
    exact (single_two hr hp (by rwa [exponent_rotate])).rotate.rotate
  by_cases z : r = 2
  · subst r
    exact (single_two hp hq (by rwa [exponent_rotate,exponent_rotate])).rotate
  have a := reciprocal (by decide : 0 < 3) (by omega : 3 ≤ p)
  have b := reciprocal (by decide : 0 < 3) (by omega : 3 ≤ q)
  have c := reciprocal (by decide : 0 < 3) (by omega : 3 ≤ r)
  unfold exponent at he
  norm_num at he a b c
  linarith

end SphericalPoints
