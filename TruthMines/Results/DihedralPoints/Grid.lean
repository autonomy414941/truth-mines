module

public import TruthMines.Results.DihedralPoints.Equation
public import Mathlib.RingTheory.Int.Basic

/-!
# A short representative in the congruence lattice

The two coordinates have size at most the integer square root of the
modulus. In the application this bounds the norm after dividing by z.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana QuadraticAlgebra

namespace DihedralPoints

variable {f : Form} {z : ℕ}

lemma grid (α : O f) (hz : 0 < z) :
    ∃ w : O f, w ≠ 0 ∧ N f w ≤ (1 + disc f) * z ∧
      (z : ℤ) ∣ α.im * w.re - α.re * w.im := by
  let : NeZero z := ⟨hz.ne'⟩
  let D := Fin (z.sqrt + 1) × Fin (z.sqrt + 1)
  let g : D → ZMod z := fun p => α.im * p.1.val - α.re * p.2.val
  have hc : Fintype.card (ZMod z) < Fintype.card D := by
    simpa [D,ZMod.card] using Nat.lt_succ_sqrt z
  obtain ⟨p,q,hpq,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  let w : O f := ⟨(p.1.val : ℤ) - q.1.val,(p.2.val : ℤ) - q.2.val⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · intro h
    apply hpq
    have hr := congrArg re h
    have hi := congrArg im h
    simp [w] at hr hi
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have hs (x y : Fin (z.sqrt+1)) : ((x.val : ℤ) - y.val).natAbs ^ 2 ≤ z := by
      have h : ((x.val : ℤ) - y.val).natAbs ≤ z.sqrt := by omega
      rw [sq]
      exact (Nat.mul_le_mul h h).trans (Nat.sqrt_le _)
    rw [add_mul,one_mul]
    exact Nat.add_le_add (hs p.1 q.1) (Nat.mul_le_mul_left _ (hs p.2 q.2))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [w]
    push_cast
    dsimp [g] at he
    linear_combination he

lemma short (α : O f) (hz : 0 < z) (hc : Nat.Coprime α.im.natAbs z) :
    ∃ (w : O f) (h : ℤ) (q : O f),
      w ≠ 0 ∧ N f w ≤ (1 + disc f) * z ∧ w = h * α + z * q := by
  obtain ⟨w,hw,hn,u,hu⟩ := grid α hz
  obtain ⟨a,b,e⟩ : IsCoprime α.im (z : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)
  refine ⟨w,a*w.im,⟨a*u+b*w.re,b*w.im⟩,hw,hn,?_⟩
  ext <;> simp
  · linear_combination a * hu - w.re * e
  · linear_combination -w.im * e

end DihedralPoints
