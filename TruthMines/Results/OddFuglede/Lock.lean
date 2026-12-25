module

public import TruthMines.Results.OddFuglede.Contraction

/-!
# Equality of the Gram matrices on a smallest low class
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

def lowBlock (z : ℂ) (A : I → ℤ) (B : J → ℤ) (u : ZMod p) (x : ZMod (p*m)) :
    Matrix (Class p A u) (Class p A u) ℂ :=
  Matrix.of fun i j => block z (p*m) B x (A i.val - A j.val)

def outside (z : ℂ) (A : I → ℤ) (B : J → ℤ) (u : ZMod p) (x : ZMod (p*m)) :
    Matrix (Class p A u) (Class p A u) ℂ :=
  Matrix.of fun i j => ∑ a : {i // ¬(A i : ZMod p) = u},
    block z (p*m) B x (A i.val - A a.val) * block z (p*m) B x (A a.val - A j.val)

variable {w : ℂ}

lemma Pair.split_gram (h : Pair ℂ (p*m*b) A B) (hp : p.Prime) (hm : m = p^n)
    (hc : p.Coprime b) {c : ℤ} (hs : ((p*m : ℕ) : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1)
    (hz : IsPrimitiveRoot w (p*m*b)) (u : ZMod p) (x : ZMod m) (t s : ZMod p)
    (i j : Class p A u) :
    (lowBlock (w^c) A B u (assemble x t) * lowBlock (w^c) A B u (assemble x s) +
      outside (w^c) A B u (assemble x (0 : ZMod p))) i j =
      ∑ a, block (w^c) (p*m) B (assemble x t) (A i.val - A a) *
        block (w^c) (p*m) B (assemble x s) (A a - A j.val) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => (A a : ZMod p) = u),
    Matrix.add_apply, Matrix.mul_apply]
  simp only [lowBlock, outside, Matrix.of_apply]
  congr 1
  apply sum_congr rfl
  intro a _
  have hia : ¬ (p : ℤ) ∣ A i.val - A a.val := by
    rw [same_iff, i.property]
    exact Ne.symm a.property
  have haj : ¬ (p : ℤ) ∣ A a.val - A j.val := by
    rw [same_iff, j.property]
    exact a.property
  rw [h.cross hp hm hc hs hd hz (assembled x 0 t) hia, h.cross hp hm hc hs hd hz
    (assembled x 0 s) haj]

lemma Pair.lock [NeZero p] [NeZero m] (h : Pair ℂ (p*m*b) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p^n) (hc : p.Coprime b)
    {c : ℤ} (hs : ((p*m : ℕ) : ℤ) ∣ c) (hd : (b : ℤ) ∣ c - 1)
    (hz : IsPrimitiveRoot w (p*m*b)) (u : ZMod p) (x : ZMod m)
    (hbound : ∀ a : ZMod (p*m), Fintype.card (Class (p*m) B a) ≤ R)
    (hlt : Fintype.card (Class p A u) * R < Fintype.card I) (t s : ZMod p)
    (i j : Class p A u) :
    block (w^c) (p*m) B (assemble x t) (A i.val - A j.val) =
      block (w^c) (p*m) B (assemble x s) (A i.val - A j.val) := by
  let W := fun r : ZMod p => lowBlock (w^c) A B u (assemble x r)
  let Z := outside (w^c) A B u (assemble x (0 : ZMod p))
  suffices hh : W t = W s from congrArg (fun M => M i j) hh
  apply rigidity ho W Z _ _ _ hlt
  · intro r
    ext a d
    unfold W Z
    rw [h.split_gram hp hm hc hs hd hz, h.square hd hz, Matrix.smul_apply]
    rfl
  · intro r v ne
    ext a d
    unfold W Z
    rw [h.split_gram hp hm hc hs hd hz,
      h.mixed_product hp hm hc hs hd hz u (assembled x r v) (fun e => ne (digit_inj x e)),
      Matrix.smul_apply, Matrix.mul_apply]
    rfl
  · intro r a d
    have hn : ‖w^c‖ = 1 := by rw [norm_zpow, hz.norm'_eq_one h.pos.ne', one_zpow]
    exact (block_size hn _ B (assemble x r) _).trans (Nat.cast_le.mpr (hbound _))

end TruthMines.Results.OddFuglede
