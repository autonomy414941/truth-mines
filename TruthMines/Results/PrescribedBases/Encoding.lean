module

public import TruthMines.Results.PrescribedBases.Alignment
public import TruthMines.Results.FixedOrderBases.Good

/-! # The two parts of each main point -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

def copies (q k g L : ℕ) := (L+1) * Lift.width k g L ^ blocks q k

def Split {n : ℕ} (A U V : Finset (ZMod n)) :=
  ∀ x ∈ A, ∃ u ∈ U, ∃ v ∈ V, x = u + v

namespace Plan.Frame

variable {V S : Type} {q b k P B : ℕ} [Fintype V] [NeZero q]
    {D : Plan V S q b k} (F : D.Frame P B)

variable [Fintype S] {n L R : ℕ}

abbrev Vars (q k W : ℕ) := Input q k → Fin W

noncomputable def bulk (n : ℕ) {W : ℕ} (v : V) (x : Vars q k W) : ZMod n :=
  ↑((F.M : ℤ) * (D.point v).val + F.pack (D.act v (signed ∘ x)))

noncomputable def tip (n : ℕ) (v : V) (a : Fin (L+1)) : ZMod n :=
  ↑(F.pack (F.offset n v a))

noncomputable def point (n : ℕ) {W : ℕ} (z : V × Vars q k W × Fin (L+1)) : ZMod n :=
  F.bulk n z.1 z.2.1 + F.tip n z.1 z.2.2

omit [Fintype S] in
lemma pack_add (U V : Addr q k → ℤ) : F.pack U + F.pack V = F.pack (U + V) := by
  simp only [pack, Pi.add_apply, mul_add, sum_add_distrib]

lemma sum_points {W : ℕ} (n : ℕ) (s : ZMod q) (e : Fin b × S)
    (x : Pos k → Fin (L+1)) (U : Pos k → Vars q k W) :
    (∑ i, F.point n (D.edge s e i, U i, x i)) =
      ↑(F.M * (↑(∑ i, (D.point (D.edge s e i)).val) : ℤ) +
        F.pack (F.out n s e x (fun i => signed ∘ U i))) := by
  unfold point bulk tip
  simp only [← Int.cast_add, ← Int.cast_sum]
  congr 1
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, F.pack_sum, F.pack_sum,
    add_assoc, pack_add]
  rfl

variable {F}

theorem Accurate.reaches (hF : F.Accurate n L R) (y : ℕ)
    (hy : Interior D.ok b (k+2) (y / F.M)) :
    Reaches k (outputs (F.point n (L := L) (W := Lift.width k (Fintype.card S) L)))
      (y : ZMod n) := by
  obtain ⟨s,e,x,X,hX,he⟩ := hF.cell y hy
  choose u hu using fun i j => signed_range (hX i j)
  let z (i) := (D.edge s e i,u i,x i)
  refine ⟨fun i => F.point n (z i), fun i => mem_outputs.mpr ⟨z i,rfl⟩, ?_⟩
  have hx : (fun i => signed ∘ u i) = X := funext fun i => funext (hu i)
  unfold z
  rw [F.sum_points, hx, he]
  simp

theorem Accurate.main (hF : F.Accurate n L R) :
    ∃ A U Z : Finset (ZMod n),
      A.card ≤ Fintype.card V * copies q k (Fintype.card S) L ∧
      (U.card + Z.card) * (L+1) ≤ 2 * Fintype.card V * copies q k (Fintype.card S) L ∧
      Split A U Z ∧
      ∀ y : ℕ, Interior D.ok b (k+2) (y / F.M) → Reaches k A (y : ZMod n) := by
  let W := Lift.width k (Fintype.card S) L
  let f (z : V × Vars q k W) := F.bulk n z.1 z.2
  let g (z : V × Fin (L+1)) := F.tip n z.1 z.2
  refine ⟨outputs (F.point n (L := L) (W := W)), outputs f, outputs g, ?_, ?_, ?_,
    hF.reaches⟩
  · apply (card_outputs_le _).trans
    simp [Vars, blocks, copies, W, mul_comm]
  · have hh : 0 < Fintype.card S := by
      by_contra! h
      have hh := hF.space
      rw [Lift.width, Nat.eq_zero_of_le_zero h, zero_mul] at hh
      omega
    have hu : L+1 ≤ W ^ blocks q k := by
      have hg := Nat.le_mul_of_pos_left ((L+1) ^ (k+1)) hh
      exact ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans hg).trans
        (Nat.le_self_pow (Nat.succ_ne_zero _) W)
    apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add (card_outputs_le f) (card_outputs_le g)))
    simp only [Fintype.card_prod, Vars, Fintype.card_fun, Fintype.card_fin, card_input]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _))
    unfold W copies
    exact le_of_eq (by ring)
  · intro y hy
    obtain ⟨⟨v,u,x⟩,rfl⟩ := mem_outputs.mp hy
    exact ⟨f (v,u),mem_outputs.mpr ⟨_,rfl⟩,g (v,x),mem_outputs.mpr ⟨_,rfl⟩,rfl⟩

end Plan.Frame
end TruthMines.Results.PrescribedBases
