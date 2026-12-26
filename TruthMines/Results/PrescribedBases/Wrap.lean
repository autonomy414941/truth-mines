module

public import TruthMines.Results.PrescribedBases.Residues

/-! # Recording the integer carry of a selected edge -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Plan

variable {V S : Type} {q b k : ℕ} [NeZero q] (D : Plan V S q b k)

noncomputable def carry (s : ZMod q) (e : Fin b × S) :=
  (∑ i, (D.point (D.edge s e i)).val) / q

lemma wrap {s : ZMod q} (hs : D.good s) (e : Fin b × S) :
    (∑ i, (D.point (D.edge s e i)).val) = s.val * b + e.1.val + q * D.carry s e := by
  let z := ∑ i, (D.point (D.edge s e i)).val
  have he : (z : ZMod q) = base b s + e.1.val := by
    simpa [z] using D.represents s hs e
  have hh : z % q = s.val * b + e.1.val := by
    rw [← ZMod.val_natCast, he, cell_val hs]
  exact ((Nat.mod_add_div z q).symm.trans (congrArg (· + q * (z / q)) hh))

lemma carry_le (s : ZMod q) (e : Fin b × S) : D.carry s e ≤ k+1 := by
  have h := sum_le_card_nsmul univ (fun i => (D.point (D.edge s e i)).val)
    q (fun i _ => (D.point (D.edge s e i)).val_lt.le)
  rw [card_univ, smul_eq_mul] at h
  have hc : Fintype.card (Pos k) = k+1 := by simp [Pos]
  rw [hc] at h
  exact (Nat.div_le_div_right h (c := q)).trans_eq (Nat.mul_div_cancel _ (NeZero.pos _))

namespace Frame

variable [Fintype V] [Fintype S] {D} {P B L : ℕ} (F : D.Frame P B)

/-- Align both the slot and the position rows with the integer target.
The first vertex supplies the correction for the entire edge. -/
noncomputable def bias (n : ℕ) (v : V) (x : Fin (L+1)) (j : Pos k) : Row q k → ℤ
  | none => 0
  | some (_, some _) => 0
  | some (r, none) =>
    let z : ZMod (F.m (reserved r j)) := (D.read r v).elim 0 fun a =>
      (if j = none then (Lift.slot a.1.2 a.2 x : ZMod (F.m (reserved r j))) else 0) +
      (if a.2 = none then F.digit (reserved r j) (D.carry r a.1 * n) else 0)
    z.val

noncomputable def offset (n : ℕ) (v : V) (x : Fin (L+1)) : Addr q k → ℤ
  | none => - ∑ j, ∑ r, F.bias n v x j r
  | some (j,r) => F.bias n v x j r

lemma offset_sum (n : ℕ) (v : V) (x : Fin (L+1)) : ∑ r, F.offset n v x r = 0 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [offset, neg_add_cancel]

lemma at_reserved (n : ℕ) {s : ZMod q} (hs : D.good s) (e : Fin b × S)
    (x : Pos k → Fin (L+1)) (j : Pos k) :
    ((∑ i, F.offset n (D.edge s e i) (x i) (reserved s j) : ℤ) : ZMod (F.m (reserved s j))) =
      (if j = none then (↑(∑ i, Lift.slot e.2 i (x i) : ℤ)) else 0) +
        F.digit (reserved s j) (D.carry s e * n) := by
  have he (i) :
      (F.offset n (D.edge s e i) (x i) (reserved s j) : ZMod (F.m (reserved s j))) =
      (if j = none then (Lift.slot e.2 i (x i) : ZMod (F.m (reserved s j))) else 0) +
        (if i = none then F.digit (reserved s j) (D.carry s e * n) else 0) := by
    have co (u : ZMod (F.m (reserved s j))) :
        ((u.val : ℤ) : ZMod (F.m (reserved s j))) = u := by simp
    unfold reserved
    rw [offset, bias, D.read_edge hs e]
    exact co _
  rw [Int.cast_sum]
  simp_rw [he, sum_add_distrib]
  by_cases hj : j = none <;> simp [hj]

end Frame

end TruthMines.Results.PrescribedBases.Plan
