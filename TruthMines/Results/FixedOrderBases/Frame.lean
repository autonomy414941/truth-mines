module

public import TruthMines.Results.FixedOrderBases.LiftColumns

/-! # Row moduli for the exact lift -/

@[expose] public section

open scoped Classical
open Finset TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases

variable {q k : ℕ}

/-- At the chosen mark s replace its first row by the global row. -/
noncomputable def useRow (s r : ZMod q) (j : Pos k) : Row q k :=
  if r = s ∧ j = none then none else some (r, j)

private lemma coprime_offset {D P : ℕ} (hP : D ∣ P - 1) (hp : 0 < P) (i : ℕ) :
    (P + D * i).Coprime D := by
  obtain ⟨idx, hk⟩ := hP
  rw [Nat.coprime_comm, mul_comm D, Nat.coprime_add_mul_right_right,
    show P = D * idx + 1 by omega, Nat.coprime_add_iff_right (dvd_mul_right D idx)]
  exact Nat.coprime_one_right _

private lemma offset_pair {D P : ℕ} (hP : D ∣ P - 1) (hp : 0 < P)
    {i j : ℕ} (hi : i < j) (hd : j - i ∣ D) :
    (P + D * i).Coprime (P + D * j) := by
  have hc := coprime_offset hP hp i
  rw [← Nat.coprime_sub_self_right (Nat.add_le_add_left (Nat.mul_le_mul_left D hi.le) P),
    Nat.add_sub_add_left, ← Nat.mul_sub]
  exact hc.mul_right (Nat.Coprime.of_dvd_right hd hc)

theorem row_offsets [NeZero q] {D P : ℕ} (hP : D ∣ P - 1) (hp : 0 < P)
    (hd : (height q k).factorial ∣ D) (hq : q ∣ D)
    (idx : Row q k ↪ ℕ) (hk : ∀ i, idx i < height q k) :
    (∀ i, q.Coprime (P + D * idx i)) ∧ Pairwise
      (fun i j => (P + D * idx i).Coprime (P + D * idx j)) := by
  constructor
  · exact fun i => (Nat.Coprime.of_dvd_right hq (coprime_offset hP hp _)).symm
  · intro i j hij
    rcases lt_or_gt_of_ne (idx.injective.ne hij) with h | h
    · exact offset_pair hP hp h (dvd_trans
        (Nat.dvd_factorial (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans (hk j).le)) hd)
    · exact (offset_pair hP hp h (dvd_trans
        (Nat.dvd_factorial (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans (hk i).le)) hd)).symm

namespace Lift

variable {V S : Type} [Fintype V] [Fintype S] [NeZero q] (D : Lift V S q k)

def width (k g L : ℕ) := g * (L + 1) ^ (k+1)

structure Frame (L : ℕ) where
  m : Row q k → ℕ
  low : ∀ i, Fintype.card S * L ^ (k+1) ≤ m i
  high : ∀ i, m i ≤ width k (Fintype.card S) L
  positive : ∀ i, 0 < m i
  base : ∀ i, q.Coprime (m i)
  cop : Pairwise fun i j => (m i).Coprime (m j)
  fits : ∀ s, D.good s → ∀ e r,
    FitsBox (D.matrix s e r) (m ∘ useRow s r) (width k (Fintype.card S) L)

private theorem uniform_box (idx : Row q k ↪ ℕ) :
    ∃ d B : ℕ, 0 < d ∧ (height q k).factorial ∣ d ∧ q ∣ d ∧
      ∀ P W : ℕ, d ∣ P - 1 → B < P → P + B < W →
        ∀ s, D.good s → ∀ e r, FitsBox (D.matrix s e r)
          (fun j => P + d * idx (useRow s r j)) W := by
  let X := {s : ZMod q // D.good s} × S × ZMod q
  let c (x : X) := complexity (D.matrix x.1.val x.2.1 x.2.2)
  let C := max (univ.sup c) (height q k)
  let d := C.factorial
  have hd (x : X) : (D.matrix x.1.val x.2.1 x.2.2).det ∣ (d : ℤ) :=
    det_dvd_factorial _ (D.nonsingular x.1.2 _ _)
      (le_max_of_le_left (le_sup (s := univ) (f := c) (mem_univ x)))
  choose b hb using fun x : X =>
    box_bound (D.matrix x.1.val x.2.1 x.2.2) (idx ∘ useRow x.1.val x.2.2) d (hd x)
  let B := univ.sup b
  have hdim : height q k ≤ C := le_max_right _ _
  refine ⟨d, B, Nat.factorial_pos _, Nat.factorial_dvd_factorial hdim,
    Nat.dvd_factorial (NeZero.pos _) (le_trans (by unfold height; exact Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hdim), ?_⟩
  intro P W hp hB hW s hs e r
  let x : X := (⟨s, hs⟩, e, r)
  have h : b x ≤ B := le_sup (mem_univ _)
  exact hb x P W hp (h.trans_lt hB) ((Nat.add_le_add_left h _).trans_lt hW)

theorem large_frames [Nonempty S] (hkpos : 0 < k) :
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ L ≥ N, d ∣ L → Nonempty (D.Frame L) := by
  let idx := (Fintype.equivFin (Row q k)).toEmbedding.trans Fin.valEmbedding
  have hk (i : Row q k) : idx i < height q k := (Fintype.equivFin _ i).isLt.trans_eq row_card
  obtain ⟨d, B, hd, hdim, hq, hb⟩ := D.uniform_box idx
  refine ⟨d, hd, B + d * height q k + 2, ?_⟩
  intro L hl hdL
  let g := Fintype.card S
  let P := g * L ^ (k+1) + 1
  let W := width k g L
  have hg : 1 ≤ g := Fintype.card_pos
  have hP : 0 < P := Nat.succ_pos _
  have hp : d ∣ P - 1 := by
    unfold P
    rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (dvd_pow hdL (by omega : k+1 ≠ 0)) _
  have hlp : L < P :=
    Nat.lt_succ_of_le ((Nat.le_self_pow (by omega : k+1 ≠ 0) L).trans (Nat.le_mul_of_pos_left _ hg))
  have hlw : P + L ≤ W := by
    unfold W width P
    have hc : L + 1 ≤ (L + 1) ^ k := Nat.le_self_pow hkpos.ne' _
    have hi : L ^ (k+1) + (L + 1) ≤ (L+1) ^ (k+1) := by
      rw [pow_succ, pow_succ, mul_add, mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)) hc
    have H := Nat.mul_le_mul_left g hi
    rw [mul_add] at H
    exact le_trans (by have := Nat.le_mul_of_pos_left (L+1) hg; omega) H
  obtain ⟨hbase, hcop⟩ := row_offsets hp hP hdim hq idx hk
  refine ⟨fun i => P + d * idx i, ?_, ?_, ?_, hbase, hcop, ?_⟩
  · intro i
    change g * L ^ (k+1) ≤ P + _
    unfold P
    omega
  · intro i
    have := Nat.mul_le_mul_left d (hk i).le
    exact (Nat.add_le_add_left (by omega : d * idx i ≤ L) P).trans hlw
  · exact fun i => hP.trans_le (Nat.le_add_right _ _)
  · exact hb P W hp (by omega) (by omega)

end Lift

end TruthMines.Results.FixedOrderBases
