module

public import TruthMines.Results.CyclicTripleBasis.LiftColumns

/-! # Row moduli for the exact lift -/

@[expose] public section

open scoped Classical
open Finset

namespace TruthMines.Results.CyclicTripleBasis

abbrev LiftRow (q : ℕ) := Option (ZMod q × Fin 3)

variable {q : ℕ}

def dim (q : ℕ) := q * 3 + 1

lemma row_card [NeZero q] : Fintype.card (LiftRow q) = dim q := by
  simp [LiftRow, Fintype.card_option, Fintype.card_prod, ZMod.card, dim]

/-- At the chosen mark s replace its first row by the global row. -/
noncomputable def useRow (s r : ZMod q) (j : Fin 3) : LiftRow q :=
  if r = s ∧ j = 0 then none else some (r, j)

private lemma coprime_offset {D P : ℕ} (hP : D ∣ P - 1) (hp : 0 < P) (i : ℕ) :
    (P + D * i).Coprime D := by
  obtain ⟨k, hk⟩ := hP
  rw [Nat.coprime_comm, mul_comm D, Nat.coprime_add_mul_right_right,
    show P = D * k + 1 by omega, Nat.coprime_add_iff_right (dvd_mul_right D k)]
  exact Nat.coprime_one_right _

private lemma offset_pair {D P : ℕ} (hP : D ∣ P - 1) (hp : 0 < P)
    {i j : ℕ} (hi : i < j) (hd : j - i ∣ D) :
    (P + D * i).Coprime (P + D * j) := by
  have hc := coprime_offset hP hp i
  rw [← Nat.coprime_sub_self_right (Nat.add_le_add_left (Nat.mul_le_mul_left D hi.le) P),
    Nat.add_sub_add_left, ← Nat.mul_sub]
  exact hc.mul_right (Nat.Coprime.of_dvd_right hd hc)

theorem row_offsets [NeZero q] {D P : ℕ} (hP : D ∣ P - 1) (hp : 0 < P)
    (hd : (dim q).factorial ∣ D) (hq : q ∣ D)
    (k : LiftRow q ↪ ℕ) (hk : ∀ i, k i < dim q) :
    (∀ i, q.Coprime (P + D * k i)) ∧ Pairwise
      (fun i j => (P + D * k i).Coprime (P + D * k j)) := by
  constructor
  · exact fun i => (Nat.Coprime.of_dvd_right hq (coprime_offset hP hp _)).symm
  · intro i j hij
    rcases lt_or_gt_of_ne (k.injective.ne hij) with h | h
    · exact offset_pair hP hp h (dvd_trans
        (Nat.dvd_factorial (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans (hk j).le)) hd)
    · exact (offset_pair hP hp h (dvd_trans
        (Nat.dvd_factorial (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans (hk i).le)) hd)).symm

namespace Design

variable {V S : Type} [Fintype V] [Fintype S] [NeZero q] (D : Design V S q)

def width (g L : ℕ) := g * (L + 1) ^ 3

structure Frame (L : ℕ) where
  m : LiftRow q → ℕ
  low : ∀ i, Fintype.card S * L ^ 3 ≤ m i
  high : ∀ i, m i ≤ width (Fintype.card S) L
  positive : ∀ i, 0 < m i
  base : ∀ i, q.Coprime (m i)
  cop : Pairwise fun i j => (m i).Coprime (m j)
  fits : ∀ s, D.good s → ∀ e r,
    FitsBox (D.matrix s e r) (m ∘ useRow s r) (width (Fintype.card S) L)

private theorem uniform_box (k : LiftRow q ↪ ℕ) :
    ∃ d B : ℕ, 0 < d ∧ (dim q).factorial ∣ d ∧ q ∣ d ∧
      ∀ P W : ℕ, d ∣ P - 1 → B < P → P + B < W →
        ∀ s, D.good s → ∀ e r, FitsBox (D.matrix s e r)
          (fun j => P + d * k (useRow s r j)) W := by
  let X := {s : ZMod q // D.good s} × S × ZMod q
  let c (x : X) := complexity (D.matrix x.1.val x.2.1 x.2.2)
  let C := max (univ.sup c) (dim q)
  let d := C.factorial
  have hd (x : X) : (D.matrix x.1.val x.2.1 x.2.2).det ∣ (d : ℤ) :=
    det_dvd_factorial _ (D.nonsingular x.1.2 _ _)
      (le_max_of_le_left (le_sup (s := univ) (f := c) (mem_univ x)))
  choose b hb using fun x : X =>
    box_bound (D.matrix x.1.val x.2.1 x.2.2) (k ∘ useRow x.1.val x.2.2) d (hd x)
  let B := univ.sup b
  have hdim : dim q ≤ C := le_max_right _ _
  refine ⟨d, B, Nat.factorial_pos _, Nat.factorial_dvd_factorial hdim,
    Nat.dvd_factorial (NeZero.pos _) (le_trans (by unfold dim; omega) hdim), ?_⟩
  intro P W hp hB hW s hs e r
  let x : X := (⟨s, hs⟩, e, r)
  have h : b x ≤ B := le_sup (mem_univ _)
  exact hb x P W hp (h.trans_lt hB) ((Nat.add_le_add_left h _).trans_lt hW)

theorem large_frames [Nonempty S] :
    ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ L ≥ N, d ∣ L → Nonempty (D.Frame L) := by
  let k := (Fintype.equivFin (LiftRow q)).toEmbedding.trans Fin.valEmbedding
  have hk (i : LiftRow q) : k i < dim q := (Fintype.equivFin _ i).isLt.trans_eq row_card
  obtain ⟨d, B, hd, hdim, hq, hb⟩ := D.uniform_box k
  refine ⟨d, hd, B + d * dim q + 2, ?_⟩
  intro L hl hdL
  let g := Fintype.card S
  let P := g * L ^ 3 + 1
  let W := width g L
  have hg : 1 ≤ g := Fintype.card_pos
  have hP : 0 < P := Nat.succ_pos _
  have hp : d ∣ P - 1 := by
    unfold P
    rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (dvd_pow hdL (by decide : 3 ≠ 0)) _
  have hlp : L < P :=
    Nat.lt_succ_of_le ((Nat.le_self_pow (by decide : 3 ≠ 0) L).trans (Nat.le_mul_of_pos_left _ hg))
  have hlw : P + L ≤ W := by
    unfold W width P
    have H := Nat.mul_le_mul_right (3 * L ^ 2 + 3 * L + 1) hg
    nlinarith
  obtain ⟨hbase, hcop⟩ := row_offsets hp hP hdim hq k hk
  refine ⟨fun i => P + d * k i, ?_, ?_, ?_, hbase, hcop, ?_⟩
  · intro i
    change g * L ^ 3 ≤ P + _
    unfold P
    omega
  · intro i
    have := Nat.mul_le_mul_left d (hk i).le
    exact (Nat.add_le_add_left (by omega : d * k i ≤ L) P).trans hlw
  · exact fun i => hP.trans_le (Nat.le_add_right _ _)
  · exact hb P W hp (by omega) (by omega)

end Design

end TruthMines.Results.CyclicTripleBasis
