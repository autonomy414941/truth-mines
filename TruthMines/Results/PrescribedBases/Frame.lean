module

public import TruthMines.Results.PrescribedBases.Square

/-! # Uniform row moduli and widths over a fixed finite grid -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases.Plan

variable {V S : Type} {q b k : ℕ} [Fintype V] [NeZero q] (D : Plan V S q b k)

structure Frame (P B : ℕ) where
  m : Addr q k → ℕ
  gap : B < P
  low : ∀ j, P ≤ m j
  high : ∀ j, m j ≤ P + B
  cop : Pairwise fun i j => (m i).Coprime (m j)
  fits : ∀ s, D.good s → ∀ e, FitsBox (D.matrix s e) (m ∘ regular s) (P+B)

theorem frames [Fintype S] :
    ∃ d B : ℕ, 0 < d ∧ ∀ P > B, d ∣ P - 1 → Nonempty (D.Frame P B) := by
  let R := Row (blocks q k) k
  have : NeZero (blocks q k) := ⟨Nat.succ_ne_zero _⟩
  let j := (Fintype.equivFin R).toEmbedding.trans Fin.valEmbedding
  let f : Addr q k ≃ R := Fintype.equivOfCardEq (card_addr.trans (row_card.symm))
  let idx := f.toEmbedding.trans j
  have hk (i : Addr q k) : idx i < dim q k :=
    (Fintype.equivFin R (f i)).isLt.trans_eq row_card
  let X := {s : ZMod q // D.good s} × Fin b × S
  let c (x : X) := complexity (D.matrix x.1.val x.2)
  let C := max (univ.sup c) (dim q k)
  let d := C.factorial
  have hd (x : X) : (D.matrix x.1.val x.2).det ∣ (d : ℤ) :=
    det_dvd_factorial _ (D.nonsingular x.1.2 _)
      (le_max_of_le_left (le_sup (s := univ) (f := c) (mem_univ x)))
  choose a ha using fun x : X =>
    box_bound (D.matrix x.1.val x.2) (idx ∘ regular x.1.val) d (hd x)
  let B := max (d * dim q k) (univ.sup a + 1)
  have hc : dim q k ≤ C := le_max_right _ _
  refine ⟨d, B, Nat.factorial_pos _, fun P hg hp => ?_⟩
  have hb : blocks q k ≤ C := (le_trans
    (Nat.le_mul_of_pos_right (blocks q k) (Nat.succ_pos k)) (Nat.le_succ _)).trans hc
  have hcop := (row_offsets (q := blocks q k) (k := k) hp ((Nat.zero_le _).trans_lt hg)
    (Nat.factorial_dvd_factorial hc) (Nat.dvd_factorial (NeZero.pos _) hb)
    j (fun i => (Fintype.equivFin _ i).isLt.trans_eq row_card)).2
  refine ⟨fun i => P + d * idx i, hg, fun _ => Nat.le_add_right .., ?_,
    fun i l h => hcop (f.injective.ne h), ?_⟩
  · intro i
    exact Nat.add_le_add_left ((Nat.mul_le_mul_left d (hk i).le).trans (le_max_left _ _)) _
  · intro s hs e
    let x : X := (⟨s,hs⟩,e)
    have h : a x < B := (Nat.succ_le_succ (le_sup (s := univ) (f := a) (mem_univ x))).trans
      (le_max_right _ _)
    exact ha x P (P+B) hp (h.trans hg) (Nat.add_lt_add_left h _)

end TruthMines.Results.PrescribedBases.Plan
