module

public import TruthMines.Results.FixedOrderBases.LinearConstraint
public import TruthMines.Results.CyclicTripleBasis.Accuracy
public import TruthMines.Results.CyclicTripleBasis.Primes
public import TruthMines.Results.CyclicTripleBasis.Residues

/-! # A private linear block for every critical family with slack -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T I : Type} [Fintype I] [Fintype T] {h : ℕ}

theorem feasible_linear {P : I → Finset T} {b : Finset I} (hp : Critical h P)
    (hstrong : 2 < Fintype.card I ∨ h < (core P univ).card + ∑ i, wt h P i)
    (hb : b.Nonempty) (hb' : ∃ r, r ∉ b) :
    Feasible h P b := by
  intro ε hε L
  obtain ⟨r, hr⟩ := hb'
  obtain ⟨a, ha⟩ := hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin h) by simpa using hp.bound)
  obtain ⟨d, hd, hi⟩ := circuit_directions e r hp hstrong
  let c (f : Fin h ↪ T) := complexity (columns d f)
  let C := univ.sup c + 1
  let K := I → Fin h → Fin (2 * carryBound d + 1)
  have hc (f : Fin h ↪ T) : c f ≤ C := (le_sup (mem_univ f)).trans (Nat.le_succ _)
  obtain ⟨R, hL, _, hR, hacc⟩ := choose_scale C h L (Fintype.card K) hε
  obtain ⟨s, p, hm⟩ := exists_scale (Fin h) C R (Nat.succ_pos _)
  let q := ∏ j, p j
  have hn := s.npos
  have hsmall : s.N ^ h ≤ q := by
    simpa [q] using prod_le_prod (s := univ) (f := fun _ : Fin h => s.N) (g := p)
      (fun j _ => (hm j).above.le)
  have hlarge : q ≤ s.top ^ h := by
    simpa [q] using prod_le_prod (s := univ) (f := p) (g := fun _ : Fin h => s.top)
      (fun j _ => (hm j).below.le)
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hsmall
  have : NeZero q := ⟨hq.ne'⟩
  have : ∀ j, NeZero (p j) := fun j => ⟨(hm j).1.ne_zero⟩
  obtain ⟨E⟩ := rows_cyclic p (fun i => (hm i).1.pos)
    (fun i j h => (hm i).coprime (hm j) (p.injective.ne h))
  let A := point (N := s.N) p d
  let B : Layer T h := ⟨q, Fin s.N, inferInstance, hq, ⟨⟨0, hn⟩⟩,
    by simpa using hsmall, fun l u => E (A l u)⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · change L ≤ Fintype.card (Fin s.N)
    simpa using hL.trans s.le_N
  · intro f
    change (1 - ε) * q ≤ ((outputs (total (fun l u => E (A l u)) f)).card : ℝ)
    rw [total_equiv, card_outputs_inj (point_inj s hm d f (hi f) (hc f)),
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (hacc s q hlarge).trans (by gcongr; omega)
  · apply sparse_equiv E A
    intro v
    have hc' : (Fintype.card K : ℝ) ≤ ε * p (e a) :=
      hR.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (s.le_N.trans (hm _).above.le)) hε.le)
    let g (k : K) := -(∑ i, form e r i (rep (v i))) -
      ∑ i, form e r i (carryVec p (k i))
    apply rare_coordinate e b a ha hc' _ g
    intro x hx
    obtain ⟨k, hk⟩ := translation_constraint e r b hr (fun i => (hm i).above.le) d P hd v x hx
    exact ⟨k, by unfold g; omega⟩

end TruthMines.Results.FixedOrderBases
