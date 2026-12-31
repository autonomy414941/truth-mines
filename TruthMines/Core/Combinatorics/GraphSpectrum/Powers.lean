module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Palette
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Colouring powers by a list of trials

A list of colours meeting every assigned set of a palette is an
ordinary colouring. Count lists missing some vertex by a union bound.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Core.Combinatorics.GraphSpectrum

variable {G : Graph}

def Graph.power (G : Graph) (n : ℕ) : Graph where
  V := Fin n → G.V
  D := {
    Adj := fun x y => ∃ i, G.D.Adj (x i) (y i)
    symm := ⟨by rintro _ _ ⟨i, h⟩; exact ⟨i, h.symm⟩⟩
    loopless := ⟨by rintro _ ⟨i, h⟩; exact h.ne rfl⟩ }

theorem Graph.Small.power (g : G.Small) (n : ℕ) : (G.power n).Small := by
  have : Finite G.V := g
  let : Fintype G.V := Fintype.ofFinite G.V
  exact inferInstanceAs (Finite (Fin n → G.V))

theorem Spectral.le_power {f : Graph → ℝ} (hf : Spectral Graph.Small f)
    (g : G.Small) (n : ℕ) : f G ^ n ≤ f (G.power n) := by
  induction n with
  | zero =>
    have p : (Graph.clique 1).Maps (G.power 0) := by
      refine ⟨fun _ => Fin.elim0, fun x y e => ?_⟩
      exact False.elim (e.ne (Subsingleton.elim (α := Fin 1) x y))
    simpa [hf.norm] using hf.mono (Graph.small_clique 1) (g.power 0) p
  | succ n ih =>
    have p : (G.prod (G.power n)).Maps (G.power (n+1)) := by
      refine ⟨fun x => Fin.cons (α := fun _ : Fin (n+1) => G.V) x.1 x.2, ?_⟩
      rintro x y (h|⟨i,h⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, h⟩
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (hf.nonneg g)).trans
      ((hf.mul g (g.power n)).ge.trans (hf.mono (g.prod (g.power n)) (g.power (n+1)) p))

namespace Palette

def power (P : Palette G) (n : ℕ) : Palette (G.power n) where
  I := Fin n → P.I
  S := Fintype.piFinset fun _ => P.S
  b := P.b ^ n
  pos := Nat.pow_pos P.pos
  p x := Fintype.piFinset fun i => P.p (x i)
  sub x := Fintype.piFinset_subset _ _ (fun i => P.sub (x i))
  many x := by
    rw [Fintype.card_piFinset]
    have h := prod_le_prod (s := (univ : Finset (Fin n)))
      (f := fun _ => P.b) (g := fun i => #(P.p (x i))) (fun i _ => P.many (x i))
    simpa using h
  sep := by
    rintro x y ⟨i, e⟩
    apply disjoint_left.mpr
    intro t ht kt
    exact disjoint_left.mp (P.sep e) (Fintype.mem_piFinset.mp ht i)
      (Fintype.mem_piFinset.mp kt i)

theorem power_size (P : Palette G) (n : ℕ) : #(P.power n).S = #P.S ^ n :=
  Fintype.card_piFinset_const _ _

/-- If the sum of the numbers of bad lists is strictly less than the
total number of lists, some list hits every vertex. -/
theorem hit [Fintype G.V] (P : Palette G) {t : ℕ}
    (h : Fintype.card G.V * (#P.S - P.b)^t < #P.S ^ t) :
    G.Maps (Graph.clique t) := by
  let all := Fintype.piFinset fun _ : Fin t => P.S
  let bad (x : G.V) := Fintype.piFinset fun _ : Fin t => P.S \ P.p x
  have few : #(univ.biUnion bad) < #all := calc
    #(univ.biUnion bad) ≤ ∑ x, #(bad x) := card_biUnion_le
    _ ≤ ∑ _ : G.V, (#P.S - P.b)^t := by
      apply sum_le_sum
      intro x _
      unfold bad
      rw [Fintype.card_piFinset_const, card_sdiff_of_subset (P.sub x)]
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (P.many x) _) _
    _ = Fintype.card G.V * (#P.S - P.b)^t := by simp
    _ < #P.S ^ t := h
    _ = #all := (Fintype.card_piFinset_const _ _).symm
  obtain ⟨w, hw, ok⟩ := exists_mem_notMem_of_card_lt_card few
  have hit (x : G.V) : ∃ i, w i ∈ P.p x := by
    by_contra! h
    exact ok <| mem_biUnion.mpr ⟨x, mem_univ _, Fintype.mem_piFinset.mpr fun i =>
      mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hw i, h i⟩⟩
  choose c hc using hit
  refine ⟨c, fun x y e => ?_⟩
  change c x ≠ c y
  intro eq
  exact disjoint_left.mp (P.sep e) (hc x) (eq.symm ▸ hc y)

end Palette

end TruthMines.Core.Combinatorics.GraphSpectrum
