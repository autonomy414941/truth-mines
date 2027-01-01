module

public import TruthMines.Results.GraphCompleteness.Shift
public import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Partial two-colourings by random orders

Keep the windows whose minimum in a chosen order is internal. Two
successive retained windows have the same minimum, which moves left
by one position. All positions are equally likely by transposition.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.GraphCompleteness

variable {d n : ℕ}

abbrev Orders (n : ℕ) := Equiv.Perm (Fin n)

def pos (x : Window d n) (σ : Orders n) : Fin (d+1) :=
  (exists_min_image univ (fun i => σ (x.val i)) univ_nonempty).choose

theorem pos_min (x : Window d n) (σ : Orders n) (i : Fin (d+1)) :
    σ (x.val (pos x σ)) ≤ σ (x.val i) :=
  (exists_min_image univ (fun j => σ (x.val j)) univ_nonempty).choose_spec.2 i (mem_univ _)

theorem pos_swap (x : Window d n) (σ : Orders n) {i j : Fin (d+1)} (h : pos x σ = i) :
    pos x (σ * Equiv.swap (x.val i) (x.val j)) = j := by
  let τ := σ * Equiv.swap (x.val i) (x.val j)
  have least (k : Fin (d+1)) : τ (x.val j) ≤ τ (x.val k) := by
    have e : τ (x.val j) = σ (x.val i) := by simp [τ]
    rw [e]
    by_cases ki : k = i
    · subst k
      simpa [τ, h] using pos_min x σ j
    by_cases kj : k = j
    · subst k
      exact e.ge
    simpa [τ, Equiv.swap_apply_of_ne_of_ne (x.property.injective.ne ki)
      (x.property.injective.ne kj), h] using pos_min x σ k
  exact x.property.injective (τ.injective (le_antisymm (pos_min x τ j) (least _)))

def hits (x : Window d n) (i : Fin (d+1)) : Finset (Orders n) :=
  univ.filter fun σ => pos x σ = i

theorem hits_eq (x : Window d n) (i j : Fin (d+1)) : #(hits x i) = #(hits x j) := by
  let t := Equiv.swap (x.val i) (x.val j)
  apply card_bij' (fun σ _ => σ * t) (fun σ _ => σ * t)
  · exact fun σ hs => mem_filter.mpr ⟨mem_univ _, pos_swap x σ (mem_filter.mp hs).2⟩
  · intro σ hs
    have h := pos_swap (j := i) x σ (mem_filter.mp hs).2
    rw [Equiv.swap_comm] at h
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  · exact fun _ _ => by simp [mul_assoc, t]
  · exact fun _ _ => by simp [mul_assoc, t]

theorem hits_count (x : Window d n) :
    Fintype.card (Orders n) = (d+1) * #(hits x 0) := by
  have h := card_eq_sum_card_fiberwise
    (show Set.MapsTo (pos x) (↑(univ : Finset (Orders n))) (↑(univ : Finset (Fin (d+1))))
      from fun _ _ => mem_univ _)
  rw [card_univ] at h
  refine h.trans ?_
  simpa only [card_univ, Fintype.card_fin, hits] using
    (sum_const_nat (s := (univ : Finset (Fin (d+1)))) (f := fun i => #(hits x i))
      (m := #(hits x 0)) fun i _ => hits_eq x i 0)

def active (x : Window d n) : Finset (Orders n) :=
  univ \ (hits x 0 ∪ hits x (Fin.last d))

theorem active_bound {k : ℕ} (x : Words k) :
    blocks k * Fintype.card (Orders (alphabet k)) ≤ (blocks k + 1) * #(active x) := by
  have bad : #(hits x 0 ∪ hits x (Fin.last (width k))) ≤ 2 * #(hits x 0) := by
    apply (card_union_le _ _).trans
    rw [hits_eq x (Fin.last _) 0, two_mul]
  have count := hits_count (d := width k) (n := alphabet k) x
  change Fintype.card _ = (2 * blocks k + 1 + 1) * #(hits x 0) at count
  have good : 2 * blocks k * #(hits x 0) ≤ #(active x) := by
    rw [active, card_sdiff_of_subset (subset_univ _), card_univ]
    rw [Nat.add_assoc, Nat.add_mul, one_add_one_eq_two, two_mul (#(hits x 0))] at count
    omega
  rw [count]
  apply le_trans _ (Nat.mul_le_mul_left _ good)
  exact le_of_eq (by ring)

def bit (x : Window d n) (σ : Orders n) : Fin 2 :=
  ⟨(pos x σ).val % 2, Nat.mod_lt _ (by decide)⟩

theorem Shift.bits {x y : Window d n} (e : Shift x y) {σ : Orders n}
    (hx : σ ∈ active x) (hy : σ ∈ active y) : bit x σ ≠ bit y σ := by
  have px : pos x σ ≠ 0 := fun h =>
    (mem_sdiff.mp hx).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have py : pos y σ ≠ Fin.last d := fun h =>
    (mem_sdiff.mp hy).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  let a := (pos x σ).pred px
  let b := (pos y σ).castPred py
  have ex : x.val (pos x σ) = y.val a.castSucc := by
    exact (congrArg x.val (Fin.succ_pred _ px)).symm.trans (e.2 a)
  have ey : y.val (pos y σ) = x.val b.succ :=
    (congrArg y.val (Fin.castSucc_castPred _ py)).symm.trans (e.2 b).symm
  have eq : pos x σ = b.succ := by
    apply x.property.injective
    apply σ.injective
    apply le_antisymm (pos_min x σ _)
    rw [← ey, ex]
    exact pos_min y σ _
  have sub : (pos x σ).val = (pos y σ).val + 1 := congrArg Fin.val eq
  intro h
  have bad : (pos x σ).val % 2 = (pos y σ).val % 2 := congrArg Fin.val h
  omega

end TruthMines.Results.GraphCompleteness
