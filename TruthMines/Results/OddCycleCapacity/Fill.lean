module

public import TruthMines.Results.OddCycleCapacity.Dimension
public import TruthMines.Results.OddCycleCapacity.Pattern

/-! Filling free slots with independent sets of different lengths. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph TruthMines.Core.Combinatorics
namespace TruthMines.Results.OddCycleCapacity

abbrev graph (k : ℕ) := (cycleGraph (2*k+1))ᶜ
abbrev Word (k n : ℕ) := Fin n → Fin (2*k+1)
abbrev Mask (k n : ℕ) := Fin n → Option (Fin (2*k+1))
def alpha (k n : ℕ) := (strongPower (graph k) n).indepNum

variable {k n d : ℕ}

theorem alpha_pos (k n : ℕ) : 0 < alpha k n := by
  let v : Word k n := fun _ => 0
  have hi : (strongPower (graph k) n).IsIndepSet (({v} : Finset _) : Set _) := by
    simp [isIndepSet_iff]
  change 1 ≤ alpha k n
  simpa [alpha] using hi.card_le_indepNum

private def maximalCode (k n : ℕ) : Finset (Word k n) :=
  Classical.choose (exists_isNIndepSet_indepNum (G := strongPower (graph k) n))

private theorem maximal_spec (k n : ℕ) :
    (strongPower (graph k) n).IsNIndepSet (alpha k n) (maximalCode k n) :=
  Classical.choose_spec (exists_isNIndepSet_indepNum (G := strongPower (graph k) n))

private theorem maximal_sep (u v : ↥(maximalCode k n)) (h : u ≠ v) :
    WordSeparated (graph k) u.val v.val := by
  have hn := (isIndepSet_iff _).mp (maximal_spec k n).isIndepSet
    u.2 v.2 (fun he => h (Subtype.ext he))
  by_contra hs
  unfold WordSeparated at hs
  push Not at hs
  exact hn ⟨fun he => h (Subtype.ext he),
    fun i => or_iff_not_imp_left.mpr (hs i)⟩

namespace Mask

def apart (p q : Mask k d) : Prop :=
  ∃ i x y, p i = some x ∧ q i = some y ∧ (cycleGraph (2*k+1)).Adj x y

theorem apart.symm {p q : Mask k d} (h : apart p q) : apart q p := by
  obtain ⟨i,x,y,hx,hy,e⟩ := h
  exact ⟨i,y,x,hy,hx,e.symm⟩

def used (p : Mask k d) : ℕ := ∑ i, if p i = none then 0 else 1

def extend (p : Mask k d) (t : ℕ) : Mask k (d+t) := Fin.addCases p fun _ => none

theorem used_extend (p : Mask k d) (t : ℕ) : used (extend p t) = used p := by
  unfold used
  rw [Fin.sum_univ_add]
  simp [extend]

theorem apart_extend {p q : Mask k d} (h : apart p q) (t : ℕ) :
    apart (extend p t) (extend q t) := by
  obtain ⟨i,x,y,hx,hy,e⟩ := h
  exact ⟨Fin.castAdd t i, x, y, by simpa [extend], by simpa [extend], e⟩

private def holes (p : Mask k n) : {i // p i = none} ≃ Fin (n - used p) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype, card_filter]
    have h : (∑ i, if p i = none then 1 else 0) + used p = n := by
      unfold used
      rw [← sum_add_distrib]
      calc
        _ = ∑ _ : Fin n, 1 := by
          apply sum_congr rfl
          intro i _
          split <;> rfl
        _ = _ := by simp
    omega)

private def fill (p : Mask k n) (w : Word k (n - used p)) : Word k n :=
  fun i => if h : p i = none then w (holes p ⟨i,h⟩) else (p i).getD 0

private theorem slot {p : Mask k n} {i : Fin n} {x : Fin (2*k+1)}
    (h : p i = some x) (w : Word k (n - used p)) : fill p w i = x := by
  simp [fill, h]

private theorem between {p q : Mask k n} (h : apart p q)
    (u : Word k (n - used p)) (v : Word k (n - used q)) :
    WordSeparated (graph k) (fill p u) (fill q v) := by
  obtain ⟨i,x,y,hx,hy,e⟩ := h
  refine ⟨i, ?_⟩
  rw [slot hx, slot hy]
  exact ⟨e.ne, fun ha => (compl_adj _ _ _ |>.mp ha).2 e⟩

private theorem inside (p : Mask k n) {u v : Word k (n - used p)}
    (h : WordSeparated (graph k) u v) :
    WordSeparated (graph k) (fill p u) (fill p v) := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨⟨i,hi⟩,rfl⟩ := (holes p).surjective j
  exact ⟨i, by simpa [fill, hi] using hj⟩

/-- Each mask gets its own optimal code on its unset coordinates. -/
theorem pack {I : Type} [Fintype I] (p : I → Mask k n)
    (hp : ∀ i j, i ≠ j → apart (p i) (p j)) :
    ∑ i, alpha k (n - used (p i)) ≤ alpha k n := by
  let X := Σ i : I, ↥(maximalCode k (n - used (p i)))
  let f : X → Word k n := fun u => fill (p u.1) u.2.1
  have hs : ∀ u v, u ≠ v → WordSeparated (graph k) (f u) (f v) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    by_cases he : i = j
    · subst j
      exact inside _ (maximal_sep u v (by intro h'; subst v; contradiction))
    · exact between (hp i j he) u.val v.val
  have hinj : Function.Injective f := by
    intro u v he
    by_contra hn
    exact (hs u v hn).ne he
  have hi : (strongPower (graph k) n).IsIndepSet (↑(univ.image f) : Set _) := by
    apply isIndepSet_strongPower_of_pairwise_separated
    intro x hx y hy hn
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact hs u v (by intro he; subst v; contradiction)
  have hc := hi.card_le_indepNum
  rw [card_image_of_injective _ hinj, card_univ] at hc
  simpa [X, Fintype.card_sigma, (maximal_spec _ _).card_eq, alpha] using hc

end Mask
end TruthMines.Results.OddCycleCapacity
