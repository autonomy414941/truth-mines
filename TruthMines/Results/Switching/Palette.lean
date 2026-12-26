module

public import TruthMines.Results.Switching.Hats
public import Mathlib.Data.Fintype.Option

/-! Color the possible sets of positions of one symbol. Different
sets with the same color must have many positions in each difference. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.Switching

variable {n k : ℕ}

private def entries (v : Fin k → Option (Fin n)) := univ.filter (fun i => ∃ j, v j = some i)

private theorem list_small (s : Finset (Fin n)) (h : #s ≤ k) :
    ∃ v : Fin k → Option (Fin n), entries v = s := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (Fin k) by simpa)
  let v := Function.extend e (fun x => some x.val) (fun _ => none)
  refine ⟨v,?_⟩
  ext i
  simp only [entries,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    by_cases im : ∃ a, e a = j
    · obtain ⟨a,rfl⟩ := im
      unfold v at hj
      rw [e.injective.extend_apply] at hj
      exact Option.some.inj hj ▸ a.property
    simp [v,im] at hj
  intro hi
  exact ⟨e ⟨i,hi⟩,e.injective.extend_apply _ _ _⟩

private def close (k : ℕ) (s t : Finset (Fin n)) := #(s \ t) ≤ k ∧ #(t \ s) ≤ k

private theorem close_bound (s : Finset (Fin n)) (k : ℕ) (u : Finset (Finset (Fin n))) :
    #(u.filter (close k s)) ≤ (n+1)^(2*k) := by
  let W := Fin k → Option (Fin n)
  let f (z : W × W) := (s \ entries z.1) ∪ entries z.2
  have sub : u.filter (close k s) ⊆ univ.image f := by
    intro t ht
    obtain ⟨_,hs,ht⟩ := mem_filter.mp ht
    obtain ⟨x,hx⟩ := list_small _ hs
    obtain ⟨y,hy⟩ := list_small _ ht
    refine mem_image.mpr ⟨(x,y),mem_univ _,?_⟩
    change (s \ entries x) ∪ entries y = t
    rw [hx,hy]
    ext i
    simp only [mem_sdiff,mem_union]
    tauto
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp [W, two_mul,pow_add]

private theorem colors_on (k : ℕ) (u : Finset (Finset (Fin n))) :
    ∃ c : Finset (Fin n) → Fin ((n+1)^(2*k)+1),
      ∀ s ∈ u, ∀ t ∈ u, close k s t → c s = c t → s = t := by
  induction u using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert s u _ ih =>
    obtain ⟨c,hc⟩ := ih
    have lt : #((u.filter (close k s)).image c) < #(univ : Finset (Fin ((n+1)^(2*k)+1))) := by
      rw [card_univ,Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (close_bound s k u))
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card lt
    refine ⟨fun t => if t = s then a else c t, fun t ht r hr h eq => ?_⟩
    dsimp only at eq
    split_ifs at eq with h₁ h₂ h₂
    · exact h₁.trans h₂.symm
    · subst t
      exact False.elim (ha (mem_image.mpr
        ⟨r, mem_filter.mpr ⟨(mem_insert.mp hr).resolve_left h₂,h⟩,eq.symm⟩))
    · subst r
      exact False.elim (ha (mem_image.mpr
        ⟨t, mem_filter.mpr ⟨(mem_insert.mp ht).resolve_left h₁, h.2,h.1⟩,eq⟩))
    exact hc t ((mem_insert.mp ht).resolve_left h₁) r ((mem_insert.mp hr).resolve_left h₂) h eq

abbrev Color (n k : ℕ) := Fin (n+1) × Fin ((n+1)^(2*k)+1)

theorem colors (n k : ℕ) :
    ∃ c : Finset (Fin n) → Color n k,
      ∀ s t, c s = c t → s ≠ t → k ≤ #(s \ t) := by
  obtain ⟨c,hc⟩ := colors_on k (univ : Finset (Finset (Fin n)))
  refine ⟨fun s => (⟨#s, Nat.lt_succ_of_le (by simpa using card_le_univ s)⟩, c s),
    fun s t e ne => ?_⟩
  have a : #s = #t := congrArg (fun x : Color n k => x.1.val) e
  by_contra! h
  have h' := card_sdiff_comm a
  exact ne (hc _ (mem_univ _) _ (mem_univ _) ⟨h.le, h' ▸ h.le⟩ (congrArg Prod.snd e))

end TruthMines.Results.Switching
