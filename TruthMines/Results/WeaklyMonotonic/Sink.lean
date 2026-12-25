module

public import TruthMines.Results.WeaklyMonotonic.Track
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# A short word resetting the sink component

Use the minimum as a lower bound and the maximum as an upper bound.
Reaching either extremum with its role reversed forces equality
throughout. Reachability follows by extending a reset word to the
minimum. A shortest path can start at either of two signed states,
and stops as soon as either of two targets is reached.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.WeaklyMonotonic

variable {Q α : Type*} [Fintype Q] [LinearOrder Q] {A : Automaton Q α}
    {σ : α → Bool} {l r : Q}

private lemma target (hs : A.IsSynchronizing) (hl : l ∈ A.sinkFinset) (r : Q)
    (σ : α → Bool) : ∃ p ∈ ({(l, true), (r, false)} : Finset (Q × Bool)), ∃ w,
      (track A σ).eval p w = (l, false) := by
  obtain ⟨u, z, hu⟩ := hs
  obtain ⟨v, hv⟩ := A.mem_sinkFinset.mp hl z
  let w := u ++ v
  have he (p : Q × Bool) : ((track A σ).eval p w).1 = l := by
    rw [state, Automaton.eval_append, hu, hv]
  have hn := opposite A σ (p := (l, true)) (q := (r, false)) (by simp) w
  cases hb : ((track A σ).eval (l, true) w).2 with
  | false => exact ⟨(l, true), by simp, w, Prod.ext (he _) hb⟩
  | true =>
    have hh : ((track A σ).eval (r, false) w).2 = false := by
      rw [hb] at hn
      cases hc : ((track A σ).eval (r, false) w).2 <;> simp_all
    exact ⟨(r, false), by simp, w, Prod.ext (he _) hh⟩

private lemma route (hs : A.IsSynchronizing) (hl : l ∈ A.sinkFinset) (hr : r ∈ A.sinkFinset)
    (hne : l ≠ r) (σ : α → Bool) :
    ∃ w : List α, w.length + 3 ≤ 2 * #A.sinkFinset ∧
      ∃ p ∈ ({(l, true), (r, false)} : Finset (Q × Bool)),
        (track A σ).eval p w ∈ ({(l, false), (r, true)} : Finset (Q × Bool)) := by
  let U := A.sinkFinset ×ˢ (univ : Finset Bool)
  let X : Finset (Q × Bool) := {(l, true), (r, false)}
  let T : Finset (Q × Bool) := {(l, false), (r, true)}
  have htu : T ⊆ U := by
    intro x hx
    simp only [T, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [U, hl, hr]
  have hxu : X ⊆ U \ T := by
    intro x hx
    simp only [X, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [U, T, hl, hr, hne, hne.symm]
  obtain ⟨p, hp, w, hw⟩ := target hs hl r σ
  have hex : ∃ q ∈ X, ∃ v, (track A σ).eval q v ∉ U \ T :=
    ⟨p, hp, w, by simp [hw, T]⟩
  obtain ⟨v, hv, q, hq, hq'⟩ := (track A σ).exit_path X (U \ T) hxu hex
  have hmem : (track A σ).eval q v ∈ U := by
    have hh := (mem_product.mp (mem_sdiff.mp (hxu hq)).1).1
    exact mem_product.mpr ⟨by rw [state]; exact A.eval_mem_sinkFinset hh v, mem_univ _⟩
  refine ⟨v, ?_, q, hq, Classical.byContradiction (fun he => hq' (mem_sdiff.mpr ⟨hmem, he⟩))⟩
  have hc := card_sdiff_add_card_eq_card htu
  have ht : #T = 2 := card_pair (by simp)
  have hx : #X = 2 := card_pair (by simp)
  have hu : #U = #A.sinkFinset * 2 := by rw [card_product, card_univ, Fintype.card_bool]
  omega

lemma reset_sink (h : Signs A σ) (hs : A.IsSynchronizing) :
    ∃ w : List α, w.length ≤ 2 * #A.sinkFinset - 3 ∧ ∃ z, ∀ x ∈ A.sinkFinset, A.eval x w = z := by
  have hn := A.sinkFinset_nonempty_of_isSynchronizing hs
  let l := A.sinkFinset.min' hn
  let r := A.sinkFinset.max' hn
  have hl : l ∈ A.sinkFinset := min'_mem ..
  have hr : r ∈ A.sinkFinset := max'_mem ..
  have hlo (x) (hx : x ∈ A.sinkFinset) : l ≤ x := min'_le _ _ hx
  have hhi (x) (hx : x ∈ A.sinkFinset) : x ≤ r := le_max' _ _ hx
  by_cases he : l = r
  · exact ⟨[], by simp, r, fun x hx => le_antisymm (hhi x hx) (he ▸ hlo x hx)⟩
  obtain ⟨w, hw, p, hp, hp'⟩ := route hs hl hr he σ
  refine ⟨w, by omega, ((track A σ).eval p w).1, ?_⟩
  intro x hx
  have hb : Bounds p x := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hlo x hx
    exact hhi x hx
  have hh := transport h hb w
  have hm := A.eval_mem_sinkFinset hx w
  simp only [mem_insert, mem_singleton] at hp'
  rcases hp' with hq | hq <;> rw [hq] at hh ⊢
  · exact le_antisymm hh (hlo _ hm)
  exact le_antisymm (hhi _ hm) hh

end TruthMines.Results.WeaklyMonotonic
