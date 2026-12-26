module

public import TruthMines.Results.StanleyIdeal.Principal

/-!
# Patching over disjoint principal filters

In a face of B there is at most one generator below it. Therefore
a cocycle supported on the ideal restricts to a cocycle on each
filter in B, and the sum of the local primitives solves all equations
on B.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics MaximumDualVC.Parity

variable {W : Type} [DecidableEq W] [Fintype W]
  {B : Set (Finset W)} {H : Finset (Finset W)} {k r : ℕ}
  {t : Finset W} {f : Cochain W}

theorem filters_exact (hb : Constructible r B) (hgen : ∀ a ∈ H, a ∈ B)
    (hdis : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → a ∪ b ∉ B)
    (hk : k + Fintype.card W < t.card + r)
    (hzero : ∀ s ⊆ t, s.card = k → s ∉ ideal B H → f s = 0)
    (hclosed : ∀ s ⊆ t, s.card = k + 1 → faces f s = 0) :
    ∃ G : Cochain W, (∀ s, s ∉ ideal B H → G s = 0) ∧
      ∀ s ⊆ t, s.card = k → s ∈ B → faces G s = f s := by
  have hc := is_complex hb
  have hu {a b s} (ha : a ∈ H) (hb' : b ∈ H) (hs : s ∈ B)
      (h₁ : a ⊆ s) (h₂ : b ⊆ s) : a = b := by
    by_contra hn
    exact hdis _ ha _ hb' hn (hc.2 _ hs _ (union_subset h₁ h₂))
  have hx : ∀ a ∈ H, ∃ g : Cochain W, (∀ u, ¬a ⊆ u → g u = 0) ∧
      ∀ u ⊆ t, u.card = k → u ∈ B → a ⊆ u → faces g u = f u := by
    intro a ha
    apply on_filter hb (hgen a ha) hk hclosed
    intro u hut hcard hB hau i hi
    have := card_erase_add_one (hau hi)
    apply hzero _ ((erase_subset i u).trans hut) (by omega)
    rintro (hn | ⟨b, hb', hb''⟩)
    · exact hn (hc.2 _ hB _ (erase_subset _ _))
    have he := hu ha hb' hB hau (hb''.trans (erase_subset _ _))
    exact notMem_erase i u (hb'' (he ▸ hi))
  choose! g hg hg' using hx
  let G : Cochain W := fun s => ∑ a ∈ H, g a s
  have ho : ∀ s, s ∉ ideal B H → G s = 0 := by
    intro s hn
    exact sum_eq_zero fun a ha => hg a ha s fun h => hn (.inr ⟨a, ha, h⟩)
  refine ⟨G, ho, ?_⟩
  intro s hst hcard hB
  by_cases hm : ∃ a ∈ H, a ⊆ s
  · obtain ⟨a, ha, has⟩ := hm
    refine (delta_congr (g := g a) ?_).trans (hg' a ha s hst hcard hB has)
    intro i _
    exact sum_eq_single_of_mem a ha fun b hb' hn =>
      hg b hb' _ fun h => hn (hu hb' ha hB (h.trans (erase_subset _ _)) has)
  have hn : s ∉ ideal B H := fun h => hm (Or.resolve_left h (not_not.mpr hB))
  rw [hzero s hst hcard hn]
  exact sum_eq_zero fun i _ => ho _ fun h => hn (upward hc h (erase_subset i s))

end TruthMines.Results.StanleyIdeal
