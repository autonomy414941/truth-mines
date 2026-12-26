module

public import TruthMines.Results.StanleyIdeal.Cochains

/-!
# Exactness for constructible complexes

Patch local primitives across a constructible intersection. Their
difference is closed on the intersection. Correct one primitive by
a coboundary so the two formulas agree on the relevant layer.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics MaximumDualVC.Parity

variable {W : Type} [DecidableEq W] [Fintype W]
  {K L : Set (Finset W)} {r : ℕ}

private theorem glue_exact (hK : Complex K) (hL : Complex L) (hk : RangeExact K (r + 1))
    (hl : RangeExact L (r + 1)) (hi : RangeExact (K ∩ L) r) :
    RangeExact (K ∪ L) (r + 1) := by
  classical
  intro t k h f hf
  obtain ⟨g, hg⟩ := hk t k h f (fun s hs hc hu => hf s hs hc (.inl hu))
  obtain ⟨p, hp⟩ := hl t k h f (fun s hs hc hu => hf s hs hc (.inr hu))
  obtain ⟨a, ha⟩ : ∃ a : Cochain W, ∀ s ⊆ t, s.card + 1 = k → s ∈ K ∩ L →
      faces a s = (g + p) s := by
    cases k with
    | zero => exact ⟨0, fun s _ hc => by omega⟩
    | succ k =>
      obtain ⟨a, ha⟩ := hi t k (by omega) (g + p) (by
        intro s hs hc hu
        rw [delta_add, hg s hs hc hu.1, hp s hs hc hu.2, twice])
      exact ⟨a, fun s hs hc => ha s hs (by omega)⟩
  let q : Cochain W := fun s => if s ∈ K then g s else p s + faces a s
  refine ⟨q, ?_⟩
  rintro s hs hc (hu | hu)
  · refine (delta_congr (g := g) ?_).trans (hg s hs hc hu)
    intro i _
    simp [q, hK.2 s hu _ (erase_subset i s)]
  have he : faces q s = faces (p + faces a) s := by
    apply delta_congr
    intro i hi
    by_cases hm : s.erase i ∈ K
    · have h₁ := ha _ ((erase_subset i s).trans hs) ((card_erase_add_one hi).trans hc)
        ⟨hm, hL.2 s hu _ (erase_subset _ _)⟩
      simp only [q, hm, ite_true, Pi.add_apply, h₁]
      rw [add_left_comm, twice, add_zero]
    simp [q, hm]
  rw [he, delta_add, faces_faces, add_zero, hp s hs hc hu]

theorem constructible_exact (h : Constructible r K) : RangeExact K r := by
  induction h with
  | simplex => exact simplex_exact _
  | glue hk hl _ ihk ihl ih => exact glue_exact (is_complex hk) (is_complex hl) ihk ihl ih

end TruthMines.Results.StanleyIdeal
