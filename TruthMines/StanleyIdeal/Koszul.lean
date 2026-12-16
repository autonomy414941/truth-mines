module

public import TruthMines.StanleyIdeal.Gluing

/-!
# Vanishing of high Koszul homology

Let N be the number of variables. In a multidegree with positive
support T, let L be the coordinates with exponent at least two.
At exterior degree |T| - k, the basis is indexed by k-subsets s of T
such that L ∪ s belongs to the ideal. Represent elements by functions
extended by zero at missing basis vectors. In characteristic two the
differential is the sum over single deletions.

We check exactness for every such multidegree at exterior degrees
strictly above N - r. A repeated variable gives a cone contraction.
-/

@[expose] public section

namespace TruthMines.StanleyIdeal

open Finset

open NonpartitionableBall MaximumDualVC.Parity

variable {W : Type} [DecidableEq W]

def Vanishes (D : Set (Finset W)) (t : Finset W) (k : ℕ) : Prop :=
  ∀ f : Cochain W, (∀ s ⊆ t, s.card = k → s ∉ D → f s = 0) →
    (∀ s ⊆ t, s.card = k + 1 → faces f s = 0) →
      ∃ g : Cochain W, (∀ s ⊆ t, s.card + 1 = k → s ∉ D → g s = 0) ∧
        ∀ s ⊆ t, s.card = k → faces g s = f s

variable [Fintype W]

def SquareExact (D : Set (Finset W)) (r : ℕ) : Prop :=
  ∀ (t : Finset W) (k : ℕ), k + Fintype.card W < t.card + r → Vanishes D t k

/-- All Koszul strands of the squarefree monomial ideal over F₂ are
exact in homological degrees strictly greater than N - r. -/
def KoszulBound (D : Set (Finset W)) (r : ℕ) : Prop :=
  ∀ (t l : Finset W), l ⊆ t → ∀ k : ℕ, k + Fintype.card W < t.card + r →
    Vanishes {s | l ∪ s ∈ D} t k

theorem all_strands {D : Set (Finset W)} {r : ℕ} (h : SquareExact D r) :
    KoszulBound D r := by
  intro t l hl k hk
  rcases l.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simpa using h t k hk
  intro f hzero hf
  refine ⟨contract i f, ?_, ?_⟩
  · intro s hs hc hn
    unfold contract
    split
    · rfl
    rename_i hni
    apply hzero _ (insert_subset_iff.mpr ⟨hl hi, hs⟩) (by rwa [card_insert_of_notMem hni])
    change l ∪ s ∉ D at hn
    change l ∪ insert i s ∉ D
    simpa [hi] using hn
  intro s hs hc
  apply contract_eq
  exact fun hn => hf _ (insert_subset_iff.mpr ⟨hl hi, hs⟩)
    (by rw [card_insert_of_notMem hn, hc])

theorem nonface_exact {B : Set (Finset W)} {r : ℕ} (hb : Constructible r B)
    (hr : r ≤ Fintype.card W) : SquareExact Bᶜ r := by
  intro t k h f hzero hf
  obtain ⟨g, hg⟩ := simplex_exact (univ : Finset W) t k (by rw [card_univ]; omega)
    f (fun s hs hc _ => hf s hs hc)
  obtain ⟨p, hp⟩ : ∃ p : Cochain W, ∀ s ⊆ t, s.card + 1 = k → s ∈ B → faces p s = g s := by
    cases k with
    | zero => exact ⟨0, fun s _ hc => by omega⟩
    | succ k =>
      obtain ⟨p, hp⟩ := constructible_exact hb t k (by omega) g (by
        intro s hs hc hu
        rw [hg s hs hc (subset_univ _)]
        exact hzero s hs hc (by simpa using hu))
      exact ⟨p, fun s hs hc => hp s hs (by omega)⟩
  refine ⟨g + faces p, ?_, ?_⟩
  · intro s hs hc hn
    rw [Pi.add_apply, hp s hs hc (by simpa using hn), twice]
  intro s hs hc
  rw [delta_add, faces_faces, add_zero, hg s hs hc (subset_univ _)]

end TruthMines.StanleyIdeal
