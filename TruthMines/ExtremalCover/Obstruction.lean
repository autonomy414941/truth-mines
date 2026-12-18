module

public import TruthMines.ExtremalCover.Maximal
public import TruthMines.ExtremalCover.Plane
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# A square-root lower bound for covers by extremal classes

Moran and Warmuth propose covering a maximal VC-d class by exp(d)
extremal classes of VC dimension O(d) as a route to linear sample
compression. Even for d = 3 and any fixed dimension budget k for the
covering classes, the number required is unbounded.
-/

@[expose] public section

namespace TruthMines.ExtremalCover

open Finset IntersectionEmbedding ExtremalEmbedding

/-- For every fixed VC budget k, there are maximal VC-three classes
on B p² coordinates for arbitrarily large p. They have p² distinguished
rows of which any extremal class of VC dimension at most k contains
fewer than A p. In particular any cover requires at least p/A pieces.
Neither disjointness nor containment in the target is required. -/
theorem extremal_cover_lower_bound (k : ℕ) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧
      ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (C H : Finset (Finset Y)),
        Fintype.card Y = B * (p * p) ∧ C.vcDim = 3 ∧
        (∀ D, C ⊂ D → 3 < D.vcDim) ∧ H ⊆ C ∧ H.card = p * p ∧
        (∀ D : Finset (Finset Y), D.card = D.shatterer.card → D.vcDim ≤ k →
          (H ∩ D).card < A * p) ∧
        (∀ F : Finset (Finset (Finset Y)), C ⊆ F.biUnion id →
          (∀ D ∈ F, D.card = D.shatterer.card ∧ D.vcDim ≤ k) → p ≤ F.card * A) := by
  classical
  obtain ⟨R,X,_,_,Z,hz,⟨r₀,-⟩,lower⟩ := exists_obstruction (k + 1)
  let : Nonempty R := ⟨r₀⟩
  let := Fintype.ofFinite R
  let := Fintype.ofFinite X
  let A := factor (Fintype.card R)
  let B := 1 + Fintype.card X
  refine ⟨A, B, Nat.succ_pos _, Nat.add_pos_left Nat.one_pos _, fun n => ?_⟩
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max A n)
  have hA := (le_max_left _ _).trans hp
  let : Fact p.Prime := ⟨prime⟩
  let K := ZMod p
  have hk : Fintype.card K = p := ZMod.card _
  have hpt : Fintype.card (Point K) = p * p := by rw [Fintype.card_prod, hk]
  obtain ⟨f, hf⟩ := exists_labels (P := Point K) (A := K) (R := R)
    through (Fintype.card_prod _ _) (hk.symm ▸ hA)
  let Y := Site K X
  let H := univ.image (row (table Z f))
  have hy : Fintype.card Y = B * (p * p) := by
    change Fintype.card (Point K ⊕ (Point K × X)) = (1 + Fintype.card X) * (p * p)
    rw [Fintype.card_sum, Fintype.card_prod (Point K) X, hpt, Nat.add_mul,
      Nat.one_mul, Nat.mul_comm (Fintype.card X)]
  have hsize : H.card = p * p := by
    unfold H
    rw [card_image_of_injective _ (row_inj Z f), card_univ, hpt]
  have hvc : H.vcDim ≤ 3 := by
    apply (vcDim_mono (ℬ := meets (table Z f)) ?_).trans (free_table hz).vcDim_le
    intro s hs
    obtain ⟨x, -, rfl⟩ := mem_image.mp hs
    exact row_mem_meets x
  have hdim : 3 ≤ Fintype.card Y := by
    rw [hy]
    exact (show 3 ≤ 1 * (2 * 2) by decide).trans
      (Nat.mul_le_mul (Nat.le_add_right 1 _) (Nat.mul_le_mul prime.two_le prime.two_le))
  obtain ⟨C,hsub,heq,hmax⟩ := maximal_three hdim hvc
  have small (D : Finset (Finset Y)) (hd : D.card = D.shatterer.card) (hv : D.vcDim ≤ k) :
      (H ∩ D).card < A * p := by
    let s := univ.filter (fun x => row (table Z f) x ∈ D)
    have hle : (H ∩ D).card ≤ s.card := by
      apply le_trans _ (card_image_le (s := s) (f := row (table Z f)))
      apply card_le_card
      intro t ht
      obtain ⟨ht,hd'⟩ := mem_inter.mp ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hd'⟩, rfl⟩
    by_contra! hlarge
    obtain ⟨l,hl⟩ := hf s (by rw [hk]; exact hlarge.trans hle)
    obtain ⟨e,hr⟩ := realizes_of_line (D := D) hl
    exact (Nat.not_succ_le_self k) ((lower e D hr hd).trans hv)
  refine ⟨p, (le_max_right _ _).trans hp, Y, inferInstance, inferInstance, C, H,
    hy, heq, hmax, hsub, hsize, small, fun F cov good => ?_⟩
  exact cover_bound prime.pos hsub hsize F cov fun D hd =>
    small D (good D hd).1 (good D hd).2

end TruthMines.ExtremalCover
