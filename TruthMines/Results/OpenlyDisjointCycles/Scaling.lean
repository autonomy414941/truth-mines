module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Prod
public import TruthMines.Results.OpenlyDisjointCycles.Defs

/-!
# Blow-ups and regular spanning subdigraphs

Two operations that carry a regular digraph with small separators to other degrees.

* `Digraph.blowUp D m` replaces every vertex by `m` copies, with all arcs between the copies of
  `u` and the copies of `w` whenever `u → w`. It multiplies the degree and the size of a
  separator by `m` (`IsRegular.blowUp`, `HasSeparator.blowUp`).
* `IsRegular.exists_sub` removes a perfect matching from an `(r + 1)`-regular digraph; the
  matching comes from Hall's theorem. Separators survive (`HasSeparator.of_sub`).
-/

@[expose] public section

namespace TruthMines.Results.OpenlyDisjointCycles

namespace Digraph

variable {V : Type*}

/-- The blow-up of `D`: `m` copies of every vertex, and an arc `(u, i) → (w, j)` whenever
`u → w` in `D`. -/
def blowUp (D : Digraph V) (m : ℕ) : Digraph (V × Fin m) where
  Adj x y := D.Adj x.1 y.1
  loopless x := D.loopless x.1

/-- The blow-up of an `r`-regular digraph by `m` is `r * m`-regular. -/
theorem IsRegular.blowUp [Finite V] {D : Digraph V} {r : ℕ} (h : D.IsRegular r) (m : ℕ) :
    (D.blowUp m).IsRegular (r * m) := by
  intro x
  have hout : {y | (D.blowUp m).Adj x y} = {w | D.Adj x.1 w} ×ˢ (Set.univ : Set (Fin m)) := by
    ext y
    simp [Digraph.blowUp]
  have hin : {y | (D.blowUp m).Adj y x} = {u | D.Adj u x.1} ×ˢ (Set.univ : Set (Fin m)) := by
    ext y
    simp [Digraph.blowUp]
  refine ⟨?_, ?_⟩
  · rw [hout, Set.ncard_prod, (h x.1).1, Set.ncard_univ, Nat.card_fin]
  · rw [hin, Set.ncard_prod, (h x.1).2, Set.ncard_univ, Nat.card_fin]

/-- A separator of size at most `t` in `D` gives one of size at most `t * m` in the blow-up. -/
theorem HasSeparator.blowUp {D : Digraph V} {v : V} {t : ℕ} (h : D.HasSeparator v t) (m : ℕ)
    (i : Fin m) : (D.blowUp m).HasSeparator (v, i) (t * m) := by
  classical
  obtain ⟨W, S, hvW, hclosed, hin, hS⟩ := h
  refine ⟨{x | x.1 ∈ W ∧ (x.1 = v → x.2 = i)}, S ×ˢ (Finset.univ : Finset (Fin m)),
    ⟨hvW, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨w, j⟩ ⟨hw, -⟩ ⟨x, j'⟩ hwx
    rcases hclosed w hw x hwx with hx | hx
    · exact Or.inl ⟨hx, fun hxv => absurd hw (hin w (hxv ▸ hwx))⟩
    · exact Or.inr (Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩)
  · rintro ⟨u, j⟩ huv ⟨hu, -⟩
    exact hin u huv hu
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right m hS

/-- An `(r + 1)`-regular digraph on a finite vertex set contains an `r`-regular digraph on the
same vertices: remove one arc at every vertex along a perfect matching from tails to heads. -/
theorem IsRegular.exists_sub [Finite V] {D : Digraph V} {r : ℕ} (h : D.IsRegular (r + 1)) :
    ∃ D' : Digraph V, (∀ u w, D'.Adj u w → D.Adj u w) ∧ D'.IsRegular r := by
  classical
  have := Fintype.ofFinite V
  have hout : ∀ a : V, (Finset.univ.filter fun b => D.Adj a b).card = r + 1 := by
    intro a
    rw [← (h a).1, ← Set.ncard_coe_finset]
    congr 1
    ext b
    simp
  have hinc : ∀ b : V, (Finset.univ.filter fun a => D.Adj a b).card = r + 1 := by
    intro b
    rw [← (h b).2, ← Set.ncard_coe_finset]
    congr 1
    ext a
    simp
  obtain ⟨f, hfinj, hf⟩ : ∃ f : V → V, Function.Injective f ∧ ∀ x, D.Adj x (f x) := by
    refine (Fintype.all_card_le_filter_rel_iff_exists_injective D.Adj).mp fun A => ?_
    set N : Finset V := Finset.univ.filter fun b => ∃ a ∈ A, D.Adj a b with hN
    have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := D.Adj) (s := A) (t := N)
    have hleft : ∀ a ∈ A, (N.bipartiteAbove D.Adj a).card = r + 1 := by
      intro a ha
      rw [← hout a]
      congr 1
      ext b
      simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_univ, true_and, hN]
      exact ⟨fun hb => hb.2, fun hb => ⟨⟨a, ha, hb⟩, hb⟩⟩
    have hright : ∀ b ∈ N, (A.bipartiteBelow D.Adj b).card ≤ r + 1 := by
      intro b _
      rw [← hinc b]
      refine Finset.card_le_card fun a ha => ?_
      simp only [Finset.bipartiteBelow, Finset.mem_filter] at ha
      simpa using ha.2
    have hsum : A.card * (r + 1) ≤ N.card * (r + 1) := by
      calc A.card * (r + 1) = ∑ a ∈ A, (N.bipartiteAbove D.Adj a).card :=
            (Finset.sum_const_nat hleft).symm
        _ = ∑ b ∈ N, (A.bipartiteBelow D.Adj b).card := hcount
        _ ≤ ∑ _b ∈ N, (r + 1) := Finset.sum_le_sum hright
        _ = N.card * (r + 1) := Finset.sum_const_nat fun _ _ => rfl
    exact Nat.le_of_mul_le_mul_right hsum (Nat.succ_pos r)
  have hfsurj : Function.Surjective f := Finite.surjective_of_injective hfinj
  refine ⟨⟨fun u w => D.Adj u w ∧ f u ≠ w, fun v hv => D.loopless v hv.1⟩,
    fun u w huw => huw.1, fun v => ⟨?_, ?_⟩⟩
  · have hset : {w | D.Adj v w ∧ f v ≠ w} = {w | D.Adj v w} \ {f v} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hw => ⟨hw.1, fun hw' => hw.2 hw'.symm⟩, fun hw => ⟨hw.1, fun hw' => hw.2 hw'.symm⟩⟩
    show {w | D.Adj v w ∧ f v ≠ w}.ncard = r
    rw [hset, Set.ncard_sdiff_singleton_of_mem (s := {w | D.Adj v w}) (hf v), (h v).1,
      Nat.add_sub_cancel]
  · obtain ⟨u₀, hu₀⟩ := hfsurj v
    have hset : {u | D.Adj u v ∧ f u ≠ v} = {u | D.Adj u v} \ {u₀} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hu => ⟨hu.1, fun huu => hu.2 (huu ▸ hu₀)⟩,
        fun hu => ⟨hu.1, fun hfu => hu.2 (hfinj (hfu.trans hu₀.symm))⟩⟩
    show {u | D.Adj u v ∧ f u ≠ v}.ncard = r
    rw [hset, Set.ncard_sdiff_singleton_of_mem (s := {u | D.Adj u v}) (hu₀ ▸ hf u₀), (h v).2,
      Nat.add_sub_cancel]

/-- An `(r + d)`-regular digraph on a finite vertex set contains an `r`-regular digraph on the
same vertices. -/
theorem IsRegular.exists_sub_add [Finite V] :
    ∀ (d : ℕ) {D : Digraph V} {r : ℕ}, D.IsRegular (r + d) →
      ∃ D' : Digraph V, (∀ u w, D'.Adj u w → D.Adj u w) ∧ D'.IsRegular r
  | 0, D, _, h => ⟨D, fun _ _ huw => huw, h⟩
  | d + 1, D, r, h => by
    obtain ⟨D₁, hsub₁, h₁⟩ := IsRegular.exists_sub (r := r + d) h
    obtain ⟨D₂, hsub₂, h₂⟩ := IsRegular.exists_sub_add d h₁
    exact ⟨D₂, fun u w huw => hsub₁ u w (hsub₂ u w huw), h₂⟩

end Digraph

end TruthMines.Results.OpenlyDisjointCycles
