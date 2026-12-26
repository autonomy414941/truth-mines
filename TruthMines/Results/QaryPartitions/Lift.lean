module

public import TruthMines.Results.QaryPartitions.Repair
public import TruthMines.Results.QaryPartitions.Blocks
public import Mathlib.InformationTheory.Hamming

/-!
# Lifting additive templates across alphabets

A single change can prescribe both a binary vector and a moment label.
The first change determines the direction of the additive map. The
second sets the coefficient in the Vandermonde system over a prime
field. There is no linearity requirement on the labeling of the group
of original symbols.
-/

public section

namespace TruthMines.Results.QaryPartitions

open Finset Function

variable {W A I J B G : Type} [DecidableEq W] [Fintype W] [DecidableEq A] [AddCommGroup G]
  {r n : ℕ}

private theorem change_dist (x y : W → A) (w : W) (a : A) (hw : y w = x w) (ha : a ≠ y w) :
    hammingDist x (update y w a) = hammingDist x y + 1 := by
  have he : (univ.filter fun k => x k ≠ update y w a k) = insert w (univ.filter fun k => x k ≠ y k) := by
    ext k
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    by_cases h : k = w
    · simp [h, ←hw, ha.symm]
    · simp [h]
  rw [hammingDist,he,card_insert_of_notMem (by simp [hw])]
  rfl

private theorem apply_changes (e : J × I ↪ W) (c : (W → A) → G) (pos : Fin r ↪ J)
    (v : Fin r → G)
    (step : ∀ x j, ∃ i a, a ≠ x (e (pos j,i)) ∧ c (update x (e (pos j,i)) a) = c x + v j)
    (x : W → A) (S : Finset (Fin r)) :
    ∃ y, hammingDist x y = S.card ∧ c y = c x + ∑ j ∈ S, v j ∧
      ∀ k ∉ S, ∀ i, y (e (pos k,i)) = x (e (pos k,i)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x, by simp, by simp, fun _ _ _ => rfl⟩
  | @insert j S hj ih =>
    obtain ⟨y, hd, hc, rest⟩ := ih
    obtain ⟨i,a,ha,hi⟩ := step y j
    refine ⟨update y (e (pos j,i)) a, ?_, ?_, ?_⟩
    · rw [change_dist _ _ _ _ (rest j hj i) ha, hd, card_insert_of_notMem hj]
    · rw [hi, hc, sum_insert hj, add_assoc, add_comm _ (v j)]
    · intro k hk t
      obtain ⟨ne, out⟩ := not_or.mp (mt mem_insert.mpr hk)
      simp [ne, rest k out t]

variable [AddCommGroup B] [Fintype J] [Fintype G]

private theorem moment_coloring {F : Type} [Field F] [DecidableEq I]
    (e : J × I ↪ Fin n) (w : J → B →+ G) (cover : Exact w r)
    (addr : J ↪ F) (flex : Flexible A I (B × F)) :
    ∃ c : (Fin n → A) → G × (Fin r → F),
      ∀ x z, ∃ y, hammingDist x y = r ∧ c y = z := by
  obtain ⟨g, hg⟩ := flex
  let f (j : J) (y : I → A) : G × (Fin r → F) :=
    (w j (g y).1, moments r (addr j) (g y).2)
  let c := blockSum e f
  refine ⟨c, fun x z => ?_⟩
  obtain ⟨p,b,_,hp⟩ := mem_reachable.mp (cover (z - c x).1)
  obtain ⟨t,ht⟩ := interpolate (addr ∘ p) (addr.injective.comp p.injective) (z - c x).2
  let v (j : Fin r) := (w (p j) (b j),moments r (addr (p j)) (t j))
  have change : ∀ u j, ∃ i a, a ≠ u (e (p j,i)) ∧ c (update u (e (p j,i)) a) = c u + v j := by
    intro u j
    let y : I → A := fun i => u (e (p j,i))
    obtain ⟨i,a,ha,hi⟩ := hg y (g y + (b j,t j))
    refine ⟨i,a,ha,block_change e f u (p j) i a (v j) ?_⟩
    change f (p j) (update y i a) = f (p j) y + v j
    exact Prod.ext (by simp [f,v,hi]) (funext fun k => by simp [f,v,hi,moments,add_mul])
  obtain ⟨y, hd, hc, _⟩ := apply_changes e c p v change x univ
  refine ⟨y, by simpa using hd, ?_⟩
  have he : ∑ j, v j = z - c x := by
    exact Prod.ext (by rw [Prod.fst_sum]; exact hp) (by rw [Prod.snd_sum]; exact ht)
  rw [hc,he,add_sub_cancel]

theorem finite_partition (A : Type) [Field A] [Fintype A] [DecidableEq A]
    [Fintype B] [Nonempty B] {p k l t : ℕ} {w : J → B →+ G}
    (cover : Exact w r) (hp : p.Prime) (hl : 0 < l) (h : p*l ≤ Fintype.card A^k)
    (ht : t.Prime) (lower : Fintype.card J ≤ t) (upper : Fintype.card B*t ≤ p^2*l)
    (room : Fintype.card J*((p+1)*(Fintype.card A^k+(Fintype.card A-2))) ≤ n*(Fintype.card A-1)) :
    ∃ color : (Fin n → A) → Fin (Fintype.card G * t^r),
      ∀ x z, ∃ y, hammingDist x y = r ∧ color y = z := by
  classical
  let : Fact t.Prime := ⟨ht⟩
  obtain ⟨I, fint, dec, size, flex⟩ :=
    flexible_block (L:=B × ZMod t) A hp hl h (by simpa [ZMod.card] using upper)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (J × I) ≤ Fintype.card (Fin n) by
      rw [Fintype.card_prod,Fintype.card_fin]
      apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt (Fintype.one_lt_card (α:=A)))
      rw [mul_assoc,size];exact room)
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (ZMod t) by simpa [ZMod.card] using lower)
  obtain ⟨c, hc⟩ := moment_coloring e w cover a flex
  let b : (G × (Fin r → ZMod t)) ≃ Fin (Fintype.card G * t^r) :=
    Fintype.equivFinOfCardEq (by simp [ZMod.card])
  refine ⟨b ∘ c, fun x z => ?_⟩
  obtain ⟨y, hy, hz⟩ := hc x (b.symm z)
  exact ⟨y, hy, by rw [Function.comp_apply, hz, b.apply_symm_apply]⟩

end TruthMines.Results.QaryPartitions
