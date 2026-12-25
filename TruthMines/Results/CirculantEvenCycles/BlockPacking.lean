module

public import TruthMines.Results.CirculantEvenCycles.ComponentBlocks
public import TruthMines.Results.CirculantEvenCycles.PairPacking

/-!
# Packing third classes supported on aligned blocks

A pair with `g` components will use at most four blocks of length `g`.
For arbitrary lengths `g,h`, the difference set costs at most
`16 * (g+h-1)` forbidden shifts. If all lengths divide a common width
we instead pack the block indices and lift their translations.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CirculantEvenCycles

variable {n r g G : ℕ}

/-- At most four aligned blocks of consecutive residues cover `S`. -/
def BlockCover (g : ℕ) (S : Finset (ZMod n)) : Prop :=
  ∃ A : Finset ℕ, A.card ≤ 4 ∧
    ∀ v ∈ S, ∃ x ∈ A, ∃ i < g, v = ((g*x + i : ℕ) : ZMod n)

/-- Alignment makes it possible to enlarge the blocks without increasing their number. -/
theorem BlockCover.coarsen {S : Finset (ZMod n)} (hs : BlockCover g S)
    (hd : g ∣ G) (hp : 0 < G) : BlockCover G S := by
  obtain ⟨q, rfl⟩ := hd
  have hq : 0 < q := Nat.pos_of_mul_pos_left hp
  obtain ⟨A, hA, ha⟩ := hs
  refine ⟨A.image (· / q), Finset.card_image_le.trans hA, ?_⟩
  intro v hv
  obtain ⟨x, hx, i, hi, rfl⟩ := ha v hv
  refine ⟨x / q, Finset.mem_image_of_mem _ hx, g * (x % q) + i, ?_, ?_⟩
  · calc
      _ < g * (x % q) + g := Nat.add_lt_add_left hi _
      _ = g * (x % q + 1) := (Nat.mul_succ ..).symm
      _ ≤ g * q := Nat.mul_le_mul_left _ (Nat.mod_lt x hq)
  · rw [mul_assoc, ← add_assoc, ← mul_add, Nat.div_add_mod]

/-- The possible differences from one support to another. -/
private def differences (S T : Finset (ZMod n)) : Finset (ZMod n) :=
  (S ×ˢ T).image (fun p => p.1 - p.2)

private theorem difference_bound {S T : Finset (ZMod n)} (hs : BlockCover g S)
    (ht : BlockCover G T) :
    (differences S T).card ≤ 16 * (g + G - 1) := by
  obtain ⟨A, hA, ha⟩ := hs
  obtain ⟨B, hB, hb⟩ := ht
  let domain := (A ×ˢ B) ×ˢ Finset.range (g + G - 1)
  let f : (ℕ × ℕ) × ℕ → ZMod n := fun p =>
    ↑(g*p.1.1 + p.2) - ↑(G*p.1.2 + (G-1))
  have sub : differences S T ⊆ domain.image f := by
    intro z hz
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨x, hx, i, hi, rfl⟩ := ha u hu
    obtain ⟨y, hy, j, hj, rfl⟩ := hb v hv
    refine Finset.mem_image.mpr ⟨((x,y), i + (G-1-j)), Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hx,hy⟩, Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
    dsimp only [f]
    rw [sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, ← Nat.cast_add]
    congr 1
    omega
  calc
    _ ≤ (domain.image f).card := Finset.card_le_card sub
    _ ≤ domain.card := Finset.card_image_le
    _ = A.card * B.card * (g + G - 1) := by simp [domain]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hB)

variable [NeZero n]

/-- Greedy packing using actual difference sets, with a separate budget at every factor. -/
private theorem pack_differences (S : Fin r → Finset (ZMod n))
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, (differences (S j) (S i)).card < n) :
    ∃ δ : Fin r → ZMod n, ∀ i j, i ≠ j →
      Disjoint ((S i).image (· + δ i)) ((S j).image (· + δ j)) := by
  suffices aux : ∀ s : Finset (Fin r), ∃ δ : Fin r → ZMod n, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint ((S i).image (· + δ i)) ((S j).image (· + δ j)) by
    simpa using aux Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨δ, hδ⟩ := ih
    let bad := s.biUnion fun j => (differences (S j) (S i)).image (· + δ j)
    have hbad : bad.card < (Finset.univ : Finset (ZMod n)).card := by
      have sub : s ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨by rintro rfl; exact hi hj, Finset.mem_univ _⟩
      rw [Finset.card_univ, ZMod.card]
      calc
        _ ≤ ∑ j ∈ s, ((differences (S j) (S i)).image (· + δ j)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ j ∈ s, (differences (S j) (S i)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ j ∈ Finset.univ.erase i, (differences (S j) (S i)).card :=
          Finset.sum_le_sum_of_subset sub
        _ < n := h i
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
    have fresh (j) (hj : j ∈ s) :
        Disjoint ((S i).image (· + d)) ((S j).image (· + δ j)) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz'
      apply hd
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr
        ⟨y-x, Finset.mem_image.mpr ⟨(y,x), Finset.mem_product.mpr ⟨hy,hx⟩, rfl⟩, by
          calc
            _ = y + δ j - x := by ring
            _ = d := by rw [he]; ring⟩⟩
    let δ' := Function.update δ i d
    have stay (j) (hj : j ∈ s) : δ' j = δ j :=
      Function.update_of_ne (by rintro rfl; exact hi hj) _ _
    have new : δ' i = d := Function.update_self ..
    refine ⟨δ', ?_⟩
    intro j hj k hk hjk
    rcases Finset.mem_insert.mp hj with rfl | hjS <;>
      rcases Finset.mem_insert.mp hk with rfl | hkS
    · exact (hjk rfl).elim
    · rw [new, stay _ hkS]; exact fresh _ hkS
    · rw [new, stay _ hjS]; exact (fresh _ hjS).symm
    · rw [stay _ hjS, stay _ hkS]; exact hδ _ hjS _ hkS hjk

theorem pack_blocks (S : Fin r → Finset (ZMod n)) (d : Fin r → ℕ)
    (hs : ∀ i, BlockCover (d i) (S i))
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, 16 * (d j + d i - 1) < n) :
    ∃ δ : Fin r → ZMod n, ∀ i j, i ≠ j →
      Disjoint ((S i).image (· + δ i)) ((S j).image (· + δ j)) := by
  apply pack_differences
  intro i
  exact lt_of_le_of_lt (Finset.sum_le_sum fun j _ => difference_bound (hs j) (hs i)) (h i)

theorem pack_common_blocks {m : ℕ} [NeZero G] [NeZero m] (he : G * m = n)
    (S : Fin r → Finset (ZMod n)) (hs : ∀ i, BlockCover G (S i))
    (h : 16 * (r-1) < m) :
    ∃ δ : Fin r → ZMod n, ∀ i j, i ≠ j →
      Disjoint ((S i).image (· + δ i)) ((S j).image (· + δ j)) := by
  choose A hA ha using hs
  let T (i : Fin r) : Finset (ZMod m) := (A i).image Nat.cast
  have ht (i) : (T i).card ≤ 4 := Finset.card_image_le.trans (hA i)
  have bound (i : Fin r) : (T i).card *
      (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), (T j).card) < m := by
    let s := Finset.univ.filter (fun j : Fin r => j.val < i.val)
    have sub : s ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hj).2, Finset.mem_univ _⟩
    have hc : s.card ≤ r - 1 := by simpa using Finset.card_le_card sub
    have sum : ∑ j ∈ s, (T j).card ≤ (r-1)*4 := calc
      _ ≤ ∑ _j ∈ s, 4 := Finset.sum_le_sum fun j _ => ht j
      _ = s.card * 4 := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
    exact lt_of_le_of_lt (Nat.mul_le_mul (ht i) sum) (by omega)
  obtain ⟨δ, hδ⟩ := exists_disjoint_translates T bound
  have lift (i) (v) (hv : v ∈ (S i).image (· + stride he (δ i))) :
      ((blocks he).symm v).1 ∈ (T i).image (· + δ i) := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨x, hx, j, hj, rfl⟩ := ha i u hu
    have eq : ((G*x + j : ℕ) : ZMod n) = blocks he (x, ⟨j,hj⟩) := by
      rw [blocks_apply, stride_natCast, Nat.cast_add]
    rw [eq, blocks_shift, Equiv.symm_apply_apply]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
  refine ⟨fun i => stride he (δ i), fun i j hij => Finset.disjoint_left.mpr ?_⟩
  exact fun v hi hj => Finset.disjoint_left.mp (hδ i j hij) (lift i v hi) (lift j v hj)

end TruthMines.Results.CirculantEvenCycles
