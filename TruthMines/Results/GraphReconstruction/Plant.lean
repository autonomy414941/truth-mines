module

public import TruthMines.Results.GraphReconstruction.Motion

/-!
# Planting a unique asymmetric pattern inside an arbitrary graph

Choose the internal edge statuses freely on A. For each competing
placement, a set of independent choices is forced by the choices off
that set. Counting completions and summing over the number of moved
points leaves at least one choice admitting no competitor.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction.Marker

variable {V : Type*} {A : Finset V} {m : ℕ}

private def fill (G : SimpleGraph V) (A : Finset V) (F : Sym2 V → Bool) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (if a ∈ A ∧ b ∈ A then F s(a, b) = true else G.Adj a b)
  symm := by
    constructor
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rw [Sym2.eq_swap (a := b) (b := a), G.adj_comm b a]
    simpa only [and_comm] using h.2
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem inside (G : SimpleGraph V) (F : Sym2 V → Bool) {a b : V}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    (fill G A F).Adj a b ↔ F s(a, b) = true := by
  simp [fill, ha, hb, hne]

private theorem same (G : SimpleGraph V) (A : Finset V) {F K : Sym2 V → Bool} {a b : V}
    (h : F s(a, b) = K s(a, b)) :
    (fill G A F).Adj a b ↔ (fill G A K).Adj a b := by
  simp only [fill, h]

private def slots (R B : Finset V) : Finset (Sym2 V) :=
  (R ×ˢ B).image fun t => s(t.1, t.2)

private theorem slots_card {R B : Finset V} (hd : Disjoint R B) :
    (slots R B).card = R.card * B.card := by
  unfold slots
  rw [← card_product, card_image_iff]
  intro a ha b hb he
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h1 h2
  · exact (disjoint_left.mp hd (mem_product.mp ha).1 (h1.symm ▸ (mem_product.mp hb).2)).elim

private theorem slots_avoid {R B : Finset V} {a b : V} (ha : a ∉ R) (hb : b ∉ R) :
    s(a, b) ∉ slots R B := by
  intro h
  obtain ⟨⟨x, y⟩, hm, he⟩ := mem_image.mp h
  have hx : x ∈ R := (mem_product.mp hm).1
  rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ha (h1 ▸ hx)
  · exact hb (h1 ▸ hx)

variable [Fintype V]

private def copies (G : SimpleGraph V) (A : Finset V) (f : V → V) :
    Finset (Sym2 V → Bool) :=
  univ.filter fun F => Agree (fill G A F) ((fill G A F).comap f) A

/-- For a fixed competitor, a filling which realizes it is determined
by the bits outside a rectangle. -/
private theorem determined (G : SimpleGraph V) {f : V → V} {R B : Finset V}
    (hr : R ⊆ A) (hb : B ⊆ A) (hd : Disjoint R B)
    (hfr : ∀ a ∈ R, f a ∉ R) (hfb : ∀ b ∈ B, f b ∉ R) :
    Function.Injective (fun F : copies G A f => fun t : ↥(slots R B)ᶜ => F.val t) := by
  intro F K he
  have off (t : Sym2 V) (ht : t ∉ slots R B) : F.val t = K.val t :=
    congrFun he ⟨t, mem_compl.mpr ht⟩
  apply Subtype.ext
  funext t
  by_cases ht : t ∈ slots R B
  · obtain ⟨⟨a, b⟩, hh, rfl⟩ := mem_image.mp ht
    obtain ⟨ha, hb'⟩ := mem_product.mp hh
    have hn : a ≠ b := by rintro rfl; exact disjoint_left.mp hd ha hb'
    have bit (L : copies G A f) :
        L.val s(a, b) = true ↔ (fill G A L.val).Adj (f a) (f b) :=
      (inside G L.val (hr ha) (hb hb') hn).symm.trans
        ((mem_filter.mp L.property).2 a (hr ha) b (hb hb'))
    exact Bool.eq_iff_iff.mpr ((bit F).trans ((same G A (off _
      (slots_avoid (hfr a ha) (hfb b hb')))).trans (bit K).symm))
  · exact off t ht

private theorem copies_bound (G : SimpleGraph V) {f : V → V}
    (hf : f ∈ competitors A m) (hs : A.card = 32 * bits (Fintype.card V)) :
    (Fintype.card V ^ 3) ^ m * (copies G A f).card ≤ Fintype.card (Sym2 V → Bool) := by
  obtain ⟨hm, _, e, he⟩ := mem_competitors.mp hf
  obtain ⟨R, hr, B, hb, hd, hfr, hfb, hc⟩ := rectangle e (bits_pos _) hs
  have heq : moved A e = moved A f := filter_congr fun a ha => by rw [he a ha]
  rw [heq, hm] at hc
  have hh := Fintype.card_le_of_injective _ (determined G (f := f) hr hb hd
    (fun a ha => by rw [← he a (hr ha)]; exact hfr a ha)
    (fun b hb' => by rw [← he b (hb hb')]; exact hfb b hb'))
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, card_compl] at hh
  have hp : (Fintype.card V ^ 3) ^ m ≤ 2 ^ (slots R B).card := by
    refine le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (le_two_pow_bits _) 3) m) ?_
    rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc, Nat.mul_comm (bits _), slots_card hd]
    exact Nat.pow_le_pow_right (by decide) hc
  refine (Nat.mul_le_mul hp hh).trans ?_
  rw [← pow_add, Nat.add_sub_of_le (card_le_univ _), Fintype.card_fun, Fintype.card_bool]


private def bad (G : SimpleGraph V) (A : Finset V) (m : ℕ) : Finset (Sym2 V → Bool) :=
  (competitors A (m + 1)).biUnion (copies G A)

private theorem bad_bound (G : SimpleGraph V) (m : ℕ) (hn : 0 < Fintype.card V)
    (hs : A.card = 32 * bits (Fintype.card V)) :
    Fintype.card V * (bad G A m).card ≤ Fintype.card (Sym2 V → Bool) := by
  let n := Fintype.card V
  let d := (n ^ 2) ^ (m + 1)
  have he : n ^ (m + 1) * d = (n ^ 3) ^ (m + 1) := by
    unfold d
    rw [← mul_pow, ← pow_succ']
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d from Nat.pow_pos (Nat.pow_pos hn))
  calc
    _ ≤ d * (n ^ (m + 1) * ∑ f ∈ competitors A (m + 1), (copies G A f).card) := by
      exact Nat.mul_le_mul_left d (Nat.mul_le_mul (Nat.le_self_pow (by omega) _) card_biUnion_le)
    _ = ∑ f ∈ competitors A (m + 1), (n ^ 3) ^ (m + 1) * (copies G A f).card := by
      rw [← mul_sum, ← mul_assoc, mul_comm d, he]
    _ ≤ ∑ _f ∈ competitors A (m + 1), Fintype.card (Sym2 V → Bool) :=
      sum_le_sum fun _ hf => copies_bound G hf hs
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_competitors _ _)

private theorem unique_fill (G : SimpleGraph V) (hs : A.card = 32 * bits (Fintype.card V))
    (hn : A.card < Fintype.card V) :
    ∃ F, IsMarker (fill G A F) A := by
  let T := (range A.card).biUnion (bad G A)
  have hn' := lt_of_le_of_lt (Nat.zero_le _) hn
  have hc : T.card < (univ : Finset (Sym2 V → Bool)).card := by
    rw [card_univ]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Fintype.card V))
    calc
      _ ≤ Fintype.card V * ∑ m ∈ range A.card, (bad G A m).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _m ∈ range A.card, Fintype.card (Sym2 V → Bool) := by
        rw [mul_sum]
        exact sum_le_sum fun m _ => bad_bound G m hn' hs
      _ < _ := by
        rw [sum_const, smul_eq_mul, card_range]
        exact Nat.mul_lt_mul_of_pos_right hn Fintype.card_pos
  obtain ⟨F, _, hF⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨F, fun e he a ha => ?_⟩
  by_contra hne
  let f (z : V) := if z ∈ A then e z else z
  have hf (z : V) (hz : z ∈ A) : e z = f z := (ite_eq_left hz).symm
  have hp : 0 < (moved A f).card :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, by rw [← hf a ha]; exact hne⟩⟩
  have hle : (moved A f).card ≤ A.card := card_filter_le _ _
  apply hF
  refine mem_biUnion.mpr ⟨(moved A f).card - 1, mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨f, mem_competitors.mpr ⟨by omega, fun _ hz => ite_eq_right hz, e, hf⟩,
      mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
  intro b hb c hc
  rw [comap_adj, ← hf b hb, ← hf c hc]
  exact he b hb c hc

/-- Replacing edges only inside the prescribed set suffices to make the
induced graph rigid and uniquely occurring throughout the host. -/
theorem plant (G : SimpleGraph V) (hs : A.card = 32 * bits (Fintype.card V))
    (hn : A.card < Fintype.card V) :
    ∃ J : SimpleGraph V, IsMarker J A ∧ ∀ x ∉ A, ∀ z, J.Adj z x ↔ G.Adj z x := by
  obtain ⟨F, hF⟩ := unique_fill G hs hn
  refine ⟨fill G A F, hF, fun x hx z => ?_⟩
  simp only [fill, hx, and_false, ite_false]
  exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩

end TruthMines.Results.GraphReconstruction.Marker
