module

public import TruthMines.Results.AffineCapSetBounds.SecantExtension

/-!
# Products of extendable triples and the affine secant construction

The two-block recursively admissible product uses the words 01 and 20.
The blocks can have different dimensions. We track the sizes of all three
parts so the resulting triple can be used again in a three-piece product.
-/

@[expose] public section

namespace TruthMines.Results.AffineCapSetBounds.SecantExtension

variable {d n a b k l : ℕ}

def Avoid (A B C : Finset (TernarySpace d)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, x + y + z ≠ 0

namespace Avoid

variable {A B C : Finset (TernarySpace d)} {X Y Z : Finset (TernarySpace n)}

lemma swap (h : Avoid A B C) : Avoid B A C := by
  intro x hx y hy z hz
  rw [add_comm x y]
  exact h y hy x hx z hz

lemma rotate (h : Avoid A B C) : Avoid B C A := by
  intro y hy z hz x hx
  rw [add_comm _ x, ← add_assoc]
  exact h x hx y hy z hz

lemma left (h : Avoid A B C) :
    Avoid (concatSet A X) (concatSet B Y) (concatSet C Z) := by
  intro x hx y hy z hz hs
  obtain ⟨_, hu, _, _, rfl⟩ := mem_concatSet.mp hx
  obtain ⟨_, hv, _, _, rfl⟩ := mem_concatSet.mp hy
  obtain ⟨_, hw, _, _, rfl⟩ := mem_concatSet.mp hz
  exact h _ hu _ hv _ hw (by simpa using leftProj_zero_sum hs)

lemma right (h : Avoid X Y Z) :
    Avoid (concatSet A X) (concatSet B Y) (concatSet C Z) := by
  intro x hx y hy z hz hs
  obtain ⟨_, _, _, hu, rfl⟩ := mem_concatSet.mp hx
  obtain ⟨_, _, _, hv, rfl⟩ := mem_concatSet.mp hy
  obtain ⟨_, _, _, hw, rfl⟩ := mem_concatSet.mp hz
  exact h _ hu _ hv _ hw (by simpa using rightProj_zero_sum hs)

lemma disjoint (h : Avoid A A B) : Disjoint A B := by
  rw [Finset.disjoint_left]
  exact fun x hx hy => h x hx x hx x hy (funext fun i => zmod3_add_self_three (x i))

lemma cap_union (h : Avoid A A B) (h' : Avoid B B A) (ha : IsCapSet A) (hb : IsCapSet B) :
    IsCapSet (A ∪ B) := by
  intro x hx y hy z hz hs
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy <;>
    rcases Finset.mem_union.mp hz with hz | hz
  · exact ha x hx y hy z hz hs
  · exact (h x hx y hy z hz hs).elim
  · exact (h.rotate x hx y hy z hz hs).elim
  · exact (h'.rotate.rotate x hx y hy z hz hs).elim
  · exact (h.rotate.rotate x hx y hy z hz hs).elim
  · exact (h'.rotate x hx y hy z hz hs).elim
  · exact (h' x hx y hy z hz hs).elim
  · exact hb x hx y hy z hz hs

end Avoid

/-- An extendable collection with two equally large caps. The first two
caps may overlap. The third one avoids their mixed sums and its own
pair sums cannot cancel points of either of the first two caps. -/
structure ExtendableTriple (d a b : ℕ) where
  pos : Finset (TernarySpace d)
  neg : Finset (TernarySpace d)
  mid : Finset (TernarySpace d)
  pos_cap : IsCapSet pos
  neg_cap : IsCapSet neg
  mid_cap : IsCapSet mid
  mixed : Avoid pos neg mid
  pos_avoid : Avoid mid mid pos
  neg_avoid : Avoid mid mid neg
  pos_card : pos.card = a
  neg_card : neg.card = a
  mid_card : mid.card = b

namespace ExtendableTriple

variable (T : ExtendableTriple d a b) (U : ExtendableTriple n k l)

/-- With part order (mid, pos, neg), the new middle part is 01 ∪ 20.
The asymmetry ensures avoidance against both 11 and 22. -/
def product : ExtendableTriple (d + n) (a * k) (b * k + a * l) where
  pos := concatSet T.pos U.pos
  neg := concatSet T.neg U.neg
  mid := concatSet T.mid U.pos ∪ concatSet T.neg U.mid
  pos_cap := concatSet_isCapSet T.pos_cap U.pos_cap
  neg_cap := concatSet_isCapSet T.neg_cap U.neg_cap
  mid_cap := T.neg_avoid.left.cap_union U.pos_avoid.right
    (concatSet_isCapSet T.mid_cap U.pos_cap) (concatSet_isCapSet T.neg_cap U.mid_cap)
  mixed := by
    intro x hx y hy z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact T.mixed.left x hx y hy z hz
    · exact U.mixed.right x hx y hy z hz
  pos_avoid := by
    intro x hx y hy z hz
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact T.pos_avoid.left x hx y hy z hz
    · exact T.mixed.rotate.swap.left x hx y hy z hz
    · exact T.mixed.rotate.left x hx y hy z hz
    · exact U.pos_avoid.right x hx y hy z hz
  neg_avoid := by
    intro x hx y hy z hz
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact T.neg_avoid.left x hx y hy z hz
    · exact U.mixed.rotate.rotate.swap.right x hx y hy z hz
    · exact U.mixed.rotate.rotate.right x hx y hy z hz
    · exact U.neg_avoid.right x hx y hy z hz
  pos_card := by rw [card_concatSet, T.pos_card, U.pos_card]
  neg_card := by rw [card_concatSet, T.neg_card, U.neg_card]
  mid_card := by
    have h : Avoid (concatSet T.mid U.pos) (concatSet T.mid U.pos) (concatSet T.neg U.mid) :=
      T.neg_avoid.left
    rw [Finset.card_union_of_disjoint h.disjoint, card_concatSet, card_concatSet,
      T.mid_card, U.pos_card, T.neg_card, U.mid_card]

lemma avoid_union : Avoid T.mid T.mid (T.pos ∪ T.neg) := by
  intro x hx y hy z hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact T.pos_avoid x hx y hy z hz
  · exact T.neg_avoid x hx y hy z hz

/-- Assign the two large parts to the two colours of Hill's cap and the
middle part to the affine extension. -/
def attach := threeProductSet T.pos T.neg T.mid red blue extra

theorem attach_cap : IsCapSet T.attach := by
  have hc : IsCapSet (red ∪ blue) := partition.symm ▸ hillCap_isCapSet
  refine threeProductSet_isCapSet T.pos_cap T.neg_cap T.mid_cap
    (hc.subset Finset.subset_union_left) (hc.subset Finset.subset_union_right)
    extra_cap ?_ avoid_red avoid_blue T.mixed T.avoid_union
  intro x hx y hy z hz hs
  have he := (hc x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy) z hz hs).1
  exact Finset.disjoint_left.mp red_blue (he ▸ hx) hy

theorem attach_card : T.attach.card = a * 112 + b * 42 := by
  rw [attach, card_threeProductSet _ _ _ red_blue red_extra blue_extra,
    T.pos_card, T.neg_card, T.mid_card, red_card, blue_card, extra_card, ← Nat.mul_add]

end ExtendableTriple

def hillTriple : ExtendableTriple 6 112 12 where
  pos := hillCap
  neg := hillCompCap
  mid := axisCap6
  pos_cap := hillCap_isCapSet
  neg_cap := hillCompCap_isCapSet
  mid_cap := axisCap6_isCapSet
  mixed := hill_comp_axis_avoid_zero_sum
  pos_avoid := fun x hx y hy z hz => axis_axis_hill_avoid_zero_sum x hx y hy z
    (Finset.mem_union_left _ hz)
  neg_avoid := fun x hx y hy z hz => axis_axis_hill_avoid_zero_sum x hx y hy z
    (Finset.mem_union_right _ hz)
  pos_card := card_hillCap
  neg_card := card_hillCompCap
  mid_card := card_axisCap6

/-- Transfer both kinds of avoidance through the reflection lift. -/
def liftedTriple : ExtendableTriple 8 512 80 where
  pos := funsearchCap8
  neg := funsearchPartner8
  mid := holdenMiddle8
  pos_cap := funsearchCap8_isCapSet
  neg_cap := funsearchPartner8_isCapSet
  mid_cap := holdenMiddle8_isCapSet
  mixed := holden8_layers_avoid_zero_sum
  pos_avoid := reflectionLift_avoid_zero_sum axisCap6_twoNegInvariant
    axisCap6_twoNegInvariant hillCap_twoNegInvariant hillTriple.pos_avoid
  neg_avoid := reflectionLift_avoid_zero_sum axisCap6_twoNegInvariant
    axisCap6_twoNegInvariant hillCompCap_twoNegInvariant hillTriple.neg_avoid
  pos_card := card_funsearchCap8
  neg_card := card_funsearchPartner8
  mid_card := card_holdenMiddle8

end TruthMines.Results.AffineCapSetBounds.SecantExtension
