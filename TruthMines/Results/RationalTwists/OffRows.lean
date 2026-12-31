module

public import TruthMines.Results.RationalTwists.Cells
public import TruthMines.Core.NumberTheory.PowerFree.FiniteCounting

/-!
# Rational linear expressions for the third coordinate

For any positive tolerance choose a fixed side length L. Off finitely
many rational planes, two different (a,b) with the same b cannot
use the same L-cell in (a,c), except on O_L(H) projected points.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes (box mem_box)

def misses (S : Finset Row) (p : Point) (c : ℤ) := ∀ m ∈ S, (c : ℚ) ≠ row m p

def offRows (P : Plane) (S : Finset Row) (H : ℝ) (p : Point) :=
  0 < p.2 ∧ ht p ≤ H ∧ ∃ c : ℤ, |(c : ℝ)| ≤ H ∧ onCurve P p c ∧ misses S p c

private lemma shift_exceptions (P : Plane) (hP : P ≠ 0) {L : ℝ} (hl : 0 < L) :
    ∃ (S : Finset Row) (C : ℝ), ∀ H : ℝ, 1 ≤ H → ∃ E : Finset Point,
      (#E : ℝ) ≤ C*H ∧ ∀ (c : Point → ℤ) (p q : Point),
        0 < p.2 → ht p ≤ H → p ∉ E → onCurve P p (c p) → misses S p (c p) →
        onCurve P q (c q) → code L c p = code L c q → p = q := by
  let t := (square L).filter fun z => z.1 ≠ 0
  have hh (i : ↥t) := shift_lines P hP i.val.1 i.val.2 (mem_filter.mp i.property).2
  choose Q hQ S hS using hh
  let R := t.attach.biUnion S
  refine ⟨R,∑ i ∈ t.attach, 3*(curveCost (Q i) : ℝ),?_⟩
  intro H hH
  let E := t.attach.biUnion fun i => exceptCells (Q i) (box H)
  refine ⟨E,?_,?_⟩
  · apply (Nat.cast_le (α := ℝ) |>.mpr (card_biUnion_le (s := t.attach)
      (t := fun i => exceptCells (Q i) (box H)))).trans
    rw [Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro i _
    have hi := Nat.cast_le (α := ℝ) |>.mpr (card_exception (hQ i) (box H))
    rw [Nat.cast_mul] at hi
    exact hi.trans ((mul_le_mul_of_nonneg_left (box_bound hH)
      (Nat.cast_nonneg _)).trans_eq (by ring))
  intro c p q hp hh he hp' hm hq hz
  obtain ⟨hb,ha,hc⟩ := Prod.mk.inj hz |>.imp_right Prod.mk.inj
  by_contra hn
  let i : ↥t := ⟨(q.1-p.1,c q-c p),mem_filter.mpr
    ⟨mem_product.mpr ⟨same_bucket hl ha.symm,same_bucket hl hc.symm⟩,by
      change q.1 - p.1 ≠ 0
      exact fun e => hn (Prod.ext (sub_eq_zero.mp e).symm hb)⟩⟩
  have hx : shifted p i.val.1 = q := Prod.ext (by change p.1 + (q.1-p.1) = q.1; ring) hb
  have hy : c p + i.val.2 = c q := by change c p + (c q - c p) = c q; ring
  rcases hS i p (c p) hp hp' (by rwa [hx,hy]) with h | ⟨m,hu,h⟩
  · obtain ⟨ha',hb'⟩ := mem_product.mp (mem_square.mpr hh)
    exact he (mem_biUnion.mpr ⟨i,mem_attach _ _,mem_exception ha' hb' hp h⟩)
  exact hm m (mem_biUnion.mpr ⟨i,mem_attach _ _,hu⟩) h

theorem row_approximation {P : Plane} (hP : P ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset Row, ∀ᶠ H : ℝ in atTop, Bound (offRows P S H) (ε*H^2) := by
  obtain ⟨A,hA,h⟩ := code_count P hP
  let L := max 1 (A/(ε/2))
  have hl : 1 ≤ L := le_max_left ..
  have hl' := zero_lt_one.trans_le hl
  have hh : A ≤ ε/2 * L := (div_le_iff₀' (by positivity)).mp (le_max_right ..)
  obtain ⟨S,C,hS⟩ := shift_exceptions P hP hl'
  refine ⟨S,?_⟩
  filter_upwards [eventually_ge_atTop L,eventually_linear C (half_pos he)] with H hH hc
  obtain ⟨E,hE,hE'⟩ := hS H (hl.trans hH)
  have he₁ : Bound (fun p => p ∈ E) (ε/2*H^2) := Bound.of_subset (fun _ hx => hx) (hE.trans hc)
  have he₂ : Bound (fun p => offRows P S H p ∧ p ∉ E) (ε/2*H^2) := by
    intro s hs
    choose! c h' using fun p hp => (hs p hp).1.2.2
    have hi : Set.InjOn (code L c) s := by
      intro p hp q hq hz
      exact hE' c p q (hs p hp).1.1 (hs p hp).1.2.1 (hs p hp).2 (h' p hp).2.1
        (h' p hp).2.2 (h' q hq).2.1 hz
    rw [← card_image_of_injOn hi]
    apply (h H L hl hH c s (fun p hp => ⟨(hs p hp).1.1,(hs p hp).1.2.1,(h' p hp).1,
      (h' p hp).2.1⟩)).trans
    rw [div_le_iff₀ hl']
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by ring)
  apply (he₁.or he₂).weaken (by ring_nf; exact le_rfl) |>.mono
  intro p hp
  exact or_iff_not_imp_left.mpr fun hn => ⟨hp,hn⟩

end RationalTwists
