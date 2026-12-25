module

public import TruthMines.Results.IrvingNumbers.Representations

/-!
# Counting pairs of previously removed colours

Every subset must satisfy the edge budget. The term `bonus` is available only
at a vertex which is not the midpoint of two points in the current set.
A new doubling edge consumes this term in the child, where its source ceases
to be a midpoint. All other new edges are charged to flexible vertices.
-/

@[expose] public section


namespace TruthMines.Results.IrvingNumbers
open Finset
open scoped Classical

variable {ι : Type} {χ : ℕ → ι} {N a p : ℕ} {c : ι} {S B T : Finset ℕ}
  {C : Finset ι} {d : ℕ → ℕ} {x y : ℕ}

noncomputable section

def Mid (S : Finset ℕ) (x : ℕ) :=
  ∃ u ∈ S, ∃ v ∈ S, u < x ∧ u+v = 2*x

def bonus (S : Finset ℕ) (x : ℕ) : ℕ := if Mid S x then 0 else 1

theorem bonus_mono (h : B ⊆ S) (x : ℕ) : bonus S x ≤ bonus B x := by
  have hm : Mid B x → Mid S x := by
    rintro ⟨u, hu, v, hv, hl, he⟩
    exact ⟨u, h hu, v, h hv, hl, he⟩
  unfold bonus
  split_ifs <;> first | omega | solve_by_elim

def deg (T : Finset ℕ) (R : ℕ → ℕ → Prop) (x : ℕ) : ℕ :=
  (T.filter (R x)).card

def edges (T : Finset ℕ) (R : ℕ → ℕ → Prop) : ℕ := ∑ x ∈ T, deg T R x

theorem edges_flip (T : Finset ℕ) (R : ℕ → ℕ → Prop) :
    edges T R = edges T (fun y x => R x y) := by
  simp only [edges, deg, card_filter]
  exact sum_comm

theorem edges_cover (R A E : ℕ → ℕ → Prop)
    (h : ∀ x ∈ T, ∀ y ∈ T, R x y → A x y ∨ E x y) :
    edges T R ≤ edges T A + edges T E := by
  unfold edges deg
  rw [← sum_add_distrib]
  refine sum_le_sum fun x hx => le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  obtain ⟨hy, hr⟩ := mem_filter.mp hy
  exact mem_union.mpr ((h x hx y hy hr).imp (fun e => mem_filter.mpr ⟨hy,e⟩)
    (fun e => mem_filter.mpr ⟨hy,e⟩))

def old (χ : ℕ → ι) (C : Finset ι) (x y : ℕ) : Prop :=
  x < y ∧ χ (y-x) ∉ C

def Sparse (χ : ℕ → ι) (a : ℕ) (S : Finset ℕ) (C : Finset ι) (d : ℕ → ℕ) : Prop :=
  ∀ T ⊆ S, edges T (old χ C) ≤ ∑ x ∈ T, (bonus S x + 2*a*d x)

def flex (χ : ℕ → ι) (a p : ℕ) (c : ι) (x : ℕ) : ℕ :=
  if low χ a c (x-p) = high χ a c (x-p) then 0 else 1

def tightEdge (χ : ℕ → ι) (a p : ℕ) (c : ι) (x y : ℕ) : Prop :=
  x < y ∧ χ (y-x) = c ∧ low χ a c (x-p) = high χ a c (y-p)

theorem Fan.noMid (b : Fan χ N p c B) (av : Avoids χ N (a+1))
    (hx : x ∈ B) (hy : y ∈ B) (hd : y-x = x-p) (hxy : x < y)
    (hh : high χ a c (y-p) = 1) (ha : 1 ≤ a) : ¬ Mid B x := by
  rintro ⟨u, hu, v, hv, hux, he⟩
  obtain ⟨hpu, -, hcu⟩ := b.valid u hu
  obtain ⟨hpv, -, hcv⟩ := b.valid v hv
  have hpx := (b.valid x hx).1
  have hne : u-p ≠ v-p := by omega
  apply b.noHigher av hy ha hh.le (D := {u-p, v-p})
  refine ⟨by simp [hne], by rw [sum_pair hne]; omega, ?_⟩
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ⟨by omega, hcu⟩
  · exact ⟨by omega, hcv⟩

theorem Fan.bonus_change (b : Fan χ N p c B) (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (hs : B ⊆ S) (hp : p ∈ S) (ht : T ⊆ B) (hx : x ∈ T) :
    bonus S x + deg T (tightEdge χ a p c) x ≤ bonus B x := by
  have hd : ∀ y ∈ T.filter (tightEdge χ a p c x),
      y-x = x-p ∧ ¬ Mid B x ∧ Mid S x := by
    intro y hy
    obtain ⟨hy, hxy, hc, hl⟩ := mem_filter.mp hy
    obtain ⟨hh, he⟩ := b.forcedDouble av ha (ht hx) (ht hy) hxy hc hl rfl
    have := (b.valid x (ht hx)).1
    exact ⟨he, b.noMid av (ht hx) (ht hy) he hxy hh ha, p, hp, y, hs (ht hy), this, by omega⟩
  rcases (T.filter (tightEdge χ a p c x)).eq_empty_or_nonempty with h | ⟨y,hy⟩
  · simpa [deg, h] using bonus_mono hs x
  obtain ⟨-, hb, hm⟩ := hd y hy
  simp only [bonus, ite_eq_right hb, ite_eq_left hm, zero_add, deg]
  apply card_le_one.mpr
  intro u hu v hv
  have := (hd u hu).1
  have := (hd v hv).1
  have := (mem_filter.mp hu).2.1
  have := (mem_filter.mp hv).2.1
  omega

def looseEdge (χ : ℕ → ι) (a p : ℕ) (c : ι) (x y : ℕ) : Prop :=
  x < y ∧ χ (y-x) = c ∧ low χ a c (x-p) ≠ high χ a c (y-p)

/-- Use the source for upper ranks and the target for lower ranks. -/
theorem Fan.loose_budget (b : Fan χ N p c B) (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (ht : T ⊆ B) {m : ℕ}
    (rank : (∀ x ∈ B, low χ a c (x-p) = m) ∨ (∀ x ∈ B, high χ a c (x-p) = m)) :
    edges T (looseEdge χ a p c) ≤ ∑ x ∈ T, 2*a*flex χ a p c x := by
  rcases rank with hl | hh
  · rw [edges_flip]
    refine sum_le_sum fun y hy => ?_
    unfold deg flex
    split
    next he =>
      have hz : (T.filter fun x => looseEdge χ a p c x y) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hx, -, -, hn⟩ := mem_filter.mp hx
        exact hn ((hl x (ht hx)).trans ((hl y (ht hy)).symm.trans he))
      simp [hz]
    next =>
      rw [mul_one]
      refine b.incoming av ha (ht hy) _ (Subset.trans (filter_subset _ _) ht) ?_
      intro x hx
      obtain ⟨hx, hxy, hc, -⟩ := mem_filter.mp hx
      exact ⟨hxy, hc, (hl x (ht hx)).trans (hl y (ht hy)).symm⟩
  · refine sum_le_sum fun x hx => ?_
    unfold deg flex
    split
    next he =>
      have hz : (T.filter (looseEdge χ a p c x)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨hy, -, -, hn⟩ := mem_filter.mp hy
        exact hn (he.trans ((hh x (ht hx)).trans (hh y (ht hy)).symm))
      simp [hz]
    next =>
      rw [mul_one]
      refine b.outgoing av ha (ht hx) _ (Subset.trans (filter_subset _ _) ht) ?_
      intro y hy
      obtain ⟨hy, hxy, hc, -⟩ := mem_filter.mp hy
      exact ⟨hxy, hc, (hh y (ht hy)).trans (hh x (ht hx)).symm⟩

theorem Sparse.child [DecidableEq ι] (s : Sparse χ a S C d)
    (b : Fan χ N p c B) (av : Avoids χ N (a+1)) (ha : 1 ≤ a)
    (hs : B ⊆ S) (hp : p ∈ S) {m : ℕ}
    (rank : (∀ x ∈ B, low χ a c (x-p) = m) ∨ (∀ x ∈ B, high χ a c (x-p) = m)) :
    Sparse χ a B (C.erase c) (fun x => d x + flex χ a p c x) := by
  intro T ht
  let R := fun x y => x < y ∧ χ (y-x) = c
  have h₁ : edges T (old χ (C.erase c)) ≤ edges T (old χ C) + edges T R := by
    refine edges_cover _ _ _ ?_
    rintro x - y - ⟨hl, hn⟩
    by_cases h : χ (y-x) = c
    · exact .inr ⟨hl,h⟩
    · exact .inl ⟨hl, fun e => hn (mem_erase.mpr ⟨h,e⟩)⟩
  have h₂ : edges T R ≤ edges T (tightEdge χ a p c) + edges T (looseEdge χ a p c) := by
    refine edges_cover _ _ _ ?_
    rintro x - y - ⟨hl, hc⟩
    exact (em (low χ a c (x-p) = high χ a c (y-p))).imp
      (fun he => ⟨hl,hc,he⟩) (fun hn => ⟨hl,hc,hn⟩)
  refine h₁.trans ((Nat.add_le_add (s T (ht.trans hs))
    (h₂.trans (Nat.add_le_add_left (b.loose_budget av ha ht rank) _))).trans ?_)
  unfold edges
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [Nat.mul_add]
  have := b.bonus_change av ha hs hp ht hx
  omega

end
end TruthMines.Results.IrvingNumbers
