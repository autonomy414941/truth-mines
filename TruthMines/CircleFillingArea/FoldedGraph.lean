module

public import TruthMines.CircleFillingArea.RimFold
public import TruthMines.CircleFillingArea.Winding

/-!
# A non-3-colorable graph from any integral word filling

Refine each square separately, then take the set of projected vertices
of these grids and of the perimeter. The construction uses no topological
assumptions on the squares or on the way their boundaries cancel.
-/

@[expose] public noncomputable section

open Finset

namespace TruthMines.CircleFillingArea.Rectangles.Lattice

variable {n t N L : ℕ}

private lemma backtrack (C : Vertex → Fin 3) (ho : Odd L) (m : ℕ) :
    winding (fun j ↦ C (ringVertex L (foldIndex L (2*L+j)))) (2*m) = 0 := by
  have he (j : ℕ) : ringVertex L (foldIndex L (2*L+j)) = ringVertex L (j % 2) := by
    by_cases hj : j = 0
    · have h := ring_shift ho (Nat.zero_le L)
      rw [Nat.zero_add] at h
      rw [hj, Nat.add_zero, foldIndex, ite_eq_left le_rfl, show 2*L = L+L by omega,
        ring_shift ho le_rfl, h, Nat.zero_mod]
    · rw [show foldIndex L (2*L+j) = j%2 by unfold foldIndex; split <;> omega]
  induction m with
  | zero => simp [winding]
  | succ m ih =>
    rw [Nat.mul_succ, winding_add, ih, zero_add]
    simp only [winding, sum_range_succ, sum_range_zero, zero_add, Nat.add_zero, Nat.reduceAdd, he]
    rw [show (2*m+2)%2 = (2*m)%2 by omega, turn_rev]
    omega

private lemma folded_winding (ho : Odd L) (hl : L ≤ t*n)
    (C : Vertex → Fin 3) {p : ℕ → Fin 3}
    (hp : ∀ i ≤ 2*(t*n), p i = C (ringVertex L (foldIndex L i)))
    (ha : ∀ i < L, p i ≠ p (i+1)) :
    winding p (2*(t*n)) ≠ 0 := by
  have hr : winding (fun i ↦ p (L+i)) L = winding p L := by
    apply winding_congr
    intro i hi
    rw [Nat.add_comm L, hp _ (by omega), hp i (by omega),
      show foldIndex L (i+L) = i+L by unfold foldIndex; split <;> omega,
      show foldIndex L i = i by unfold foldIndex; split <;> omega, ring_shift ho hi]
  have hw := winding_parity ha
  have he := Nat.odd_iff.mp ho
  have ht : winding (fun i ↦ p (2*L+i)) (2*(t*n-L)) = 0 := by
    rw [← backtrack C ho (t*n-L)]
    exact winding_congr fun i hi ↦ hp _ (by omega)
  rw [show 2*(t*n) = 2*L+2*(t*n-L) by omega, winding_add, ht, add_zero,
    show 2*L = L+L by omega, winding_add, hr]
  omega

/-- A graph with one vertex per distinct projected label. The cardinality
estimate deliberately allows all vertices of different squares to be distinct. -/
theorem folded_graph (hn : 0 < n) (ht : t % 2 = 0) (ht' : 0 < t)
    (hL : 1 < L) (ho : Odd L) (hl : L ≤ t*n-t)
    (Q : Fin N → Quad (Word n)) (hq : ∀ k, (Q k).unit)
    (hz : (∑ k, (Q k).rim) = path (cycleWord n) (2*n)) :
    ∃ S : Finset Vertex, S.card ≤ N * (t+1)^2 + (2*(t*n)+1) ∧
      OddGirthAtLeast (graph S hL) L ∧ ¬(graph S hL).Colorable 3 := by
  classical
  let f := project hn t L
  let A (a : Fin N × Fin (t+1) × Fin (t+1)) :=
    f (grid t (Q a.1) a.2.1.val a.2.2.val)
  let B (i : ℕ) := f (rimPoint t n i)
  let S := univ.image A ∪ (range (2*(t*n)+1)).image B
  refine ⟨S, ?_, graph_odd_girth _ _, ?_⟩
  · apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    simp [Fintype.card_prod, pow_two]
  rintro ⟨C⟩
  let color (x : Vertex) := if hx : x ∈ S then C ⟨x, hx⟩ else (0 : Fin 3)
  let c := color ∘ f
  have hproper {x y : Point n} (hx : f x ∈ S) (hy : f y ∈ S) (h : Next x y) :
      c x ≠ c y := by
    change color (f x) ≠ color (f y)
    simp only [color, dite_eq_left hx, dite_eq_left hy]
    exact C.valid (project_link hn t L h)
  have hg (k : Fin N) (i j : ℕ) (hi : i ≤ t) (hj : j ≤ t) : f (grid t (Q k) i j) ∈ S :=
    mem_union_left _ (mem_image.mpr
      ⟨(k, ⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩), mem_univ _, rfl⟩)
  have hb (i : ℕ) (hi : i ≤ 2*(t*n)) : f (rimPoint t n i) ∈ S :=
    mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
  have hzero := rim_winding_zero ht Q hq hz (c := c)
    (fun k i hi j hj ↦ hproper (hg k _ _ hi.le hj) (hg k _ _ hi hj) (grid_x ht hi hj _))
    (fun k i hi j hj ↦ hproper (hg k _ _ hi hj.le) (hg k _ _ hi hj) (grid_y ht hi hj _))
  apply folded_winding ho (show L ≤ t*n by omega) color (p := c ∘ rimPoint t n) _ _ hzero
  · exact fun i hi ↦ congrArg color (project_rim hn ht' hL hl hi)
  · intro i hi
    exact hproper (hb i (by omega)) (hb (i+1) (by omega)) (next_rim ht ht' (by omega))

end TruthMines.CircleFillingArea.Rectangles.Lattice
