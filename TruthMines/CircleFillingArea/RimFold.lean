module

public import TruthMines.CircleFillingArea.RimLattice
public import TruthMines.CircleFillingArea.OddWalk
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Folding the perimeter into two copies of an odd cycle

First map the refined perimeter onto a cycle of length `2*L`. The excess
edges go back and forth along one edge. The truncation estimate guarantees
that each distance function on the new cycle extends to the entire lattice
with Lipschitz constant one. Complementing these functions at odd vertices
identifies antipodal positions when `L` is odd.
-/

@[expose] public noncomputable section

open Finset

namespace TruthMines.CircleFillingArea.Rectangles.Lattice

variable {n t L p i j : ℕ}

def foldIndex (L i : ℕ) : ℕ := if i ≤ 2*L then i else i % 2

lemma fold_le (hL : 1 < L) (i : ℕ) : foldIndex L i ≤ 2*L := by
  unfold foldIndex
  split <;> omega

private lemma fold_lip (hL : 1 < L) (hl : L ≤ p) (hi : i ≤ 2*p) (hj : j ≤ 2*p) :
    arc L (foldIndex L i) (foldIndex L j) ≤ arc p i j := by
  wlog hij : i ≤ j generalizing i j
  · rw [arc_comm, arc_comm p]
    exact this hj hi (by omega)
  unfold foldIndex arc Nat.dist
  split_ifs <;> omega

def gap (x y : Point n) : ℕ :=
  univ.sup fun k ↦ Nat.dist (x k) (y k)

private lemma gap_coord (x y : Point n) (k : Fin n) : Nat.dist (x k) (y k) ≤ gap x y :=
  le_sup (f := fun k ↦ Nat.dist (x k) (y k)) (mem_univ k)

private lemma gap_step {x y : Point n} (h : Next x y) (z : Point n) :
    gap x z ≤ gap y z + 1 := by
  apply Finset.sup_le
  intro k _
  have hu := Nat.dist.triangle_inequality (x k) (y k) (z k)
  rw [h k] at hu
  have := gap_coord y z k
  omega

def cone (t L : ℕ) (x : Point n) (s i : ℕ) : ℕ :=
  arc L (foldIndex L i) (min s (2*L)) + gap x (rimPoint t n i)

def level (t L : ℕ) (x : Point n) (s : ℕ) : ℕ :=
  (range (2*(t*n)+1)).inf' nonempty_range_add_one (cone t L x s)

private lemma level_step {x y : Point n} (h : Next x y) (s : ℕ) :
    level t L x s ≤ level t L y s + 1 := by
  unfold level
  obtain ⟨i, hi, he⟩ := exists_mem_eq_inf'
    (s := range (2*(t*n)+1)) nonempty_range_add_one (cone t L y s)
  rw [he]
  refine (inf'_le _ hi).trans ?_
  unfold cone
  have := gap_step h (rimPoint t n i)
  omega

private lemma level_rim (ht : 0 < t) (hL : 1 < L) (hl : L ≤ t*n-t)
    (hi : i ≤ 2*(t*n)) (s : ℕ) :
    level t L (rimPoint t n i) s = arc L (foldIndex L i) (min s (2*L)) := by
  unfold level
  apply le_antisymm
  · refine (inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hi))).trans ?_
    simp [cone, gap]
  · apply le_inf'
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have hu := rim_truncated ht hi hj' (gap_coord _ _)
    have hv := fold_lip hL (Nat.le_trans hl (Nat.sub_le _ _)) hi hj'
    have hw := arc_le L (foldIndex L i) (foldIndex L j)
    have hz := arc_lip (fold_le hL i) (fold_le hL j) (min_le_right s (2*L))
    unfold cone
    unfold Nat.dist at hz
    omega

def twist (L a d : ℕ) : ℤ :=
  if a % 2 = 0 then d else (L : ℤ) - d

def mark (L a : ℕ) (f : ℕ → ℤ) : Vertex := by
  classical
  exact (f, if Extreme L f then false else decide (a % 2 = 0))

def project (hn : 0 < n) (t L : ℕ) (x : Point n) : Vertex :=
  mark L (x ⟨0, hn⟩) fun s ↦ twist L (x ⟨0, hn⟩) (level t L x s)

lemma project_link (hn : 0 < n) (t L : ℕ) {x y : Point n} (h : Next x y) :
    Link L (project hn t L x) (project hn t L y) := by
  have hp := h ⟨0, hn⟩
  unfold Nat.dist at hp
  have h' : Next y x := fun k ↦ (Nat.dist_comm _ _).trans (h k)
  constructor
  · intro s
    have hx := level_step (t := t) (L := L) h s
    have hy := level_step (t := t) (L := L) h' s
    simp only [project, mark, twist]
    split_ifs <;> omega
  · simp only [project, mark]
    by_cases he : Extreme L (fun s ↦ twist L (x ⟨0, hn⟩) (level t L x s))
    · exact Or.inl he
    right
    by_cases hf : Extreme L (fun s ↦ twist L (y ⟨0, hn⟩) (level t L y s))
    · exact Or.inl hf
    right
    rw [ite_eq_right he, ite_eq_right hf, ne_eq, decide_eq_decide]
    omega

/-- After twisting, the two halves give identical vertices. -/
def ringVertex (L i : ℕ) : Vertex :=
  (fun s ↦ twist L i (arc L i (min s (2*L))), false)

lemma ring_shift (ho : Odd L) (hi : i ≤ L) :
    ringVertex L (i+L) = ringVertex L i := by
  refine Prod.ext ?_ rfl
  funext s
  have h := arc_opposite hi (min_le_right s (2*L))
  have hl := Nat.odd_iff.mp ho
  simp only [ringVertex, twist]
  split_ifs <;> omega

lemma project_rim (hn : 0 < n) (ht : 0 < t) (hL : 1 < L) (hl : L ≤ t*n-t)
    (hi : i ≤ 2*(t*n)) :
    project hn t L (rimPoint t n i) = ringVertex L (foldIndex L i) := by
  have hp : rimPoint t n i ⟨0, hn⟩ % 2 = foldIndex L i % 2 := by
    rw [rim_parity hi]
    unfold foldIndex
    split <;> simp
  have hf : (fun s ↦ twist L (rimPoint t n i ⟨0, hn⟩) (level t L (rimPoint t n i) s)) =
      (fun s ↦ twist L (foldIndex L i) (arc L (foldIndex L i) (min s (2*L)))) := by
    funext s
    rw [level_rim ht hL hl hi]
    simp only [twist, hp]
  have he : Extreme L (fun s ↦ twist L (foldIndex L i)
      (arc L (foldIndex L i) (min s (2*L)))) := by
    refine ⟨foldIndex L i, ?_⟩
    simp only [min_eq_left (fold_le hL i)]
    unfold twist
    split <;> simp [arc]
  rw [project, hf]
  simp only [ringVertex, mark, ite_eq_left he]

end TruthMines.CircleFillingArea.Rectangles.Lattice
