module

public import TruthMines.Results.AffineTriples.Count
public import TruthMines.Results.AffineTriples.Defs
public import Mathlib.Tactic.FinCases

/-! # Residue partitions and the three possible endpoint blocks -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.AffineTriples

def slice (A : ISet) (k r : ℤ) := A.filter fun x => x % k = r

@[simp] theorem mem_slice {x k r : ℤ} {A : ISet} :
    x ∈ slice A k r ↔ x ∈ A ∧ x % k = r := mem_filter

theorem Parts.restrict {A X Y : ISet} (p : Parts A X Y) (k r : ℤ) :
    Parts (slice A k r) (slice X k r) (slice Y k r) where
  mem i := by simp only [mem_slice, p.mem]; tauto
  sep i h g := p.sep i (mem_slice.mp h).1 (mem_slice.mp g).1

theorem keep_last {X Y Z : ISet} {d k r : ℤ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, 2*x+z = 3*y+d → z % k = r) :
    hits X Y Z d = hits X Y (slice Z k r) d := by
  unfold hits
  congr 2
  ext ⟨x,y,z⟩
  simp only [mem_triples, mem_slice]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,b,⟨c,h x a y b z c e⟩,e⟩,
    fun ⟨a,b,⟨c,_⟩,e⟩ => ⟨a,b,c,e⟩⟩

theorem keep_middle {X Y Z : ISet} {d k r : ℤ}
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, 2*x+z = 3*y+d → y % k = r) :
    hits X Y Z d = hits X (slice Y k r) Z d := by
  unfold hits
  congr 2
  ext ⟨x,y,z⟩
  simp only [mem_triples, mem_slice]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,⟨b,h x a y b z c e⟩,c,e⟩,
    fun ⟨a,⟨b,_⟩,c,e⟩ => ⟨a,b,c,e⟩⟩

/-- Either orientation of the three residue classes. -/
def Turn (s : ℤ) := s = 1 ∨ s = 2

theorem turn_mod {d : ℤ} (hd : d % 3 ≠ 0) : Turn (d%3) := by unfold Turn; omega

def others (A : ISet) := A.filter fun x => x % 3 ≠ 0

theorem zero_third (A : ISet) : Parts A (slice A 3 0) (others A) where
  mem i := by simp only [others, mem_filter, mem_slice]; tauto
  sep i h g := (mem_filter.mp g).2 (mem_slice.mp h).2

theorem nonzero_thirds (A : ISet) {s : ℤ} (hs : Turn s) :
    Parts (others A) (slice A 3 s) (slice A 3 (3-s)) where
  mem i := by
    simp only [others, mem_filter, mem_slice]
    by_cases h : i ∈ A
    · simp only [h, true_and]
      rcases hs with rfl | rfl <;> omega
    · simp [h]
  sep i h g := by
    have := (mem_slice.mp h).2
    have := (mem_slice.mp g).2
    rcases hs with rfl | rfl <;> omega

noncomputable def bins (A : ISet) (s : ℤ) : Tri :=
  ![wt (slice A 3 0), wt (slice A 3 s), wt (slice A 3 (3-s))]

theorem bins_nn (A : ISet) (s : ℤ) : 0 ≤ bins A s := by
  intro i
  fin_cases i <;> exact wt_nonneg _

theorem bins_tot (A : ISet) {s : ℤ} (hs : Turn s) : tot (bins A s) = wt A := by
  change wt (slice A 3 0) + wt (slice A 3 s) + wt (slice A 3 (3-s)) = _
  rw [(zero_third A).weight, (nonzero_thirds A hs).weight, add_assoc]

theorem Parts.bins_add {A X Y : ISet} (p : Parts A X Y) (s : ℤ) :
    bins A s = bins X s + bins Y s := by
  funext i
  fin_cases i
  · exact (p.restrict 3 0).weight
  · exact (p.restrict 3 s).weight
  · exact (p.restrict 3 (3-s)).weight

theorem third_left (X Y Z : ISet) (d : ℤ) {s : ℤ} (hs : Turn s) :
    hits X Y Z d = hits (slice X 3 0) Y Z d + hits (slice X 3 s) Y Z d +
      hits (slice X 3 (3-s)) Y Z d := by
  rw [(zero_third X).left, (nonzero_thirds X hs).left, add_assoc]

theorem third_middle (X Y Z : ISet) (d : ℤ) {s : ℤ} (hs : Turn s) :
    hits X Y Z d = hits X (slice Y 3 0) Z d + hits X (slice Y 3 s) Z d +
      hits X (slice Y 3 (3-s)) Z d := by
  rw [(zero_third Y).mid, (nonzero_thirds Y hs).mid, add_assoc]

theorem equal_thirds (X Y Z : ISet) {s : ℤ} (hs : Turn s) :
    hits X Y Z 0 =
      hits (slice X 3 0) Y (slice Z 3 0) 0 +
      hits (slice X 3 s) Y (slice Z 3 s) 0 +
      hits (slice X 3 (3-s)) Y (slice Z 3 (3-s)) 0 := by
  have hh (r : ℤ) : hits (slice X 3 r) Y Z 0 = hits (slice X 3 r) Y (slice Z 3 r) 0 := by
    apply keep_last
    intro x h y _ z _ e
    have := (mem_slice.mp h).2
    omega
  rw [third_left X Y Z 0 hs, hh 0, hh s, hh (3-s)]

theorem shifted_thirds (X Y Z : ISet) {s d : ℤ} (hs : Turn s) (hd : d%3 = s) :
    hits X Y Z d =
      hits (slice X 3 0) Y (slice Z 3 s) d +
      hits (slice X 3 s) Y (slice Z 3 (3-s)) d +
      hits (slice X 3 (3-s)) Y (slice Z 3 0) d := by
  rw [third_left X Y Z d hs]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    apply keep_last
    intro x h y _ z _ e
    have := (mem_slice.mp h).2
    rcases hs with h | h <;> omega

end TruthMines.Results.AffineTriples
