module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# Newton polyhedra and the compact face formula

The integral closure consists of the lattice points of the Newton
polyhedron. Analytic spread is one more than the maximum dimension
of a nonempty compact face, by the formula of Bivià-Ausina.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AnalyticSpread

open Module

variable {W : Type}

/-- Real coordinates of a monomial exponent. -/
def point (x : W → ℕ) : W → ℝ := fun i => x i

def hull (G : Finset (W → ℕ)) : Set (W → ℝ) :=
  convexHull ℝ (point '' (G : Set (W → ℕ)))

def newton (G : Finset (W → ℕ)) : Set (W → ℝ) :=
  {v | ∃ u ∈ hull G, u ≤ v}

def integralClosure (G : Finset (W → ℕ)) : Set (W → ℕ) :=
  {x | point x ∈ newton G}

/-- A face in the segment sense, with nonemptiness and compactness. -/
structure CompactFace (P F : Set (W → ℝ)) : Prop where
  inhabited : F.Nonempty
  convex : Convex ℝ F
  extreme : IsExtreme ℝ P F
  compact : IsCompact F

def spread (G : Finset (W → ℕ)) : ℕ :=
  sSup {r | ∃ F, CompactFace (newton G) F ∧ r = finrank ℝ (vectorSpan ℝ F) + 1}

theorem face_le [Fintype W] {G : Finset (W → ℕ)} {F : Set (W → ℝ)}
    (h : CompactFace (newton G) F) :
    finrank ℝ (vectorSpan ℝ F) + 1 ≤ spread G := by
  apply le_csSup _ (show _ ∈ {r | ∃ F, CompactFace (newton G) F ∧
    r = finrank ℝ (vectorSpan ℝ F) + 1} from ⟨F, h, rfl⟩)
  refine ⟨finrank ℝ (W → ℝ) + 1, ?_⟩
  rintro _ ⟨K, _, rfl⟩
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

theorem hull_compact (G : Finset (W → ℕ)) : IsCompact (hull G) :=
  (G.finite_toSet.image point).isCompact_convexHull ℝ

theorem hull_convex (G : Finset (W → ℕ)) : Convex ℝ (hull G) :=
  convex_convexHull _ _

theorem hull_nonempty {G : Finset (W → ℕ)} (hG : G.Nonempty) : (hull G).Nonempty := by
  obtain ⟨g, hg⟩ := hG
  exact ⟨_, subset_convexHull ℝ _ ⟨g, hg, rfl⟩⟩

theorem hull_newton (G : Finset (W → ℕ)) : hull G ⊆ newton G :=
  fun u hu => ⟨u, hu, le_rfl⟩

theorem newton_convex (G : Finset (W → ℕ)) : Convex ℝ (newton G) := by
  rintro x ⟨u, hu, hx⟩ y ⟨v, hv, hy⟩ a b ha hb he
  refine ⟨_, hull_convex G hu hv ha hb he, ?_⟩
  exact add_le_add (smul_le_smul_of_nonneg_left hx ha) (smul_le_smul_of_nonneg_left hy hb)

end TruthMines.AnalyticSpread
