module

public import TruthMines.Results.RationalTwists.Multiplicity

/-!
# Bounding the number of primitive representatives of one twist

Outside a fixed bounded set and the exceptional fibres, the Cartesian
square of the cover values is contained in the zero locus of one
fixed nonzero bivariate polynomial. Schwartz–Zippel bounds the size
of this set uniformly in the squareclass.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace IntegralOrbits

open RationalTwists

def represents (F : ℤ[X]) (n : ℕ) (d : ℤ) (p : Point) :=
  prim p ∧ ∃ y : ℕ, form F n p = d * (y:ℤ)^2

variable {F : ℤ[X]} {n : ℕ}

theorem uniform (hf : Simple F) (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) : ∃ M : ℝ, 0 < M ∧ ∀ d : ℤ, Bound (represents F n d) M := by
  obtain ⟨f⟩ := Simple.cover hf
  obtain ⟨P,hP,L,h⟩ := dependence f hn hu h6
  apply uniform_fibres f _ (fun _ _ hp => hp.1) hP (L := L)
  intro d u hu
  obtain ⟨hp,hl,_,a,he⟩ := hu true
  obtain ⟨hq,_,_,b,he'⟩ := hu false
  have hh := h _ _ hp hq (linked_of_twist he he') hl
  rwa [show duo (u true) (u false) = u by funext i; cases i <;> rfl] at hh

end IntegralOrbits
