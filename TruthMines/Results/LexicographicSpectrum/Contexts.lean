module

public import TruthMines.Results.LexicographicSpectrum.Statement
public import TruthMines.Core.Combinatorics.GraphSpectrum.Powers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# An alphabet from the eighteen-ray configuration

Take the intersection graph of the eighteen pairs of contexts in
Cabello, Estebaranz and García-Alcaine (quant-ph/9706009, equations 1–9).
Nonadjacent distinct letters use disjoint pairs, but adjacent letters
can be represented by orthogonal vectors in just four dimensions.
-/

@[expose] public noncomputable section

open scoped Classical
open TruthMines.Core.Combinatorics.GraphSpectrum
namespace TruthMines.Results.LexicographicSpectrum

open Finset

theorem small_lex {G H : Graph} (g : G.Small) (h : H.Small) : (lex G H).Small :=
  g.prod h

def ray : Fin 18 → Fin 4 → ℤ :=
  ![![0,0,0,1], ![0,0,1,0], ![1,1,0,0], ![1,-1,0,0],
    ![0,1,0,0], ![1,0,1,0], ![1,0,-1,0], ![1,-1,1,-1],
    ![1,-1,-1,1], ![0,0,1,1], ![1,1,1,1], ![0,1,0,-1],
    ![1,0,0,1], ![1,0,0,-1], ![0,1,-1,0], ![1,1,-1,1],
    ![1,1,1,-1], ![-1,1,1,1]]

theorem small_base : base.Small := inferInstanceAs (Finite (Fin 18))

theorem ray_ne : ∀ x, ∃ i, ray x i ≠ 0 := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem ray_dot {x y : Fin 18} (h : base.D.Adj x y) :
    ∑ i, ray x i * ray y i = 0 := by
  obtain ⟨ne, a, b, eq⟩ := h
  have check : ∀ x y : Fin 18, x ≠ y → ∀ a b, ctx x a = ctx y b →
      ray x 0 * ray y 0 + (ray x 1 * ray y 1 +
      (ray x 2 * ray y 2 + ray x 3 * ray y 3)) = 0 := by decide +kernel
  simpa [Fin.sum_univ_succ] using check x y ne a b eq

theorem few_letters (s : Finset (Fin 18))
    (h : ∀ x ∈ s, ∀ y ∈ s, ¬ base.D.Adj x y) : #s ≤ 4 := by
  have p : ∀ (x : Fin 18) (a b : Bool), ctx x a = ctx x b → a = b := by decide +kernel
  have inj : Function.Injective (fun w : ↥s × Bool => ctx w.1 w.2) := by
    rintro ⟨x,a⟩ ⟨y,b⟩ e
    have eq : x = y := Subtype.ext (by
      by_contra n
      exact h x x.property y y.property ⟨n, a, b, e⟩)
    subst y
    exact Prod.ext rfl (p _ _ _ e)
  have hc := Fintype.card_le_of_injective _ inj
  simp at hc
  omega

end TruthMines.Results.LexicographicSpectrum
