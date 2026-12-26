module

public import TruthMines.Results.PositiveTwists.Contraction
public import TruthMines.Results.PositiveTwists.Glue

/-! # Solving the simultaneous reflection equations by iteration -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}


/-- Restriction to the outer integration line. -/
def edge (u : ι → ℂ → ℂ) (i : ι) (t : ℝ) := u i (line (1/8) t)

variable {move : Bool} {a : ℝ}

theorem Driven.boundary (h : D.Driven L A B) (move : Bool) (ha : 0 < a) (hu : a ≤ 1/10) :
    D.Boundary (edge (D.jump move a B)) := by
  refine ⟨fun i => (h.window move ha hu i).cont (by norm_num), ?_, ?_⟩
  · intro i t
    simpa only [edge, line_conj] using h.jump_conj move ha hu i (z := line (1/8) t)
      (by rw [line_re]; norm_num) (by rw [line_re])
  · intro i t
    simpa only [edge, line_im] using h.jump_size move ha hu i (z := line (1/8) t)
      (by rw [line_re]; norm_num) (by rw [line_re])

theorem Driven.close (h : D.Driven L A B) (h' : D.Driven L A B')
    (hε : 0 ≤ ε) (hc : D.Nearby L A ε B B') (move : Bool) (a : ℝ) :
    D.Close (ε/2) (edge (D.jump move a B)) (edge (D.jump move a B')) := by
  intro i t
  simpa only [edge, line_im] using h.jump_move h' hε hc move a i (z := line (1/8) t)
    (by rw [line_re]; norm_num) (by rw [line_re])

structure Response (D : Rows ι) (L A : ℝ) (T : (ι → ℝ → ℂ) → ι → ℂ → ℂ) : Prop where
  reg : ∀ f, D.Boundary f → D.Regular L A (T f)
  stable : ∀ f g ε, D.Boundary f → D.Boundary g → 0 ≤ ε →
    D.Close ε f g → D.Nearby L A ε (T f) (T g)

theorem Response.solve {T : (ι → ℝ → ℂ) → ι → ℂ → ℂ}
    (h : D.Response L A T) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (hg : D.Arch L A G) (move : Bool) (ha : 0 < a) (hu : a ≤ 1/10) :
    ∃ f, D.Boundary f ∧ edge (D.jump move a (G+T f)) = f := by
  have hd (f : ι → ℝ → ℂ) (hf : D.Boundary f) := (h.reg f hf).driven hL hA hg
  exact D.fixed_boundary (fun f => edge (D.jump move a (G+T f)))
    (fun f hf => (hd f hf).boundary move ha hu)
    (fun f g ε hf hg hε hc => (hd f hf).close (hd g hg) hε
      ((h.stable f g ε hf hg hε hc).add G) move a)

end Rows

end TruthMines.Results.PositiveTwists
