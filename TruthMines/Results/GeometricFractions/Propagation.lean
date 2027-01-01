module

public import TruthMines.Results.GeometricFractions.Statement
public import TruthMines.Results.GeometricFractions.Coordinates

/-!
# The exact recurrence across a block of constant digits
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions

variable {a : ℤ} {K : Type} [Field K]

private theorem cancel_frame (A : Frame ℝ) (x v low high : ℝ) (hd : A.det ≠ 0)
    (hx : A.low x * v = A.high x)
    (hy : (A.a*low+A.b*high)*v = A.c*low+A.e*high) :
    low*x = high := by
  apply mul_left_cancel₀ hd
  unfold Frame.low Frame.high at hx
  unfold Frame.det
  linear_combination (A.a + A.b*x)*hy - (A.a*low + A.b*high)*hx

private theorem cancel_block (σ : K →+* ℝ) (A : Mat K) (z t s : K) (v x y : ℝ)
    (hd : A.det ≠ 0) (hs : s ≠ 0)
    (hx : ((toFrame A).map σ).low x * v = ((toFrame A).map σ).high x)
    (hy : let B := toFrame (s • (A * torus z * shock t))
          (B.map σ).low y * v = (B.map σ).high y) :
    (Frame.step (σ t)).low y * x = σ z * (Frame.step (σ t)).high y := by
  have he : ((toFrame A).map σ).det = σ A.det := by
    simp [Frame.det,Frame.map,toFrame,Matrix.det_fin_two]
  refine cancel_frame _ _ _ _ _ (by rw [he]; exact (map_ne_zero σ).mpr hd) hx ?_
  apply mul_left_cancel₀ ((map_ne_zero σ).mpr hs)
  simp [toFrame,Frame.map,Frame.low,Frame.high,Matrix.mul_apply,Fin.sum_univ_two,
    torus,shock] at hy
  dsimp only [toFrame,Frame.map,Frame.low,Frame.high,Frame.step]
  linear_combination hy

variable (r : Root a K) {u : ℕ → ℕ} {d : ℕ → ℤ} {y : ℕ → ℝ}

theorem recurrence (hu : StrictMono u) (hd : Sparse u a d) (hy : Expansion d y) (n : ℕ) :
    let A := Frame.step (r.σ (r.change (d (u (n+1)))))
    A.low (coordinate r (y (u (n+1)+1))) * coordinate r (y (u n+1)) =
      r.σ (r.ratio ^ gap u n) * A.high (coordinate r (y (u (n+1)+1))) := by
  obtain ⟨_,hb⟩ := hd.bounded
  have he := prefix_sends r hb hy (u (n+1)+1)
  unfold prefixFrame at he
  rw [r.advance_of_strict hu hd n] at he
  exact cancel_block r.σ _ _ _ _ _ _ _ (r.state_det d (u n+1)) (pow_ne_zero _ r.leading_ne)
    (prefix_sends r hb hy (u n+1)) he

end TruthMines.GeometricFractions
