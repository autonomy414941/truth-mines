module

public import TruthMines.Results.GeometricFractions.Projective
public import TruthMines.Results.GeometricFractions.RealBounds
public import TruthMines.Results.SparseFractions.Matrices

/-!
# Real tail coordinates in the two eigenlines
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions

variable {a : ℤ} {K : Type} [Field K] (r : Root a K)
    {d : ℕ → ℤ} {y : ℕ → ℝ} {b : ℕ}

def toFrame (A : Mat K) : Frame K := ⟨A 0 0,A 0 1,A 1 0,A 1 1⟩

theorem toFrame_det (A : Mat K) : (toFrame A).det = A.det :=
  (Matrix.det_fin_two A).symm

def coordinate (y : ℝ) : ℝ := (r.σ r.θ - y) / (size r + y)

theorem abs_coordinate {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |coordinate r u| ≤ 1 := by
  obtain ⟨hl,hh⟩ := hu
  have hp := size_gt r
  rw [coordinate,abs_div,abs_of_pos (show 0 < size r + u by linarith),
    div_le_iff₀ (by linarith),one_mul,abs_le]
  constructor <;> linarith [r.pos,r.lt_one]

theorem coordinate_eq {u : ℝ} (hu : 0 ≤ u) :
    (1+coordinate r u) * u = r.σ r.θ - size r * coordinate r u := by
  have h : size r + u ≠ 0 := by linarith [size_gt r]
  unfold coordinate
  field_simp
  ring

def prefixFrame (d : ℕ → ℤ) (m : ℕ) := toFrame (r.state d m)

theorem prefix_det (d : ℕ → ℤ) (m : ℕ) : (prefixFrame r d m).det ≠ 0 := by
  rw [prefixFrame,toFrame_det]
  exact r.state_det d m

theorem prefix_sends (hd : Alphabet d b) (hy : Expansion d y) (m : ℕ) :
    ((prefixFrame r d m).map r.σ).low (coordinate r (y m)) * value d =
    ((prefixFrame r d m).map r.σ).high (coordinate r (y m)) := by
  have ht := hy.transfer 0 m
  rw [Nat.zero_add] at ht
  rw [hy.value_eq hd]
  have hc := coordinate_eq r (hy.range m).1
  simp only [size] at hc
  simp [prefixFrame,toFrame,Frame.map,Frame.low,Frame.high,Root.state,Root.frame,
    Matrix.mul_apply,Fin.sum_univ_two]
  linear_combination
    (1+coordinate r (y m))*ht -
    (y 0 * word d 0 m 0 1 - word d 0 m 1 1)*hc

end TruthMines.GeometricFractions
