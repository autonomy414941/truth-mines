module

public import TruthMines.Results.SphericalPoints.ReducedSize

/-!
# Integral coefficient reduction

Uniformly in the three coefficients of the equation, each oriented
orbit meets a box of polynomial size in the integral coefficient space.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {s : Signature} {e : Equation}

lemma Chart.model_coeff (f : Chart s e) (i : Slot) (l : ℕ) :
    ((f.G i).coeff l : ℝ) = denom s * (f.over ℝ i).coeff l := by
  have h := congrArg (fun p => Polynomial.coeff p l) (f.over_model ℝ i)
  simpa only [coeff_map, Int.coe_castRingHom, coeff_C_mul] using h

theorem reduction_bound (s : Signature) :
    ∃ k : ℕ, ∀ {e : Equation} (f : Chart s e), ∃ M : Frame, ∀ i l,
      |(((f.move M).G i).coeff l : ℝ)| ≤ e.W^k := by
  obtain ⟨k,hk⟩ := Reduction.uniform s
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (denom s : ℝ) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+k,fun {e} f => ?_⟩
  obtain ⟨M,d,he,hd⟩ := f.reduce
  refine ⟨M,fun i l => ?_⟩
  rw [Chart.model_coeff, hd, abs_mul, Nat.abs_cast, pow_add]
  have hl := hk d i l
  rw [he] at hl
  exact mul_le_mul (hn.le.trans (pow_le_pow_left₀ (by norm_num) e.ge _)) hl
    (abs_nonneg _) (pow_nonneg e.pos.le _)

def boxExp (s : Signature) := (reduction_bound s).choose

def Small (s : Signature) (e : Equation) :=
  { f : Chart s e // ∀ i l, |((f.G i).coeff l : ℝ)| ≤ e.W^boxExp s }

lemma Chart.toSmall (f : Chart s e) : ∃ (M : Frame) (g : Small s e), f.move M = g.val := by
  obtain ⟨M,hM⟩ := (reduction_bound s).choose_spec f
  exact ⟨M,⟨_,hM⟩,rfl⟩

end SphericalPoints
