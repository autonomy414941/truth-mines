module

public import TruthMines.Results.SparseFractions.Quadratic

/-!
# Continued-fraction prefixes in the background eigenbasis

The first column represents the quadratic approximation obtained by
continuing the prefix with the constant tail. The second column keeps
the conjugate line. The scale of a whole intervening block is the
dominant eigenvalue to the power of its length.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset Real
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

namespace Root

variable {a : ℤ} {K : Type} [Field K] (r : Root a K)

def frame : Mat K := !![1, 1; r.θ, -r.leading]

def state (d : ℕ → ℤ) (m : ℕ) : Mat K :=
  (Int.castRingHom K).mapMatrix (word d 0 m) * r.frame

theorem state_first (d : ℕ → ℤ) (m : ℕ) (i : Fin 2) :
    r.state d m i 0 = (word d 0 m i 0 : K) + word d 0 m i 1 * r.θ := by
  simp [state, frame, Matrix.mul_apply, Fin.sum_univ_two]

theorem state_det (d : ℕ → ℤ) (m : ℕ) : (r.state d m).det ≠ 0 := by
  have he : r.frame.det = -r.gap := by
    simp [frame,Matrix.det_fin_two,leading,gap]
    ring
  rw [state, Matrix.det_mul, ← RingHom.map_det, word_det, he]
  exact mul_ne_zero (by simp) (neg_ne_zero.mpr r.gap_ne)

theorem diagonalize :
    (Int.castRingHom K).mapMatrix (letter a) * r.frame =
      r.leading • (r.frame * torus r.ratio) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, frame, torus, ratio, leading, letter]
  · linear_combination -r.θ * r.eqn
  · linear_combination -r.eqn
  · linear_combination -(r.θ * (a + r.θ) + 1) * r.eqn

theorem diagonalize_power (m : ℕ) :
    (Int.castRingHom K).mapMatrix (letter a ^ m) * r.frame =
      r.leading ^ m • (r.frame * torus (r.ratio ^ m)) := by
  induction m with
  | zero => simp [torus_one]
  | succ m ih =>
    rw [pow_succ',map_mul,mul_assoc,ih,mul_smul_comm,← mul_assoc,r.diagonalize,
      smul_mul_assoc,smul_smul,mul_assoc,torus_mul,← pow_succ,← pow_succ']

theorem exceptional (b : ℤ) :
    (Int.castRingHom K).mapMatrix (letter b) * r.frame =
      (Int.castRingHom K).mapMatrix (letter a) * r.frame * shock (r.change b) := by
  have he : r.change b * r.gap = b - (a : K) := div_mul_cancel₀ _ r.gap_ne
  rw [gap] at he
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, frame, leading, letter, shock]
  all_goals linear_combination -he

variable {u : ℕ → ℕ} {d : ℕ → ℤ}

theorem advance_of_strict (hu : StrictMono u) (hd : Sparse u a d) (n : ℕ) :
    r.state d (u (n+1)+1) = r.leading ^ (u (n+1) - u n) •
      (r.state d (u n+1) * torus (r.ratio ^ (u (n+1) - u n)) *
        shock (r.change (d (u (n+1))))) := by
  have hv : u n + 1 ≤ u (n+1) := hu (Nat.lt_succ_self n)
  have he : u (n+1) - (u n+1) + 1 = u (n+1) - u n := by omega
  rw [state,hd.runs_of_strict hu,map_mul,map_mul,mul_assoc,r.exceptional,
    ← mul_assoc,← mul_assoc, mul_assoc _ _ ((Int.castRingHom K).mapMatrix (letter a)),
    ← map_mul, ← pow_succ, he, mul_assoc _ _ r.frame, r.diagonalize_power,
    mul_smul_comm, smul_mul_assoc, state]
  simp only [mul_assoc]

theorem advance (hu : Grid u) (hd : Sparse u a d) (n : ℕ) :
    r.state d (u (n+1)+1) = r.leading ^ (u (n+1) - u n) •
      (r.state d (u n+1) * torus (r.ratio ^ (u (n+1) - u n)) *
        shock (r.change (d (u (n+1))))) :=
  r.advance_of_strict hu.strict hd n

variable [NumberField K]

theorem state_fits (hd : Sparse u a d) (i j : Fin 2) :
    Fits u (fun n => r.state d (u n+1) i j) := by
  obtain ⟨b,hb⟩ := hd.bounded
  simp only [state,Matrix.mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,
    Int.coe_castRingHom]
  exact Fits.sum _ (fun k => (Fits.word_entry hb i k).mul (Fits.const _))

end Root

end TruthMines.SparseFractions
