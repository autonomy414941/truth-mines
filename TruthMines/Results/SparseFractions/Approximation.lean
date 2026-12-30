module

public import TruthMines.Results.SparseFractions.Matrices

/-!
# Approximating by a constant infinite tail

The first line of the state is unchanged from the position after a
grid letter up to the position immediately before the next one.
Estimate at the latter position and charge height at the former.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset Real
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

namespace Root

variable {K : Type} [Field K] {a : ℤ} {u : ℕ → ℕ} {d : ℕ → ℤ} (r : Root a K)

def slope (d : ℕ → ℤ) (m : ℕ) : K := r.state d m 1 0 / r.state d m 0 0

theorem denom_le {b : ℕ} (hd : Alphabet d b) (m : ℕ) :
    (q d 0 m : ℝ) ≤ r.σ (r.state d m 0 0) := by
  rw [state_first,map_add,map_intCast,map_mul,map_intCast]
  have hq : (q d 0 m : ℝ) = word d 0 m 0 0 := by simp [q,product]
  rw [hq]
  exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hd.nonneg 0 m 0 1) r.pos.le)

theorem denom_ne {b : ℕ} (hd : Alphabet d b) (m : ℕ) : r.state d m 0 0 ≠ 0 := by
  have hp : (0 : ℝ) < q d 0 m := by exact_mod_cast hd.q_pos 0 m
  intro h
  exact (hp.trans_le (r.denom_le hd m)).ne' (by rw [h,map_zero])

theorem constant (hu : Grid u) (hd : Sparse u a d) (n : ℕ) :
    r.slope d (u (n+1)) = r.slope d (u n+1) := by
  let k := u (n+1) - (u n+1)
  have he : r.state d (u (n+1)) =
      r.leading ^ k • (r.state d (u n+1) * torus (r.ratio ^ k)) := by
    rw [state,hd.run hu,map_mul,mul_assoc,r.diagonalize_power,
      mul_smul_comm,state,mul_assoc]
  have hcol (i : Fin 2) : r.state d (u (n+1)) i 0 = r.leading ^ k * r.state d (u n+1) i 0 := by
    rw [he]
    simp [Matrix.mul_apply, Fin.sum_univ_two,torus]
  rw [slope,hcol,hcol,mul_div_mul_left _ _ (pow_ne_zero _ r.leading_ne),slope]

theorem close {b : ℕ} (hd : Alphabet d b) (m : ℕ) :
    |r.σ (r.slope d m) - value d| ≤ 2 / (2 : ℝ)^(m/2) := by
  obtain ⟨x,hx⟩ := hd.exists_expansion
  let D := r.σ (r.state d m 0 0)
  have hq : (1 : ℝ) ≤ q d 0 m := by exact_mod_cast hd.q_one 0 m
  have hp : 1 ≤ D := hq.trans (r.denom_le hd m)
  have hd' := zero_lt_one.trans_le hp
  have hb : (2 : ℝ) ^ (m/2) ≤ D := by
    apply le_trans _ (r.denom_le hd m)
    have hq' : (q d 0 m : ℝ) = word d 0 m 0 0 := by simp [q,product]
    rw [hq']
    exact_mod_cast hd.lower 0 m
  apply le_trans _ (div_le_div_of_nonneg_left (by norm_num) (by positivity) hb)
  rw [slope,map_div₀,hx.value_eq hd, abs_sub_comm, sub_div' hd'.ne',
    abs_div, abs_of_pos hd']
  apply div_le_div_of_nonneg_right _ hd'.le
  obtain ⟨h₀,h₁⟩ := hx.errors hd 0 m
  have hi := inv_le_one_of_one_le₀ hq
  have he : x 0 * D - r.σ (r.state d m 1 0) =
      (x 0 * (word d 0 m 0 0 : ℝ) - word d 0 m 1 0) +
      (x 0 * (word d 0 m 0 1 : ℝ) - word d 0 m 1 1) * r.σ r.θ := by
    simp only [D,state_first,map_add,map_intCast,map_mul]
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos r.pos]
  have hl := (mul_le_mul_of_nonneg_right (h₁.trans hi) r.pos.le).trans
    (by simpa using r.lt_one.le : (1 : ℝ) * r.σ r.θ ≤ 1)
  linarith

end Root

end TruthMines.SparseFractions
