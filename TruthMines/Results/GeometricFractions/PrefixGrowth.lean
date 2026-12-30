module

public import TruthMines.Results.GeometricFractions.Spacing
public import TruthMines.Results.GeometricFractions.Coefficients
public import TruthMines.Results.GeometricFractions.UnitScale

/-!
# Matching the size of the prefixes to the unit scale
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
    {u : ℕ → ℕ} {d : ℕ → ℤ} {b : ℕ}

def denominatorSize (u p : ℕ → ℕ) (n : ℕ) := (size r ^ 2) ^ gap u (p n)

theorem denominatorSize_one (u p : ℕ → ℕ) (n : ℕ) : 1 ≤ denominatorSize r u p n :=
  one_le_pow₀ (one_le_pow₀ (size_gt r).le)

theorem moderate_word (hu : Spaced u) (hd : Alphabet d b) (p : ℕ → ℕ) (i j : Fin 2) :
    Moderate r (denominatorSize r u p) (fun n => (word d 0 (u (p n)+1) i j : K)) := by
  obtain ⟨C,hC⟩ := hu.width
  have hr : 1 < size r ^ 2 := one_lt_pow₀ (size_gt r) (by decide)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((b : ℝ)+1) hr
  refine ⟨m*C, Control.of_box fun n => (Box.int r _).mono ?_⟩
  rw [abs_of_nonneg (by exact_mod_cast hd.nonneg 0 (u (p n)+1) i j)]
  have he := (hd.entry_le 0 (u (p n)+1) i j).trans (hd.upper _ _)
  calc
    _ ≤ ((b : ℝ)+1) ^ (u (p n)+1) := by exact_mod_cast he
    _ ≤ ((size r ^ 2) ^ m) ^ (u (p n)+1) := pow_le_pow_left₀ (by positivity) hm.le _
    _ ≤ _ := by
      rw [denominatorSize,← pow_mul (size r ^ 2) m,
        ← pow_mul (size r ^ 2) (gap u (p n)),Nat.mul_comm (gap u (p n)),Nat.mul_assoc]
      exact pow_le_pow_right₀ hr.le (Nat.mul_le_mul_left m (hC (p n)))

theorem moderate_state (hr : Generated r) (hu : Spaced u) (hd : Sparse u a d)
    (p : ℕ → ℕ) (i j : Fin 2) :
    Moderate r (denominatorSize r u p) (fun n => r.state d (u (p n)+1) i j) := by
  obtain ⟨_,hb⟩ := hd.bounded
  simp only [Root.state,Matrix.mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,
    Int.coe_castRingHom]
  exact Moderate.sum (denominatorSize_one r u p) _ fun k =>
    (moderate_word r hu hb p i k).mul (Moderate.const hr _ _)

theorem moderate_prefix (hr : Generated r) (hu : Spaced u) (hd : Sparse u a d) (p : ℕ → ℕ) :
    ModerateFrame r (denominatorSize r u p) (fun n => prefixFrame r d (u (p n)+1)) := by
  have he := moderate_state r hr hu hd p
  exact ⟨he 0 0,he 0 1,he 1 0,he 1 1⟩

theorem small_ratio (hu : Spaced u) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) :
    Tendsto (fun n => r.σ (r.ratio ^ gap u (p n))) atTop (𝓝 0) := by
  have hl : |r.σ r.ratio| < 1 := by
    rw [Root.ratio,map_neg,abs_neg,map_pow,abs_pow,abs_of_pos r.pos]
    exact pow_lt_one₀ r.pos.le r.lt_one (by decide)
  simp only [map_pow]
  exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl).comp (hu.tendsto_gap.comp hp)

end TruthMines.GeometricFractions
