module

public import TruthMines.Results.NikodymNeighborhoods.Scales

/-!
# Blocks of binary choices

Block k has 3·4ᵏ decisions. All earlier blocks have a total of
4ᵏ−1 decisions. Thus a bound at the end of each block controls
a full interval whose logarithmic endpoints have bounded ratio.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

def size (k : ℕ) : ℕ := 4^k
def bits (k : ℕ) : ℕ := size k - 1
def radius (k : ℕ) : ℝ := dyad (bits k)

@[simp] lemma size_zero : size 0 = 1 := rfl
@[simp] lemma bits_zero : bits 0 = 0 := rfl
@[simp] lemma radius_zero : radius 0 = 1 := dyad_zero

lemma size_pos (k : ℕ) : 0 < size k := by unfold size; positivity

lemma size_succ (k : ℕ) : size (k+1) = 4 * size k := pow_succ' _ _

lemma size_ge (k : ℕ) : k+1 ≤ size k := by
  induction k with
  | zero => simp
  | succ k ih => rw [size_succ]; omega

lemma bits_succ (k : ℕ) : bits (k+1) = bits k + 3 * size k := by
  have := size_pos k
  unfold bits
  rw [size_succ]
  omega

lemma radius_pos (k : ℕ) : 0 < radius k := dyad_pos _

lemma radius_succ (k : ℕ) : radius (k+1) = radius k * dyad (3*size k) := by
  unfold radius
  rw [bits_succ, dyad_add]

lemma radius_refine (k : ℕ) : radius (k+1) ≤ radius k / 8 := by
  rw [radius_succ]
  have h := dyad_strict.antitone (show 3 ≤ 3*size k by have := size_pos k; omega)
  norm_num [show dyad 3 = 1/8 by norm_num [dyad]] at h
  nlinarith only [mul_le_mul_of_nonneg_left h (radius_pos k).le]

lemma radius_strict : StrictAnti radius := strictAnti_nat_of_succ_lt fun k => by
  linarith [radius_pos k,radius_refine k]

lemma radius_tendsto : Tendsto radius atTop (𝓝[>] 0) := by
  apply dyad_tendsto.comp
  apply tendsto_atTop_mono _ tendsto_id
  intro k
  change k ≤ bits k
  have := size_ge k
  unfold bits
  omega

def tailScale (k : ℕ) := (size k:ℝ) * radius k

lemma tailScale_pos (k : ℕ) : 0 < tailScale k :=
  mul_pos (Nat.cast_pos.mpr (size_pos k)) (radius_pos _)

lemma tailScale_refine (k : ℕ) : tailScale (k+1) ≤ tailScale k / 2 := by
  rw [tailScale,tailScale,size_succ,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (radius_refine k) (Nat.cast_nonneg (size k))]

lemma tailScale_le (k : ℕ) : tailScale k ≤ dyad k := by
  induction k with
  | zero => simp [tailScale]
  | succ k ih => rw [dyad_succ]; linarith [tailScale_refine k]

lemma radius_le_inv (k : ℕ) : radius (k+1) ≤ (size k:ℝ)⁻¹ := by
  have hn : 0 < (size k:ℝ) := Nat.cast_pos.mpr (size_pos k)
  rw [← one_div,le_div_iff₀ hn,mul_comm]
  exact (mul_le_mul_of_nonneg_left (radius_strict.antitone (Nat.le_succ k)) hn.le).trans
    ((tailScale_le k).trans (dyad_one _))

lemma tailScale_limit : Tendsto tailScale atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_nhdsWithin_iff.mp dyad_tendsto).1 (fun k => (tailScale_pos k).le)
    tailScale_le

lemma tailScale_to_prefix (k : ℕ) {j : ℕ} (hj : j ≤ size k) :
    tailScale (k+1) ≤ 4 * (radius k * dyad j / size k) := by
  let n := size k
  have hn : 0 < n := size_pos k
  have hpow : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hn' : 0 < (n:ℝ) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dyad_strict.antitone hj) (radius_pos _).le) hn'.le)
      (by norm_num : (0:ℝ) ≤ 4))
  rw [tailScale,size_succ,radius_succ]
  push_cast
  have h := radius_pos k
  rw [show 3 * size k = n + n + n by unfold n; omega, dyad_add, dyad_add]
  change 4*(n:ℝ) * (radius k * (dyad n * dyad n * dyad n)) ≤ 4 * (radius k * dyad n / n)
  unfold dyad
  field_simp
  nlinarith only [mul_le_mul hpow hpow (by positivity) (by positivity)]

end TruthMines.Results.NikodymNeighborhoods.Uniform
