module

public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Weighted determinants for families of binary columns

We use square matrices whose columns are genuine tests or auxiliary
coordinate vectors. A test earns a bonus for each scale, with a penalty
for its length beyond the dimension. The determinant controls all
coefficients of a change of basis by replacing one column at a time.
-/

@[expose] public section

open Matrix Finset

namespace TruthMines.Results.FourRendezvous.Volume

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A column, its test indicator, and its length penalty in bits. -/
structure Column (I : Type*) where
  vec : I → ℝ
  tag : ℕ
  delay : ℕ

noncomputable def axis (i : I) : Column I :=
  ⟨Pi.single i 1, 0, 0⟩

noncomputable def test (v : I → ℝ) (d : ℕ) : Column I :=
  ⟨v, 1, d⟩

abbrev Frame (I : Type*) := I → Column I

noncomputable def mat (X : Frame I) : Matrix I I ℝ := Matrix.of fun i j => (X j).vec i
def count (X : Frame I) := ∑ i, (X i).tag
def delay (X : Frame I) := ∑ i, (X i).delay
noncomputable def volume (X : Frame I) : ℝ := |(mat X).det| / 2 ^ delay X
noncomputable def score (s : ℝ) (X : Frame I) : ℝ := volume X * s ^ count X
noncomputable def weight (s : ℝ) (x : Column I) : ℝ := s ^ x.tag / 2 ^ x.delay

def Best (C : Set (Column I)) (s : ℝ) (X : Frame I) : Prop :=
  (∀ i, X i ∈ C) ∧ ∀ Y : Frame I, (∀ i, Y i ∈ C) → score s Y ≤ score s X

omit [Fintype I] in
lemma mat_update (X : Frame I) (i : I) (v : Column I) :
    mat (Function.update X i v) = (mat X).updateCol i v.vec := by
  ext j k
  by_cases h : k = i
  · subst k
    simp [mat]
  · simp [mat, h]

lemma exists_best {C : Set (Column I)} (hC : C.Finite) (hc : C.Nonempty) (s : ℝ) :
    ∃ X : Frame I, Best C s X := by
  classical
  have hf : {X : Frame I | ∀ i, X i ∈ C}.Finite := by
    have := Set.Finite.pi' (t := fun _ : I => C) (fun _ : I => hC)
    exact this
  obtain ⟨x, hx⟩ := hc
  obtain ⟨X, hX, hmax⟩ := hf.toFinset.exists_max_image (score s)
    ⟨fun _ => x, hf.mem_toFinset.mpr fun _ => hx⟩
  exact ⟨X, hf.mem_toFinset.mp hX, fun Y h => hmax Y (hf.mem_toFinset.mpr h)⟩

omit [Fintype I] in
lemma mat_axis : mat (axis : Frame I) = 1 := by
  ext i j
  simp [mat, axis, Pi.single_apply, Matrix.one_apply]

lemma Best.det_ne {C : Set (Column I)} {s : ℝ} {X : Frame I}
    (h : Best C s X) (ha : ∀ i, axis i ∈ C) : (mat X).det ≠ 0 := by
  intro e
  have h1 := h.2 _ ha
  simp [score, volume, mat_axis, e, delay, count, axis] at h1
  norm_num at h1

omit [Fintype I] [DecidableEq I] in
lemma weight_pos {s : ℝ} (hs : 0 < s) (x : Column I) : 0 < weight s x := by
  unfold weight
  positivity

lemma score_eq (s : ℝ) (X : Frame I) :
    score s X = |(mat X).det| * ∏ i, weight s (X i) := by
  unfold score volume weight count delay
  rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  ring

/-- An upper bound for the numerator of Cramer's rule. -/
lemma Best.change {C : Set (Column I)} {s : ℝ} {X : Frame I}
    (h : Best C s X) (hs : 0 < s) {v : Column I} (hv : v ∈ C) (i : I) :
    |(mat X).cramer v.vec i| * weight s v ≤ |(mat X).det| * weight s (X i) := by
  have hi := h.2 (Function.update X i v) (by
    intro j
    by_cases hj : j = i
    · simpa [hj] using hv
    · simpa [hj] using h.1 j)
  rw [score_eq, score_eq, mat_update, ← cramer_apply,
    ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => weight s (X j)) (mem_univ i)] at hi
  rw [Function.update_self] at hi
  have he : ∏ j ∈ univ.erase i, weight s (Function.update X i v j) =
      ∏ j ∈ univ.erase i, weight s (X j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he, ← mul_assoc, ← mul_assoc] at hi
  exact le_of_mul_le_mul_right hi (prod_pos fun j _ => weight_pos hs _)

lemma binary_det {X : Frame I} (h : ∀ i j, (X j).vec i = 0 ∨ (X j).vec i = 1) :
    (mat X).det = 0 ∨ 1 ≤ |(mat X).det| := by
  let M : Matrix I I ℤ := Matrix.of fun i j => if (X j).vec i = 0 then 0 else 1
  have he : M.map (fun x => (x : ℝ)) = mat X := by
    ext i j
    rcases h i j with hi | hi <;> simp [M, mat, hi]
  rw [← he, ← Int.cast_det]
  by_cases hz : M.det = 0
  · exact Or.inl (by simp [hz])
  · right
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |M.det| by have := abs_pos.mpr hz; omega)

lemma volume_le {X : Frame I} (h : ∀ i j, (X j).vec i = 0 ∨ (X j).vec i = 1) :
    volume X ≤ (Fintype.card I : ℝ) ^ Fintype.card I := by
  have hu : |(mat X).det| ≤ ∑ _ : Equiv.Perm I, (1 : ℝ) := by
    rw [Matrix.det_apply']
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_prod]
    have hs : |((↑(Equiv.Perm.sign σ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with ht | ht <;> simp [ht]
    rw [hs, one_mul]
    apply prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    rcases h (σ i) i with hi | hi <;> simp [mat, hi]
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul, mul_one] at hu
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
    (hu.trans (by exact_mod_cast Nat.factorial_le_pow (Fintype.card I)))

end TruthMines.Results.FourRendezvous.Volume
