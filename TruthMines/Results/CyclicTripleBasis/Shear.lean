module

public import TruthMines.Results.CyclicTripleBasis.Columns

/-! # Adding a new ordinary direction

We adjoin the first unit vector, then shear the directions in the other
two rows to make room for the next step. A common multiple of the
determinants preserves the integral inverse columns.
-/

@[expose] public section

open Finset Matrix

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type}

def firstCol : Col := ⟨1, 0, 0⟩
def quiet : Col := ⟨0, 1, 0⟩

def shear (u v : ℤ) (x : Col) : Col := ⟨x.m, x.a + u * x.m, x.b + v * x.m⟩

lemma shear_pair (u v : ℤ) (x y : Col) :
    (pairMat (shear u v x) (shear u v y)).det = (pairMat x y).det := by
  simp only [pair_det, shear]
  ring

lemma shear_tri (u v : ℤ) (x y z : Col) :
    (triMat (shear u v x) (shear u v y) (shear u v z)).det = (triMat x y z).det := by
  simp only [tri_det, shear]
  ring

private lemma first_pair_shear (x y : Col) (h : First (pairMat x y))
    {D : ℤ} (hd : (pairMat x y).det ∣ D) (k l : ℤ) :
    First (pairMat (shear (D * k) (D * l) x) (shear (D * k) (D * l) y)) := by
  obtain ⟨z, hz⟩ := h.shift hd ![0, -k]
  rw [pair_mul] at hz
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  simp at h0 h1
  refine ⟨z, ?_⟩
  rw [pair_mul]
  ext i
  fin_cases i <;> simp [shear]
  · exact h0
  · linear_combination h1 + D * k * h0

private lemma first_tri_shear (x y z : Col) (h : First (triMat x y z))
    {D : ℤ} (hd : (triMat x y z).det ∣ D) (k l : ℤ) :
    First (triMat (shear (D * k) (D * l) x) (shear (D * k) (D * l) y)
      (shear (D * k) (D * l) z)) := by
  obtain ⟨t, ht⟩ := h.shift hd ![0, -k, -l]
  rw [tri_mul] at ht
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  have h2 := congrFun ht 2
  simp at h0 h1 h2
  refine ⟨t, ?_⟩
  rw [tri_mul]
  ext i
  fin_cases i <;> simp [shear]
  · exact h0
  · linear_combination h1 + D * k * h0
  · linear_combination h2 + D * l * h0

structure Calibrated (d : T → Col) : Prop where
  two : ∀ i j, i ≠ j → (pairMat (d i) (d j)).det ≠ 0 ∧ First (pairMat (d i) (d j))
  three : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (triMat (d i) (d j) (d k)).det ≠ 0 ∧ First (triMat (d i) (d j) (d k))

structure Regular (d : T → Col) : Prop extends Calibrated d where
  aux : ∀ i, (d i).a ≠ 0
  radial : ∀ i j, i ≠ j → (d i).a * (d j).b - (d j).a * (d i).b ≠ 0

lemma Regular.comp {S : Type} {d : T → Col} (h : Regular d) (f : S → T)
    (hf : Function.Injective f) : Regular (d ∘ f) where
  two _ _ hij := h.two _ _ (hf.ne hij)
  three _ _ _ hij hik hjk := h.three _ _ _ (hf.ne hij) (hf.ne hik) (hf.ne hjk)
  aux _ := h.aux _
  radial _ _ hij := h.radial _ _ (hf.ne hij)

/-- One integer avoiding all the nonconstant linear equations. -/
lemma avoid_linear [Fintype T] (a b : T → ℤ) :
    ∃ k : ℤ, ∀ i, a i ≠ 0 ∨ b i ≠ 0 → a i + b i * k ≠ 0 := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => |a i|).bddAbove
  refine ⟨B + 1, fun i h e => ?_⟩
  have h1 : |a i| ≤ B := hB ⟨i, rfl⟩
  by_cases hb : b i = 0
  · simp [hb] at h e
    contradiction
  · have hh : 0 ≤ B := (abs_nonneg _).trans h1
    have := le_mul_of_one_le_left (show 0 ≤ B + 1 by omega) (Int.one_le_abs hb)
    have H := congrArg abs (add_eq_zero_iff_eq_neg.mp e)
    rw [abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ B + 1 by omega)] at H
    omega

lemma regular_shear [Fintype T] (d : T → Col) (h : Calibrated d)
    (hcol : ∀ i, (d i).a ≠ 0 ∨ (d i).m ≠ 0) : ∃ u v, Regular (shear u v ∘ d) := by
  let c (p : T × T) := complexity (pairMat (d p.1) (d p.2))
  let t (p : T × T × T) := complexity (triMat (d p.1) (d p.2.1) (d p.2.2))
  let C := max (univ.sup c) (univ.sup t)
  let D := (C.factorial : ℤ)
  have hd : D ≠ 0 := by unfold D; exact_mod_cast (Nat.factorial_pos C).ne'
  obtain ⟨k, hk⟩ := avoid_linear (fun i => (d i).a) (fun i => D * (d i).m)
  let a (i : T) := (d i).a + D * k * (d i).m
  obtain ⟨l, hl⟩ := avoid_linear
    (fun p : T × T => a p.1 * (d p.2).b - a p.2 * (d p.1).b)
    (fun p => -D * (pairMat (d p.1) (d p.2)).det)
  refine ⟨D * k, D * l, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro i j hij
    obtain ⟨h0, h1⟩ := h.two i j hij
    have hc : c (i, j) ≤ C := le_max_of_le_left (le_sup (mem_univ _))
    exact ⟨by simpa only [Function.comp_apply, shear_pair] using h0,
      first_pair_shear _ _ h1 (det_dvd_factorial _ h0 hc) k l⟩
  · intro i j r hij hir hjr
    obtain ⟨h0, h1⟩ := h.three i j r hij hir hjr
    have hc : t (i, j, r) ≤ C := le_max_of_le_right (le_sup (mem_univ _))
    exact ⟨by simpa only [Function.comp_apply, shear_tri] using h0,
      first_tri_shear _ _ _ h1 (det_dvd_factorial _ h0 hc) k l⟩
  · intro i
    have H := hk i ((hcol i).imp_right (mul_ne_zero hd))
    simpa [shear, mul_right_comm D k] using H
  · intro i j hij
    have H := hl (i, j) (Or.inr (mul_ne_zero (neg_ne_zero.mpr hd) (h.two i j hij).1))
    simp only [pair_det, a] at H
    simp only [Function.comp_apply, shear]
    convert H using 1
    ring

end TruthMines.Results.CyclicTripleBasis
