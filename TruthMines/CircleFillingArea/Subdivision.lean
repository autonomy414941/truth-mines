module

public import TruthMines.CircleFillingArea.TriangleBound
import Mathlib.Tactic.Linarith

/-!
# Polygonal subdivision

The refined chain is capped along each side by a fan of zero-cost
triangles. This keeps the boundary identity literal on individual edges,
including when a chain has repeated vertices or degenerate triangles.
-/

@[expose] public noncomputable section

open Set

namespace TruthMines.CircleFillingArea

variable {ι : Type*} [Fintype ι]

lemma mass_collinear (w : ι → ℝ) (s t : ℝ) : mass (s • w) (t • w) = 0 := by
  refine le_antisymm (mass_le ?_) (mass_nonneg _ _)
  let r := ‖w‖ + 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨(s * r, 0), (t * r, 0), r⁻¹ • w, 0, ?_, ?_, ?_, by simp⟩
  · intro i
    have h : |w i| ≤ r := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm w i).trans (le_add_of_nonneg_right zero_le_one)
    have h' : |r⁻¹ * w i| ≤ 1 := by
      rw [inv_mul_eq_div, abs_div, abs_of_pos hr]
      exact div_le_one_of_le₀ h hr.le
    simpa using (sq_le_sq.mpr (show |r⁻¹ * w i| ≤ |(1 : ℝ)| by simpa using h'))
  · simp [mul_smul, smul_inv_smul₀ hr.ne']
  · simp [mul_smul, smul_inv_smul₀ hr.ne']

namespace Grid

variable {X : Type*} {k n : ℕ}

lemma arc_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin k) :
    ((i.val : ℝ) + t) / k ∈ Icc (0 : ℝ) 1 := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) ht.1) (Nat.cast_nonneg _), ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < (k : ℝ)), one_mul]
  exact (add_le_add_right ht.2 _).trans hi

def fan (γ : ℝ → X) (k n : ℕ) (i j : ℕ) : Triangle X :=
  ⟨γ (coord k i), arc γ k i (coord n (j+1)), arc γ k i (coord n j)⟩

lemma fan_in {S : Set X} {γ : ℝ → X} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S)
    (i : Fin k) (j : Fin n) : (fan γ k n i j).In S :=
  ⟨hγ _ (coord_mem i.isLt.le), hγ _ (arc_mem (coord_mem (Nat.succ_le_of_lt j.isLt)) i),
    hγ _ (arc_mem (coord_mem j.isLt.le) i)⟩

private lemma sum_fan_row (γ : ℝ → X) {W : X → X → ℝ} (hW : ∀ x y, W x y = -W y x)
    (hn : 0 < n) (k i : ℕ) :
    (∑ j : Fin n, (fan γ k n i j).boundary W) =
      W (γ (coord k i)) (γ (coord k (i+1))) - action W (arc γ k i) n := by
  let c := arc γ k i
  let p := γ (coord k i)
  have he (j : ℕ) : (fan γ k n i j).boundary W =
      (W p (c (coord n (j+1))) - W p (c (coord n j))) -
        W (c (coord n j)) (c (coord n (j+1))) := by
    change W p (c (coord n (j+1))) + W (c (coord n (j+1))) (c (coord n j)) + W (c (coord n j)) p = _
    rw [hW (c (coord n (j+1))) (c (coord n j)), hW (c (coord n j)) p]
    ring
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (fan γ k n i j).boundary W)]
  simp_rw [he, Finset.sum_sub_distrib (f := fun j ↦ W p (c (coord n (j+1))) - W p (c (coord n j)))]
  have hp : W p p = 0 := by linarith [hW p p]
  have h₀ : c 0 = p := by simp [c, p, coord, arc]
  have h₁ : c 1 = γ (coord k (i+1)) := by simp [c, coord, arc]
  rw [Finset.sum_range_sub (fun j ↦ W p (c (coord n j))), coord_self hn, coord_zero,
    h₀, h₁, hp, sub_zero]
  rfl

lemma sum_fan (γ : ℝ → X) {W : X → X → ℝ} (hW : ∀ x y, W x y = -W y x)
    (k : ℕ) (hn : 0 < n) :
    (∑ p : Fin k × Fin n, (fan γ k n p.1 p.2).boundary W) =
      action W γ k - action W γ (k * n) := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_fan_row γ hW hn k, Finset.sum_sub_distrib, sum_arc_action W γ k n hn,
    Fin.sum_univ_eq_sum_range (fun i ↦ W (γ (coord k i)) (γ (coord k (i+1))))]
  rfl

end Grid

open Grid

variable {S : Set (ι → ℝ)} {γ : ℝ → ι → ℝ} {k : ℕ} {B : ℝ}

def Polygonal (γ : ℝ → ι → ℝ) (k : ℕ) : Prop :=
  ∀ i : Fin k, ∃ w : ι → ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
    arc γ k i t = γ (coord k i) + t • w

lemma Polygonal.fan_cost (hp : Polygonal γ k) {n : ℕ} (i : Fin k) (j : Fin n) :
    (fan γ k n i j).cost = 0 := by
  obtain ⟨w, hw⟩ := hp i
  simp only [Triangle.cost, fan, hw _ (coord_mem j.isLt.le),
    hw _ (coord_mem (Nat.succ_le_of_lt j.isLt)), add_sub_cancel_left, mass_collinear, zero_div]

theorem TriangleBound.subdivide (H : TriangleBound S γ k B)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) (hp : Polygonal γ k) (n : ℕ) (hn : 0 < n) :
    TriangleBound S γ (k * n) B := by
  intro N T hT hb
  let U := Sum.elim T (fun p : Fin k × Fin n ↦ fan γ k n p.1 p.2)
  have hU (i) : (U i).In S := by
    cases i with
    | inl i => exact hT i
    | inr p => exact fan_in hγ p.1 p.2
  have h : B ≤ ∑ i, (U i).cost := by
    refine H.apply U hU fun W hW ↦ ?_
    rw [Fintype.sum_sum_type]
    simp only [U, Sum.elim_inl, Sum.elim_inr, hb W hW, sum_fan γ hW k hn]
    ring
  simpa only [Fintype.sum_sum_type, U, Sum.elim_inl, Sum.elim_inr, hp.fan_cost,
    Finset.sum_const_zero, add_zero] using h

end TruthMines.CircleFillingArea
