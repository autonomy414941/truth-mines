import TruthMines.SphericalPoints.Binary

/-!
# Changes of coordinates of binary forms
-/

noncomputable section

open Finset Polynomial

namespace SphericalPoints

variable {K : Type*} [Field K] {n : ℕ} {f : K[X]}

lemma hom_eval (hf : f.natDegree ≤ n) (t : K) :
    hom n f (1,t) = eval t f := by
  rw [hom, eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  simp

lemma hom_chart (hf : f.natDegree ≤ n) {x y : K} (hx : x ≠ 0) :
    hom n f (x,y) = x^n * eval (y/x) f := by
  rw [← hom_eval hf, ← hom_smul]
  simp [mul_div_cancel₀ _ hx]

lemma hom_slice (n : ℕ) (f : K[X]) (u v z : K × K) :
    hom n (slice n f u v) z = hom n f (act u v z) := by
  rcases z with ⟨x,y⟩
  by_cases hx : x = 0
  · subst x
    have hz : ((0:K),y) = (y*0,y*1) := by simp
    rw [hz, hom_smul n _ (0,1), hom_right, slice_top, ← hom_smul n f v y]
    simp [act]
  · rw [hom_chart (slice_degree ..) hx, eval_slice, ← hom_smul]
    congr 1
    ext <;> simp only [act, one_mul, mul_add, ← mul_assoc, mul_div_cancel₀ _ hx]

variable [Infinite K]

lemma slice_act (n : ℕ) (f : K[X]) (u v x y : K × K) :
    slice n (slice n f u v) x y = slice n f (act u v x) (act u v y) := by
  apply eq_of_infinite_eval_eq
  exact Set.infinite_univ.mono fun t _ => by
    change eval t _ = eval t _
    rw [eval_slice, hom_slice, eval_slice, act_assoc]

lemma slice_base (hf : f.natDegree ≤ n) : slice n f (1,0) (0,1) = f := by
  apply eq_of_infinite_eval_eq
  exact Set.infinite_univ.mono fun t _ => by
    change eval t _ = eval t _
    rw [eval_slice, show act ((1:K),0) (0,1) (1,t) = (1,t) by simp [act], hom_eval hf]

lemma slice_eq_of_hom {g : K[X]} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (h : ∀ x, hom n f x = hom n g x) : f = g := by
  apply eq_of_infinite_eval_eq
  exact Set.infinite_univ.mono fun t _ => by
    change eval t _ = eval t _
    rw [← hom_eval hf, ← hom_eval hg, h]

lemma eq_of_line {u v : K × K} (h : det u v ≠ 0) {f g : K[X]}
    (he : ∀ t, u.1+t*v.1 ≠ 0 → eval t f = eval t g) : f = g := by
  apply eq_of_infinite_eval_eq
  by_cases hv : v.1 = 0
  · have hu : u.1 ≠ 0 := by
      intro hu
      exact h (by simp [det,hu,hv])
    exact Set.infinite_univ.mono fun t _ => he t (by simpa [hv])
  · apply (Set.infinite_univ.sdiff (Set.finite_singleton (-u.1/v.1))).mono
    intro t ht
    apply he
    intro hx
    apply ht.2
    exact (eq_div_iff hv).mpr (by linear_combination hx)

end SphericalPoints
