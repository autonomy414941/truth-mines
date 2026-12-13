import TruthMines.CubicSurfaces.Cone
import TruthMines.CubicSurfaces.Scarcity

/-! # Finding a nonzero equation of smaller degree -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

lemma derivative_exists {p : Curve} (hp : p ≠ 0) {x : Plane} (hx : eval x p = 0) :
    ∃ i : Fin 2, pderiv i p ≠ 0 := by
  by_contra! h
  have he : p = C (p.coeff 0) := by
    refine MvPolynomial.ext _ _ fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! e
      exact hm (Finsupp.ext e)
    have hl : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
    let k := m - Finsupp.single i 1
    have hg := coeff_pderiv (i := i) p k
    rw [h,tsub_add_cancel_of_le hl] at hg
    have hn : (k i : ℚ) + 1 ≠ 0 := by positivity
    have hz : (0 : ℚ) = p.coeff m * (k i + 1) := hg
    have hz' := (mul_eq_zero.mp hz.symm).resolve_right hn
    simp [hz',coeff_C,Ne.symm hm]
  rw [he,eval_C] at hx
  exact hp (he.trans (by rw [hx,map_zero]))

lemma degree_derivative {p : Curve} {n : ℕ} (h : p.totalDegree ≤ n) (i : Fin 2) :
    (pderiv i p).totalDegree ≤ n-1 := by
  unfold totalDegree
  refine Finset.sup_le_iff.mpr fun m hm => ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hg := (le_totalDegree (p := p) (s := m + Finsupp.single i 1)
    (mem_support_iff.mpr (left_ne_zero_of_mul hne))).trans h
  change Finsupp.degree m ≤ n-1
  change Finsupp.degree (m+Finsupp.single i 1) ≤ n at hg
  rw [map_add,Finsupp.degree_single] at hg
  omega

lemma degree_excludes {p g : Curve} (hg : g ≠ 0) (hd : g.totalDegree < p.totalDegree) :
    ¬ p ∣ g := by
  rintro ⟨f,rfl⟩
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)] at hd
  omega

lemma support_size {p : Curve} {d : ℕ} (hd : p.totalDegree ≤ d) :
    #p.support ≤ (d+1)^2 := by
  have h : p.support ⊆ (univ : Finset (Grid d)).image powerIndex := by
    intro m hm
    obtain ⟨a,rfl⟩ := grid_covers hd hm
    exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
  simpa [Grid,Fintype.card_fun] using (card_le_card h).trans card_image_le

end CubicSurfaces
