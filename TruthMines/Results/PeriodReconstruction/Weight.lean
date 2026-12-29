module

public import TruthMines.Results.PeriodReconstruction.Statement
public import TruthMines.Results.PeriodReconstruction.Apolar

/-! The two determinants force equality of the two weights. -/

public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K]

variable [Fintype σ] [DecidableEq σ]
variable {I : Ideal (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₗ[K] K} {N d : ℕ}

/-- No degree-sum assumption on the given list of generators is needed. -/
theorem jac_bound (h : AtDegree φ N) (ha : Apolar I φ)
    (g : σ → MvPolynomial σ K) (e : σ → ℕ) (he : ∀ i, 0 < e i)
    (hg : ∀ i, (g i).IsHomogeneous (e i)) (hj : (jac g).det ∉ I) :
    ∑ i, e i ≤ N + Fintype.card σ := by
  by_contra! hh
  apply hj
  rw [det_apply']
  refine Ideal.sum_mem _ fun τ _ => ?_
  apply Ideal.mul_mem_left
  apply (ha _).mpr
  apply h.high_left (IsHomogeneous.prod _ _ (fun i => e (τ i) - 1)
    (fun i _ => (hg (τ i)).pderiv))
  have hs : (∑ i, (e (τ i) - 1)) + Fintype.card σ = ∑ i, e i := by
    calc
      _ = (∑ i, (e (τ i) - 1)) + ∑ _ : σ, (1 : ℕ) := by simp
      _ = ∑ i, e (τ i) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => Nat.sub_add_cancel (he (τ i))
      _ = _ := Equiv.sum_comp τ e
  omega

omit [DecidableEq σ] in
private theorem sum_weight (e : σ → ℕ) (τ : Equiv.Perm σ)
    (h : ∀ i, d ≤ e (τ i) + e i) :
    (∑ i, (e (τ i) + e i - d)) + Fintype.card σ * d = 2 * ∑ i, e i := by
  calc
    _ = (∑ i, (e (τ i) + e i - d)) + ∑ _ : σ, d := by simp
    _ = ∑ i, (e (τ i) + e i) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)
    _ = _ := by rw [sum_add_distrib, Equiv.sum_comp τ e, two_mul]

/-- A polynomial matrix with nonzero determinant whose active
permutation products have degree zero has unit determinant. -/
theorem detUnit (H : Matrix σ σ (MvPolynomial σ K)) (hn : H.det ≠ 0)
    (term : ∀ τ : Equiv.Perm σ, (∏ i, H (τ i) i) ≠ 0 →
      (∏ i, H (τ i) i).IsHomogeneous 0) : IsUnit H.det := by
  have hc : H.det.IsHomogeneous 0 := by
    rw [det_apply']
    apply IsHomogeneous.sum
    intro τ _
    by_cases hz : (∏ i, H (τ i) i) = 0
    · rw [hz, mul_zero]
      exact isHomogeneous_zero _ _ _
    · have hmul := (term τ hz).C_mul ((Equiv.Perm.sign τ : ℤ) : K)
      rw [map_intCast] at hmul
      exact hmul
  have ht := (totalDegree_zero_iff_isHomogeneous σ).mpr hc
  have hC := totalDegree_eq_zero_iff_eq_C.mp ht
  have hx : H.det.coeff 0 ≠ 0 := by
    intro hz
    apply hn
    rw [hC, hz, map_zero]
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hx).map C

/-- Every nonzero permutation term forces equality and is constant. -/
theorem weight (e : σ → ℕ) (H : Matrix σ σ (MvPolynomial σ K))
    (hb : ∑ i, e i ≤ N + Fintype.card σ)
    (hr : 2 * (N + Fintype.card σ) ≤ Fintype.card σ * d)
    (hh : ∀ i j, H i j ≠ 0 → d ≤ e i + e j ∧ (H i j).IsHomogeneous (e i + e j - d))
    (hn : H.det ≠ 0) :
    2 * (N + Fintype.card σ) = Fintype.card σ * d ∧ IsUnit H.det ∧
    2 * (∑ i, e i) = Fintype.card σ * d ∧
    ∃ τ : Equiv.Perm σ, ∀ i, d ≤ e (τ i) + e i := by
  have term (τ : Equiv.Perm σ) (hnz : (∏ i, H (τ i) i) ≠ 0) :
      2 * (N + Fintype.card σ) = Fintype.card σ * d ∧
      (∏ i, H (τ i) i).IsHomogeneous 0 := by
    have hs (i : σ) := hh (τ i) i (fun he => hnz (prod_eq_zero (mem_univ i) he))
    have hi := sum_weight e τ (fun i => (hs i).1)
    refine ⟨by omega, ?_⟩
    have hh' := IsHomogeneous.prod univ (fun i => H (τ i) i)
      (fun i => e (τ i) + e i - d) (fun i _ => (hs i).2)
    rwa [show (∑ i, (e (τ i) + e i - d)) = 0 by omega] at hh'
  obtain ⟨τ, hnz⟩ : ∃ τ : Equiv.Perm σ, (∏ i, H (τ i) i) ≠ 0 := by
    by_contra! hh'
    apply hn
    rw [det_apply']
    simp only [hh', mul_zero, sum_const_zero]
  have hτ (i : σ) : d ≤ e (τ i) + e i :=
    (hh (τ i) i (fun he => hnz (prod_eq_zero (mem_univ i) he))).1
  have hi := sum_weight e τ hτ
  exact ⟨(term τ hnz).1, detUnit H hn (fun ρ hz => (term ρ hz).2),
    by omega, τ, hτ⟩

end TruthMines.Results.PeriodReconstruction
