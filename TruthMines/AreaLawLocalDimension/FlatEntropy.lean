module

public import TruthMines.Core.InformationTheory.Quantum.SchmidtDecomposition

/-!
# Entropy of a flat Schmidt spectrum

A bipartite vector of constant modulus on the pairs `(u, v)` with `A u = B v`, where all fibres of
`A` and all fibres of `B` have constant size, has a flat Schmidt spectrum on as many values as
there are labels.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace TruthMines.AreaLawLocalDimension

open Core.InformationTheory.Quantum

/-- A state proportional to a projection has the entropy of its only nonzero eigenvalue. -/
theorem entropy_of_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) (κ : ℝ)
    (h : ρ.mat * ρ.mat = (κ : ℂ) • ρ.mat) : ρ.vonNeumannEntropy = -Real.log κ := by
  have hev : ∀ i, ρ.isHermitian.eigenvalues i = 0 ∨ ρ.isHermitian.eigenvalues i = κ := by
    intro i
    set l := ρ.isHermitian.eigenvalues i with hl
    set v := ρ.isHermitian.eigenvectorBasis i with hv
    have h1 : ρ.mat *ᵥ ⇑v = (l : ℂ) • ⇑v := by
      have := ρ.isHermitian.mulVec_eigenvectorBasis i
      rw [← hl, ← hv] at this
      rw [this]
      ext x
      simp
    have h2 : ((l : ℂ) * l) • ⇑v = ((κ : ℂ) * l) • ⇑v := by
      have h3 : (ρ.mat * ρ.mat) *ᵥ ⇑v = ((κ : ℂ) • ρ.mat) *ᵥ ⇑v := by rw [h]
      rwa [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, Matrix.smul_mulVec, h1,
        smul_smul] at h3
    have hne : ⇑v ≠ (0 : ι → ℂ) := by
      intro h0
      have h4 : v = 0 := by ext x; simpa using congrFun h0 x
      have h5 := ρ.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [← hv, h4, norm_zero] at h5
      exact zero_ne_one h5
    have h6 : (l : ℂ) * l = (κ : ℂ) * l := smul_left_injective ℂ hne h2
    have h7 : l * l = κ * l := by exact_mod_cast h6
    rcases eq_or_ne l 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_right_cancel₀ h0 h7)
  rw [ρ.vonNeumannEntropy_eq_sum_negMulLog]
  have h1 : ∀ i, Real.negMulLog (ρ.isHermitian.eigenvalues i) =
      -Real.log κ * ρ.isHermitian.eigenvalues i := by
    intro i
    rcases hev i with h0 | h0 <;> rw [h0, Real.negMulLog] <;> ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ρ.sum_eigenvalues_eq_one, mul_one]

variable {U V K : Type*} [Fintype U] [DecidableEq U] [Fintype V] [Fintype K] [DecidableEq K]

/-- **Entropy of a flat Schmidt spectrum.** -/
theorem entropy_flat {ψ : U × V → ℂ} (hψ : ∑ p, ‖ψ p‖ ^ 2 = 1) (A : U → K) (B : V → K)
    (α : U → ℂ) (β : V → ℂ) (c : ℂ) (hα : ∀ u, ‖α u‖ = 1) (hβ : ∀ v, ‖β v‖ = 1)
    (h : ∀ u v, ψ (u, v) = if A u = B v then c * α u * β v else 0) (NL NR : ℕ)
    (hA : ∀ k, (Finset.univ.filter fun u => A u = k).card = NL)
    (hB : ∀ k, (Finset.univ.filter fun v => B v = k).card = NR) :
    (DensityMatrix.pureVec hψ).marginalLeft.vonNeumannEntropy = Real.log (Fintype.card K) := by
  set ρ := (DensityMatrix.pureVec hψ).marginalLeft with hρ
  have hunit : ∀ z : ℂ, ‖z‖ = 1 → z * conj z = 1 := by
    intro z hz
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  set κ : ℝ := ‖c‖ ^ 2 * NR with hκ
  have hentry : ∀ u u', ρ.mat u u' = if A u = A u' then (κ : ℂ) * (α u * conj (α u')) else 0 := by
    intro u u'
    rw [hρ, DensityMatrix.marginalLeft_pureVec, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, coeffMatrix_apply, h]
    by_cases huu : A u = A u'
    · rw [ite_eq_left huu]
      have h1 : ∀ v, (if A u = B v then c * α u * β v else 0) *
          star (if A u' = B v then c * α u' * β v else 0) =
          if B v = A u then (c * conj c) * (α u * conj (α u')) else 0 := by
        intro v
        rw [← huu]
        by_cases hv : A u = B v
        · simp only [hv, ite_true, Complex.star_def, map_mul]
          linear_combination (c * conj c * (α u * conj (α u'))) * hunit _ (hβ v)
        · simp [hv, Ne.symm hv]
      rw [Finset.sum_congr rfl fun v _ => h1 v, ← Finset.sum_filter, Finset.sum_const, hB,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, hκ, nsmul_eq_mul]
      push_cast
      ring
    · rw [ite_eq_right huu]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : A u = B v
      · have : A u' ≠ B v := fun h' => huu (hv.trans h'.symm)
        simp [this]
      · simp [hv]
  have hcardU : (Fintype.card U : ℝ) = Fintype.card K * NL := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset U))
      (t := (Finset.univ : Finset K)) (f := A) fun _ _ => Finset.mem_univ _
    rw [Finset.sum_congr rfl fun k _ => hA k, Finset.sum_const, Finset.card_univ, Finset.card_univ,
      smul_eq_mul] at h1
    exact_mod_cast h1
  have htr : κ * (Fintype.card K * NL) = 1 := by
    have h1 := ρ.trace_one
    rw [Matrix.trace] at h1
    have h2 : ∀ u, Matrix.diag ρ.mat u = (κ : ℂ) := by
      intro u
      rw [Matrix.diag_apply, hentry, ite_eq_left rfl, hunit _ (hα u), mul_one]
    rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h1
    rw [← hcardU, mul_comm]
    exact_mod_cast h1
  have hK : (0 : ℝ) < Fintype.card K := by
    rcases (Nat.cast_nonneg (Fintype.card K) : (0 : ℝ) ≤ _).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at htr; simp at htr
  have hflat : κ * NL = (Fintype.card K : ℝ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← htr]; ring
  have hsq : ρ.mat * ρ.mat = (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) • ρ.mat := by
    ext u u'
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [hentry]
    by_cases huu : A u = A u'
    · rw [ite_eq_left huu]
      have h1 : ∀ x, (if A u = A x then (κ : ℂ) * (α u * conj (α x)) else 0) *
          (if A x = A u' then (κ : ℂ) * (α x * conj (α u')) else 0) =
          if A x = A u then (κ : ℂ) * κ * (α u * conj (α u')) else 0 := by
        intro x
        by_cases hx : A x = A u
        · rw [ite_eq_left hx.symm, ite_eq_left (hx.trans huu), ite_eq_left hx]
          linear_combination ((κ : ℂ) * κ * (α u * conj (α u'))) * hunit _ (hα x)
        · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx, zero_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.sum_filter, Finset.sum_const, hA,
        nsmul_eq_mul, ← hflat]
      push_cast
      ring
    · rw [ite_eq_right huu, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : A u = A x
      · rw [ite_eq_right (fun h' => huu (hx.trans h')), mul_zero]
      · rw [ite_eq_right hx, zero_mul]
  rw [entropy_of_mul_self ρ _ hsq, Real.log_inv, neg_neg]

/-- Fibres of a map that intertwines invertible maps with translations have equal size. -/
theorem card_fiber_eq {X G : Type*} [Fintype X] [AddCommGroup G] [DecidableEq G] (F : X → G)
    (S : G → X → X) (hF : ∀ k x, F (S k x) = F x + k) (hS : ∀ k x, S (-k) (S k x) = x) (k : G) :
    (Finset.univ.filter fun x => F x = k).card = (Finset.univ.filter fun x => F x = 0).card := by
  refine Finset.card_nbij' (S (-k)) (S k) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => ?_)
    fun x _ => hS k x
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hF, hx, add_neg_cancel]
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hF, hx, zero_add]
  · have := hS (-k) x
    rwa [neg_neg] at this

end TruthMines.AreaLawLocalDimension
