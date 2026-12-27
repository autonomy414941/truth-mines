module

public import TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelBundle
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The second-order obstruction for the PPAV theta-kernel bundle

The determinant trivialization and the scalar untwisting step use the actual kernel
frames and the two automorphy cocycles constructed in `ThetaKernelBundle`.
-/

@[expose] public section

namespace TruthMines.Results.WeakSemiregularityObstruction

open Complex Set Filter Bundle
open scoped BigOperators ContDiff Manifold Matrix Topology
open TruthMines.Core.Geometry.Hodge

noncomputable section

/-- The determinant of the central kernel transition is the ratio of the
holomorphic augmented-frame determinants. This is the actual determinant
trivialization, not merely the vanishing of the first Chern class. -/
theorem ppavTransitionMat_det_ratio (yi yj y : AbelianCover 3)
    (l : (ppavPeriodData 3).L₀)
    (hi : (ppavAugMatrix yi y).det ≠ 0) :
    (ppavTransitionMat yi yj l y).det =
      (ppavAugMatrix yj (y + l.val)).det / (ppavAugMatrix yi y).det := by
  let A := ppavAugMatrix yi y
  let B := ppavAugMatrix yj (y + l.val)
  let J := ppavJTilde10 l y
  let H := ppavJTilde6 l y
  let Q : Matrix (Fin 10) (Fin 10) ℂ := A.det⁻¹ • A.adjugate
  let T := ppavTransitionMat yi yj l y
  have hAQ : A * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hi,one_smul]
  let M := B * J * Q
  let N := Matrix.reindex ppavAugEquiv.symm ppavAugEquiv.symm M
  have htop : M.submatrix (fun r : Fin 6 => ppavAugEquiv (Sum.inl r)) id =
      H * ((1 : Matrix (Fin 10) (Fin 10) ℂ).submatrix
      (fun r : Fin 6 => ppavAugEquiv (Sum.inl r)) id) := by
    calc
      _ = (ppavG0 (ppavZCoord (y + l.val)) * J) * Q := by
        ext r s
        simp only [M,B,Matrix.submatrix_apply,id_eq,Matrix.mul_apply,ppavAugMatrix_inl]
      _ = (H * ppavG0 (ppavZCoord y)) * Q := by
        rw [ppavG0_intertwine]
      _ = H * ((A * Q).submatrix (fun r : Fin 6 => ppavAugEquiv (Sum.inl r)) id) := by
        rw [Matrix.mul_assoc]
        congr 1
        ext r s
        simp only [A,Matrix.submatrix_apply,id_eq,Matrix.mul_apply,ppavAugMatrix_inl]
      _ = _ := by rw [hAQ]
  have h11 : N.toBlocks₁₁ = H := by
    ext r s
    have h := congrArg (fun D : Matrix (Fin 6) (Fin 10) ℂ =>
      D r (ppavAugEquiv (Sum.inl s))) htop
    change M (ppavAugEquiv (Sum.inl r)) (ppavAugEquiv (Sum.inl s)) = H r s
    simpa only [Matrix.submatrix_apply,id_eq,Matrix.mul_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq,Sum.inl.injEq,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h
  have h12 : N.toBlocks₁₂ = 0 := by
    ext r s
    have h := congrArg (fun D : Matrix (Fin 6) (Fin 10) ℂ =>
      D r (ppavAugEquiv (Sum.inr s))) htop
    change M (ppavAugEquiv (Sum.inl r)) (ppavAugEquiv (Sum.inr s)) = 0
    simpa only [Matrix.submatrix_apply,id_eq,Matrix.mul_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq,Sum.inl_ne_inr,ite_false,mul_zero,Finset.sum_const_zero] using h
  have h22 : N.toBlocks₂₂ = T := by
    ext b a
    change M (ppavAugEquiv (Sum.inr b)) (ppavAugEquiv (Sum.inr a)) = T b a
    simp only [M,B,Q,T,ppavTransitionMat,ppavLocalFrame,Matrix.mul_apply,Matrix.smul_apply,
      smul_eq_mul,ppavAugMatrix_inr,A,J]
  have hdetN : N.det = H.det * T.det := by
    rw [← Matrix.fromBlocks_toBlocks N,h11,h12,h22,Matrix.det_fromBlocks_zero₁₂]
  have hdetM : B.det * J.det * Q.det = H.det * T.det := by
    rw [← hdetN]
    change B.det * J.det * Q.det = (Matrix.reindex ppavAugEquiv.symm ppavAugEquiv.symm M).det
    rw [Matrix.det_reindex_self]
    simp only [M,Matrix.det_mul]
  have hAQdet : A.det * Q.det = 1 := by
    simpa only [Matrix.det_mul,Matrix.det_one] using congrArg Matrix.det hAQ
  have hJdet : J.det = H.det := ppavJTilde10_det_eq_ppavJTilde6_det l y
  have hH : H.det ≠ 0 := by
    intro h
    have hc := congrArg Matrix.det (ppavJTilde6_add l (-l) y)
    rw [Matrix.det_mul,add_neg_cancel,ppavJTilde6_zero,Matrix.det_one] at hc
    change (ppavJTilde6 (-l) (y+l.val)).det * H.det = 1 at hc
    rw [h,mul_zero] at hc
    exact zero_ne_one hc
  rw [hJdet] at hdetM
  have ht : B.det * Q.det = T.det := by
    apply mul_left_cancel₀ hH
    calc
      _ = B.det * H.det * Q.det := by ring
      _ = _ := hdetM
  change T.det = B.det / A.det
  apply (eq_div_iff hi).2
  calc
    _ = B.det * Q.det * A.det := by rw [← ht]
    _ = B.det * (A.det * Q.det) := by ring
    _ = B.det := by rw [hAQdet,mul_one]

/-- The principal inverse fourth root, on the slit plane in particular. -/
def ppavInvFourthRoot (z : ℂ) : ℂ := Complex.exp (-Complex.log z / 4)

theorem ppavInvFourthRoot_ne_zero (z : ℂ) : ppavInvFourthRoot z ≠ 0 :=
  Complex.exp_ne_zero _

@[simp] theorem ppavInvFourthRoot_one : ppavInvFourthRoot 1 = 1 := by
  simp [ppavInvFourthRoot]

theorem ppavInvFourthRoot_pow {z : ℂ} (hz : z ≠ 0) : ppavInvFourthRoot z ^ 4 = z⁻¹ := by
  rw [ppavInvFourthRoot, ← Complex.exp_nat_mul]
  rw [show (4 : ℂ) * (-Complex.log z / 4) = -Complex.log z by ring]
  rw [Complex.exp_neg,Complex.exp_log hz]

theorem contDiffAt_ppavInvFourthRoot {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℂ ∞ ppavInvFourthRoot z := by
  unfold ppavInvFourthRoot
  exact Complex.contDiff_exp.contDiffAt.comp z ((Complex.contDiffAt_log hz).neg.div_const 4)

/-- Determinant-one normalization of an actual complex rank-four transition. -/
def ppavNormalizeTransition (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ppavInvFourthRoot A.det • A

theorem ppavNormalizeTransition_det {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : A.det ≠ 0) :
    (ppavNormalizeTransition A).det = 1 := by
  rw [ppavNormalizeTransition,Matrix.det_smul,Fintype.card_fin,ppavInvFourthRoot_pow hA,
    inv_mul_cancel₀ hA]

/-- The scalar cocycle after the determinant normalization. -/
def ppavNormalizedTwist (A B C : Matrix (Fin 4) (Fin 4) ℂ) (θ : ℂ) : ℂ :=
  ppavInvFourthRoot A.det * ppavInvFourthRoot B.det * θ / ppavInvFourthRoot C.det

theorem ppavNormalizeTransition_comp {A B C : Matrix (Fin 4) (Fin 4) ℂ}
    {θ : ℂ} (h : A * B = θ • C) :
    ppavNormalizeTransition A * ppavNormalizeTransition B =
      ppavNormalizedTwist A B C θ • ppavNormalizeTransition C := by
  unfold ppavNormalizeTransition ppavNormalizedTwist
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,smul_smul,smul_smul]
  congr 1
  field_simp [ppavInvFourthRoot_ne_zero]

theorem ppavNormalizedTwist_pow {A B C : Matrix (Fin 4) (Fin 4) ℂ}
    {θ : ℂ} (h : A * B = θ • C) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (hC : C.det ≠ 0) : ppavNormalizedTwist A B C θ ^ 4 = 1 := by
  have e := congrArg Matrix.det (ppavNormalizeTransition_comp h)
  rw [Matrix.det_mul,Matrix.det_smul,Fintype.card_fin,ppavNormalizeTransition_det hA,
    ppavNormalizeTransition_det hB,ppavNormalizeTransition_det hC,one_mul,mul_one] at e
  exact e.symm

private theorem ppavFourthRoot_mem {z : ℂ} (hz : z ^ 4 = 1) :
    z ∈ ({1,-1,Complex.I,-Complex.I} : Set ℂ) := by
  have h : (z - 1) * (z + 1) * ((z - Complex.I) * (z + Complex.I)) = 0 := by
    calc
      _ = (z^2-1) * (z^2-Complex.I^2) := by ring
      _ = z^4-1 := by rw [Complex.I_sq]; ring
      _ = 0 := by rw [hz,sub_self]
  rcases mul_eq_zero.mp h with h | h <;> rcases mul_eq_zero.mp h with e | e
  · have e' : z = 1 := sub_eq_zero.mp e
    simp [e']
  · have e' : z = -1 := eq_neg_of_add_eq_zero_left e
    simp [e']
  · have e' : z = Complex.I := sub_eq_zero.mp e
    simp [e']
  · have e' : z = -Complex.I := eq_neg_of_add_eq_zero_left e
    simp [e']

/-- On a connected overlap a normalized scalar twist agreeing with the
ordinary central cocycle is identically one. -/
theorem ppavFourthRoot_eq_one_of_preconnected {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) (f : X → ℂ) (hf : ContinuousOn f s)
    (hpow : ∀ x ∈ s, f x ^ 4 = 1) {x₀ : X} (hx₀ : x₀ ∈ s) (h₀ : f x₀ = 1) :
    ∀ x ∈ s, f x = 1 := by
  have hsub : f '' s ⊆ ({1,-1,Complex.I,-Complex.I} : Set ℂ) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ppavFourthRoot_mem (hpow x hx)
  have hfin : (f '' s).Finite := (Set.finite_insert _ (Set.finite_insert _
    (Set.finite_insert _ (Set.finite_singleton _)))).subset hsub
  intro x hx
  by_contra hn
  have hnt : (f '' s).Nontrivial := ⟨f x, ⟨x,hx,rfl⟩,f x₀,⟨x₀,hx₀,rfl⟩,by simpa [h₀] using hn⟩
  exact (hs.image f hf).infinite_of_nontrivial hnt hfin

end
end TruthMines.Results.WeakSemiregularityObstruction
