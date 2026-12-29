module

public import TruthMines.Results.OptimalMatrixOrbitDimension.ProjectorShell
public import TruthMines.Results.OptimalMatrixOrbitDimension.FiniteFrameControl

/-! # The energy of signed Hermitian-projector differences survives a near-optimal map -/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {F : RowSpace 𝕜 n → Coordinates m}

theorem RowBounds.difference_energy {t s : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht6 : t^6≤1/16) (hs : 0≤s)
    (u v : ι → RowSpace 𝕜 n) (hu : ∀ i, ‖u i‖=1) (hv : ∀ i, ‖v i‖=1)
    (x : ι → ℝ) :
    let g := fun i => F ((s:𝕜) • u i)-F ((s:𝕜) • v i)
    let p := fun i => rowProjector (u i)-rowProjector (v i)
    s^2 * ‖∑ i, x i • p i‖^2 ≤
      2*‖∑ i, x i • g i‖^2 + 512*s^2*t^6*(∑ i, |x i|)^2 := by
  classical
  let labels : ι ⊕ ι → RowSpace 𝕜 n := Sum.elim u v
  let weights : ι ⊕ ι → ℝ := Sum.elim x (fun i => -x i)
  let Y := fun a : RowSpace 𝕜 n => F ((s:𝕜) • a)
  let P := fun a : RowSpace 𝕜 n => (s/Real.sqrt 2) • rowProjector a
  have hz : ∑ i, weights i=0 := by
    simp [weights,Fintype.sum_sum_type,Finset.sum_neg_distrib]
  have hn (i : ι ⊕ ι) : ‖labels i‖=1 := by
    cases i with
    | inl i => exact hu i
    | inr i => exact hv i
  have he := affine_energy_upper (fun i => Y (labels i)) (fun i => P (labels i)) weights hz
    (fun i j => (abs_sub_comm _ _).trans_le (h.shell_scaled ht ht6 s hs _ _ (hn i) (hn j)))
  have hl : (∑ i, |weights i|)=2*(∑ i, |x i|) := by
    simp [weights,Fintype.sum_sum_type,two_mul]
  rw [hl] at he
  have he' : 2*‖∑ i, x i • (P (u i)-P (v i))‖^2 -
      2*‖∑ i, x i • (Y (u i)-Y (v i))‖^2 ≤
        128*s^2*t^6*(2*(∑ i, |x i|))^2 := by
    simpa only [weights,labels,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,neg_smul,
      smul_sub,Finset.sum_sub_distrib,Finset.sum_neg_distrib,sub_eq_add_neg,smul_add,
      smul_neg,Finset.sum_add_distrib] using he
  have hscale : (∑ i, x i • (P (u i)-P (v i))) =
      (s/Real.sqrt 2) • (∑ i, x i • (rowProjector (u i)-rowProjector (v i))) := by
    dsimp only [P]; rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← smul_sub,smul_comm]
  rw [hscale,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,div_pow,
    Real.sq_sqrt (by norm_num)] at he'
  dsimp only [Y] at he'
  dsimp only
  nlinarith only [he']

end TruthMines.Results.OptimalMatrixOrbitDimension
