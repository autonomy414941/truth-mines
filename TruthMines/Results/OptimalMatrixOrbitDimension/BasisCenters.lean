module

public import TruthMines.Results.OptimalMatrixOrbitDimension.PairRadialTests
public import TruthMines.Results.OptimalMatrixOrbitDimension.SimplexVariance

/-! # Basis-independent centers and centered shell radii -/

@[expose] public section

open WithLp
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {F : RowSpace 𝕜 n → Coordinates m}

abbrev RowBasis (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := OrthonormalBasis (Fin n) 𝕜 (RowSpace 𝕜 n)

theorem basis_sum_projector (b : RowBasis 𝕜 n) (p : Fin n × Fin n) :
    (∑ i, rowProjector (b i)) p = if p.1=p.2 then 1 else 0 := by
  classical
  obtain ⟨j,k⟩ := p
  have h := b.sum_inner_mul_inner (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,map_one,one_mul,
    PiLp.single_apply] at h
  simp only [WithLp.ofLp_sum,Finset.sum_apply,rowProjector]
  by_cases he : j=k <;> simpa [he,eq_comm,mul_comm] using h

theorem basis_through_unit [NeZero n] (u : RowSpace 𝕜 n) (hu : ‖u‖=1) :
    ∃ b : RowBasis 𝕜 n, b 0 = u := by
  classical
  let S : Set (Fin n) := {0}
  have hs : Orthonormal 𝕜 (S.domRestrict (fun _ => u)) := by
    dsimp [S]; apply orthonormal_subsingleton_iff.mpr; intro _; exact hu
  obtain ⟨b,hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  exact ⟨b,hb 0 (by simp [S])⟩

noncomputable def basisCenter (F : RowSpace 𝕜 n → Coordinates m) (b : RowBasis 𝕜 n) (s : ℝ) :
    Coordinates m := meanPoint (fun i => atRadius F s (b i))

theorem RowBounds.basis_centers_close [NeZero n] {t s : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht6 : t^6≤1/16) (hs : 0≤s) (b c : RowBasis 𝕜 n) :
    ‖basisCenter F b s-basisCenter F c s‖ ≤ 16*s*t^3 := by
  classical
  let u : Fin n ⊕ Fin n → RowSpace 𝕜 n := Sum.elim b c
  let weights : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hu (i) : ‖u i‖=1 := by
    cases i with
    | inl i => exact b.orthonormal.norm_eq_one i
    | inr i => exact c.orthonormal.norm_eq_one i
  have hz : ∑ i, weights i = 0 := by simp [weights,Fintype.sum_sum_type]
  have hh : ∑ i, weights i • rowProjector (u i) = 0 := by
    simp [weights,u,Fintype.sum_sum_type,Finset.sum_neg_distrib]
    ext p; simp only [PiLp.add_apply,PiLp.neg_apply,PiLp.zero_apply,basis_sum_projector]; ring
  have h' := h.projector_relation ht ht6 s hs u hu weights hz hh
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [weights,u,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,one_smul,neg_one_smul,
    Finset.sum_neg_distrib,abs_neg,abs_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h'
  change ‖(Fintype.card (Fin n):ℝ)⁻¹ • _ - (Fintype.card (Fin n):ℝ)⁻¹ • _‖ ≤ _
  rw [Fintype.card_fin,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    ← div_eq_inv_mul,div_le_iff₀ hn]
  change ‖(∑ i, F ((s:𝕜) • b i))-(∑ i, F ((s:𝕜) • c i))‖ ≤ 16*s*t^3*(n:ℝ)
  rw [sub_eq_add_neg]
  exact h'.trans (le_of_eq (by ring))

theorem RowBounds.basis_squares {t s : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht6 : t^6≤1/16) (hs : 0≤s) (b : RowBasis 𝕜 n) (i j : Fin n) :
    |‖atRadius F s (b i)-atRadius F s (b j)‖^2-(if i=j then 0 else s^2)| ≤ 128*s^2*t^6 := by
  by_cases hij : i=j
  · subst j; simp; positivity
  have h0 : ⟪b i,b j⟫_𝕜=0 := b.orthonormal.2 hij
  have h' := h.shell_scaled ht ht6 s hs _ _ (b.orthonormal.norm_eq_one i) (b.orthonormal.norm_eq_one j)
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow,unitProjector_sub_sq _ _ (b.orthonormal.norm_eq_one i) (b.orthonormal.norm_eq_one j),
    h0,norm_zero,div_pow,Real.sq_sqrt (by norm_num)] at h'
  dsimp only [atRadius]; simp only [hij,ite_false]; convert h' using 1; norm_num

end TruthMines.Results.OptimalMatrixOrbitDimension
