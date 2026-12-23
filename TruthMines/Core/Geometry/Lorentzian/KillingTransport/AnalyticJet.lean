module

public import TruthMines.Core.Geometry.Lorentzian.AffineGermRigidity
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Local uniqueness of a finite coordinate jet system
The estimates turn a basis-component differential bound into the
existing local zero-germ theorem. No geometric equation is assumed here;
the application proves that bound from actual connection and curvature
coefficients.
-/
@[expose] public noncomputable section
open Filter Set
open scoped Topology
namespace TruthMines.Core.Geometry.Lorentzian.KillingTransport
variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

private theorem norm_clm_of_basis_components (b : Module.Basis ι ℝ E)
    (T : E →L[ℝ] (κ → ℝ)) {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ i j, ‖T (b i) j‖ ≤ N) :
    ‖T‖ ≤ (∑ i, ‖(b.coord i).toContinuousLinearMap‖) * N := by
  classical
  have hsum : 0 ≤ ∑ i, ‖(b.coord i).toContinuousLinearMap‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  apply T.opNorm_le_bound (mul_nonneg hsum hN)
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hsum hN) (norm_nonneg v))).2
  intro j
  have he : T v j = ∑ i, b.coord i v * T (b i) j := by
    calc
      T v j = T (∑ i, b.repr v i • b i) j :=
        congrArg (fun w => T w j) (b.sum_repr v).symm
      _ = _ := by
        simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Module.Basis.coord_apply]
  rw [he]
  calc
    ‖∑ i, b.coord i v * T (b i) j‖ ≤ ∑ i, ‖b.coord i v * T (b i) j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, (‖(b.coord i).toContinuousLinearMap‖ * ‖v‖) * N := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul ((b.coord i).toContinuousLinearMap.le_opNorm v)
        (h i j) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ i, ‖(b.coord i).toContinuousLinearMap‖) * N * ‖v‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring

/-- A finite real-coordinate first-order homogeneous bound on an actual
map forces its vanishing on a neighborhood of any zero initial value.
The upper bound on all basis derivatives suffices; it is not necessary
to construct a separate global ODE flow. -/
theorem zero_germ_of_basis_component_bound (b : Module.Basis ι ℝ E)
    {p : E} {J : E → κ → ℝ} (hp : J p = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ J x ∧
      ∀ i j, ‖fderiv ℝ J x (b i) j‖ ≤ C * ‖J x‖) :
    J =ᶠ[𝓝 p] 0 := by
  classical
  let B := ∑ i, ‖(b.coord i).toContinuousLinearMap‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => norm_nonneg _
  apply AffineGerm.zero_germ_of_derivative_bound (K := B * C) (mul_nonneg hB hC) hp
  filter_upwards [h] with x hx
  refine ⟨hx.1, ?_⟩
  have e := norm_clm_of_basis_components b (fderiv ℝ J x)
    (mul_nonneg hC (norm_nonneg _)) hx.2
  simpa [B, mul_assoc] using e

abbrev JetIndex (ι : Type*) := ι ⊕ (ι × ι)

def jetRate (Γ : ι → ι → ι → ℝ) (R : ι → ι → ι → ι → ℝ)
    (H : JetIndex ι → ℝ) (k : ι) : JetIndex ι → ℝ
  | Sum.inl i => H (.inr (i,k)) - ∑ m, H (.inl m) * Γ i m k
  | Sum.inr (i,j) => (∑ m, Γ m j k * H (.inr (i,m))) +
      (∑ m, H (.inl m) * R i j m k) -
      (∑ m, H (.inr (m,j)) * Γ i m k)

private theorem norm_sum_products_le {f g : ι → ℝ} {C N : ℝ}
    (hC : 0 ≤ C) (_hN : 0 ≤ N) (hf : ∀ i, ‖f i‖ ≤ C) (hg : ∀ i, ‖g i‖ ≤ N) :
    ‖∑ i, f i * g i‖ ≤ (Fintype.card ι : ℝ) * C * N := by
  calc
    ‖∑ i, f i * g i‖ ≤ ∑ i, ‖f i * g i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, C * N := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (hf i) (hg i) (norm_nonneg _) hC
    _ = _ := by simp [mul_assoc]

/-- Every component of the homogeneous jet rate is bounded by a fixed
multiple of the finite jet norm when the connection and curvature
coefficients are uniformly bounded. -/
theorem norm_jetRate_le (Γ : ι → ι → ι → ℝ) (R : ι → ι → ι → ι → ℝ)
    (H : JetIndex ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hΓ : ∀ i j k, ‖Γ i j k‖ ≤ B)
    (hR : ∀ i j m k, ‖R i j m k‖ ≤ B) (k : ι) (a : JetIndex ι) :
    ‖jetRate Γ R H k a‖ ≤
      (1 + 3 * (Fintype.card ι : ℝ) * B) * ‖H‖ := by
  classical
  have hn : 0 ≤ ‖H‖ := norm_nonneg _
  have hcard : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have pos : 0 ≤ (Fintype.card ι : ℝ) * B * ‖H‖ := by positivity
  rcases a with i | ⟨i,j⟩
  · have e := norm_sum_products_le hn hB (fun m => norm_le_pi_norm H (.inl m))
      (fun m => hΓ i m k)
    change ‖H (.inr (i,k)) - ∑ m, H (.inl m) * Γ i m k‖ ≤ _
    have q := norm_sub_le (H (.inr (i,k))) (∑ m, H (.inl m) * Γ i m k)
    nlinarith [norm_le_pi_norm H (.inr (i,k))]
  · have e₁ := norm_sum_products_le hB hn (fun m => hΓ m j k)
      (fun m => norm_le_pi_norm H (.inr (i,m)))
    have e₂ := norm_sum_products_le hn hB (fun m => norm_le_pi_norm H (.inl m))
      (fun m => hR i j m k)
    have e₃ := norm_sum_products_le hn hB (fun m => norm_le_pi_norm H (.inr (m,j)))
      (fun m => hΓ i m k)
    change ‖(∑ m, Γ m j k * H (.inr (i,m))) + (∑ m, H (.inl m) * R i j m k) -
      (∑ m, H (.inr (m,j)) * Γ i m k)‖ ≤ _
    have q₁ := norm_sub_le ((∑ m, Γ m j k * H (.inr (i,m))) + (∑ m, H (.inl m) * R i j m k))
      (∑ m, H (.inr (m,j)) * Γ i m k)
    have q₂ := norm_add_le (∑ m, Γ m j k * H (.inr (i,m))) (∑ m, H (.inl m) * R i j m k)
    nlinarith

end TruthMines.Core.Geometry.Lorentzian.KillingTransport
