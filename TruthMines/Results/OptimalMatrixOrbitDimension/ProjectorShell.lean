module

public import TruthMines.Results.OptimalMatrixOrbitDimension.AllShellDistances
public import TruthMines.Results.OptimalMatrixOrbitDimension.ZeroSumDistances

/-! # The approximate Veronese model and stability of its affine relations -/

@[expose] public section

open Real WithLp
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {F : RowSpace 𝕜 n → Coordinates m}

abbrev SquareSpace (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := EuclideanSpace 𝕜 (Fin n × Fin n)

/-- The flattened, genuine row Gram matrix x* x. -/
noncomputable def rowProjector (x : RowSpace 𝕜 n) : SquareSpace 𝕜 n :=
  toLp 2 fun ij => conj (x ij.1) * x ij.2

theorem rowProjector_inner (x y : RowSpace 𝕜 n) :
    ⟪rowProjector x,rowProjector y⟫_𝕜 = (‖⟪x,y⟫_𝕜‖ : 𝕜)^2 := by
  rw [← RCLike.conj_mul]
  simp only [PiLp.inner_apply,RCLike.inner_apply',rowProjector,
    map_sum,map_mul,RCLike.conj_conj, Finset.sum_mul,Finset.mul_sum,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem rowProjector_norm (x : RowSpace 𝕜 n) : ‖rowProjector x‖ = ‖x‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  have h := rowProjector_inner x x
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg x),← RCLike.ofReal_pow,← RCLike.ofReal_pow] at h
  exact RCLike.ofReal_injective h

theorem unitProjector_sub_sq (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ‖rowProjector x-rowProjector y‖^2 = 2*(1-‖⟪x,y⟫_𝕜‖^2) := by
  rw [norm_sub_sq (𝕜 := 𝕜),rowProjector_norm,rowProjector_norm,rowProjector_inner,hx,hy,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]
  ring

theorem RowBounds.shell_scaled {t : ℝ} (h : RowBounds F ((t^6)^3)) (ht : 0<t)
    (ht' : t^6 ≤ 1/16) (s : ℝ) (hs : 0 ≤ s) (x y : RowSpace 𝕜 n)
    (hx : ‖x‖=1) (hy : ‖y‖=1) :
    |dist (F ((s:𝕜) • x)) (F ((s:𝕜) • y))^2 -
      dist ((s/sqrt 2) • rowProjector x) ((s/sqrt 2) • rowProjector y)^2|
      ≤ 128*s^2*t^6 := by
  rcases hs.eq_or_lt with rfl|hs
  · simp
  have hp := (h.rescale hs).shell_distance (by positivity) ht' x y hx hy
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le)] at hp
  have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg s)
  rw [← abs_of_nonneg (sq_nonneg s), ← abs_mul] at hp'
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    mul_pow,unitProjector_sub_sq x y hx hy]
  have hs' : (s/sqrt 2)^2 = s^2/2 := by rw [div_pow,Real.sq_sqrt (by norm_num)]
  rw [hs']
  have he : s^2*((s⁻¹*‖F ((s:𝕜) • x)-F ((s:𝕜) • y)‖)^2-(1-‖⟪x,y⟫_𝕜‖^2)) =
      ‖F ((s:𝕜) • x)-F ((s:𝕜) • y)‖^2-s^2/2*(2*(1-‖⟪x,y⟫_𝕜‖^2)) := by
    field_simp
  rw [he,abs_of_nonneg (sq_nonneg s)] at hp'
  exact hp'.trans (le_of_eq (by ring))

theorem RowBounds.projector_relation {ι : Type*} [Fintype ι] {t : ℝ}
    (h : RowBounds F ((t^6)^3)) (ht : 0<t) (ht' : t^6 ≤ 1/16) (s : ℝ) (hs : 0≤s)
    (v : ι → RowSpace 𝕜 n) (hv : ∀ i, ‖v i‖=1) (c : ι → ℝ) (hc : ∑ i, c i = 0)
    (hrel : ∑ i, c i • rowProjector (v i) = 0) :
    ‖∑ i, c i • F ((s:𝕜) • v i)‖ ≤ 8*(∑ i, |c i|)*s*t^3 := by
  have he : ∑ i, c i • ((s/sqrt 2) • rowProjector (v i)) = 0 := by
    simp_rw [smul_comm (c _) (s/sqrt 2)]
    rw [← Finset.smul_sum,hrel,smul_zero]
  have hh := short_affine_relation (fun i => (s/sqrt 2) • rowProjector (v i))
    (fun i => F ((s:𝕜) • v i)) c hc he (by positivity : 0 ≤ 128*s^2*t^6)
    (fun i j => h.shell_scaled ht ht' s hs _ _ (hv i) (hv j))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [hh]

end TruthMines.Results.OptimalMatrixOrbitDimension
