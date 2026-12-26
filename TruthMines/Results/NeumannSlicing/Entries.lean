module

public import TruthMines.Results.NeumannSlicing.Level

/-!
# Hilbert–Schmidt norm of the transverse potential

The matrix entries of the potential of a piece `S` of the domain are `1 - q·q'` times the
integral over `S` of an exponential with frequency `q' - q`. Bessel's inequality in a box
therefore bounds the trace of the square by the volume of `S` times the largest sum of
`(1 - q·q')²` over pairs with a fixed difference.
-/

open MeasureTheory Finset ComplexConjugate Module
open scoped Real InnerProductSpace

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

open NeumannCount

theorem gram_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] X → ℂ) (hT : ∀ v, MemLp (T v) 2 μ) (v w : V) :
    gram T hT v w = ∫ x, conj (T v x) * T w x ∂μ := by
  rw [gram_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hT v).coeFn_toLp, (hT w).coeFn_toLp] with x hx hy
  have hx' : lpMap T hT v x = T v x := hx
  have hy' : lpMap T hT w x = T w x := hy
  rw [hx', hy', RCLike.inner_apply, mul_comm]

variable {n : ℕ} {ι : Type*} [Fintype ι] {Ω : Set (Space (n+1))}

private lemma mode_sub (p q : Fin n → ℝ) (x : Space (n+1)) :
    conj (mode p x) * mode q x = mode (q - p) x := by
  rw [mode, mode, mode, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, Complex.ofReal_sub]
  ring

private lemma mode_cont (q : Fin n → ℝ) : Continuous (mode q) := by
  unfold mode
  fun_prop

variable [DecidableEq ι]

private lemma field_single (q : ι → Fin n → ℝ) (c : ι) (x : Space (n+1)) :
    field q (EuclideanSpace.single c (1:ℂ)) x = mode (q c) x := by
  rw [field_apply, sum_eq_single c]
  · simp
  · intro d _ hd
    simp [hd]
  · simp

private lemma field_diff_single (q : ι → Fin n → ℝ) (i : Fin n) (c : ι) (x : Space (n+1)) :
    field q (diffCoef q i (EuclideanSpace.single c (1:ℂ))) x =
      (q c i * Complex.I) * mode (q c) x := by
  rw [field_apply, sum_eq_single c]
  · rw [diffCoef_apply]
    simp
  · intro d _ hd
    rw [diffCoef_apply]
    simp [hd]
  · simp

namespace Mesh

variable {M : Mesh} {N : ℝ} {m : ℕ} {q : ι → Fin n → ℝ}

theorem potential_entry (hΩ : M.Covers N m Ω) (j : ℕ) (c d : ι) :
    ⟪EuclideanSpace.single c (1:ℂ), potential hΩ q j (EuclideanSpace.single d (1:ℂ))⟫_ℂ =
      ((1 - ∑ i, q c i * q d i : ℝ) : ℂ) * ∫ x in Ω ∩ M.cell n j, mode (q d - q c) x := by
  have h1 (i : Fin n) (x : Space (n+1)) :
      conj ((q c i * Complex.I) * mode (q c) x) * ((q d i * Complex.I) * mode (q d) x) =
        ((q c i * q d i : ℝ) : ℂ) * mode (q d - q c) x := by
    rw [← mode_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (-(q c i : ℂ) * q d i * conj (mode (q c) x) * mode (q d) x) * Complex.I_sq
  simp only [potential, LinearMap.sub_apply, LinearMap.sum_apply, inner_sub_right, inner_sum,
    gramOp_inner, gram_integral, LinearMap.comp_apply, field_single, field_diff_single, h1,
    mode_sub, integral_const_mul]
  rw [← sum_mul]
  push_cast
  ring

omit [DecidableEq ι] in
/-- **Bessel inequality** for the integrals of lattice exponentials over a piece. -/
theorem piece_bessel (hN : 0 < N) (hq : OnLattice N q) (hΩ : M.Covers N m Ω) (j : ℕ) :
    ∑ c, ‖∫ x in Ω ∩ M.cell n j, mode (q c) x‖^2 ≤
      M.step * (2 * π * N)^n * volume.real (Ω ∩ M.cell n j) := by
  set S := Ω ∩ M.cell n j
  set τ := M.step * (2 * π * N)^n
  have hτ : 0 < τ := mul_pos M.step_pos (by positivity)
  set I : ι → ℂ := fun c => ∫ x in S, mode (q c) x
  let z : EuclideanSpace ℂ ι := WithLp.toLp 2 fun c => conj (I c)
  have hz : ‖z‖^2 = ∑ c, ‖I c‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [z]
  have hint {f : Space (n+1) → ℂ} (hf : Continuous f) : IntegrableOn f S := by
    have := (piece_memLp hΩ j hf)
    exact (box_integrable N _ _ hf).mono_set (piece_sub hΩ j)
  have hre : ∫ x in S, (field q z x).re = ∑ c, ‖I c‖^2 := by
    have h := integral_re (𝕜 := ℂ) (hint (field_cont q z))
    refine h.trans ?_
    simp only [field_apply]
    rw [integral_finsetSum _ fun c _ => (hint (mode_cont (q c))).const_mul (z c)]
    simp_rw [integral_const_mul]
    change (∑ c, conj (I c) * I c).re = _
    rw [Complex.re_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hc := field_cont q z
  have hpt (x : Space (n+1)) : 2 * (field q z x).re ≤ τ⁻¹ * ‖field q z x‖^2 + τ := by
    have h1 := Complex.re_le_norm (field q z x)
    have h2 : 0 ≤ τ⁻¹ * (‖field q z x‖ - τ)^2 := by positivity
    have h3 : τ⁻¹ * (‖field q z x‖ - τ)^2 = τ⁻¹ * ‖field q z x‖^2 + τ - 2 * ‖field q z x‖ := by
      field_simp
      ring
    linarith
  have hi := setIntegral_mono (μ := volume) (s := S)
    (piece_integrable hΩ j (f := fun x => 2 * (field q z x).re) (by fun_prop))
    (piece_integrable hΩ j (f := fun x => τ⁻¹ * ‖field q z x‖^2 + τ) (by fun_prop)) hpt
  rw [integral_const_mul, hre, integral_add (piece_integrable hΩ j (by fun_prop))
    (piece_integrable hΩ j continuous_const), integral_const_mul, setIntegral_const,
    smul_eq_mul] at hi
  have hm := mul_le_mul_of_nonneg_left (piece_mass_le hN hq hΩ j z) (inv_pos.mpr hτ).le
  rw [hz, ← mul_assoc, inv_mul_cancel₀ hτ.ne', one_mul] at hm
  linarith

omit [DecidableEq ι] in
/-- Trace of the square of the potential. The number `G` bounds the sums over pairs of
frequencies with a given difference. -/
theorem potential_sq_trace (hN : 0 < N) (hq : OnLattice N q) (hΩ : M.Covers N m Ω) {G : ℝ}
    (hG : ∀ k, ∑ p : ι × ι, (if q p.2 - q p.1 = k then
      (1 - ∑ i, q p.1 i * q p.2 i)^2 else 0) ≤ G) (j : ℕ) :
    reTrace (potential hΩ q j ∘ₗ potential hΩ q j) ≤
      G * (M.step * (2 * π * N)^n * volume.real (Ω ∩ M.cell n j)) := by
  classical
  set T := potential hΩ q j
  set I : (Fin n → ℝ) → ℂ := fun k => ∫ x in Ω ∩ M.cell n j, mode k x
  let b := EuclideanSpace.basisFun ι ℂ
  have h1 : reTrace (T ∘ₗ T) = ∑ p : ι × ι, (1 - ∑ i, q p.1 i * q p.2 i)^2 *
      ‖I (q p.2 - q p.1)‖^2 := by
    rw [reTrace_eq _ b, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun d _ => ?_
    have h2 : (⟪b d, T (T (b d))⟫_ℂ).re = ‖T (b d)‖^2 := by
      rw [← potential_symm hΩ j]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (T (b d))
    rw [LinearMap.comp_apply, h2, ← b.sum_sq_norm_inner_right]
    refine sum_congr rfl fun c _ => ?_
    have h3 : ⟪b c, T (b d)⟫_ℂ = ((1 - ∑ i, q c i * q d i : ℝ) : ℂ) * I (q d - q c) := by
      simpa only [b, EuclideanSpace.basisFun_apply] using potential_entry hΩ j c d
    rw [h3, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let K : Finset (Fin n → ℝ) := univ.image fun p : ι × ι => q p.2 - q p.1
  have hK : OnLattice N (Subtype.val : K → Fin n → ℝ) := by
    refine ⟨Subtype.val_injective, fun k => ?_⟩
    obtain ⟨p, -, hp⟩ := mem_image.mp k.2
    obtain ⟨a, ha⟩ := hq.coord p.1
    obtain ⟨b, hb⟩ := hq.coord p.2
    refine ⟨fun i => b i - a i, fun i => ?_⟩
    rw [← hp, Pi.sub_apply, ha, hb]
    push_cast
    ring
  have hB := piece_bessel hN hK hΩ j
  rw [Finset.sum_coe_sort K (fun k => ‖I k‖^2)] at hB
  have hG0 : 0 ≤ G := le_trans (sum_nonneg fun p _ => by positivity) (hG 0)
  rw [h1, ← sum_fiberwise_of_maps_to (t := K) (g := fun p : ι × ι => q p.2 - q p.1)
    (fun p _ => mem_image_of_mem _ (mem_univ p))]
  calc _ ≤ ∑ k ∈ K, G * ‖I k‖^2 := by
        refine sum_le_sum fun k _ => ?_
        have h2 := mul_le_mul_of_nonneg_right (hG k) (sq_nonneg ‖I k‖)
        rw [← sum_filter, sum_mul] at h2
        refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_)) h2
        rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hB hG0

end Mesh

end TruthMines.Results.NeumannSlicing
