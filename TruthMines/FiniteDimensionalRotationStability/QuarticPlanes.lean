import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.RCLike.Basic

/-!
# The quartic pair of planes in `ℓ₄³`

For the exponent `p = 4` (so `k = 2`, `m = k + 1 = 3`) the binomially weighted maps
`J_e (s, t) = (c_j (s + j t))_{j = 0, 2, 4}` and `J_o (s, t) = (c_j (s + j t))_{j = 1, 3, 5}`,
with `c_j = binom(5, j)^{1/4}`, embed `𝕜²` into `ℓ₄³` over `𝕜 = ℝ` or `ℂ`.
Their ranges are isometric through `u = J_o J_e⁻¹`, but every linear extension `T` of `u`
to the whole of `ℓ₄³` satisfies `‖T‖⁴ ≥ 68608 / 66929`; in particular `u` has no contractive
(hence no isometric) extension.
-/

open scoped ENNReal

namespace TruthMines.FiniteDimensionalRotationStability

instance fact_one_le_four_ennreal : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The space `ℓ₄³` over `𝕜`. -/
abbrev L4 (𝕜 : Type*) [RCLike 𝕜] := PiLp 4 (fun _ : Fin 3 => 𝕜)

/-- The binomial weight `c_j = binom(5, j)^{1/4}`. -/
noncomputable def weight (j : ℕ) : ℝ := ((Nat.choose 5 j : ℕ) : ℝ) ^ ((4 : ℕ)⁻¹ : ℝ)

lemma weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight; positivity

lemma weight_pow_four (j : ℕ) : weight j ^ 4 = (Nat.choose 5 j : ℝ) :=
  Real.rpow_inv_natCast_pow (by positivity) (by norm_num)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The map `(s, t) ↦ (c_{ν(i)} (s + ν(i) t))_i` for a choice of three nodes `ν`. -/
noncomputable def planeMap (node : Fin 3 → ℕ) : 𝕜 × 𝕜 →ₗ[𝕜] L4 𝕜 where
  toFun z := WithLp.toLp 4 (fun i => ((weight (node i) : ℝ) : 𝕜) * (z.1 + (node i : 𝕜) * z.2))
  map_add' z w := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
    ring
  map_smul' a z := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, PiLp.smul_apply, RingHom.id_apply]
    ring

/-- `J_e`: the even nodes `0, 2, 4`. -/
noncomputable def evenPlane (𝕜 : Type*) [RCLike 𝕜] : 𝕜 × 𝕜 →ₗ[𝕜] L4 𝕜 :=
  planeMap (fun i => 2 * (i : ℕ))

/-- `J_o`: the odd nodes `1, 3, 5`. -/
noncomputable def oddPlane (𝕜 : Type*) [RCLike 𝕜] : 𝕜 × 𝕜 →ₗ[𝕜] L4 𝕜 :=
  planeMap (fun i => 2 * (i : ℕ) + 1)

lemma planeMap_apply (node : Fin 3 → ℕ) (z : 𝕜 × 𝕜) (i : Fin 3) :
    (planeMap node z : L4 𝕜) i = ((weight (node i) : ℝ) : 𝕜) * (z.1 + (node i : 𝕜) * z.2) :=
  rfl

/-- The fourth power of the `ℓ₄` norm is the sum of fourth powers of the coordinates. -/
lemma norm_pow_four (f : L4 𝕜) : ‖f‖ ^ 4 = ∑ i, ‖f i‖ ^ 4 := by
  have hp : 0 < (4 : ℝ≥0∞).toReal := by norm_num
  have h4 : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [PiLp.norm_eq_sum hp, h4]
  have hS : 0 ≤ ∑ i, ‖f i‖ ^ ((4 : ℕ) : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  rw [one_div, Real.rpow_inv_natCast_pow hS (by norm_num)]
  simp only [Real.rpow_natCast]

lemma norm_ofReal_mul_pow_four (c : ℝ) (hc : 0 ≤ c) (w : 𝕜) :
    ‖(c : 𝕜) * w‖ ^ 4 = c ^ 4 * ‖w‖ ^ 4 := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hc, mul_pow]

/-- `‖s + j t‖⁴` as a real polynomial in `j` and the real and imaginary parts. -/
lemma norm_add_natCast_mul_pow_four (s t : 𝕜) (j : ℕ) :
    ‖s + (j : 𝕜) * t‖ ^ 4 =
      ((RCLike.re s + j * RCLike.re t) ^ 2 + (RCLike.im s + j * RCLike.im t) ^ 2) ^ 2 := by
  have h : ‖s + (j : 𝕜) * t‖ ^ 2 =
      (RCLike.re s + j * RCLike.re t) ^ 2 + (RCLike.im s + j * RCLike.im t) ^ 2 := by
    rw [RCLike.norm_sq_eq_def]
    simp only [map_add, RCLike.mul_re, RCLike.mul_im, RCLike.natCast_re, RCLike.natCast_im]
    ring
  rw [show ‖s + (j : 𝕜) * t‖ ^ 4 = (‖s + (j : 𝕜) * t‖ ^ 2) ^ 2 by ring, h]

lemma norm_planeMap_pow_four (node : Fin 3 → ℕ) (z : 𝕜 × 𝕜) :
    ‖(planeMap node z : L4 𝕜)‖ ^ 4 = ∑ i, (Nat.choose 5 (node i) : ℝ) *
      ((RCLike.re z.1 + node i * RCLike.re z.2) ^ 2 +
        (RCLike.im z.1 + node i * RCLike.im z.2) ^ 2) ^ 2 := by
  rw [norm_pow_four]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [planeMap_apply, norm_ofReal_mul_pow_four _ (weight_nonneg _), weight_pow_four,
    norm_add_natCast_mul_pow_four]

/-- `u = J_o J_e⁻¹` is an isometry: `‖J_o z‖ = ‖J_e z‖` for every `z ∈ 𝕜²`. -/
theorem norm_oddPlane_eq_norm_evenPlane (z : 𝕜 × 𝕜) :
    ‖oddPlane 𝕜 z‖ = ‖evenPlane 𝕜 z‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  rw [evenPlane, oddPlane, norm_planeMap_pow_four, norm_planeMap_pow_four]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Nat.choose]
  ring

lemma weight_ne_zero {j : ℕ} (hj : j ≤ 5) : ((weight j : ℝ) : 𝕜) ≠ 0 := by
  rw [RCLike.ofReal_ne_zero]
  intro h
  have := weight_pow_four j
  rw [h] at this
  have hpos : 0 < (Nat.choose 5 j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  norm_num at this
  linarith

theorem evenPlane_injective : Function.Injective (evenPlane 𝕜) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h0 := congrArg (fun f : L4 𝕜 => f 0) hz
  have h1 := congrArg (fun f : L4 𝕜 => f 1) hz
  simp only [evenPlane, planeMap_apply, PiLp.zero_apply] at h0 h1
  simp only [Fin.val_zero, mul_zero, Nat.cast_zero, zero_mul, add_zero,
    mul_eq_zero, weight_ne_zero (by norm_num : 0 ≤ 5), false_or] at h0
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd h (weight_ne_zero (by norm_num))
  · rw [h0, zero_add] at h
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    rcases mul_eq_zero.1 h with h' | h'
    · norm_num at h'
    · exact Prod.ext h0 h'

theorem oddPlane_injective : Function.Injective (oddPlane 𝕜) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h0 := congrArg (fun f : L4 𝕜 => f 0) hz
  have h1 := congrArg (fun f : L4 𝕜 => f 1) hz
  simp only [oddPlane, planeMap_apply, PiLp.zero_apply] at h0 h1
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (weight_ne_zero (by norm_num))
  rcases mul_eq_zero.1 h1 with h' | h'
  · exact absurd h' (weight_ne_zero (by norm_num))
  norm_num at h h'
  have ht : z.2 = 0 := by linear_combination (h' - h) / 2
  have hs : z.1 = 0 := by linear_combination h - ht
  exact Prod.ext hs ht

/-- Tangent inequality for `‖·‖⁴` at a real point: `‖y + w‖⁴ ≥ y⁴ + 4 y³ Re w`. -/
lemma tangent_pow_four (y : ℝ) (w : 𝕜) :
    y ^ 4 + 4 * y ^ 3 * RCLike.re w ≤ ‖(y : 𝕜) + w‖ ^ 4 := by
  have h : ‖(y : 𝕜) + w‖ ^ 2 = (y + RCLike.re w) ^ 2 + RCLike.im w ^ 2 := by
    rw [RCLike.norm_sq_eq_def]
    simp only [map_add, RCLike.ofReal_re, RCLike.ofReal_im, zero_add]
    ring
  rw [show ‖(y : 𝕜) + w‖ ^ 4 = (‖(y : 𝕜) + w‖ ^ 2) ^ 2 by ring, h]
  nlinarith [sq_nonneg (2 * y * RCLike.re w + RCLike.re w ^ 2 + RCLike.im w ^ 2),
    mul_nonneg (sq_nonneg y) (add_nonneg (sq_nonneg (RCLike.re w)) (sq_nonneg (RCLike.im w)))]

/-- The first coordinate vector of `ℓ₄³`. -/
noncomputable def firstCoord (𝕜 : Type*) [RCLike 𝕜] : L4 𝕜 :=
  WithLp.toLp 4 (fun i => if i = 0 then 1 else 0)

/-- Lower bound for one test vector: with `x = J_o (s, 1) + a v`, the tangent inequality. -/
lemma oddTest_lower (s a : ℝ) (v : L4 𝕜) :
    ∑ i : Fin 3, ((Nat.choose 5 (2 * (i : ℕ) + 1) : ℝ) * (s + (2 * (i : ℕ) + 1)) ^ 4 +
        4 * (weight (2 * (i : ℕ) + 1)) ^ 3 * (s + (2 * (i : ℕ) + 1)) ^ 3 * a *
          RCLike.re (v i)) ≤
      ‖oddPlane 𝕜 ((s : 𝕜), 1) + (a : 𝕜) • v‖ ^ 4 := by
  rw [norm_pow_four]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcoord : (oddPlane 𝕜 ((s : 𝕜), 1) + (a : 𝕜) • v) i =
      (((weight (2 * (i : ℕ) + 1)) * (s + (2 * (i : ℕ) + 1)) : ℝ) : 𝕜) + (a : 𝕜) * v i := by
    simp only [oddPlane, PiLp.add_apply, PiLp.smul_apply, planeMap_apply, smul_eq_mul, mul_one]
    push_cast
    ring
  rw [hcoord]
  refine le_trans (le_of_eq ?_) (tangent_pow_four _ _)
  rw [mul_pow, weight_pow_four, RCLike.re_ofReal_mul]
  ring

/-- Exact value for one source test vector `J_e (s, 1) + a e₀`. -/
lemma evenTest_norm (s a : ℝ) :
    ‖evenPlane 𝕜 ((s : 𝕜), 1) + (a : 𝕜) • firstCoord 𝕜‖ ^ 4 =
      (s + a) ^ 4 + 10 * (s + 2) ^ 4 + 5 * (s + 4) ^ 4 := by
  have w0 : weight 0 = 1 := by simp [weight]
  have w2 := weight_pow_four 2
  have w4 := weight_pow_four 4
  norm_num [Nat.choose] at w2 w4
  have h0c : (evenPlane 𝕜 ((s : 𝕜), 1) + (a : 𝕜) • firstCoord 𝕜) 0 = ((s + a : ℝ) : 𝕜) := by
    simp [evenPlane, firstCoord, planeMap_apply, w0]
    exact (Algebra.algebraMap_eq_smul_one a).symm
  have h1c : (evenPlane 𝕜 ((s : 𝕜), 1) + (a : 𝕜) • firstCoord 𝕜) 1 =
      ((weight 2 * (s + 2) : ℝ) : 𝕜) := by
    simp [evenPlane, firstCoord, planeMap_apply]
    exact Or.inl (map_ofNat (algebraMap ℝ 𝕜) 2).symm
  have h2c : (evenPlane 𝕜 ((s : 𝕜), 1) + (a : 𝕜) • firstCoord 𝕜) 2 =
      ((weight 4 * (s + 4) : ℝ) : 𝕜) := by
    simp [evenPlane, firstCoord, planeMap_apply]
    exact Or.inl (map_ofNat (algebraMap ℝ 𝕜) 4).symm
  have ev : Even 4 := by decide
  rw [norm_pow_four, Fin.sum_univ_three, h0c, h1c, h2c, RCLike.norm_ofReal, RCLike.norm_ofReal,
    RCLike.norm_ofReal, ev.pow_abs, ev.pow_abs, ev.pow_abs, mul_pow, mul_pow, w2, w4]

/-- **Quartic certificate.** Every linear extension `T` of the isometry `u = J_o J_e⁻¹` between
the two planes of `ℓ₄³` has `‖T‖⁴ ≥ 68608 / 66929`. -/
theorem extension_opNorm_pow_four_ge (T : L4 𝕜 →L[𝕜] L4 𝕜)
    (hT : ∀ z, T (evenPlane 𝕜 z) = oddPlane 𝕜 z) :
    (68608 / 66929 : ℝ) ≤ ‖T‖ ^ 4 := by
  set v := T (firstCoord 𝕜)
  have key : ∀ s a : ℝ,
      ‖oddPlane 𝕜 ((s : 𝕜), 1) + (a : 𝕜) • v‖ ^ 4 ≤
        ‖T‖ ^ 4 * ((s + a) ^ 4 + 10 * (s + 2) ^ 4 + 5 * (s + 4) ^ 4) := by
    intro s a
    have himg : T (evenPlane 𝕜 ((s : 𝕜), 1) + (a : 𝕜) • firstCoord 𝕜) =
        oddPlane 𝕜 ((s : 𝕜), 1) + (a : 𝕜) • v := by
      rw [map_add, map_smul, hT]
    rw [← himg, ← evenTest_norm (𝕜 := 𝕜) s a, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 4
  have l1 := oddTest_lower (-7) (-1 / 2) v
  have l2 := oddTest_lower (-3) (1 / 2) v
  have l3 := oddTest_lower (-2) (1 / 2) v
  have l4 := oddTest_lower (-1) (-1 / 2) v
  have k1 := key (-7) (-1 / 2)
  have k2 := key (-3) (1 / 2)
  have k3 := key (-2) (1 / 2)
  have k4 := key (-1) (-1 / 2)
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at l1 l2 l3 l4
  norm_num [Nat.choose] at l1 l2 l3 l4 k1 k2 k3 k4
  nlinarith [l1, l2, l3, l4, k1, k2, k3, k4]

/-- No contraction of `ℓ₄³` extends `u`; in particular no isometry of `ℓ₄³` does. -/
theorem not_exists_contractive_extension :
    ¬ ∃ T : L4 𝕜 →L[𝕜] L4 𝕜, ‖T‖ ≤ 1 ∧ ∀ z, T (evenPlane 𝕜 z) = oddPlane 𝕜 z := by
  rintro ⟨T, hT1, hT⟩
  have h := extension_opNorm_pow_four_ge T hT
  have : ‖T‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hT1
  linarith

end TruthMines.FiniteDimensionalRotationStability
