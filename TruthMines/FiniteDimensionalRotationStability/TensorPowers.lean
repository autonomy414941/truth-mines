import TruthMines.FiniteDimensionalRotationStability.QuarticPlanes
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tensor powers of the quartic pair of planes

Identify `ℓ₄^{3^h}` with `PiLp 4` over the words `Fin h → Fin 3`, so that the elementary tensor
of `f₁, …, f_h ∈ ℓ₄³` is the vector `w ↦ ∏ l, f_l (w l)`. A linear map `T` of `ℓ₄^{3^h}` extends
`u^{⊗h}` exactly when it sends `J_e z₁ ⊗ ⋯ ⊗ J_e z_h` to `J_o z₁ ⊗ ⋯ ⊗ J_o z_h` for all `zᵢ ∈ 𝕜²`.
We prove that every such `T` has `‖T‖⁴ ≥ (68608 / 66929)^h`, so the least norm of an extension
grows like a positive power of the ambient dimension `3^h`.

The proof tensorizes the quartic certificate: the test vectors are the tensor products of the
`J_e (s, 1) ± e₀ / 2`, and after the multilinear expansion every term containing a coordinate
vector `e₀` is killed by the cubic identity in that slot.
-/

open scoped ENNReal
open Finset

namespace TruthMines.FiniteDimensionalRotationStability

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The space `ℓ₄^{3^h}`, with coordinates indexed by words of length `h` over `Fin 3`. -/
abbrev L4Pow (𝕜 : Type*) [RCLike 𝕜] (h : ℕ) := PiLp 4 (fun _ : Fin h → Fin 3 => 𝕜)

lemma norm_pow_four_pi {ι : Type*} [Fintype ι] (f : PiLp 4 (fun _ : ι => 𝕜)) :
    ‖f‖ ^ 4 = ∑ i, ‖f i‖ ^ 4 := by
  have hp : 0 < (4 : ℝ≥0∞).toReal := by norm_num
  have h4 : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  rw [PiLp.norm_eq_sum hp, h4]
  have hS : 0 ≤ ∑ i, ‖f i‖ ^ ((4 : ℕ) : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  rw [one_div, Real.rpow_inv_natCast_pow hS (by norm_num)]
  simp only [Real.rpow_natCast]

/-- The elementary tensor `f₁ ⊗ ⋯ ⊗ f_h ∈ ℓ₄^{3^h}`. -/
noncomputable def tensorPow {h : ℕ} (f : Fin h → L4 𝕜) : L4Pow 𝕜 h :=
  WithLp.toLp 4 (fun w => ∏ l, f l (w l))

lemma tensorPow_apply {h : ℕ} (f : Fin h → L4 𝕜) (w : Fin h → Fin 3) :
    tensorPow f w = ∏ l, f l (w l) := rfl

/-- The `ℓ₄` norm is multiplicative on elementary tensors. -/
lemma norm_tensorPow_pow_four {h : ℕ} (f : Fin h → L4 𝕜) :
    ‖tensorPow f‖ ^ 4 = ∏ l, ‖f l‖ ^ 4 := by
  rw [norm_pow_four_pi]
  simp_rw [norm_pow_four]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [tensorPow_apply, norm_prod, ← Finset.prod_pow]

/-- Offsets `s` of the certificate. -/
noncomputable def certS : Fin 4 → ℝ := ![-7, -3, -2, -1]
/-- Signed half-shifts `u_s = sgn(b_s) / 2`. -/
noncomputable def certA : Fin 4 → ℝ := ![-1 / 2, 1 / 2, 1 / 2, -1 / 2]
/-- Absolute weights `|b_s|`. -/
noncomputable def certB : Fin 4 → ℝ := ![1, 25, 16, 10]

/-- The real coordinates of `J_o (s, 1)`. -/
noncomputable def oddCoord (s : Fin 4) (i : Fin 3) : ℝ :=
  weight (2 * (i : ℕ) + 1) * (certS s + ((2 * (i : ℕ) + 1 : ℕ) : ℝ))

lemma oddPlane_cert_apply (s : Fin 4) (i : Fin 3) :
    (oddPlane 𝕜 ((certS s : 𝕜), 1)) i = ((oddCoord s i : ℝ) : 𝕜) := by
  rw [oddPlane, planeMap_apply, oddCoord]
  push_cast
  ring

lemma cubic_cancel (i : Fin 3) : ∑ s, certB s * certA s * oddCoord s i ^ 3 = 0 := by
  have key : ∑ s, certB s * certA s * (certS s + ((2 * (i : ℕ) + 1 : ℕ) : ℝ)) ^ 3 = 0 := by
    fin_cases i <;> simp [Fin.sum_univ_four, certB, certA, certS] <;> norm_num
  calc ∑ s, certB s * certA s * oddCoord s i ^ 3
      = weight (2 * (i : ℕ) + 1) ^ 3 *
          ∑ s, certB s * certA s * (certS s + ((2 * (i : ℕ) + 1 : ℕ) : ℝ)) ^ 3 := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        simp only [oddCoord]
        ring
    _ = 0 := by rw [key, mul_zero]

lemma odd_weighted_sum :
    ∑ s, certB s * ∑ i, oddCoord s i ^ 4 = 17152 := by
  have w1 := weight_pow_four 1
  have w3 := weight_pow_four 3
  have w5 := weight_pow_four 5
  norm_num [Nat.choose] at w1 w3 w5
  simp only [oddCoord, mul_pow, Fin.sum_univ_three, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num [w1, w3, w5, certB, certS]

lemma even_weighted_sum :
    ∑ s, certB s * ((certS s + certA s) ^ 4 + 10 * (certS s + 2) ^ 4 + 5 * (certS s + 4) ^ 4) =
      66929 / 4 := by
  simp only [Fin.sum_univ_four]
  norm_num [certB, certS, certA]

/-- If `H` ignores slot `l₀` and `∑ φ = 0`, then `∑_S φ (S l₀) H S = 0`. -/
lemma sum_slot_mul_eq_zero {h : ℕ} (φ : Fin 4 → ℝ) (hφ : ∑ s, φ s = 0) (l₀ : Fin h)
    (H : (Fin h → Fin 4) → ℝ) (hH : ∀ S S' : Fin h → Fin 4, (∀ l, l ≠ l₀ → S' l = S l) →
      H S' = H S) :
    ∑ S, φ (S l₀) * H S = 0 := by
  classical
  let e : Fin 4 → Equiv.Perm (Fin h → Fin 4) := fun k =>
    { toFun := fun S => Function.update S l₀ (S l₀ + k)
      invFun := fun S => Function.update S l₀ (S l₀ - k)
      left_inv := fun S => by
        funext l
        by_cases hl : l = l₀
        · subst hl; simp
        · simp [Function.update_of_ne hl]
      right_inv := fun S => by
        funext l
        by_cases hl : l = l₀
        · subst hl; simp
        · simp [Function.update_of_ne hl] }
  have hk : ∀ k, ∑ S, φ (S l₀) * H S = ∑ S, φ (S l₀ + k) * H S := by
    intro k
    rw [← Equiv.sum_comp (e k)]
    refine sum_congr rfl fun S _ => ?_
    have h1 : (e k S) l₀ = S l₀ + k := by simp [e]
    have h2 : H (e k S) = H S := hH S _ fun l hl => by simp [e, Function.update_of_ne hl]
    rw [h1, h2]
  have h4 : (4 : ℝ) * ∑ S, φ (S l₀) * H S = 0 := by
    calc (4 : ℝ) * ∑ S, φ (S l₀) * H S = ∑ k : Fin 4, ∑ S, φ (S l₀ + k) * H S := by
          rw [← sum_congr rfl fun k _ => hk k]; simp
      _ = ∑ S, H S * ∑ k, φ (S l₀ + k) := by
          rw [sum_comm]; refine sum_congr rfl fun S _ => ?_; rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_; ring
      _ = 0 := by
          refine sum_eq_zero fun S _ => ?_
          rw [show ∑ k, φ (S l₀ + k) = ∑ k, φ k from Equiv.sum_comp (Equiv.addLeft (S l₀)) φ, hφ,
            mul_zero]
  linarith

/-- **Tensor-power certificate.** Every linear map `T` of `ℓ₄^{3^h}` extending `u^{⊗h}` has
`‖T‖⁴ ≥ (68608 / 66929)^h`. -/
theorem tensor_extension_opNorm_pow_four_ge (h : ℕ) (T : L4Pow 𝕜 h →L[𝕜] L4Pow 𝕜 h)
    (hT : ∀ z : Fin h → 𝕜 × 𝕜,
      T (tensorPow fun l => evenPlane 𝕜 (z l)) = tensorPow fun l => oddPlane 𝕜 (z l)) :
    (68608 / 66929 : ℝ) ^ h ≤ ‖T‖ ^ 4 := by
  classical
  set e0 := firstCoord 𝕜
  set x : Fin 4 → L4 𝕜 := fun s => evenPlane 𝕜 ((certS s : 𝕜), 1) with hx
  set W : (Fin h → Fin 4) → L4Pow 𝕜 h :=
    fun S => tensorPow fun l => x (S l) + ((certA (S l) : ℝ) : 𝕜) • e0 with hWdef
  set E : Finset (Fin h) → (Fin h → Fin 4) → L4Pow 𝕜 h := fun A S =>
    WithLp.toLp 4 (fun w => (∏ l ∈ A, x (S l) (w l)) * ∏ l ∈ Aᶜ, e0 (w l)) with hEdef
  set c : Finset (Fin h) → (Fin h → Fin 4) → ℝ := fun A S => ∏ l ∈ Aᶜ, certA (S l) with hcdef
  set YR : (Fin h → Fin 4) → (Fin h → Fin 3) → ℝ := fun S w => ∏ l, oddCoord (S l) (w l)
    with hYR
  set β : (Fin h → Fin 4) → ℝ := fun S => ∏ l, certB (S l) with hβ
  -- multilinear expansion of the test vectors
  have hW : ∀ S, W S = ∑ A, ((c A S : ℝ) : 𝕜) • E A S := by
    intro S
    ext w
    simp only [hWdef, hEdef, hcdef, tensorPow_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply, RCLike.ofReal_prod]
    rw [Fintype.prod_add]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib]
    ring
  have hEuniv : ∀ S, T (E univ S) = tensorPow fun l => oddPlane 𝕜 ((certS (S l) : 𝕜), 1) := by
    intro S
    have : E univ S = tensorPow fun l => evenPlane 𝕜 ((certS (S l) : 𝕜), 1) := by
      ext w
      simp [hEdef, tensorPow_apply, hx]
    rw [this, hT fun l => ((certS (S l) : 𝕜), 1)]
  have hTW : ∀ S, T (W S) = (tensorPow fun l => oddPlane 𝕜 ((certS (S l) : 𝕜), 1)) +
      ∑ A ∈ univ.erase univ, ((c A S : ℝ) : 𝕜) • T (E A S) := by
    intro S
    rw [hW, map_sum, ← add_sum_erase _ _ (mem_univ univ)]
    simp only [map_smul, hEuniv, hcdef, compl_univ, prod_empty, RCLike.ofReal_one, one_smul]
  have hYcoord : ∀ S w, (tensorPow fun l => oddPlane 𝕜 ((certS (S l) : 𝕜), 1)) w =
      ((YR S w : ℝ) : 𝕜) := by
    intro S w
    simp only [tensorPow_apply, oddPlane_cert_apply, hYR, RCLike.ofReal_prod]
  -- lower bound for each test vector
  have hlow : ∀ S, ∑ w, (YR S w ^ 4 + 4 * YR S w ^ 3 *
      ∑ A ∈ univ.erase univ, c A S * RCLike.re ((T (E A S)) w)) ≤ ‖T (W S)‖ ^ 4 := by
    intro S
    rw [norm_pow_four_pi]
    refine sum_le_sum fun w _ => ?_
    rw [hTW, PiLp.add_apply, hYcoord]
    refine le_trans (le_of_eq ?_) (tangent_pow_four _ _)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, map_sum,
      RCLike.re_ofReal_mul]
  -- upper bound for each test vector
  have hup : ∀ S, ‖T (W S)‖ ^ 4 ≤ ‖T‖ ^ 4 * ∏ l, ((certS (S l) + certA (S l)) ^ 4 +
      10 * (certS (S l) + 2) ^ 4 + 5 * (certS (S l) + 4) ^ 4) := by
    intro S
    have hn : ‖W S‖ ^ 4 = ∏ l, ((certS (S l) + certA (S l)) ^ 4 +
        10 * (certS (S l) + 2) ^ 4 + 5 * (certS (S l) + 4) ^ 4) := by
      rw [hWdef, norm_tensorPow_pow_four]
      exact prod_congr rfl fun l _ => evenTest_norm _ _
    rw [← hn, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 4
  -- the cross terms cancel
  have hcross : ∀ w, ∀ A ∈ univ.erase univ,
      ∑ S, β S * (YR S w ^ 3 * (c A S * RCLike.re ((T (E A S)) w))) = 0 := by
    intro w A hA
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∈ Aᶜ := by
      by_contra hne
      push Not at hne
      exact (ne_of_mem_erase hA) (by
        ext l; simpa using hne l)
    have hl₀A : l₀ ∉ A := by simpa using hl₀
    refine (sum_congr rfl fun S _ => ?_).trans (sum_slot_mul_eq_zero
      (fun s => certB s * certA s * oddCoord s (w l₀) ^ 3) (cubic_cancel _) l₀
      (fun S => (∏ l ∈ univ.erase l₀, certB (S l) * oddCoord (S l) (w l) ^ 3) *
        (∏ l ∈ Aᶜ.erase l₀, certA (S l)) * RCLike.re ((T (E A S)) w)) ?_)
    · have h1 : β S * YR S w ^ 3 = (certB (S l₀) * oddCoord (S l₀) (w l₀) ^ 3) *
          ∏ l ∈ univ.erase l₀, certB (S l) * oddCoord (S l) (w l) ^ 3 := by
        rw [mul_prod_erase _ (fun l => certB (S l) * oddCoord (S l) (w l) ^ 3) (mem_univ l₀),
          prod_mul_distrib, hβ, hYR, prod_pow]
      have h2 : c A S = certA (S l₀) * ∏ l ∈ Aᶜ.erase l₀, certA (S l) := by
        rw [hcdef, mul_prod_erase _ (fun l => certA (S l)) hl₀]
      calc β S * (YR S w ^ 3 * (c A S * RCLike.re ((T (E A S)) w)))
          = (β S * YR S w ^ 3) * c A S * RCLike.re ((T (E A S)) w) := by ring
        _ = _ := by rw [h1, h2]; ring
    · intro S S' hSS
      have hE : E A S' = E A S := by
        ext w'
        simp only [hEdef, PiLp.toLp_apply]
        congr 1
        exact prod_congr rfl fun l hl => by rw [hSS l (fun h => hl₀A (h ▸ hl))]
      have hp1 : ∏ l ∈ univ.erase l₀, certB (S' l) * oddCoord (S' l) (w l) ^ 3 =
          ∏ l ∈ univ.erase l₀, certB (S l) * oddCoord (S l) (w l) ^ 3 :=
        prod_congr rfl fun l hl => by rw [hSS l (ne_of_mem_erase hl)]
      have hp2 : ∏ l ∈ Aᶜ.erase l₀, certA (S' l) = ∏ l ∈ Aᶜ.erase l₀, certA (S l) :=
        prod_congr rfl fun l hl => by rw [hSS l (ne_of_mem_erase hl)]
      simp only [hE, hp1, hp2]
  -- assemble
  have hsumY : ∑ S, β S * ∑ w, YR S w ^ 4 = 17152 ^ h := by
    have : ∀ S, β S * ∑ w, YR S w ^ 4 = ∏ l, (certB (S l) * ∑ i, oddCoord (S l) i ^ 4) := by
      intro S
      rw [prod_mul_distrib, hβ]
      congr 1
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [hYR, prod_pow]
    rw [sum_congr rfl fun S _ => this S,
      show (∑ S : Fin h → Fin 4, ∏ l, (certB (S l) * ∑ i, oddCoord (S l) i ^ 4)) =
        ∏ _l : Fin h, ∑ s, (certB s * ∑ i, oddCoord s i ^ 4) from
        (Fintype.prod_sum fun (_ : Fin h) s => certB s * ∑ i, oddCoord s i ^ 4).symm,
      odd_weighted_sum, prod_const, card_univ, Fintype.card_fin]
  have hsumW : ∑ S, β S * ∏ l, ((certS (S l) + certA (S l)) ^ 4 +
      10 * (certS (S l) + 2) ^ 4 + 5 * (certS (S l) + 4) ^ 4) = (66929 / 4) ^ h := by
    have : ∀ S, β S * ∏ l, ((certS (S l) + certA (S l)) ^ 4 +
        10 * (certS (S l) + 2) ^ 4 + 5 * (certS (S l) + 4) ^ 4) =
        ∏ l, (certB (S l) * ((certS (S l) + certA (S l)) ^ 4 +
          10 * (certS (S l) + 2) ^ 4 + 5 * (certS (S l) + 4) ^ 4)) := fun S => by
      simp only [hβ, prod_mul_distrib]
    rw [sum_congr rfl fun S _ => this S,
      show (∑ S : Fin h → Fin 4, ∏ l, (certB (S l) * ((certS (S l) + certA (S l)) ^ 4 +
          10 * (certS (S l) + 2) ^ 4 + 5 * (certS (S l) + 4) ^ 4))) =
        ∏ _l : Fin h, ∑ s, (certB s * ((certS s + certA s) ^ 4 +
          10 * (certS s + 2) ^ 4 + 5 * (certS s + 4) ^ 4)) from
        (Fintype.prod_sum fun (_ : Fin h) s => certB s * ((certS s + certA s) ^ 4 +
          10 * (certS s + 2) ^ 4 + 5 * (certS s + 4) ^ 4)).symm,
      even_weighted_sum, prod_const, card_univ, Fintype.card_fin]
  have hb : ∀ s, 0 ≤ certB s := by
    intro s; fin_cases s <;> simp [certB]
  have hβnn : ∀ S, 0 ≤ β S := fun S => prod_nonneg fun l _ => hb (S l)
  have hmain : (17152 : ℝ) ^ h ≤ ‖T‖ ^ 4 * (66929 / 4) ^ h := by
    calc (17152 : ℝ) ^ h
        = ∑ S, β S * ∑ w, (YR S w ^ 4 + 4 * YR S w ^ 3 *
            ∑ A ∈ univ.erase univ, c A S * RCLike.re ((T (E A S)) w)) := by
          rw [← hsumY]
          have : ∀ S, β S * ∑ w, (YR S w ^ 4 + 4 * YR S w ^ 3 *
              ∑ A ∈ univ.erase univ, c A S * RCLike.re ((T (E A S)) w)) =
              β S * ∑ w, YR S w ^ 4 + 4 * ∑ w, ∑ A ∈ univ.erase univ,
                β S * (YR S w ^ 3 * (c A S * RCLike.re ((T (E A S)) w))) := by
            intro S
            simp only [sum_add_distrib, mul_add, mul_sum]
            congr 1
            refine sum_congr rfl fun w _ => sum_congr rfl fun A _ => ?_
            ring
          have hz : ∑ S, ∑ w, ∑ A ∈ univ.erase univ,
              β S * (YR S w ^ 3 * (c A S * RCLike.re ((T (E A S)) w))) = 0 := by
            rw [sum_comm]
            refine sum_eq_zero fun w _ => ?_
            rw [sum_comm]
            exact sum_eq_zero fun A hA => hcross w A hA
          rw [sum_congr rfl fun S _ => this S, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
      _ ≤ ∑ S, β S * ‖T (W S)‖ ^ 4 :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hlow S) (hβnn S)
      _ ≤ ∑ S, β S * (‖T‖ ^ 4 * ∏ l, ((certS (S l) + certA (S l)) ^ 4 +
            10 * (certS (S l) + 2) ^ 4 + 5 * (certS (S l) + 4) ^ 4)) :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hup S) (hβnn S)
      _ = ‖T‖ ^ 4 * (66929 / 4) ^ h := by
          rw [← hsumW, mul_sum]
          refine sum_congr rfl fun S _ => ?_
          ring
  have hq : (68608 / 66929 : ℝ) ^ h = 17152 ^ h / (66929 / 4) ^ h := by
    rw [← div_pow]; norm_num
  rw [hq, div_le_iff₀ (by positivity)]
  exact hmain

end TruthMines.FiniteDimensionalRotationStability
