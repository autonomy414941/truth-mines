module

public import TruthMines.YangMills4DMassGap.CasimirPlaquetteScaling

/-!
# All-Coupling 4D `SU(N)` Plaquette Positivity and Volume-Uniform Weak-Coupling UV Ordering

Complements the Dyson–Schwinger Casimir upper bound `avgPlaquette_le_casimir_ratio` with exact
zero-coupling vanishing, strict positivity across **all positive couplings `β > 0`**, and
**self-contained volume-uniform weak-coupling UV ordering** as `β → ∞`:
- `avgPlaquette_zero`: `avgPlaquette N L 0 = 0` (`N ≥ 2`, `∀ μ, 2 ≤ L μ`);
- `avgPlaquette_pos` and `avgPlaquette_lt_one`:
  `0 < avgPlaquette N L β < 1` for every `N ≥ 2`, `∀ μ, 2 ≤ L μ`, and `β > 0`;
- `exists_beta_plaquetteDefect_le`: for every `N ≥ 1` and `ε > 0`, there exists a threshold
  `β₀ > 0` **independent of the 4D torus dimensions `L = (L_0, L_1, L_2, L_3)`** such that
  `1 - avgPlaquette N L β ≤ ε` (and `1 - ε ≤ avgPlaquette N L β`) for all `β ≥ β₀` and all 4D
  periodic tori `L`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Zero-Coupling Vanishing and All-Coupling Strict Positivity (`0 < u_p(β) < 1`) -/

private noncomputable def totalPlaquetteRe {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig N L) : ℝ :=
  ∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)

private theorem continuous_totalPlaquetteRe {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (totalPlaquetteRe (N := N) (L := L)) := by
  unfold totalPlaquetteRe
  refine continuous_finsetSum _ fun p _ => ?_
  exact (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _

private theorem partitionFunction_zero (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    partitionFunction N L 0 = 1 := by
  unfold partitionFunction boltzmannWeight wilsonAction
  simp [Measure.real, measure_univ]

private theorem integral_plaquetteHolonomy_trace_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) (p : Plaquette4D L) :
    ∫ U : GaugeConfig N L, (plaquetteHolonomy U p).1.trace ∂(configHaar N L) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let e₀ : Link4D L := plaquetteBoundaryLinks p 0
  have hinj := plaquetteBoundaryLinks_injective hL p
  have hne01 : plaquetteBoundaryLinks p 1 ≠ e₀ := fun h =>
    absurd (hinj h) (show (1 : Fin 4) ≠ 0 by decide)
  have hne02 : plaquetteBoundaryLinks p 2 ≠ e₀ := fun h =>
    absurd (hinj h) (show (2 : Fin 4) ≠ 0 by decide)
  have hne03 : plaquetteBoundaryLinks p 3 ≠ e₀ := fun h =>
    absurd (hinj h) (show (3 : Fin 4) ≠ 0 by decide)
  have hrot : ∀ k : ZMod N,
      (∫ U : GaugeConfig N L, (plaquetteHolonomy U p).1.trace ∂(configHaar N L)) =
        centerScalar N k *
          ∫ U : GaugeConfig N L, (plaquetteHolonomy U p).1.trace ∂(configHaar N L) := by
    intro k
    let Zk : GaugeConfig N L := singleLinkMultiplier e₀ (centerPhase N k)
    have hleft := integral_mul_left_eq_self (μ := configHaar N L)
      (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace) Zk
    conv_lhs => rw [← hleft]
    have hpt : (fun U : GaugeConfig N L => (plaquetteHolonomy (Zk * U) p).1.trace) =
        fun U => centerScalar N k * (plaquetteHolonomy U p).1.trace := by
      funext U
      have hhol : plaquetteHolonomy (Zk * U) p = centerPhase N k * plaquetteHolonomy U p := by
        change (Zk * U) (plaquetteBoundaryLinks p 0) *
            (Zk * U) (plaquetteBoundaryLinks p 1) *
            ((Zk * U) (plaquetteBoundaryLinks p 2))⁻¹ *
            ((Zk * U) (plaquetteBoundaryLinks p 3))⁻¹ =
          centerPhase N k * (U (plaquetteBoundaryLinks p 0) *
            U (plaquetteBoundaryLinks p 1) *
            (U (plaquetteBoundaryLinks p 2))⁻¹ *
            (U (plaquetteBoundaryLinks p 3))⁻¹)
        simp only [Pi.mul_apply, Zk, singleLinkMultiplier, e₀, ↓reduceIte,
          hne01, hne02, hne03, one_mul]
        group
      rw [hhol]
      change ((centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ)) *
        (plaquetteHolonomy U p).1).trace = _
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hpt, integral_const_mul]
  set I : ℂ := ∫ U : GaugeConfig N L, (plaquetteHolonomy U p).1.trace ∂(configHaar N L)
  have hsum : (∑ _k : ZMod N, I) = (∑ k : ZMod N, centerScalar N k) * I := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hrot k
  rw [sum_centerScalar_eq_zero hN, zero_mul, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hsum).resolve_left hNc

private theorem integral_totalPlaquetteRe_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) :
    ∫ U : GaugeConfig N L, totalPlaquetteRe U ∂(configHaar N L) = 0 := by
  unfold totalPlaquetteRe
  rw [integral_finsetSum _ fun p _ => by
    exact ((Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [integral_div]
  have htr_cont : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1.trace) :=
    (continuous_plaquetteHolonomy p).subtype_val.matrix_trace
  have hre : (∫ U : GaugeConfig N L, ((plaquetteHolonomy U p).1.trace).re ∂(configHaar N L)) =
      (∫ U : GaugeConfig N L, (plaquetteHolonomy U p).1.trace ∂(configHaar N L)).re :=
    Complex.reCLM.integral_comp_comm
      (htr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hre, integral_plaquetteHolonomy_trace_eq_zero hN hL p]
  simp

/-- At infinite temperature (`β = 0`), the 4D `SU(N)` average plaquette expectation vanishes
identically (`N ≥ 2`, `∀ μ, 2 ≤ L μ`). -/
theorem avgPlaquette_zero {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) :
    avgPlaquette N L 0 = 0 := by
  unfold avgPlaquette wilsonExpectation
  rw [partitionFunction_zero, div_one]
  have hpt : (fun U : GaugeConfig N L =>
      (∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) /
        (Fintype.card (Plaquette4D L) : ℝ) * boltzmannWeight 0 U) =
      fun U => totalPlaquetteRe U / (Fintype.card (Plaquette4D L) : ℝ) := by
    funext U
    unfold boltzmannWeight wilsonAction totalPlaquetteRe
    simp
  rw [hpt, integral_div, integral_totalPlaquetteRe_eq_zero hN hL, zero_div]

/-- **Strict All-Coupling Positivity of the 4D `SU(N)` Average Plaquette (`0 < u_p(β)`)**:
For every `N ≥ 2`, 4D periodic torus with `∀ μ, 2 ≤ L μ`, and `β > 0`,
`0 < avgPlaquette N L β`. -/
theorem avgPlaquette_pos {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 < β) :
    0 < avgPlaquette N L β := by
  have hP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) :=
    Nat.cast_pos.mpr (card_plaquette4D_pos L)
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  unfold avgPlaquette wilsonExpectation
  refine div_pos ?_ hZ_pos
  have hpull : (fun U : GaugeConfig N L =>
      (totalPlaquetteRe U / (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) =
      fun U => (Real.exp (-β * (Fintype.card (Plaquette4D L) : ℝ)) /
          (Fintype.card (Plaquette4D L) : ℝ)) *
        (totalPlaquetteRe U * Real.exp (β * totalPlaquetteRe U)) := by
    funext U
    unfold boltzmannWeight wilsonAction totalPlaquetteRe
    have hact : -(β * ∑ p : Plaquette4D L,
        (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) =
        (-β * (Fintype.card (Plaquette4D L) : ℝ)) +
          (β * ∑ p : Plaquette4D L, ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    rw [hact, Real.exp_add]
    ring
  change 0 < ∫ U : GaugeConfig N L,
    (totalPlaquetteRe U / (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U
      ∂(configHaar N L)
  rw [hpull, integral_const_mul]
  refine mul_pos (div_pos (Real.exp_pos _) hP_pos) ?_
  have hint_exp : Integrable (fun U : GaugeConfig N L =>
      totalPlaquetteRe U * Real.exp (β * totalPlaquetteRe U)) (configHaar N L) :=
    (continuous_totalPlaquetteRe.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_totalPlaquetteRe))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_lin : Integrable (totalPlaquetteRe (N := N) (L := L)) (configHaar N L) :=
    continuous_totalPlaquetteRe.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub : (∫ U : GaugeConfig N L,
      totalPlaquetteRe U * Real.exp (β * totalPlaquetteRe U) ∂(configHaar N L)) =
      ∫ U : GaugeConfig N L,
        totalPlaquetteRe U * (Real.exp (β * totalPlaquetteRe U) - 1) ∂(configHaar N L) := by
    have hfn : (fun U : GaugeConfig N L =>
        totalPlaquetteRe U * (Real.exp (β * totalPlaquetteRe U) - 1)) =
        fun U => totalPlaquetteRe U * Real.exp (β * totalPlaquetteRe U) - totalPlaquetteRe U := by
      funext U; ring
    rw [hfn, integral_sub hint_exp hint_lin, integral_totalPlaquetteRe_eq_zero hN hL, sub_zero]
  rw [hsub]
  let g : GaugeConfig N L → ℝ :=
    fun U => totalPlaquetteRe U * (Real.exp (β * totalPlaquetteRe U) - 1)
  have hg_cont : Continuous g :=
    continuous_totalPlaquetteRe.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_totalPlaquetteRe)).sub
        continuous_const)
  have hg_nn : 0 ≤ g := by
    intro U
    dsimp only [g]
    by_cases hx : 0 ≤ totalPlaquetteRe U
    · exact mul_nonneg hx (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (le_of_lt hβ) hx)))
    · have hx' : totalPlaquetteRe U < 0 := lt_of_not_ge hx
      have hexp : Real.exp (β * totalPlaquetteRe U) - 1 < 0 :=
        sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ hx'))
      exact le_of_lt (mul_pos_of_neg_of_neg hx' hexp)
  let U₁ : GaugeConfig N L := fun _ => 1
  have hU₁ : totalPlaquetteRe U₁ = (Fintype.card (Plaquette4D L) : ℝ) := by
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold totalPlaquetteRe
    have hp1 : ∀ p : Plaquette4D L, plaquetteHolonomy U₁ p = 1 := by
      intro p; unfold plaquetteHolonomy; simp [U₁]
    simp_rw [hp1]
    change (∑ _p : Plaquette4D L, ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re / (N : ℝ)) = _
    simp [Matrix.trace_one, hNr]
  have hg_ne : g U₁ ≠ 0 := by
    dsimp only [g]
    rw [hU₁]
    have hexp : 0 < Real.exp (β * (Fintype.card (Plaquette4D L) : ℝ)) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ hP_pos))
    exact ne_of_gt (mul_pos hP_pos hexp)
  exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hg_nn hg_ne

/-- Strict upper bound `avgPlaquette N L β < 1` at every finite coupling `β > 0` (`N ≥ 2`,
`∀ μ, 2 ≤ L μ`). -/
theorem avgPlaquette_lt_one {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ)
    {β : ℝ} (hβ : 0 < β) :
    avgPlaquette N L β < 1 := by
  have hle := avgPlaquette_le_casimir_ratio hN hL hβ
  have hN2 : (1 : ℝ) < (N : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hlt : (12 * β) / (((N : ℝ) ^ 2 - 1) + 12 * β) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact lt_of_le_of_lt hle hlt

/-! ## Section 2: Self-Contained Volume-Uniform Weak-Coupling UV Ordering (`u_p(β) → 1`) -/

private def sunIdBall (N : ℕ) (δ : ℝ) : Set (SUN N) :=
  { W : SUN N | ∀ i j : Fin N, ‖W.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ < δ }

private theorem isOpen_sunIdBall (N : ℕ) (δ : ℝ) : IsOpen (sunIdBall N δ) := by
  have h : sunIdBall N δ =
      ⋂ i : Fin N, ⋂ j : Fin N,
        { W : SUN N | ‖W.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ < δ } := by
    ext W
    simp [sunIdBall]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  have hentry : Continuous (fun W : SUN N => W.1 i j) := by
    have hm : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M i j)
      exact (continuous_apply j).comp (continuous_apply i)
    exact hm.comp continuous_subtype_val
  exact isOpen_lt (hentry.sub continuous_const).norm continuous_const

private theorem one_mem_sunIdBall (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (1 : SUN N) ∈ sunIdBall N δ := by
  intro i j
  change ‖(1 : Matrix (Fin N) (Fin N) ℂ) i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ < δ
  simpa using hδ

private theorem sunIdBall_measureReal_pos (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < (sunHaar N).real (sunIdBall N δ) := by
  have hpos : (sunHaar N) (sunIdBall N δ) ≠ 0 :=
    ((isOpen_sunIdBall N δ).measure_pos (sunHaar N) ⟨1, one_mem_sunIdBall N hδ⟩).ne'
  exact ENNReal.toReal_pos hpos (measure_ne_top (sunHaar N) _)

private theorem card_link4D_le_card_plaquette4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Link4D L) ≤ Fintype.card (Plaquette4D L) := by
  let f : Link4D L → Plaquette4D L
    | (x, ⟨0, _⟩) => ⟨(x, 0, 1), show (0 : Fin 4) < 1 by decide⟩
    | (x, ⟨1, _⟩) => ⟨(x, 0, 2), show (0 : Fin 4) < 2 by decide⟩
    | (x, ⟨2, _⟩) => ⟨(x, 0, 3), show (0 : Fin 4) < 3 by decide⟩
    | (x, ⟨3, _⟩) => ⟨(x, 1, 2), show (1 : Fin 4) < 2 by decide⟩
  refine Fintype.card_le_of_injective f ?_
  intro ⟨x₁, μ₁⟩ ⟨x₂, μ₂⟩ heq
  fin_cases μ₁ <;> fin_cases μ₂ <;>
    simp only [f, Subtype.mk.injEq, Prod.mk.injEq] at heq
  · exact Prod.ext heq.1 rfl
  · exact absurd heq.2.2 (by decide)
  · exact absurd heq.2.2 (by decide)
  · exact absurd heq.2.1 (by decide)
  · exact absurd heq.2.2 (by decide)
  · exact Prod.ext heq.1 rfl
  · exact absurd heq.2.2 (by decide)
  · exact absurd heq.2.1 (by decide)
  · exact absurd heq.2.2 (by decide)
  · exact absurd heq.2.2 (by decide)
  · exact Prod.ext heq.1 rfl
  · exact absurd heq.2.1 (by decide)
  · exact absurd heq.2.1 (by decide)
  · exact absurd heq.2.1 (by decide)
  · exact absurd heq.2.1 (by decide)
  · exact Prod.ext heq.1 rfl

private theorem mul_id_dist_le {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hB : B ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {a b : ℝ}
    (hA : ∀ i j : Fin N, ‖A i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ a)
    (hBb : ∀ i j : Fin N, ‖B i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ b) :
    ∀ i j : Fin N, ‖(A * B) i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ (N : ℝ) * a + b := by
  intro i j
  have hid : (A * B) i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j =
      (∑ k : Fin N, (A i k - (1 : Matrix (Fin N) (Fin N) ℂ) i k) * B k j) +
        (B i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j) := by
    have h1B : (1 * B : Matrix (Fin N) (Fin N) ℂ) = B := Matrix.one_mul B
    calc
      (A * B) i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j
          = ((A - 1) * B) i j + (B i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j) := by
            rw [Matrix.sub_mul, h1B, Matrix.sub_apply]
            ring
      _ = _ := by
            simp [Matrix.mul_apply, Matrix.sub_apply]
  rw [hid]
  calc
    ‖(∑ k : Fin N, (A i k - (1 : Matrix (Fin N) (Fin N) ℂ) i k) * B k j) +
        (B i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j)‖
        ≤ ‖∑ k : Fin N, (A i k - (1 : Matrix (Fin N) (Fin N) ℂ) i k) * B k j‖ +
            ‖B i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ := norm_add_le _ _
    _ ≤ (∑ k : Fin N, ‖(A i k - (1 : Matrix (Fin N) (Fin N) ℂ) i k) * B k j‖) + b :=
          add_le_add (norm_sum_le _ _) (hBb i j)
    _ ≤ (∑ _k : Fin N, a) + b := by
          refine add_le_add (Finset.sum_le_sum fun k _ => ?_) (le_refl b)
          rw [norm_mul]
          calc
            ‖A i k - (1 : Matrix (Fin N) (Fin N) ℂ) i k‖ * ‖B k j‖
                ≤ a * 1 := mul_le_mul (hA i k)
                    (entry_norm_le_one_of_mem_unitaryGroup hB k j) (norm_nonneg _)
                    (le_trans (norm_nonneg _) (hA i k))
            _ = a := mul_one a
    _ = (N : ℝ) * a + b := by simp

private theorem inv_mem_sunIdBall_le {N : ℕ} {W : SUN N} {δ : ℝ} (hW : W ∈ sunIdBall N δ) :
    ∀ i j : Fin N, ‖(W⁻¹).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ δ := by
  intro i j
  have hcoe : (W⁻¹).1 = W.1ᴴ := rfl
  rw [hcoe]
  have h1 : (W.1ᴴ i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j) =
      star (W.1 j i - (1 : Matrix (Fin N) (Fin N) ℂ) j i) := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [Matrix.conjTranspose_apply, hij, hji]
  rw [h1, norm_star]
  exact le_of_lt (hW j i)

/-- **Self-Contained Volume-Uniform Weak-Coupling UV Ordering (`1 - u_p(β) → 0`)**:
For every `N ≥ 1` and `ε > 0`, there exists a coupling threshold `β₀ > 0` **completely independent
of the 4D torus dimensions `L = (L_0, L_1, L_2, L_3)`** such that for every 4D periodic torus `L`
(`∀ μ, NeZero (L μ)`) and every `β ≥ β₀`,
`0 ≤ 1 - avgPlaquette N L β ≤ ε` (equivalently `1 - ε ≤ avgPlaquette N L β ≤ 1`). -/
theorem exists_beta_plaquetteDefect_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ}, β₀ ≤ β →
        0 ≤ 1 - avgPlaquette N L β ∧ 1 - avgPlaquette N L β ≤ ε := by
  set η : ℝ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  have hη_le1 : η ≤ 1 := min_le_right _ _
  have hη_leε : η ≤ ε := min_le_left _ _
  have hNr1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNr1
  set δ : ℝ := η / (16 * ((N : ℝ) ^ 3))
  have hδ_pos : 0 < δ := by positivity
  set v : ℝ := (sunHaar N).real (sunIdBall N δ)
  have hv_pos : 0 < v := sunIdBall_measureReal_pos N hδ_pos
  have hv_le1 : v ≤ 1 := by
    dsimp only [v]
    exact measureReal_le_one
  set β₀ : ℝ := max 1 ((4 / η) * Real.log (4 / (η * v)))
  refine ⟨β₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro L _ β hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hβ
  have hP_pos_nat : 1 ≤ Fintype.card (Plaquette4D L) := card_plaquette4D_pos L
  have hP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) := by exact_mod_cast hP_pos_nat
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  let D : GaugeConfig N L → ℝ := fun U =>
    ∑ p : Plaquette4D L, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
  have hD_cont : Continuous D := by
    refine continuous_finsetSum _ fun p _ => continuous_const.sub ?_
    exact (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _
  have hD_nn : ∀ U : GaugeConfig N L, 0 ≤ D U :=
    fun U => Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg hN U p
  have hD_le : ∀ U : GaugeConfig N L, D U ≤ 2 * (Fintype.card (Plaquette4D L) : ℝ) := by
    intro U
    calc
      D U ≤ ∑ _p : Plaquette4D L, (2 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
          ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
        have hge : -(N : ℝ) ≤ (plaquetteHolonomy U p).1.trace.re := (abs_le.mp habs).1
        have hdiv : (-1 : ℝ) ≤ ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) := by
          rw [le_div_iff₀ hNr_pos]; linarith
        linarith
      _ = 2 * (Fintype.card (Plaquette4D L) : ℝ) := by simp [mul_comm (2 : ℝ)]
  have hdefect_eq : 1 - avgPlaquette N L β =
      (∫ U : GaugeConfig N L, D U * boltzmannWeight β U ∂(configHaar N L)) /
        ((Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β) := by
    unfold avgPlaquette wilsonExpectation
    have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt hZ_pos
    have hP_ne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 := ne_of_gt hP_pos
    have hint_u : Integrable (fun U : GaugeConfig N L =>
        (totalPlaquetteRe U / (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U)
        (configHaar N L) :=
      ((continuous_totalPlaquetteRe.div_const _).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_bw : Integrable (fun U : GaugeConfig N L => boltzmannWeight β U) (configHaar N L) :=
      (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn : (fun U : GaugeConfig N L => D U * boltzmannWeight β U) =
        fun U => (Fintype.card (Plaquette4D L) : ℝ) *
          (boltzmannWeight β U -
            (totalPlaquetteRe U / (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) := by
      funext U
      dsimp only [D, totalPlaquetteRe]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hP_ne]
    rw [hfn, integral_const_mul, integral_sub hint_bw hint_u]
    change 1 - (∫ U : GaugeConfig N L,
        (totalPlaquetteRe U / (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U
          ∂(configHaar N L)) / partitionFunction N L β =
      ((Fintype.card (Plaquette4D L) : ℝ) *
        (partitionFunction N L β - ∫ U : GaugeConfig N L,
          (totalPlaquetteRe U / (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U
            ∂(configHaar N L))) /
        ((Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β)
    field_simp [hP_ne, hZ_ne]
  refine ⟨?_, ?_⟩
  · rw [hdefect_eq]
    exact div_nonneg (integral_nonneg fun U =>
      mul_nonneg (hD_nn U) (le_of_lt (boltzmannWeight_pos β U))) (by positivity)
  · let Bcfg : Set (GaugeConfig N L) := Set.univ.pi (fun _ : Link4D L => sunIdBall N δ)
    have hB_meas : MeasurableSet Bcfg :=
      MeasurableSet.univ_pi fun _ => (isOpen_sunIdBall N δ).measurableSet
    have hB_defect : ∀ U ∈ Bcfg,
        D U ≤ (η / 4) * (Fintype.card (Plaquette4D L) : ℝ) := by
      intro U hU
      have hp_le : ∀ p : Plaquette4D L,
          1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) ≤ η / 4 := by
        intro p
        let W₁ := U (p.1.1, p.1.2.1)
        let W₂ := U (shiftSite p.1.1 p.1.2.1, p.1.2.2)
        let W₃ := U (shiftSite p.1.1 p.1.2.2, p.1.2.1)
        let W₄ := U (p.1.1, p.1.2.2)
        have h1 : ∀ i j, ‖W₁.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ δ :=
          fun i j => le_of_lt (hU (p.1.1, p.1.2.1) trivial i j)
        have h2 : ∀ i j, ‖W₂.1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ δ :=
          fun i j => le_of_lt (hU (shiftSite p.1.1 p.1.2.1, p.1.2.2) trivial i j)
        have h3 : ∀ i j, ‖(W₃⁻¹).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ δ :=
          inv_mem_sunIdBall_le (hU (shiftSite p.1.1 p.1.2.2, p.1.2.1) trivial)
        have h4 : ∀ i j, ‖(W₄⁻¹).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ δ :=
          inv_mem_sunIdBall_le (hU (p.1.1, p.1.2.2) trivial)
        have h12 := mul_id_dist_le
          ((Matrix.mem_specialUnitaryGroup_iff.mp W₂.2).1) h1 h2
        have h123 := mul_id_dist_le
          ((Matrix.mem_specialUnitaryGroup_iff.mp (W₃⁻¹).2).1) h12 h3
        have h1234 := mul_id_dist_le
          ((Matrix.mem_specialUnitaryGroup_iff.mp (W₄⁻¹).2).1) h123 h4
        have hdiag : ∀ i : Fin N, 1 - ((plaquetteHolonomy U p).1 i i).re ≤ η / 4 := by
          intro i
          have hentry : ‖(plaquetteHolonomy U p).1 i i - 1‖ ≤
              (N : ℝ) * ((N : ℝ) * ((N : ℝ) * δ + δ) + δ) + δ := by
            simpa [plaquetteHolonomy, W₁, W₂, W₃, W₄] using h1234 i i
          have hre_le : 1 - ((plaquetteHolonomy U p).1 i i).re ≤
              ‖(plaquetteHolonomy U p).1 i i - 1‖ := by
            have h1' : 1 - ((plaquetteHolonomy U p).1 i i).re =
                (1 - (plaquetteHolonomy U p).1 i i).re := by simp
            rw [h1', norm_sub_rev]
            exact Complex.re_le_norm _
          have hN3 : (N : ℝ) * ((N : ℝ) * ((N : ℝ) * δ + δ) + δ) + δ ≤ η / 4 := by
            have hN12 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
            have hN23 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
            have h13 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by linarith
            have hN13 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by linarith
            have hpoly : (N : ℝ) * ((N : ℝ) * ((N : ℝ) * δ + δ) + δ) + δ ≤
                4 * ((N : ℝ) ^ 3) * δ := by
              have hexp : (N : ℝ) * ((N : ℝ) * ((N : ℝ) * δ + δ) + δ) + δ =
                  ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 + (N : ℝ) + 1) * δ := by ring
              rw [hexp]
              exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
            have h4δ : 4 * ((N : ℝ) ^ 3) * δ = η / 4 := by
              dsimp only [δ]
              have hN3_ne : (N : ℝ) ^ 3 ≠ 0 := by positivity
              field_simp [hN3_ne]
              ring
            linarith
          exact le_trans hre_le (le_trans hentry hN3)
        have htr : ((plaquetteHolonomy U p).1.trace.re) =
            ∑ i : Fin N, ((plaquetteHolonomy U p).1 i i).re := by
          change Complex.reAddGroupHom (∑ i : Fin N, (plaquetteHolonomy U p).1 i i) = _
          exact map_sum Complex.reAddGroupHom _ _
        rw [htr]
        have hsum : (∑ i : Fin N, (1 - ((plaquetteHolonomy U p).1 i i).re)) ≤
            (N : ℝ) * (η / 4) := by
          calc
            (∑ i : Fin N, (1 - ((plaquetteHolonomy U p).1 i i).re))
                ≤ ∑ _i : Fin N, (η / 4) := Finset.sum_le_sum fun i _ => hdiag i
            _ = (N : ℝ) * (η / 4) := by simp
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hsum
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hNr_pos]
        linarith
      calc
        D U ≤ ∑ _p : Plaquette4D L, (η / 4) := Finset.sum_le_sum fun p _ => hp_le p
        _ = (η / 4) * (Fintype.card (Plaquette4D L) : ℝ) := by simp [mul_comm (η / 4)]
    have hZ_lower : Real.exp (-(β * (η / 4) * (Fintype.card (Plaquette4D L) : ℝ))) *
        (v ^ Fintype.card (Plaquette4D L)) ≤ partitionFunction N L β := by
      set c₀ : ℝ := Real.exp (-(β * (η / 4) * (Fintype.card (Plaquette4D L) : ℝ)))
      have hc₀_pos : 0 < c₀ := Real.exp_pos _
      have hvol_eq : (configHaar N L).real Bcfg = v ^ Fintype.card (Link4D L) := by
        unfold configHaar
        dsimp only [Bcfg, v]
        simp only [Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
          ENNReal.toReal_pow]
      have hv_pow : v ^ Fintype.card (Plaquette4D L) ≤ v ^ Fintype.card (Link4D L) :=
        pow_le_pow_of_le_one (le_of_lt hv_pos) hv_le1 (card_link4D_le_card_plaquette4D L)
      calc
        c₀ * (v ^ Fintype.card (Plaquette4D L))
            ≤ c₀ * (v ^ Fintype.card (Link4D L)) :=
              mul_le_mul_of_nonneg_left hv_pow (le_of_lt hc₀_pos)
        _ = ∫ _U in Bcfg, c₀ ∂(configHaar N L) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, hvol_eq]
        _ ≤ ∫ U in Bcfg, boltzmannWeight β U ∂(configHaar N L) := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn hB_meas ?_
              intro U hU
              dsimp only [c₀, boltzmannWeight, wilsonAction]
              apply Real.exp_le_exp.mpr
              rw [neg_le_neg_iff]
              have hd := hB_defect U hU
              nlinarith
        _ ≤ partitionFunction N L β := by
              unfold partitionFunction
              exact setIntegral_le_integral
                ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (Filter.Eventually.of_forall fun U => le_of_lt (boltzmannWeight_pos β U))
    have hnum_upper : (∫ U : GaugeConfig N L, D U * boltzmannWeight β U ∂(configHaar N L)) ≤
        (η / 2) * (Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β +
          2 * (Fintype.card (Plaquette4D L) : ℝ) *
            Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) := by
      have hpt : ∀ U : GaugeConfig N L,
          D U * boltzmannWeight β U ≤
            ((η / 2) * (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U +
              2 * (Fintype.card (Plaquette4D L) : ℝ) *
                Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) := by
        intro U
        have htail_nn : 0 ≤ 2 * (Fintype.card (Plaquette4D L) : ℝ) *
            Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) := by positivity
        by_cases hle : D U ≤ (η / 2) * (Fintype.card (Plaquette4D L) : ℝ)
        · have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt (boltzmannWeight_pos β U))
          linarith
        · have hgt : (η / 2) * (Fintype.card (Plaquette4D L) : ℝ) < D U := lt_of_not_ge hle
          have hbw : boltzmannWeight β U ≤
              Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) := by
            unfold boltzmannWeight wilsonAction
            apply Real.exp_le_exp.mpr
            rw [neg_le_neg_iff]
            have hmul := mul_le_mul_of_nonneg_left (le_of_lt hgt) (le_of_lt hβ_pos)
            dsimp only [D] at hmul
            linarith
          have h2 : D U * boltzmannWeight β U ≤
              2 * (Fintype.card (Plaquette4D L) : ℝ) *
                Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) :=
            mul_le_mul (hD_le U) hbw (le_of_lt (boltzmannWeight_pos β U))
              (mul_nonneg zero_le_two (le_of_lt hP_pos))
          have hhead_nn : 0 ≤ ((η / 2) * (Fintype.card (Plaquette4D L) : ℝ)) *
              boltzmannWeight β U :=
            mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hη_pos) zero_le_two) (le_of_lt hP_pos))
              (le_of_lt (boltzmannWeight_pos β U))
          linarith
      have hint_lhs : Integrable (fun U : GaugeConfig N L => D U * boltzmannWeight β U)
          (configHaar N L) :=
        (hD_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_bw : Integrable (fun U : GaugeConfig N L =>
          ((η / 2) * (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U) (configHaar N L) :=
        (continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc
        (∫ U : GaugeConfig N L, D U * boltzmannWeight β U ∂(configHaar N L))
            ≤ ∫ U : GaugeConfig N L,
                (((η / 2) * (Fintype.card (Plaquette4D L) : ℝ)) * boltzmannWeight β U +
                  2 * (Fintype.card (Plaquette4D L) : ℝ) *
                    Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))))
                ∂(configHaar N L) :=
              integral_mono hint_lhs (hint_bw.add (integrable_const _)) hpt
        _ = (η / 2) * (Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β +
              2 * (Fintype.card (Plaquette4D L) : ℝ) *
                Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) := by
              rw [integral_add hint_bw (integrable_const _), integral_const_mul]
              simp [partitionFunction, Measure.real, measure_univ]
    rw [hdefect_eq]
    have hdiv_le : (∫ U : GaugeConfig N L, D U * boltzmannWeight β U ∂(configHaar N L)) /
          ((Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β) ≤
        η / 2 + 2 * (Real.exp (-(β * (η / 4))) / v) ^ Fintype.card (Plaquette4D L) := by
      have h1 := div_le_div_of_nonneg_right hnum_upper (by positivity :
        0 ≤ (Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β)
      have hP_ne : (Fintype.card (Plaquette4D L) : ℝ) ≠ 0 := ne_of_gt hP_pos
      have hZ_ne : partitionFunction N L β ≠ 0 := ne_of_gt hZ_pos
      have hsplit : ((η / 2) * (Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β +
            2 * (Fintype.card (Plaquette4D L) : ℝ) *
              Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ)))) /
            ((Fintype.card (Plaquette4D L) : ℝ) * partitionFunction N L β) =
          η / 2 + 2 * (Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) /
            partitionFunction N L β) := by
        field_simp [hP_ne, hZ_ne]
      rw [hsplit] at h1
      have hratio : Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) /
            partitionFunction N L β ≤
          (Real.exp (-(β * (η / 4))) / v) ^ Fintype.card (Plaquette4D L) := by
        have hlow_pos : 0 < Real.exp (-(β * (η / 4) * (Fintype.card (Plaquette4D L) : ℝ))) *
            (v ^ Fintype.card (Plaquette4D L)) := by positivity
        calc
          Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) /
              partitionFunction N L β
              ≤ Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) /
                  (Real.exp (-(β * (η / 4) * (Fintype.card (Plaquette4D L) : ℝ))) *
                    (v ^ Fintype.card (Plaquette4D L))) :=
                div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) hlow_pos hZ_lower
          _ = (Real.exp (-(β * (η / 4))) / v) ^ Fintype.card (Plaquette4D L) := by
                rw [div_pow, ← Real.exp_nat_mul]
                have hexp_split : Real.exp (-(β * (η / 2) * (Fintype.card (Plaquette4D L) : ℝ))) =
                    Real.exp ((Fintype.card (Plaquette4D L) : ℝ) * (-(β * (η / 4)))) *
                      Real.exp (-(β * (η / 4) * (Fintype.card (Plaquette4D L) : ℝ))) := by
                  rw [← Real.exp_add]
                  congr 1; ring
                rw [hexp_split]
                have he1_ne : Real.exp (-(β * (η / 4) * (Fintype.card (Plaquette4D L) : ℝ))) ≠ 0 :=
                  ne_of_gt (Real.exp_pos _)
                have hv_ne : v ^ Fintype.card (Plaquette4D L) ≠ 0 := ne_of_gt (pow_pos hv_pos _)
                field_simp [he1_ne, hv_ne]
      linarith
    have hbase_le : Real.exp (-(β * (η / 4))) / v ≤ η / 4 := by
      have hlog : (4 / η) * Real.log (4 / (η * v)) ≤ β :=
        le_trans (le_max_right _ _) hβ
      have hlog2 : Real.log (4 / (η * v)) ≤ β * (η / 4) := by
        have hη_ne : η ≠ 0 := ne_of_gt hη_pos
        have hmul := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ η / 4)
        have hsimp : ((4 / η) * Real.log (4 / (η * v))) * (η / 4) = Real.log (4 / (η * v)) := by
          field_simp [hη_ne]
        linarith
      have hexp_ge : 4 / (η * v) ≤ Real.exp (β * (η / 4)) := by
        rw [← Real.exp_log (by positivity : 0 < 4 / (η * v))]
        exact Real.exp_le_exp.mpr hlog2
      rw [div_le_iff₀ hv_pos, Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have hmul2 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (η / 4) * v)
      have h1 : ((η / 4) * v) * (4 / (η * v)) = 1 := by
        have hη_ne : η ≠ 0 := ne_of_gt hη_pos
        have hv_ne : v ≠ 0 := ne_of_gt hv_pos
        field_simp [hη_ne, hv_ne]
      linarith
    have hbase_nn : 0 ≤ Real.exp (-(β * (η / 4))) / v := by positivity
    have hbase_le1 : Real.exp (-(β * (η / 4))) / v ≤ 1 := by linarith
    have hpow_le : (Real.exp (-(β * (η / 4))) / v) ^ Fintype.card (Plaquette4D L) ≤ η / 4 := by
      calc
        (Real.exp (-(β * (η / 4))) / v) ^ Fintype.card (Plaquette4D L)
            ≤ (Real.exp (-(β * (η / 4))) / v) ^ 1 :=
              pow_le_pow_of_le_one hbase_nn hbase_le1 hP_pos_nat
        _ = Real.exp (-(β * (η / 4))) / v := pow_one _
        _ ≤ η / 4 := hbase_le
    linarith

end TruthMines.YangMills4DMassGap
