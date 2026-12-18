import TruthMines.AbsolutePPTSeparability.SymmetricExtensionIdentityMinusPure
import TruthMines.AbsolutePPTSeparability.WernerStatesAPPT

/-!
# All-Dimension Absolute Two-Copy Bose-Symmetric Extendibility of APPT Werner States

Addresses the symmetric-extension open problem posed in Section 7 (Outlook, p. 16) — in direct
connection with the Section 6.1 absolutely PPT Werner state interval `[-1 / (n - 1), 1 / n]` — of
S. Arunachalam, N. Johnston, and V. Russo, *"Is Absolute Separability Determined by the Partial
Transpose?"*, *Quantum Inf. Comput.* **15**(7&8), 0694–0720 (2015), `arXiv:1405.5853v3`:

> "For instance, are there other separability criteria that can be shown to be incapable of
> detecting entanglement in absolutely PPT states? There are separability criteria such as those
> based on covariance matrices [55] and symmetric extensions [56] for which we still do not know
> the answer."

Here `[56]` is A. C. Doherty, P. A. Parrilo, and F. M. Spedalieri, *"Complete family of
separability criteria"*, *Phys. Rev. A* **69**, 022308 (2004), `arXiv:quant-ph/0308032`. Focusing on
the bare (`(1, 2)`) two-copy Bose-symmetric extension criterion of M. Navascués, M. Owari, and
M. B. Plenio, *Phys. Rev. A* **80**, 052306 (2009), `arXiv:0906.2731` (Definition 1, p. 2; the
base non-PPT Bose-symmetric extension condition of `[DPS04]`, Section II, Eqs. (5)–(6), before
adding the PPT constraints of Eqs. (7)–(8)), we prove unconditionally
(`wernerState_isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT`) that for **every** local dimension
`n ≥ 2` and **every** `α ∈ [-1 / (n - 1), 1 / n]` — including the subinterval
`[-1 / (n - 1), -n / (n² - 2))` for `n ≥ 3` outside the Gurvits–Barnum separable ball
(`Phys. Rev. A` **66**, 062311 (2002), `arXiv:quant-ph/0204159`, Corollary 3) where absolute
separability remains unresolved — **every** global unitary conjugate
`U (wernerState n α) Uᴴ` (`U ∈ U(n × n)`) admits an explicit two-copy Bose-symmetric extension
(`IsAbsolutelyTwoBoseExtendible (wernerState n α)`).

## Proof Architecture

By affine linearity of `1 - α • swapMatrix n` in `α`, it suffices to establish two-copy
Bose-symmetric extendibility across all `U ∈ U(n × n)` at the two APPT boundary endpoints
`α_hi = 1 / n` and `α_lo = -1 / (n - 1)`:

1. **All-dimension upper endpoint `α = 1 / n` (`n ≥ 2`)**: for `P = U (antiSymmProj n) Uᴴ`
   (`0 ≤ P ≤ 1`, `0 ≤ P_A ≤ n • 1`), the affine right-inverse operator decomposes as a sum of
   three positive semidefinite terms:
   `2(n + 1) M - Tr_B(M) ⊗ I_n = ((n - 2)(n + 1) / n) • 1 + (2 / n) • ((n • 1 - P_A) ⊗ I_n) + (4(n + 1) / n) • P ≥ 0`.
2. **High-dimension lower endpoint `α = -1 / (n - 1)` (`n ≥ 4`)**: rescaling by `(n - 1) / 2 > 0`
   to `N = (n / 2) • 1 - P`,
   `2(n + 1) N - Tr_B(N) ⊗ I_n = ((n² - 2n - 4) / 2) • 1 + 2(n + 1) • (1 - P) + (P_A ⊗ I_n) ≥ 0`
   since `n² - 2n - 4 = (n - 4)(n + 2) + 4 > 0` for all `n ≥ 4`.
3. **Two-qubit lower endpoint `n = 2, α = -1`**: `1 + swapMatrix 2 = 2 • (1 - |Ψ⁻⟩⟨Ψ⁻|)`, handled
   directly by our universal identity-minus-pure-state extension theorem
   `isTwoBoseExtendible_unitaryConj_one_sub_pureStateProj`.
4. **Critical `3 ⊗ 3` lower endpoint `n = 3, α = -1 / 2` (`three_by_three_affine_bose_posSemidef`)**:
   although the scalar identity term vanishes negatively (`(3² - 6 - 4) / 2 = -1 / 2 < 0`), for
   every `3 ⊗ 3` orthogonal projection `P` (`P² = P`, `Pᴴ = P`) of trace `3`, diagonalizing the
   reduced state of a test unit vector `ψ` (`0 ≤ y_0 ≤ y_1 ≤ y_2`, `y_0 + y_1 + y_2 = 1`) and
   combining slice Cauchy–Schwarz `p μ_i ≥ E_i` with `μ_0 + μ_1 + μ_2 = 3` and the rational
   harmonic cap `∑_{i=0}^2 y_i / d_i ≤ 1 / 8` proves `(15 / 2) • 1 + (P_A ⊗ I_3) - 8 • P ≥ 0`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

private theorem unitaryConj_posSemidef {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (unitaryConj U A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun x => ?_⟩
  · change (U * A * Uᴴ)ᴴ = U * A * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.1.eq, Matrix.mul_assoc]
  · unfold unitaryConj
    have hq : star x ⬝ᵥ (U * A * Uᴴ).mulVec x = star (Uᴴ.mulVec x) ⬝ᵥ A.mulVec (Uᴴ.mulVec x) := by
      have h1 : (U * A * Uᴴ).mulVec x = (Uᴴ)ᴴ.mulVec (A.mulVec (Uᴴ.mulVec x)) := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hq]
    exact hA.2 (Uᴴ.mulVec x)

private theorem partialTraceB_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix (α × β) (α × β) ℂ} (hA : A.PosSemidef) :
    (partialTraceB A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨partialTraceB_isHermitian hA.1, fun x => ?_⟩
  let xb : β → α × β → ℂ := fun b p => if p.2 = b then x p.1 else 0
  have hsum : star x ⬝ᵥ (partialTraceB A).mulVec x =
      ∑ b : β, star (xb b) ⬝ᵥ A.mulVec (xb b) := by
    have hterm : ∀ b : β,
        star (xb b) ⬝ᵥ A.mulVec (xb b) =
          ∑ a₁ : α, star (x a₁) * ∑ a₂ : α, A (a₁, b) (a₂, b) * x a₂ := fun b => by
      simp only [xb, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b₂ _ hb₂; simp [hb₂]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b₁ _ hb₁; simp [hb₁]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, partialTraceB_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.sum_mul]
  rw [hsum]
  exact Finset.sum_nonneg fun b _ => hA.2 (xb b)

private theorem partialTraceB_one {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β] :
    partialTraceB (1 : Matrix (α × β) (α × β) ℂ) =
      ((Fintype.card β : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
  apply Matrix.ext; intro a₁ a₂
  simp only [partialTraceB_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · have hne : ∀ j : β, (a₁, j) ≠ (a₂, j) := fun _ h => ha (Prod.mk.inj h).1
    simp only [Matrix.one_apply_ne (hne _), Matrix.one_apply_ne ha, Finset.sum_const_zero, mul_zero]

private theorem swapMatrix_mul_self (n : ℕ) :
    swapMatrix n * swapMatrix n = (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) := by
  apply Matrix.ext; intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (b₁, a₁)]
  · simp only [true_and, ↓reduceIte, one_mul]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [Matrix.one_apply, Prod.mk.injEq, ha, hb]
  · intro ⟨c, d⟩ _ hne
    have hnot : ¬ (a₁ = d ∧ b₁ = c) := fun ⟨h1, h2⟩ => hne (Prod.ext h2.symm h1.symm)
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem antiSymmProj_mul_self (n : ℕ) :
    antiSymmProj n * antiSymmProj n = antiSymmProj n := by
  unfold antiSymmProj
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, swapMatrix_mul_self]
  apply Matrix.ext; intro p q
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private theorem unitaryConj_one_sub_smul_swap_eq {n : ℕ}
    {U : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n × Fin n) ℂ) (α : ℝ) :
    unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - (α : ℂ) • swapMatrix n) =
      ((1 - α : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
        ((2 * α : ℝ) : ℂ) • unitaryConj U (antiSymmProj n) := by
  have hU_inv' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  rw [one_sub_smul_swap_eq_antiSymmProj]
  unfold unitaryConj
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hU_inv']

/-- **All-dimension upper endpoint (`α = 1 / n`, `n ≥ 2`)**: every unitary conjugate of
`1 - (1 / n) • swapMatrix n` admits an explicit two-copy Bose-symmetric extension via the affine
right-inverse criterion. -/
private theorem isTwoBoseExtendible_upperEndpoint {n : ℕ} (hn : 2 ≤ n)
    {U : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n × Fin n) ℂ) :
    IsTwoBoseExtendible
      (unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
        (((1 / (n : ℝ) : ℝ)) : ℂ) • swapMatrix n)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_c_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hU_inv' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  rcases antiSymmProj_properties n with ⟨hP0_psd, hIP0_psd, _⟩
  let P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := unitaryConj U (antiSymmProj n)
  have hP_psd : P.PosSemidef := unitaryConj_posSemidef U hP0_psd
  have hIP_eq : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P =
      unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - antiSymmProj n) := by
    dsimp only [P, unitaryConj]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_inv']
  have hIP_psd : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P).PosSemidef := by
    rw [hIP_eq]; exact unitaryConj_posSemidef U hIP0_psd
  have hPA_ub : (((n : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - partialTraceB P).PosSemidef := by
    have hp := partialTraceB_posSemidef hIP_psd
    rw [partialTraceB_sub, partialTraceB_one, Fintype.card_fin] at hp
    exact hp
  let M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
      (((1 / (n : ℝ) : ℝ)) : ℂ) • swapMatrix n)
  refine isTwoBoseExtendible_of_two_mul_succ_smul_sub_kron_posSemidef ?_
  have hM_eq : M = ((1 - 1 / (n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
      ((2 * (1 / (n : ℝ)) : ℝ) : ℂ) • P :=
    unitaryConj_one_sub_smul_swap_eq hU (1 / (n : ℝ))
  have hpt_M : partialTraceB M =
      ((((n : ℝ) - 1 : ℝ)) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        ((2 / (n : ℝ) : ℝ) : ℂ) • partialTraceB P := by
    rw [hM_eq, partialTraceB_add, partialTraceB_smul, partialTraceB_smul, partialTraceB_one,
      Fintype.card_fin]
    apply Matrix.ext; intro a₁ a₂
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; field_simp [hn_c_ne]
  have hdecomp : (((2 * ((n : ℝ) + 1) : ℝ)) : ℂ) • M -
      kron (partialTraceB M) (1 : Matrix (Fin n) (Fin n) ℂ) =
      ((((((n : ℝ) - 2) * ((n : ℝ) + 1)) / (n : ℝ) : ℝ)) : ℂ) •
        (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
      (((2 / (n : ℝ) : ℝ)) : ℂ) •
        kron (((n : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - partialTraceB P)
          (1 : Matrix (Fin n) (Fin n) ℂ) +
      ((((4 * ((n : ℝ) + 1)) / (n : ℝ) : ℝ)) : ℂ) • P := by
    rw [hpt_M, hM_eq]
    apply Matrix.ext; intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kron_apply, smul_eq_mul]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
    · subst ha; subst hb
      simp only [Matrix.one_apply_eq]
      push_cast; field_simp [hn_c_ne]; ring
    · have hpq : (a₁, b₁) ≠ (a₂, b₂) := fun h => hb (Prod.mk.inj h).2
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne hb, mul_zero, add_zero, sub_zero,
        zero_add]
      push_cast; field_simp [hn_c_ne]; ring
    · have hpq : (a₁, b₁) ≠ (a₂, b₂) := fun h => ha (Prod.mk.inj h).1
      subst hb
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne ha, Matrix.one_apply_eq]
      push_cast; field_simp [hn_c_ne]; ring
    · have hpq : (a₁, b₁) ≠ (a₂, b₂) := fun h => ha (Prod.mk.inj h).1
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne ha, Matrix.one_apply_ne hb,
        mul_zero, add_zero, sub_zero, zero_add]
      push_cast; field_simp [hn_c_ne]; ring
  rw [hdecomp]
  have hc1 : (0 : ℂ) ≤ ((((((n : ℝ) - 2) * ((n : ℝ) + 1)) / (n : ℝ) : ℝ)) : ℂ) := by
    rw [Complex.le_def]; refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hn_pos.le
  have hc2 : (0 : ℂ) ≤ (((2 / (n : ℝ) : ℝ)) : ℂ) := by
    rw [Complex.le_def]; refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    exact div_nonneg (by norm_num) hn_pos.le
  have hc3 : (0 : ℂ) ≤ ((((4 * ((n : ℝ) + 1)) / (n : ℝ) : ℝ)) : ℂ) := by
    rw [Complex.le_def]; refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    exact div_nonneg (by linarith) hn_pos.le
  exact ((Matrix.PosSemidef.one.smul hc1).add
    ((kron_posSemidef_one hPA_ub).smul hc2)).add (hP_psd.smul hc3)

/-- **High-dimension lower endpoint (`α = -1 / (n - 1)`, `n ≥ 4`)**: every unitary conjugate of
`1 + (1 / (n - 1)) • swapMatrix n` admits an explicit two-copy Bose-symmetric extension via the
affine right-inverse criterion. -/
private theorem isTwoBoseExtendible_lowerEndpoint_ge_four {n : ℕ} (hn : 4 ≤ n)
    {U : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n × Fin n) ℂ) :
    IsTwoBoseExtendible
      (unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
        (((-1 / ((n : ℝ) - 1) : ℝ)) : ℂ) • swapMatrix n)) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn1_c_ne : ((n : ℂ) - 1) ≠ 0 := by
    have : (((n : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1_pos.ne'
    simpa using this
  have hU_inv' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  rcases antiSymmProj_properties n with ⟨hP0_psd, hIP0_psd, _⟩
  let P : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := unitaryConj U (antiSymmProj n)
  have hP_psd : P.PosSemidef := unitaryConj_posSemidef U hP0_psd
  have hIP_psd : ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P).PosSemidef := by
    have hIP_eq : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P =
        unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - antiSymmProj n) := by
      dsimp only [P, unitaryConj]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_inv']
    rw [hIP_eq]; exact unitaryConj_posSemidef U hIP0_psd
  let N : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    (((n : ℝ) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P
  have hM_eq : unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
        (((-1 / ((n : ℝ) - 1) : ℝ)) : ℂ) • swapMatrix n) =
      (((2 / ((n : ℝ) - 1) : ℝ)) : ℂ) • N := by
    rw [unitaryConj_one_sub_smul_swap_eq hU (-1 / ((n : ℝ) - 1))]
    dsimp only [N, P]
    apply Matrix.ext; intro p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; field_simp [hn1_c_ne]; ring
  rw [hM_eq]
  refine (isTwoBoseExtendible_of_two_mul_succ_smul_sub_kron_posSemidef ?_).smul_ofReal
    (div_nonneg (by norm_num) hn1_pos.le)
  have hpt_N : partialTraceB N =
      ((((n : ℝ) ^ 2 / 2 : ℝ)) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - partialTraceB P := by
    dsimp only [N]
    rw [partialTraceB_sub, partialTraceB_smul, partialTraceB_one, Fintype.card_fin]
    apply Matrix.ext; intro a₁ a₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  let c1_ge4 : ℝ := ((n : ℝ) ^ 2 - 2 * (n : ℝ) - 4) / 2
  let c2_ge4 : ℝ := 2 * ((n : ℝ) + 1)
  have hdecomp : (((2 * ((n : ℝ) + 1) : ℝ)) : ℂ) • N -
      kron (partialTraceB N) (1 : Matrix (Fin n) (Fin n) ℂ) =
      (c1_ge4 : ℂ) • (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) +
      (c2_ge4 : ℂ) • ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - P) +
      kron (partialTraceB P) (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [hpt_N]
    dsimp only [N, c1_ge4, c2_ge4]
    apply Matrix.ext; intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kron_apply, smul_eq_mul]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
    · subst ha; subst hb; simp only [Matrix.one_apply_eq]; push_cast; ring
    · have hpq : (a₁, b₁) ≠ (a₂, b₂) := fun h => hb (Prod.mk.inj h).2
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne hb]; push_cast; ring
    · have hpq : (a₁, b₁) ≠ (a₂, b₂) := fun h => ha (Prod.mk.inj h).1
      subst hb
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne ha, Matrix.one_apply_eq]
      push_cast; ring
    · have hpq : (a₁, b₁) ≠ (a₂, b₂) := fun h => ha (Prod.mk.inj h).1
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne ha, Matrix.one_apply_ne hb]
      push_cast; ring
  rw [hdecomp]
  have hc1 : (0 : ℂ) ≤ (c1_ge4 : ℂ) := by
    rw [Complex.le_def]; refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re, c1_ge4]
    nlinarith
  have hc2 : (0 : ℂ) ≤ (c2_ge4 : ℂ) := by
    rw [Complex.le_def]; refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re, c2_ge4]
    linarith
  exact ((Matrix.PosSemidef.one.smul hc1).add (hIP_psd.smul hc2)).add
    (kron_posSemidef_one (partialTraceB_posSemidef hP_psd))

/-- **Two-qubit lower endpoint (`n = 2, α = -1`)**: `1 + swapMatrix 2 = 2 • (1 - |Ψ⁻⟩⟨Ψ⁻|)`, so
every global unitary conjugate admits a two-copy Bose-symmetric extension via
`isTwoBoseExtendible_unitaryConj_one_sub_pureStateProj`. -/
private theorem isTwoBoseExtendible_lowerEndpoint_two
    {U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    IsTwoBoseExtendible
      (unitaryConj U ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        (((-1 / ((2 : ℝ) - 1) : ℝ)) : ℂ) • swapMatrix 2)) := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  let ψ : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 1) then (s : ℂ) else if p = (1, 0) then -(s : ℂ) else 0
  have hs_sq : s * s = 1 / 2 := by
    dsimp only [s]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hψ_norm : (∑ p : Fin 2 × Fin 2, Complex.normSq (ψ p)) = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ψ, Prod.mk.injEq, Fin.zero_eq_one_iff, Nat.succ_ne_self, and_false, false_and,
      ↓reduceIte, Complex.normSq_zero, Complex.normSq_neg, Complex.normSq_ofReal, hs_sq]
    norm_num
  have hanti : antiSymmProj 2 = pureStateProj ψ := by
    apply Matrix.ext; intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hsc : (s : ℂ) * (s : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, hs_sq]; push_cast; rfl
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [antiSymmProj, swapMatrix, pureStateProj, ψ, Fin.zero_eta, Fin.mk_one, hsc]
  have heq : unitaryConj U ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        (((-1 / ((2 : ℝ) - 1) : ℝ)) : ℂ) • swapMatrix 2) =
      ((2 : ℝ) : ℂ) •
        unitaryConj U ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - pureStateProj ψ) := by
    have hU_inv' : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
    rw [unitaryConj_one_sub_smul_swap_eq hU (-1 / ((2 : ℝ) - 1)), hanti]
    unfold unitaryConj
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_inv']
    apply Matrix.ext; intro p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; norm_num; ring
  rw [heq]
  exact (isTwoBoseExtendible_unitaryConj_one_sub_pureStateProj hψ_norm hU).smul_ofReal (by norm_num)

/-! ### Critical `3 ⊗ 3` Lower Endpoint (`n = 3, α = -1 / 2`) -/

private theorem three_by_three_harmonic_cap {y₀ y₁ y₂ : ℝ}
    (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hsum : y₀ + y₁ + y₂ = 1) :
    y₀ / (15 / 2 + 3 * y₀) + y₁ / (15 / 2 + y₁ + 2 * y₀) + y₂ / (15 / 2 + y₂ + 2 * y₀) ≤
      1 / 8 := by
  let c : ℝ := 15 / 2 + 2 * y₀
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hd₀_pos : 0 < 15 / 2 + 3 * y₀ := by linarith
  have hd₁_pos : 0 < c + y₁ := by linarith
  have hd₂_pos : 0 < c + y₂ := by linarith
  have hcm_pos : 0 < c + (y₁ + y₂) / 2 := by linarith
  have hstep1 : y₁ / (c + y₁) + y₂ / (c + y₂) ≤ (y₁ + y₂) / (c + (y₁ + y₂) / 2) := by
    have hdiff : (y₁ + y₂) / (c + (y₁ + y₂) / 2) - (y₁ / (c + y₁) + y₂ / (c + y₂)) =
        ((c / 2) * (y₁ - y₂) ^ 2) / ((c + (y₁ + y₂) / 2) * (c + y₁) * (c + y₂)) := by
      field_simp [hcm_pos.ne', hd₁_pos.ne', hd₂_pos.ne']
      ring
    have hnn : 0 ≤ ((c / 2) * (y₁ - y₂) ^ 2) / ((c + (y₁ + y₂) / 2) * (c + y₁) * (c + y₂)) :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_nonneg (mul_nonneg hcm_pos.le hd₁_pos.le) hd₂_pos.le)
    linarith
  have hstep2 : y₀ / (15 / 2 + 3 * y₀) + (1 - y₀) / (c + (1 - y₀) / 2) ≤ 1 / 8 := by
    have h15_eq : 15 / 2 + 3 * y₀ = (15 + 6 * y₀) / 2 := by ring
    have h16_eq : c + (1 - y₀) / 2 = (16 + 3 * y₀) / 2 := by dsimp only [c]; ring
    have h15_pos : 0 < 15 + 6 * y₀ := by linarith
    have h16_pos : 0 < 16 + 3 * y₀ := by linarith
    rw [h15_eq, h16_eq]
    have hdiff : 1 / 8 - (y₀ / ((15 + 6 * y₀) / 2) + (1 - y₀) / ((16 + 3 * y₀) / 2)) =
        (y₀ * (29 + 66 * y₀)) / (8 * (15 + 6 * y₀) * (16 + 3 * y₀)) := by
      field_simp [h15_pos.ne', h16_pos.ne']
      ring
    have hnn : 0 ≤ (y₀ * (29 + 66 * y₀)) / (8 * (15 + 6 * y₀) * (16 + 3 * y₀)) :=
      div_nonneg (mul_nonneg hy₀ (by linarith))
        (mul_nonneg (by linarith) h16_pos.le)
    linarith
  have hy12 : y₁ + y₂ = 1 - y₀ := by linarith
  have heq1 : 15 / 2 + y₁ + 2 * y₀ = c + y₁ := by dsimp only [c]; ring
  have heq2 : 15 / 2 + y₂ + 2 * y₀ = c + y₂ := by dsimp only [c]; ring
  rw [heq1, heq2]
  rw [hy12] at hstep1
  linarith

private theorem exists_sorted_eigenbasis_fin3
    {S : Matrix (Fin 3) (Fin 3) ℂ} (hS_psd : S.PosSemidef) (hS_tr : S.trace.re = 1) :
    ∃ (y : Fin 3 → ℝ) (e : Fin 3 → Fin 3 → ℂ),
      (∀ i, 0 ≤ y i) ∧ y 0 ≤ y 1 ∧ y 0 ≤ y 2 ∧ y 0 + y 1 + y 2 = 1 ∧
      (∀ i j, (∑ a : Fin 3, star (e i a) * e j a) = if i = j then 1 else 0) ∧
      (∀ a₁ a₂, (∑ i : Fin 3, e i a₁ * star (e i a₂)) = if a₁ = a₂ then 1 else 0) ∧
      S = ∑ i : Fin 3, ((y i : ℝ) : ℂ) • pureStateProj (e i) := by
  let hH := hS_psd.isHermitian
  let V : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  let ev : Fin 3 → ℝ := hH.eigenvalues
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin 3) ℂ := hH.eigenvectorUnitary.2
  have hV_inv : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hV_mem)
  have hV_inv' : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hV_mem)
  have hS_spec : S = V * Matrix.diagonal (fun k => (ev k : ℂ)) * Vᴴ := by
    simpa [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  have hev_nn : ∀ k : Fin 3, 0 ≤ ev k := fun k => by
    let uk : Fin 3 → ℂ := fun a => V a k
    have hnn := (Complex.le_def.mp (hS_psd.dotProduct_mulVec_nonneg uk)).1
    have hdiag_eq : Vᴴ * S * V = Matrix.diagonal (fun r => (ev r : ℂ)) := by
      rw [hS_spec]
      calc Vᴴ * (V * Matrix.diagonal (fun r => (ev r : ℂ)) * Vᴴ) * V
          = (Vᴴ * V) * Matrix.diagonal (fun r => (ev r : ℂ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r => (ev r : ℂ)) := by rw [hV_inv, Matrix.one_mul, Matrix.mul_one]
    have hkk : (Vᴴ * S * V) k k = (ev k : ℂ) := by rw [hdiag_eq, Matrix.diagonal_apply_eq]
    have hquad : (Vᴴ * S * V) k k = star uk ⬝ᵥ S.mulVec uk := by
      simp only [uk, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
    rw [hquad] at hkk
    have hre := congrArg Complex.re hkk
    simp only [Complex.zero_re, Complex.ofReal_re] at hnn hre
    linarith
  have hev_sum : (∑ k : Fin 3, ev k) = 1 := by
    have htc : S.trace = (((∑ k : Fin 3, ev k) : ℝ) : ℂ) := by
      rw [hS_spec, Matrix.trace_mul_cycle, hV_inv, Matrix.one_mul, Matrix.trace_diagonal]
      push_cast; rfl
    have hre := congrArg Complex.re htc
    rw [Complex.ofReal_re, hS_tr] at hre
    exact hre.symm
  let τ : Equiv.Perm (Fin 3) := Tuple.sort ev
  let y : Fin 3 → ℝ := ev ∘ τ
  let e : Fin 3 → Fin 3 → ℂ := fun i a => V a (τ i)
  have hy_mono : Monotone y := Tuple.monotone_sort ev
  refine ⟨y, e, fun i => hev_nn (τ i),
    hy_mono (by decide : (0 : Fin 3) ≤ 1),
    hy_mono (by decide : (0 : Fin 3) ≤ 2), ?_, ?_, ?_, ?_⟩
  · have hsum_y : (∑ i : Fin 3, y i) = 1 := (Equiv.sum_comp τ ev).trans hev_sum
    rwa [Fin.sum_univ_three] at hsum_y
  · intro i j
    have h1 := congrFun (congrFun hV_inv (τ i)) (τ j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, τ.injective.eq_iff]
      at h1
    exact h1
  · intro a₁ a₂
    have h1 := congrFun (congrFun hV_inv' a₁) a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    exact (Equiv.sum_comp τ (fun k => V a₁ k * star (V a₂ k))).trans h1
  · rw [hS_spec]
    apply Matrix.ext; intro a₁ a₂
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, pureStateProj, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    symm
    refine (Equiv.sum_comp τ (fun k => (ev k : ℂ) * (V a₁ k * star (V a₂ k)))).trans ?_
    refine Finset.sum_congr rfl fun k _ => by ring

/-- **Sharp `3 ⊗ 3` Sub-Rank-3 Affine Operator Inequality**: for every `3 ⊗ 3` positive
semidefinite idempotent projection `P` (`P * P = P`) of trace `3`,
`(15 / 2) • I_9 + Tr_B(P) ⊗ I_3 - 8 • P` is positive semidefinite. -/
theorem three_by_three_affine_bose_posSemidef
    {P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hP_psd : P.PosSemidef) (hP_idem : P * P = P) (hP_tr : P.trace.re = 3) :
    ((((15 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) +
      kron (partialTraceB P) (1 : Matrix (Fin 3) (Fin 3) ℂ)) -
      ((8 : ℝ) : ℂ) • P).PosSemidef := by
  let Q : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
    (((15 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) +
      kron (partialTraceB P) (1 : Matrix (Fin 3) (Fin 3) ℂ)) - ((8 : ℝ) : ℂ) • P
  have hP_herm : P.IsHermitian := hP_psd.1
  have hQ_herm : Q.IsHermitian := by
    dsimp only [Q]
    exact ((isHermitian_ofReal_smul (15 / 2) Matrix.isHermitian_one).add
      (kron_isHermitian (partialTraceB_isHermitian hP_herm) Matrix.isHermitian_one)).sub
      (isHermitian_ofReal_smul 8 hP_herm)
  suffices h_unit : ∀ ψ : Fin 3 × Fin 3 → ℂ,
      (∑ q : Fin 3 × Fin 3, Complex.normSq (ψ q)) = 1 →
      0 ≤ (star ψ ⬝ᵥ Q.mulVec ψ).re by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun x => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, (isHermitian_dotProduct_mulVec_im_zero hQ_herm x).symm⟩
    rw [Complex.zero_re]
    let Nx : ℝ := ∑ q : Fin 3 × Fin 3, Complex.normSq (x q)
    have hNx_nn : 0 ≤ Nx := Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
    by_cases hNx0 : Nx = 0
    · have hx0 : x = 0 := by
        ext q
        exact Complex.normSq_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => Complex.normSq_nonneg _).mp
            hNx0 q (Finset.mem_univ q))
      simp [hx0]
    · have hNx_pos : 0 < Nx := lt_of_le_of_ne hNx_nn (Ne.symm hNx0)
      let s : ℝ := Real.sqrt Nx
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hNx_pos
      have hs_sq : s * s = Nx := Real.mul_self_sqrt hNx_nn
      let ψ : Fin 3 × Fin 3 → ℂ := fun q => ((s⁻¹ : ℝ) : ℂ) * x q
      have hψ1 : (∑ q : Fin 3 × Fin 3, Complex.normSq (ψ q)) = 1 := by
        have hpull : (∑ q : Fin 3 × Fin 3, Complex.normSq (ψ q)) = (s⁻¹ * s⁻¹) * Nx := by
          dsimp only [ψ, Nx]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by
            rw [map_mul, Complex.normSq_ofReal, mul_assoc]
        rw [hpull, ← mul_inv, hs_sq, inv_mul_cancel₀ hNx0]
      have hscale : (star x ⬝ᵥ Q.mulVec x).re = Nx * (star ψ ⬝ᵥ Q.mulVec ψ).re := by
        have hx_eq : x = ((s : ℝ) : ℂ) • ψ := by
          ext q; dsimp only [ψ, Pi.smul_apply, smul_eq_mul]
          push_cast; rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'),
            one_mul]
        conv_lhs => rw [hx_eq]
        rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
          hs_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hscale]
      exact mul_nonneg hNx_nn (h_unit ψ hψ1)
  intro ψ hψ
  let p : ℝ := (star ψ ⬝ᵥ P.mulVec ψ).re
  have hp_nn : 0 ≤ p := (Complex.le_def.mp (hP_psd.dotProduct_mulVec_nonneg ψ)).1
  have hray_one : (star ψ ⬝ᵥ (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ).mulVec ψ).re = 1 := by
    rw [Matrix.one_mulVec]
    have hc : (star ψ ⬝ᵥ ψ).re = ∑ q : Fin 3 × Fin 3, Complex.normSq (ψ q) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hc, hψ]
  have hQ_eval : (star ψ ⬝ᵥ Q.mulVec ψ).re =
      15 / 2 + (star ψ ⬝ᵥ (kron (partialTraceB P) (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec ψ).re -
        8 * p := by
    dsimp only [Q, p]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hray_one, mul_one]
    norm_num
  rw [hQ_eval]
  by_cases hp0 : p = 0
  · rw [hp0, mul_zero, sub_zero]
    have hK_nn : 0 ≤
        (star ψ ⬝ᵥ (kron (partialTraceB P) (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec ψ).re :=
      (Complex.le_def.mp ((kron_posSemidef_one
        (partialTraceB_posSemidef hP_psd)).dotProduct_mulVec_nonneg ψ)).1
    linarith
  have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
  let S : Matrix (Fin 3) (Fin 3) ℂ := partialTraceB (pureStateProj ψ)
  have hS_psd : S.PosSemidef := partialTraceB_posSemidef (pureStateProj_posSemidef ψ)
  have hS_tr : S.trace.re = 1 := by
    rw [partialTraceB_trace]
    have hc : (pureStateProj ψ).trace.re = ∑ q : Fin 3 × Fin 3, Complex.normSq (ψ q) := by
      simp only [Matrix.trace, Matrix.diag, pureStateProj, Matrix.of_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hc, hψ]
  rcases exists_sorted_eigenbasis_fin3 hS_psd hS_tr with
    ⟨y, e, hy_nn, hy01, hy02, hysum, he_orth, he_compl, hS_eq⟩
  let ψ_slice : Fin 3 → Fin 3 → ℂ := fun i b => ∑ a : Fin 3, star (e i a) * ψ (a, b)
  let η_slice : Fin 3 → Fin 3 → ℂ := fun i b => ∑ a : Fin 3, star (e i a) * (P.mulVec ψ) (a, b)
  let E : Fin 3 → ℝ := fun i => ∑ b : Fin 3, Complex.normSq (η_slice i b)
  let μ : Fin 3 → ℝ := fun i => (star (e i) ⬝ᵥ (partialTraceB P).mulVec (e i)).re
  -- Parseval identity across the orthonormal basis `e` of `ℂ^3`
  have hparseval : ∀ u w : Fin 3 × Fin 3 → ℂ,
      (∑ i : Fin 3, ∑ b : Fin 3,
        star (∑ a : Fin 3, star (e i a) * u (a, b)) *
          (∑ a : Fin 3, star (e i a) * w (a, b))) = star u ⬝ᵥ w := fun u w => by
    rw [Finset.sum_comm]
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : (∑ i : Fin 3,
        star (∑ a₁ : Fin 3, star (e i a₁) * u (a₁, b)) *
          (∑ a₂ : Fin 3, star (e i a₂) * w (a₂, b))) =
        ∑ a₁ : Fin 3, ∑ a₂ : Fin 3,
          (star (u (a₁, b)) * w (a₂, b)) * (∑ i : Fin 3, e i a₁ * star (e i a₂)) := by
      trans ∑ i : Fin 3, ∑ a₁ : Fin 3, ∑ a₂ : Fin 3,
        (e i a₁ * star (u (a₁, b))) * (star (e i a₂) * w (a₂, b))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => by rw [star_mul, star_star]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    simp_rw [he_compl a₁]
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro a₂ _ ha₂; simp [ha₂.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hψ_slice_norm : ∀ i : Fin 3, (∑ b : Fin 3, Complex.normSq (ψ_slice i b)) = y i := fun i => by
    have hL : (star (e i) ⬝ᵥ S.mulVec (e i)).re = ∑ b : Fin 3, Complex.normSq (ψ_slice i b) := by
      have hc : star (e i) ⬝ᵥ S.mulVec (e i) =
          ∑ b : Fin 3, ((Complex.normSq (ψ_slice i b) : ℝ) : ℂ) := by
        have hexp_S : star (e i) ⬝ᵥ S.mulVec (e i) =
            ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b : Fin 3,
              star (e i a₁) * (ψ (a₁, b) * star (ψ (a₂, b)) * e i a₂) := by
          simp only [S, partialTraceB_apply, pureStateProj, Matrix.of_apply, dotProduct,
            Matrix.mulVec, Pi.star_apply]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => by
            rw [Finset.sum_mul, Finset.mul_sum]
        rw [hexp_S]
        trans ∑ b : Fin 3, ∑ a₁ : Fin 3, ∑ a₂ : Fin 3,
          star (e i a₁) * (ψ (a₁, b) * star (ψ (a₂, b)) * e i a₂)
        · trans ∑ a₁ : Fin 3, ∑ b : Fin 3, ∑ a₂ : Fin 3,
            star (e i a₁) * (ψ (a₁, b) * star (ψ (a₂, b)) * e i a₂)
          · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun b _ => ?_
          have hns : ((Complex.normSq (ψ_slice i b) : ℝ) : ℂ) =
              ψ_slice i b * star (ψ_slice i b) := by
            rw [Complex.star_def, Complex.mul_conj]
          rw [hns]
          dsimp only [ψ_slice]
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => by rw [star_mul, star_star]; ring
      rw [hc, Complex.re_sum]
      exact Finset.sum_congr rfl fun b _ => Complex.ofReal_re _
    have hR : (star (e i) ⬝ᵥ S.mulVec (e i)).re = y i := by
      rw [hS_eq]
      have hm : (∑ j : Fin 3, ((y j : ℝ) : ℂ) • pureStateProj (e j)).mulVec (e i) =
          ∑ j : Fin 3, (((y j : ℝ) : ℂ) • pureStateProj (e j)).mulVec (e i) := by
        ext a; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul,
          Finset.sum_apply]
        rw [Finset.sum_comm]
      rw [hm, dotProduct_sum]
      have hterm : ∀ j : Fin 3,
          star (e i) ⬝ᵥ (((y j : ℝ) : ℂ) • pureStateProj (e j)).mulVec (e i) =
            if i = j then (y i : ℂ) else 0 := fun j => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hpj : star (e i) ⬝ᵥ (pureStateProj (e j)).mulVec (e i) =
            (∑ a₁ : Fin 3, star (e i a₁) * e j a₁) * (∑ a₂ : Fin 3, star (e j a₂) * e i a₂) := by
          simp only [dotProduct, Matrix.mulVec, pureStateProj, Matrix.of_apply, Pi.star_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => by ring
        rw [hpj, he_orth i j, he_orth j i]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_re]
    linarith
  have hE_sum : E 0 + E 1 + E 2 = p := by
    have h1 := congrArg Complex.re (hparseval (P.mulVec ψ) (P.mulVec ψ))
    have hL : (∑ i : Fin 3, ∑ b : Fin 3,
        star (η_slice i b) * η_slice i b).re = E 0 + E 1 + E 2 := by
      rw [← Fin.sum_univ_three E]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [E]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have hR : (star (P.mulVec ψ) ⬝ᵥ (P.mulVec ψ)).re = p := by
      have hsq : star (P.mulVec ψ) ⬝ᵥ (P.mulVec ψ) = star ψ ⬝ᵥ P.mulVec ψ := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hP_herm.eq,
          hP_idem, ← Matrix.dotProduct_mulVec]
      rw [hsq]
    change (∑ i : Fin 3, ∑ b : Fin 3, star (η_slice i b) * η_slice i b).re =
      (star (P.mulVec ψ) ⬝ᵥ (P.mulVec ψ)).re at h1
    linarith
  have hip_sum : (∑ i : Fin 3, ∑ b : Fin 3, (star (ψ_slice i b) * η_slice i b).re) = p := by
    have h1 := congrArg Complex.re (hparseval ψ (P.mulVec ψ))
    change (∑ i : Fin 3, ∑ b : Fin 3, star (ψ_slice i b) * η_slice i b).re = p at h1
    simpa only [Complex.re_sum] using h1
  have hμ_sum : μ 0 + μ 1 + μ 2 = 3 := by
    let A := partialTraceB P
    have htrA : (∑ i : Fin 3, star (e i) ⬝ᵥ A.mulVec (e i)) = A.trace := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, A a₁ a₂ * ∑ i : Fin 3, star (e i a₁) * e i a₂
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      · have hcompl_star : ∀ a₁ a₂ : Fin 3,
            (∑ i : Fin 3, star (e i a₁) * e i a₂) = if a₁ = a₂ then 1 else 0 := fun a₁ a₂ => by
          have h := congrArg star (he_compl a₁ a₂)
          rw [star_sum] at h
          have hst : (∑ i : Fin 3, star (e i a₁ * star (e i a₂))) =
              ∑ i : Fin 3, star (e i a₁) * e i a₂ :=
            Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star, mul_comm]
          rw [← hst, h]
          by_cases ha : a₁ = a₂ <;> simp [ha]
        simp_rw [hcompl_star]
        simp [Matrix.trace, Matrix.diag]
    have hre := congrArg Complex.re htrA
    rw [Complex.re_sum, Fin.sum_univ_three] at hre
    have hPA_tr : A.trace.re = 3 := by
      dsimp only [A]; rw [partialTraceB_trace]; exact hP_tr
    change μ 0 + μ 1 + μ 2 = A.trace.re at hre
    linarith
  have hK_eval :
      (star ψ ⬝ᵥ (kron (partialTraceB P) (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec ψ).re =
        y 0 * μ 0 + y 1 * μ 1 + y 2 * μ 2 := by
    let A := partialTraceB P
    have htr_SA : star ψ ⬝ᵥ (kron A (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec ψ = (S * A).trace := by
      simp only [dotProduct, Matrix.mulVec, kron_apply, Matrix.one_apply, Pi.star_apply,
        Fintype.sum_prod_type, S, partialTraceB_apply, pureStateProj, Matrix.of_apply,
        Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have h1 : (∑ a₁ : Fin 3, ∑ b₁ : Fin 3, star (ψ (a₁, b₁)) *
          ∑ a₂ : Fin 3, ∑ b₂ : Fin 3, (A a₁ a₂ * if b₁ = b₂ then 1 else 0) * ψ (a₂, b₂)) =
          ∑ a₁ : Fin 3, ∑ b₁ : Fin 3, ∑ a₂ : Fin 3,
            star (ψ (a₁, b₁)) * (A a₁ a₂ * ψ (a₂, b₁)) := by
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        congr 1
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b₂ _ hb₂; simp [hb₂.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1]
      trans ∑ a₁ : Fin 3, ∑ a₂ : Fin 3, ∑ b₁ : Fin 3,
          star (ψ (a₁, b₁)) * (A a₁ a₂ * ψ (a₂, b₁))
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => by ring
    rw [htr_SA, hS_eq]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, Complex.re_sum]
    have hterm : ∀ i : Fin 3,
        (((y i : ℝ) : ℂ) * (pureStateProj (e i) * A).trace).re = y i * μ i := fun i => by
      have hpA : (pureStateProj (e i) * A).trace = star (e i) ⬝ᵥ A.mulVec (e i) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureStateProj, Matrix.of_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      rw [hpA, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hterm]
    rw [Fin.sum_univ_three]
  have hE_le : ∀ i : Fin 3, E i ≤ p * μ i := fun i => by
    let zb : Fin 3 → Fin 3 × Fin 3 → ℂ := fun b q => if q.2 = b then e i q.1 else 0
    have hpt_b : ∀ b : Fin 3, Complex.normSq (η_slice i b) ≤
        p * (star (zb b) ⬝ᵥ P.mulVec (zb b)).re := fun b => by
      let wb : Fin 3 × Fin 3 → ℂ := ((p : ℝ) : ℂ) • zb b - (star (η_slice i b)) • ψ
      have hwb_nn : 0 ≤ (star wb ⬝ᵥ P.mulVec wb).re :=
        (Complex.le_def.mp (hP_psd.dotProduct_mulVec_nonneg wb)).1
      have hzb_Pψ : star (zb b) ⬝ᵥ P.mulVec ψ = η_slice i b := by
        simp only [zb, η_slice, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hψ_Pzb : star ψ ⬝ᵥ P.mulVec (zb b) = star (η_slice i b) := by
        calc star ψ ⬝ᵥ P.mulVec (zb b)
            = star (Pᴴ.mulVec ψ) ⬝ᵥ zb b := by
              rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
          _ = star (star (zb b) ⬝ᵥ P.mulVec ψ) := by
              rw [hP_herm.eq]; simp [dotProduct, mul_comm]
          _ = star (η_slice i b) := by rw [hzb_Pψ]
      have hexp : (star wb ⬝ᵥ P.mulVec wb).re =
          p ^ 2 * (star (zb b) ⬝ᵥ P.mulVec (zb b)).re - p * Complex.normSq (η_slice i b) := by
        dsimp only [wb]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, star_sub, star_smul,
          star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
          smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, dotProduct_smul, hzb_Pψ, hψ_Pzb]
        simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
        have hns : star (η_slice i b) * η_slice i b =
            ((Complex.normSq (η_slice i b) : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        have hns' : η_slice i b * star (η_slice i b) =
            ((Complex.normSq (η_slice i b) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        simp only [Complex.sub_re]
        have ht1 : ((p : ℂ) * ((p : ℂ) * (star (zb b) ⬝ᵥ P.mulVec (zb b)))).re =
            p ^ 2 * (star (zb b) ⬝ᵥ P.mulVec (zb b)).re := by
          rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]; ring
        have ht2 : ((p : ℂ) * ((starRingEnd ℂ) (η_slice i b) * η_slice i b)).re =
            p * Complex.normSq (η_slice i b) := by
          change ((p : ℂ) * (star (η_slice i b) * η_slice i b)).re = _
          rw [hns, ← Complex.ofReal_mul, Complex.ofReal_re]
        have ht3 : (η_slice i b * ((p : ℂ) * (starRingEnd ℂ) (η_slice i b))).re =
            p * Complex.normSq (η_slice i b) := by
          change (η_slice i b * ((p : ℂ) * star (η_slice i b))).re = _
          rw [mul_left_comm, hns', ← Complex.ofReal_mul, Complex.ofReal_re]
        have ht4 : (η_slice i b * ((starRingEnd ℂ) (η_slice i b) * (star ψ ⬝ᵥ P.mulVec ψ))).re =
            Complex.normSq (η_slice i b) * p := by
          change (η_slice i b * (star (η_slice i b) * (star ψ ⬝ᵥ P.mulVec ψ))).re = _
          rw [← mul_assoc, hns', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        rw [ht1, ht2, ht3, ht4]; ring
      rw [hexp] at hwb_nn
      have hmul_le : p * Complex.normSq (η_slice i b) ≤
          p * (p * (star (zb b) ⬝ᵥ P.mulVec (zb b)).re) := by linarith
      exact le_of_mul_le_mul_left hmul_le hp_pos
    have hsum_zb : (∑ b : Fin 3, (star (zb b) ⬝ᵥ P.mulVec (zb b)).re) = μ i := by
      have hc : (∑ b : Fin 3, star (zb b) ⬝ᵥ P.mulVec (zb b)) =
          star (e i) ⬝ᵥ (partialTraceB P).mulVec (e i) := by
        have hterm : ∀ b : Fin 3,
            star (zb b) ⬝ᵥ P.mulVec (zb b) =
              ∑ a₁ : Fin 3, star (e i a₁) * ∑ a₂ : Fin 3, P (a₁, b) (a₂, b) * e i a₂ := fun b => by
          simp only [zb, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
          rw [Finset.sum_comm, Finset.sum_eq_single b]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_eq_single b]
            · simp
            · intro b₂ _ hb₂; simp [hb₂]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro b₁ _ hb₁; simp [hb₁]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hterm]
        rw [Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, partialTraceB_apply, Pi.star_apply]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.sum_mul]
      have hre := congrArg Complex.re hc
      rwa [Complex.re_sum] at hre
    calc E i = ∑ b : Fin 3, Complex.normSq (η_slice i b) := rfl
      _ ≤ ∑ b : Fin 3, p * (star (zb b) ⬝ᵥ P.mulVec (zb b)).re :=
          Finset.sum_le_sum fun b _ => hpt_b b
      _ = p * ∑ b : Fin 3, (star (zb b) ⬝ᵥ P.mulVec (zb b)).re := (Finset.mul_sum _ _ _).symm
      _ = p * μ i := by rw [hsum_zb]
  -- Combine into the weighted quadratic lower bound and harmonic upper bound
  rw [hK_eval]
  let d : Fin 3 → ℝ := fun i =>
    if i = 0 then 15 / 2 + 3 * y 0
    else if i = 1 then 15 / 2 + y 1 + 2 * y 0
    else 15 / 2 + y 2 + 2 * y 0
  have hd0 : d 0 = 15 / 2 + 3 * y 0 := rfl
  have hd1 : d 1 = 15 / 2 + y 1 + 2 * y 0 := rfl
  have hd2 : d 2 = 15 / 2 + y 2 + 2 * y 0 := rfl
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i => by
    fin_cases i <;> dsimp only [d] <;> norm_num <;> linarith [hy_nn 0, hy_nn 1, hy_nn 2]
  have hdE_le : d 0 * E 0 + d 1 * E 1 + d 2 * E 2 ≤
      p * (15 / 2 + (y 0 * μ 0 + y 1 * μ 1 + y 2 * μ 2)) := by
    have hE1 := hE_le 1
    have hE2 := hE_le 2
    rw [hd0, hd1, hd2]
    have hid_dE : p * (15 / 2 + (y 0 * μ 0 + y 1 * μ 1 + y 2 * μ 2)) -
        ((15 / 2 + 3 * y 0) * E 0 + (15 / 2 + y 1 + 2 * y 0) * E 1 +
          (15 / 2 + y 2 + 2 * y 0) * E 2) =
        (15 / 2 + 3 * y 0) * (p - (E 0 + E 1 + E 2)) +
          p * y 0 * ((μ 0 + μ 1 + μ 2) - 3) +
          (y 1 - y 0) * (p * μ 1 - E 1) + (y 2 - y 0) * (p * μ 2 - E 2) := by ring
    have h1 : 0 ≤ (y 1 - y 0) * (p * μ 1 - E 1) :=
      mul_nonneg (sub_nonneg.mpr hy01) (sub_nonneg.mpr hE1)
    have h2 : 0 ≤ (y 2 - y 0) * (p * μ 2 - E 2) :=
      mul_nonneg (sub_nonneg.mpr hy02) (sub_nonneg.mpr hE2)
    have h0a : p - (E 0 + E 1 + E 2) = 0 := by linarith
    have h0b : (μ 0 + μ 1 + μ 2) - 3 = 0 := by linarith
    rw [h0a, h0b, mul_zero, mul_zero, zero_add, zero_add] at hid_dE
    linarith
  have hamgm_pt : ∀ i b : Fin 3,
      (star (ψ_slice i b) * η_slice i b).re ≤
        (4 * p / d i) * Complex.normSq (ψ_slice i b) +
          (d i / (16 * p)) * Complex.normSq (η_slice i b) := fun i b => by
    let u := ψ_slice i b
    let v := η_slice i b
    have hdi : 0 < d i := hd_pos i
    have hpd : 0 < 16 * p * d i := by positivity
    have hsq : 0 ≤ (8 * p * u.re - d i * v.re) ^ 2 + (8 * p * u.im - d i * v.im) ^ 2 := by
      positivity
    have hid : ((4 * p / d i) * Complex.normSq u + (d i / (16 * p)) * Complex.normSq v) -
        (star u * v).re =
        ((8 * p * u.re - d i * v.re) ^ 2 + (8 * p * u.im - d i * v.im) ^ 2) /
          (16 * p * d i) := by
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      field_simp [hp_pos.ne', hdi.ne']
      ring
    have hnn : 0 ≤ ((8 * p * u.re - d i * v.re) ^ 2 + (8 * p * u.im - d i * v.im) ^ 2) /
        (16 * p * d i) := div_nonneg hsq hpd.le
    linarith
  have hamgm_sum : p ≤
      4 * p * (y 0 / d 0 + y 1 / d 1 + y 2 / d 2) +
        (d 0 * E 0 + d 1 * E 1 + d 2 * E 2) / (16 * p) := by
    conv_lhs => rw [← hip_sum]
    have hi : ∀ i : Fin 3,
        (∑ b : Fin 3, (star (ψ_slice i b) * η_slice i b).re) ≤
          (4 * p / d i) * y i + (d i / (16 * p)) * E i := fun i => by
      calc (∑ b : Fin 3, (star (ψ_slice i b) * η_slice i b).re)
          ≤ ∑ b : Fin 3, ((4 * p / d i) * Complex.normSq (ψ_slice i b) +
              (d i / (16 * p)) * Complex.normSq (η_slice i b)) :=
            Finset.sum_le_sum fun b _ => hamgm_pt i b
        _ = (4 * p / d i) * (∑ b : Fin 3, Complex.normSq (ψ_slice i b)) +
              (d i / (16 * p)) * E i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (4 * p / d i) * y i + (d i / (16 * p)) * E i := by rw [hψ_slice_norm i]
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
    rw [Fin.sum_univ_three]
    have halg : ((4 * p / d 0) * y 0 + (d 0 / (16 * p)) * E 0) +
        ((4 * p / d 1) * y 1 + (d 1 / (16 * p)) * E 1) +
        ((4 * p / d 2) * y 2 + (d 2 / (16 * p)) * E 2) =
        4 * p * (y 0 / d 0 + y 1 / d 1 + y 2 / d 2) +
          (d 0 * E 0 + d 1 * E 1 + d 2 * E 2) / (16 * p) := by
      field_simp [hp_pos.ne', (hd_pos 0).ne', (hd_pos 1).ne', (hd_pos 2).ne']
      ring
    linarith
  have hcap : y 0 / d 0 + y 1 / d 1 + y 2 / d 2 ≤ 1 / 8 := by
    rw [hd0, hd1, hd2]
    exact three_by_three_harmonic_cap (hy_nn 0) (hy_nn 1) (hy_nn 2) hysum
  have hhalf : p / 2 ≤ (d 0 * E 0 + d 1 * E 1 + d 2 * E 2) / (16 * p) := by
    have h4p : 4 * p * (y 0 / d 0 + y 1 / d 1 + y 2 / d 2) ≤ 4 * p * (1 / 8) :=
      mul_le_mul_of_nonneg_left hcap (by linarith)
    linarith
  have h8p2 : p * (8 * p) ≤ p * (15 / 2 + (y 0 * μ 0 + y 1 * μ 1 + y 2 * μ 2)) := by
    have h16p : 0 < 16 * p := by linarith
    have hm := (le_div_iff₀ h16p).mp hhalf
    have hm' : p * (8 * p) ≤ d 0 * E 0 + d 1 * E 1 + d 2 * E 2 := by linarith
    exact le_trans hm' hdE_le
  have hfin : 8 * p ≤ 15 / 2 + (y 0 * μ 0 + y 1 * μ 1 + y 2 * μ 2) :=
    le_of_mul_le_mul_left h8p2 hp_pos
  linarith

/-- **Three-qutrit lower endpoint (`n = 3, α = -1 / 2`)**: every global unitary conjugate of
`1 + (1 / 2) • swapMatrix 3` admits a two-copy Bose-symmetric extension. -/
private theorem isTwoBoseExtendible_lowerEndpoint_three
    {U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ) :
    IsTwoBoseExtendible
      (unitaryConj U ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
        (((-1 / ((3 : ℝ) - 1) : ℝ)) : ℂ) • swapMatrix 3)) := by
  have hU_inv : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  rcases antiSymmProj_properties 3 with ⟨hP0_psd, _, hP0_tr⟩
  let P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := unitaryConj U (antiSymmProj 3)
  have hP_psd : P.PosSemidef := unitaryConj_posSemidef U hP0_psd
  have hP_idem : P * P = P := by
    dsimp only [P, unitaryConj]
    calc (U * antiSymmProj 3 * Uᴴ) * (U * antiSymmProj 3 * Uᴴ)
        = U * antiSymmProj 3 * (Uᴴ * U) * antiSymmProj 3 * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (antiSymmProj 3 * antiSymmProj 3) * Uᴴ := by
          rw [hU_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * antiSymmProj 3 * Uᴴ := by rw [antiSymmProj_mul_self]
  have hP_tr : P.trace.re = 3 := by
    have htc : P.trace = (antiSymmProj 3).trace := by
      dsimp only [P, unitaryConj]
      rw [Matrix.trace_mul_cycle, hU_inv, Matrix.one_mul]
    rw [htc, hP0_tr]; norm_num
  let M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
    unitaryConj U ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) -
      (((-1 / ((3 : ℝ) - 1) : ℝ)) : ℂ) • swapMatrix 3)
  refine isTwoBoseExtendible_of_two_mul_succ_smul_sub_kron_posSemidef ?_
  have hM_eq : M = ((3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) - P := by
    dsimp only [M, P]
    rw [unitaryConj_one_sub_smul_swap_eq hU (-1 / ((3 : ℝ) - 1))]
    apply Matrix.ext; intro p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; norm_num; ring
  have hpt_M : partialTraceB M =
      ((9 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - partialTraceB P := by
    rw [hM_eq, partialTraceB_sub, partialTraceB_smul, partialTraceB_one, Fintype.card_fin]
    apply Matrix.ext; intro a₁ a₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; norm_num; ring
  have hdecomp : (((2 * (((3 : ℕ) : ℝ) + 1) : ℝ)) : ℂ) • M -
      kron (partialTraceB M) (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      ((((15 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) +
        kron (partialTraceB P) (1 : Matrix (Fin 3) (Fin 3) ℂ)) - ((8 : ℝ) : ℂ) • P) := by
    rw [hpt_M, hM_eq]
    apply Matrix.ext; intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kron_apply, smul_eq_mul]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
    · subst ha; subst hb; simp only [Matrix.one_apply_eq]; push_cast; norm_num; ring
    · have hpq : (a₁, b₁) ≠ (a₂, b₂) := fun h => hb (Prod.mk.inj h).2
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne hb, mul_zero, add_zero, sub_zero]
      push_cast; norm_num
    · have hpq : (a₁, b₁) ≠ (a₂, b₂) := fun h => ha (Prod.mk.inj h).1
      subst hb
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne ha, Matrix.one_apply_eq]
      push_cast; norm_num; ring
    · have hpq : (a₁, b₁) ≠ (a₂, b₂) := fun h => ha (Prod.mk.inj h).1
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne ha, Matrix.one_apply_ne hb,
        mul_zero, add_zero, sub_zero]
      push_cast; norm_num
  change ((((2 * (((3 : ℕ) : ℝ) + 1) : ℝ)) : ℂ) • M -
      kron (partialTraceB M) (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosSemidef
  rw [hdecomp]
  exact three_by_three_affine_bose_posSemidef hP_psd hP_idem hP_tr

/-! ### Main All-Dimension Werner APPT Absolute Two-Copy Bose-Symmetric Extendibility Theorems -/

private theorem isTwoBoseExtendible_lowerEndpoint {n : ℕ} (hn : 2 ≤ n)
    {U : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n × Fin n) ℂ) :
    IsTwoBoseExtendible
      (unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
        (((-1 / ((n : ℝ) - 1) : ℝ)) : ℂ) • swapMatrix n)) := by
  by_cases hn4 : 4 ≤ n
  · exact isTwoBoseExtendible_lowerEndpoint_ge_four hn4 hU
  · have hcases : n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl
    · simpa using isTwoBoseExtendible_lowerEndpoint_two hU
    · simpa using isTwoBoseExtendible_lowerEndpoint_three hU

/-- **All-Dimension Sufficiency on `[-1 / (n - 1), 1 / n]`**: for every local dimension `n ≥ 2` and
every `α ∈ [-1 / (n - 1), 1 / n]`, the Werner state `wernerState n α` is absolutely two-copy
Bose-symmetric extendible (`IsAbsolutelyTwoBoseExtendible (wernerState n α)`). -/
theorem wernerState_isAbsolutelyTwoBoseExtendible_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hlo : -1 / ((n : ℝ) - 1) ≤ α) (hhi : α ≤ 1 / (n : ℝ)) :
    IsAbsolutelyTwoBoseExtendible (wernerState n α) := by
  have hAPPT := wernerState_isAbsolutelyPPT_of_mem_Icc hn hlo hhi
  refine ⟨hAPPT.1, fun U hU => ?_⟩
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let α_lo : ℝ := -1 / ((n : ℝ) - 1)
  let α_hi : ℝ := 1 / (n : ℝ)
  have hlt : α_lo < α_hi := by
    have h1 : α_lo < 0 := div_neg_of_neg_of_pos (by norm_num) hn1_pos
    have h2 : 0 < α_hi := div_pos (by norm_num) hn_pos
    linarith
  have hspan_pos : 0 < α_hi - α_lo := sub_pos.mpr hlt
  let t : ℝ := (α - α_lo) / (α_hi - α_lo)
  have ht0 : 0 ≤ t := div_nonneg (by dsimp only [α_lo]; linarith) hspan_pos.le
  have ht1 : 0 ≤ 1 - t := by
    have h1t : 1 - t = (α_hi - α) / (α_hi - α_lo) := by
      dsimp only [t]; rw [one_sub_div hspan_pos.ne']; ring
    rw [h1t]
    exact div_nonneg (by dsimp only [α_hi]; linarith) hspan_pos.le
  have hα_conv : α = (1 - t) * α_lo + t * α_hi := by
    dsimp only [t]
    field_simp [hspan_pos.ne']
    ring
  have hαn : α * (n : ℝ) ≤ 1 := (le_div_iff₀ hn_pos).mp hhi
  have hZ_pos : 0 < (n : ℝ) ^ 2 - (n : ℝ) * α := by nlinarith
  have hZ_inv_nn : 0 ≤ ((n : ℝ) ^ 2 - (n : ℝ) * α)⁻¹ := inv_nonneg.mpr hZ_pos.le
  have hW_eq : unitaryConj U (wernerState n α) =
      ((((n : ℝ) ^ 2 - (n : ℝ) * α)⁻¹ : ℝ) : ℂ) •
        (((1 - t : ℝ) : ℂ) •
          unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
            (α_lo : ℂ) • swapMatrix n) +
        ((t : ℝ) : ℂ) •
          unitaryConj U ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
            (α_hi : ℂ) • swapMatrix n)) := by
    have hlin : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - (α : ℂ) • swapMatrix n =
        ((1 - t : ℝ) : ℂ) •
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - (α_lo : ℂ) • swapMatrix n) +
        ((t : ℝ) : ℂ) •
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) - (α_hi : ℂ) • swapMatrix n) := by
      apply Matrix.ext; intro p q
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      conv_lhs => rw [hα_conv]
      push_cast; ring
    unfold wernerState unitaryConj
    rw [hlin]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hW_eq]
  exact (((isTwoBoseExtendible_lowerEndpoint hn hU).smul_ofReal ht1).add
    ((isTwoBoseExtendible_upperEndpoint hn hU).smul_ofReal ht0)).smul_ofReal hZ_inv_nn

/-- **All-Dimension Absolute Two-Copy Bose-Symmetric Extendibility of APPT Werner States**
(partial progress on the symmetric-extension open problem in S. Arunachalam, N. Johnston, and
V. Russo, *Quantum Inf. Comput.* **15**(7&8), 0694–0720 (2015), `arXiv:1405.5853v3`, Section 7,
across the full Section 6.1 APPT Werner family, including the subinterval
`[-1 / (n - 1), -n / (n² - 2))` for `n ≥ 3` outside the Gurvits–Barnum separable ball, for the bare
two-copy Bose-symmetric extension criterion of M. Navascués, M. Owari, and M. B. Plenio,
`arXiv:0906.2731`, Definition 1 / Doherty–Parrilo–Spedalieri, `arXiv:quant-ph/0308032`, Section II,
Eqs. (5)–(6)):
for every local dimension `n ≥ 2` and every `α : ℝ`, if `wernerState n α` is absolutely PPT, then
`wernerState n α` is absolutely two-copy Bose-symmetric extendible (`U (wernerState n α) Uᴴ`
admits a two-copy Bose-symmetric extension for every `U ∈ U(n × n)`). -/
theorem wernerState_isAbsolutelyTwoBoseExtendible_of_isAbsolutelyPPT {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hρ : IsAbsolutelyPPT (wernerState n α)) :
    IsAbsolutelyTwoBoseExtendible (wernerState n α) := by
  rcases mem_Icc_of_wernerState_isAbsolutelyPPT hn hρ with ⟨hlo, hhi⟩
  exact wernerState_isAbsolutelyTwoBoseExtendible_of_mem_Icc hn hlo hhi

end TruthMines.AbsolutePPTSeparability
