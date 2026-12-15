import TruthMines.AbsolutePPTSeparability.CovarianceMatrixDefs

/-!
# Zero-Loss Legendre-Linearized Block-Positive Witness for the Covariance Matrix Criterion

Constructs for any finite index type `ι`, local dimensions `m, n`, Hilbert–Schmidt orthonormal
Hermitian observable families `A : ι → Matrix (Fin m) (Fin m) ℂ` and
`B : ι → Matrix (Fin n) (Fin n) ℂ`, scale parameter `α > 0`, and traceless Hermitian shift
operators `XA ∈ Herm₀(ℂ^m)`, `XB ∈ Herm₀(ℂ^n)` the Hermitian operator
`cmcLegendreWitness α XA XB A B`:

`W(α, XA, XB) = c(α, XA, XB) • 1 - (∑_s Å_s ⊗ B̊_s + UA ⊗ 1 + 1 ⊗ UB)`

where `Å_s, B̊_s` are the traceless parts of `A_s, B_s`,
- `Q(XA, XB) = (α / 2) Tr(XA^2) + (α⁻¹ / 2) Tr(XB^2) - ∑_s Tr(XA Å_s) Tr(XB B̊_s)`,
- `c(α, XA, XB) = (α / 2)(1 - 1 / m) + (α⁻¹ / 2)(1 - 1 / n) + Q(XA, XB)`,
- `UA = α • XA - ∑_s Tr(XB B̊_s) • Å_s`, and `UB = α⁻¹ • XB - ∑_s Tr(XA Å_s) • B̊_s`.

We prove three core theorems:
1. **Block-positivity (`cmcLegendreWitness_pureProductState_nonneg`)**: for all normalized unit
   vectors `ψ, φ`, `0 ≤ (pureProductState ψ φ * W(α, XA, XB)).trace.re`.
2. **Exact zero-loss Legendre evaluation (`diag_sum_sq_le_of_cmcLegendreWitness_nonneg` &
   `nuclearNorm_crossCovarianceMatrix_sq_le_of_isSeparableState`)**: evaluating at
   `(XA, XB) = (tracelessPart ρ_A, tracelessPart ρ_B)` yields the exact identity
   `Re Tr(ρ W) = (α / 2)(1 - Tr(ρ_A^2)) + (α⁻¹ / 2)(1 - Tr(ρ_B^2)) - ∑_s C_{s, s}`,
   establishing Proposition IV.2 of Gittsovich–Gühne–Hyllus–Eisert (*Phys. Rev. A* **78**, 052319
   (2008)) for all separable states across all dimensions `m, n ≥ 1` and all partial or complete
   orthonormal observable families.
3. **Uniform Frobenius witness cap (`cmcLegendreWitness_frobenius_le_three`)**: for all
   `2 ≤ m ≤ n` with `¬ (m = 2 ∧ n = 2)` and all `α > 0`, `XA, XB` traceless Hermitian,
   `0 < W.trace.re ∧ (m * n : ℝ) * (W * W).trace.re ≤ 3 * (W.trace.re) ^ 2`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Traceless part `X - (Re Tr(X) / d) • 1` of a `d × d` complex matrix `X`. -/
noncomputable def tracelessPart {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  X - ((X.trace.re / (d : ℝ) : ℝ) : ℂ) • 1

theorem tracelessPart_isHermitian {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    (tracelessPart X).IsHermitian := by
  change (tracelessPart X)ᴴ = tracelessPart X
  unfold tracelessPart
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hX.eq]
  simp

theorem isHermitian_trace_im_eq_zero {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    X.trace.im = 0 := by
  simpa using isHermitian_mul_trace_im_eq_zero hX Matrix.isHermitian_one

theorem tracelessPart_trace_eq_zero {d : ℕ} (hd : 1 ≤ d) {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) :
    (tracelessPart X).trace = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hX_tr : X.trace = (X.trace.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [isHermitian_trace_im_eq_zero hX]
  unfold tracelessPart
  rw [Matrix.trace_sub, Matrix.trace_smul, hX_tr]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).trace = (d : ℂ) := by simp [Matrix.trace]
  rw [h1, smul_eq_mul]
  have hcancel : (X.trace.re / (d : ℝ)) * (d : ℝ) = X.trace.re := div_mul_cancel₀ _ hd_ne
  calc (X.trace.re : ℂ) - ((X.trace.re / (d : ℝ) : ℝ) : ℂ) * (d : ℂ)
      = ((X.trace.re - (X.trace.re / (d : ℝ)) * (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    _ = 0 := by rw [hcancel, sub_self]; simp

theorem tracelessPart_mul_trace_re {d : ℕ} (hd : 1 ≤ d) {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) :
    (tracelessPart X * tracelessPart Y).trace.re =
      (X * Y).trace.re - (X.trace.re * Y.trace.re) / (d : ℝ) := by
  have htr0 := tracelessPart_trace_eq_zero hd hX
  have h1 : tracelessPart X * tracelessPart Y =
      tracelessPart X * Y - ((Y.trace.re / (d : ℝ) : ℝ) : ℂ) • tracelessPart X := by
    unfold tracelessPart
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [h1, Matrix.trace_sub, Matrix.trace_smul, htr0, smul_zero, sub_zero]
  unfold tracelessPart
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, div_mul_eq_mul_div]

theorem mul_tracelessPart_eq_of_trace_zero {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX0 : X.trace = 0) :
    (X * tracelessPart Y).trace = (X * Y).trace := by
  unfold tracelessPart
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    hX0, smul_zero, sub_zero]

/-- Quadratic Legendre potential
`Q(XA, XB) = (α / 2) Re Tr(XA^2) + (α⁻¹ / 2) Re Tr(XB^2) - ∑_s Re Tr(XA Å_s) Re Tr(XB B̊_s)`. -/
noncomputable def cmcLegendreQuad {ι : Type*} [Fintype ι] {m n : ℕ}
    (α : ℝ) (XA : Matrix (Fin m) (Fin m) ℂ) (XB : Matrix (Fin n) (Fin n) ℂ)
    (A : ι → Matrix (Fin m) (Fin m) ℂ) (B : ι → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (1 / 2 : ℝ) * α * (XA * XA).trace.re +
    (1 / 2 : ℝ) * α⁻¹ * (XB * XB).trace.re -
    ∑ s : ι, (XA * tracelessPart (A s)).trace.re * (XB * tracelessPart (B s)).trace.re

/-- Identity coefficient `c(α, XA, XB)` of `cmcLegendreWitness`. -/
noncomputable def cmcLegendreConst {ι : Type*} [Fintype ι] {m n : ℕ}
    (α : ℝ) (XA : Matrix (Fin m) (Fin m) ℂ) (XB : Matrix (Fin n) (Fin n) ℂ)
    (A : ι → Matrix (Fin m) (Fin m) ℂ) (B : ι → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (1 / 2 : ℝ) * α * (1 - 1 / (m : ℝ)) +
    (1 / 2 : ℝ) * α⁻¹ * (1 - 1 / (n : ℝ)) +
    cmcLegendreQuad α XA XB A B

/-- Traceless interaction + local shift part `M(α, XA, XB)` of `W = c • 1 - M`. -/
noncomputable def cmcLegendreInteraction {ι : Type*} [Fintype ι] {m n : ℕ}
    (α : ℝ) (XA : Matrix (Fin m) (Fin m) ℂ) (XB : Matrix (Fin n) (Fin n) ℂ)
    (A : ι → Matrix (Fin m) (Fin m) ℂ) (B : ι → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  let UA : Matrix (Fin m) (Fin m) ℂ :=
    (α : ℂ) • XA - ∑ s : ι, (((XB * tracelessPart (B s)).trace.re : ℝ) : ℂ) • tracelessPart (A s)
  let UB : Matrix (Fin n) (Fin n) ℂ :=
    ((α⁻¹ : ℝ) : ℂ) • XB - ∑ s : ι, (((XA * tracelessPart (A s)).trace.re : ℝ) : ℂ) • tracelessPart (B s)
  (∑ s : ι, kron (tracelessPart (A s)) (tracelessPart (B s))) + kron UA 1 + kron 1 UB

/-- Legendre-linearized block-positive witness `W(α, XA, XB) = c(α, XA, XB) • 1 - M(α, XA, XB)`. -/
noncomputable def cmcLegendreWitness {ι : Type*} [Fintype ι] {m n : ℕ}
    (α : ℝ) (XA : Matrix (Fin m) (Fin m) ℂ) (XB : Matrix (Fin n) (Fin n) ℂ)
    (A : ι → Matrix (Fin m) (Fin m) ℂ) (B : ι → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  (cmcLegendreConst α XA XB A B : ℂ) • 1 - cmcLegendreInteraction α XA XB A B

theorem cmcLegendreQuad_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    {α : ℝ} (hα : 0 < α)
    {XA : Matrix (Fin m) (Fin m) ℂ} {XB : Matrix (Fin n) (Fin n) ℂ}
    (hXA : XA.IsHermitian) (hXA0 : XA.trace = 0)
    (hXB : XB.IsHermitian) (hXB0 : XB.trace = 0)
    {A : ι → Matrix (Fin m) (Fin m) ℂ} {B : ι → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B) :
    let a : ι → ℝ := fun s => (XA * tracelessPart (A s)).trace.re
    let b : ι → ℝ := fun s => (XB * tracelessPart (B s)).trace.re
    0 ≤ (XA * XA).trace.re - (∑ s : ι, (a s) ^ 2) ∧
    0 ≤ (XB * XB).trace.re - (∑ s : ι, (b s) ^ 2) ∧
    cmcLegendreQuad α XA XB A B =
      (1 / 2 : ℝ) * α * ((XA * XA).trace.re - ∑ s : ι, (a s) ^ 2) +
        (1 / 2 : ℝ) * α⁻¹ * ((XB * XB).trace.re - ∑ s : ι, (b s) ^ 2) +
        (1 / 2 : ℝ) * ∑ s : ι, (Real.sqrt α * a s - (Real.sqrt α)⁻¹ * b s) ^ 2 := by
  intro a b
  have ha_eq : ∀ s : ι, a s = (XA * A s).trace.re := fun s => by
    dsimp [a]; rw [mul_tracelessPart_eq_of_trace_zero hXA0]
  have hb_eq : ∀ s : ι, b s = (XB * B s).trace.re := fun s => by
    dsimp [b]; rw [mul_tracelessPart_eq_of_trace_zero hXB0]
  have hΔA : 0 ≤ (XA * XA).trace.re - ∑ s : ι, (a s) ^ 2 := by
    simp_rw [ha_eq]
    linarith [bessel_sum_re_sq_trace_le hA hXA]
  have hΔB : 0 ≤ (XB * XB).trace.re - ∑ s : ι, (b s) ^ 2 := by
    simp_rw [hb_eq]
    linarith [bessel_sum_re_sq_trace_le hB hXB]
  refine ⟨hΔA, hΔB, ?_⟩
  have hsq_a : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
  have hsq_ai : ((Real.sqrt α)⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, hsq_a]
  have hmul_a : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hα))
  have hu_sum : (∑ s : ι, (Real.sqrt α * a s - (Real.sqrt α)⁻¹ * b s) ^ 2) =
      α * (∑ s : ι, (a s) ^ 2) + α⁻¹ * (∑ s : ι, (b s) ^ 2) - 2 * ∑ s : ι, a s * b s := by
    have hpt : ∀ s : ι,
        (Real.sqrt α * a s - (Real.sqrt α)⁻¹ * b s) ^ 2 =
          α * (a s) ^ 2 + α⁻¹ * (b s) ^ 2 - 2 * (a s * b s) := fun s => by
      calc (Real.sqrt α * a s - (Real.sqrt α)⁻¹ * b s) ^ 2
          = (Real.sqrt α) ^ 2 * (a s) ^ 2 + ((Real.sqrt α)⁻¹) ^ 2 * (b s) ^ 2 -
              2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (a s * b s) := by ring
        _ = α * (a s) ^ 2 + α⁻¹ * (b s) ^ 2 - 2 * (a s * b s) := by
            rw [hsq_a, hsq_ai, hmul_a]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hu_sum]
  unfold cmcLegendreQuad
  change (1 / 2 : ℝ) * α * (XA * XA).trace.re + (1 / 2 : ℝ) * α⁻¹ * (XB * XB).trace.re -
      ∑ s : ι, a s * b s = _
  ring

theorem cmcLegendreWitness_isHermitian {ι : Type*} [Fintype ι] {m n : ℕ}
    (α : ℝ) {XA : Matrix (Fin m) (Fin m) ℂ} {XB : Matrix (Fin n) (Fin n) ℂ}
    (hXA : XA.IsHermitian) (hXB : XB.IsHermitian)
    {A : ι → Matrix (Fin m) (Fin m) ℂ} {B : ι → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ s, (A s).IsHermitian) (hB : ∀ s, (B s).IsHermitian) :
    (cmcLegendreWitness α XA XB A B).IsHermitian := by
  change (cmcLegendreWitness α XA XB A B)ᴴ = cmcLegendreWitness α XA XB A B
  unfold cmcLegendreWitness cmcLegendreInteraction
  dsimp only
  have hUA : ((α : ℂ) • XA - ∑ s : ι,
      (((XB * tracelessPart (B s)).trace.re : ℝ) : ℂ) • tracelessPart (A s)).IsHermitian := by
    change ((α : ℂ) • XA - _)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hXA.eq]
    simp only [Complex.star_def, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by
      rw [Matrix.conjTranspose_smul, (tracelessPart_isHermitian (hA s)).eq]; simp
  have hUB : (((α⁻¹ : ℝ) : ℂ) • XB - ∑ s : ι,
      (((XA * tracelessPart (A s)).trace.re : ℝ) : ℂ) • tracelessPart (B s)).IsHermitian := by
    change (((α⁻¹ : ℝ) : ℂ) • XB - _)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hXB.eq]
    simp only [Complex.star_def, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by
      rw [Matrix.conjTranspose_smul, (tracelessPart_isHermitian (hB s)).eq]; simp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
    (kron_isHermitian hUA Matrix.isHermitian_one).eq,
    (kron_isHermitian Matrix.isHermitian_one hUB).eq]
  simp only [Complex.star_def, Complex.conj_ofReal]
  congr 3
  refine Finset.sum_congr rfl fun s _ =>
    (kron_isHermitian (tracelessPart_isHermitian (hA s)) (tracelessPart_isHermitian (hB s))).eq

theorem pureStateProj_isHermitian {α : Type*} (ψ : α → ℂ) :
    (pureStateProj ψ).IsHermitian := by
  ext i₁ i₂
  simp [pureStateProj, Matrix.conjTranspose_apply, mul_comm]

theorem pureStateProj_trace {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureStateProj ψ).trace = ∑ i : α, (Complex.normSq (ψ i) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureStateProj, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj]

theorem pureStateProj_sq {α : Type*} [Fintype α] {ψ : α → ℂ}
    (hψ : (∑ i : α, Complex.normSq (ψ i)) = 1) :
    pureStateProj ψ * pureStateProj ψ = pureStateProj ψ := by
  have htr : (∑ i : α, star (ψ i) * ψ i) = 1 := by
    have h1 : (∑ i : α, star (ψ i) * ψ i) = (((∑ i : α, Complex.normSq (ψ i)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [h1, hψ]; simp
  ext i₁ i₂
  simp only [Matrix.mul_apply, pureStateProj, Matrix.of_apply]
  calc (∑ k : α, (ψ i₁ * star (ψ k)) * (ψ k * star (ψ i₂)))
      = ψ i₁ * (∑ k : α, star (ψ k) * ψ k) * star (ψ i₂) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ψ i₁ * star (ψ i₂) := by rw [htr, mul_one]

/-- Block-positivity of `cmcLegendreWitness`: for every normalized pure product state
`|ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|`, `α > 0`, and traceless Hermitian `XA, XB`,
`0 ≤ (pureProductState ψ φ * cmcLegendreWitness α XA XB A B).trace.re`. -/
theorem cmcLegendreWitness_pureProductState_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 < α)
    {XA : Matrix (Fin m) (Fin m) ℂ} {XB : Matrix (Fin n) (Fin n) ℂ}
    (hXA : XA.IsHermitian) (hXA0 : XA.trace = 0)
    (hXB : XB.IsHermitian) (hXB0 : XB.trace = 0)
    {A : ι → Matrix (Fin m) (Fin m) ℂ} {B : ι → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B)
    {ψ : Fin m → ℂ} {φ : Fin n → ℂ}
    (hψ : (∑ i : Fin m, Complex.normSq (ψ i)) = 1)
    (hφ : (∑ j : Fin n, Complex.normSq (φ j)) = 1) :
    0 ≤ (pureProductState ψ φ * cmcLegendreWitness α XA XB A B).trace.re := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let PA := pureStateProj ψ
  let PB := pureStateProj φ
  have hPA_herm : PA.IsHermitian := pureStateProj_isHermitian ψ
  have hPB_herm : PB.IsHermitian := pureStateProj_isHermitian φ
  have hPA_tr : PA.trace = 1 := by rw [pureStateProj_trace, ← Complex.ofReal_sum, hψ]; simp
  have hPB_tr : PB.trace = 1 := by rw [pureStateProj_trace, ← Complex.ofReal_sum, hφ]; simp
  have hPA_re : PA.trace.re = 1 := by rw [hPA_tr]; norm_num
  have hPB_re : PB.trace.re = 1 := by rw [hPB_tr]; norm_num
  let YA : Matrix (Fin m) (Fin m) ℂ := tracelessPart PA - XA
  let YB : Matrix (Fin n) (Fin n) ℂ := tracelessPart PB - XB
  have hYA_herm : YA.IsHermitian := by
    change YAᴴ = YA; dsimp only [YA]
    rw [Matrix.conjTranspose_sub, (tracelessPart_isHermitian hPA_herm).eq, hXA.eq]
  have hYB_herm : YB.IsHermitian := by
    change YBᴴ = YB; dsimp only [YB]
    rw [Matrix.conjTranspose_sub, (tracelessPart_isHermitian hPB_herm).eq, hXB.eq]
  have hYA_tr0 : YA.trace = 0 := by
    dsimp only [YA]; rw [Matrix.trace_sub, tracelessPart_trace_eq_zero hm hPA_herm, hXA0, sub_zero]
  have hYB_tr0 : YB.trace = 0 := by
    dsimp only [YB]; rw [Matrix.trace_sub, tracelessPart_trace_eq_zero hn hPB_herm, hXB0, sub_zero]
  have hQ_nn : 0 ≤ cmcLegendreQuad α YA YB A B := by
    rcases cmcLegendreQuad_nonneg hα hYA_herm hYA_tr0 hYB_herm hYB_tr0 hA hB with ⟨h1, h2, h3⟩
    rw [h3]
    have hs1 : 0 ≤ (1 / 2 : ℝ) * α * ((YA * YA).trace.re -
        ∑ s : ι, ((YA * tracelessPart (A s)).trace.re) ^ 2) :=
      mul_nonneg (by positivity) h1
    have hs2 : 0 ≤ (1 / 2 : ℝ) * α⁻¹ * ((YB * YB).trace.re -
        ∑ s : ι, ((YB * tracelessPart (B s)).trace.re) ^ 2) :=
      mul_nonneg (by positivity) h2
    have hs3 : 0 ≤ (1 / 2 : ℝ) * ∑ s : ι,
        (Real.sqrt α * (YA * tracelessPart (A s)).trace.re -
          (Real.sqrt α)⁻¹ * (YB * tracelessPart (B s)).trace.re) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hPA0_sq : (tracelessPart PA * tracelessPart PA).trace.re = 1 - 1 / (m : ℝ) := by
    rw [tracelessPart_mul_trace_re hm hPA_herm, pureStateProj_sq hψ, hPA_re]
    ring
  have hPB0_sq : (tracelessPart PB * tracelessPart PB).trace.re = 1 - 1 / (n : ℝ) := by
    rw [tracelessPart_mul_trace_re hn hPB_herm, pureStateProj_sq hφ, hPB_re]
    ring
  have hPA_XA : (tracelessPart PA * XA).trace.re = (PA * XA).trace.re := by
    rw [Matrix.trace_mul_comm (tracelessPart PA) XA, mul_tracelessPart_eq_of_trace_zero hXA0,
      Matrix.trace_mul_comm XA PA]
  have hPB_XB : (tracelessPart PB * XB).trace.re = (PB * XB).trace.re := by
    rw [Matrix.trace_mul_comm (tracelessPart PB) XB, mul_tracelessPart_eq_of_trace_zero hXB0,
      Matrix.trace_mul_comm XB PB]
  have hPA_As : ∀ s : ι,
      (tracelessPart PA * tracelessPart (A s)).trace.re = (PA * tracelessPart (A s)).trace.re :=
    fun s => by
      rw [Matrix.trace_mul_comm (tracelessPart PA),
        mul_tracelessPart_eq_of_trace_zero (tracelessPart_trace_eq_zero hm (hA.1 s)),
        Matrix.trace_mul_comm (tracelessPart (A s))]
  have hPB_Bs : ∀ s : ι,
      (tracelessPart PB * tracelessPart (B s)).trace.re = (PB * tracelessPart (B s)).trace.re :=
    fun s => by
      rw [Matrix.trace_mul_comm (tracelessPart PB),
        mul_tracelessPart_eq_of_trace_zero (tracelessPart_trace_eq_zero hn (hB.1 s)),
        Matrix.trace_mul_comm (tracelessPart (B s))]
  have hYA_sq : (YA * YA).trace.re =
      (1 - 1 / (m : ℝ)) - 2 * (PA * XA).trace.re + (XA * XA).trace.re := by
    dsimp only [YA]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_mul_comm XA (tracelessPart PA)]
    simp only [Complex.sub_re, hPA0_sq, hPA_XA]; ring
  have hYB_sq : (YB * YB).trace.re =
      (1 - 1 / (n : ℝ)) - 2 * (PB * XB).trace.re + (XB * XB).trace.re := by
    dsimp only [YB]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_mul_comm XB (tracelessPart PB)]
    simp only [Complex.sub_re, hPB0_sq, hPB_XB]; ring
  have heq : (pureProductState ψ φ * cmcLegendreWitness α XA XB A B).trace.re =
      cmcLegendreQuad α YA YB A B := by
    unfold cmcLegendreWitness cmcLegendreInteraction cmcLegendreConst
    dsimp only
    change (kron PA PB * (_ - _)).trace.re = _
    have hP1 : (kron PA PB * (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)).trace = 1 := by
      rw [Matrix.mul_one, kron_trace, hPA_tr, hPB_tr, mul_one]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hP1, smul_eq_mul,
      mul_one, Matrix.mul_add, Matrix.mul_add, Matrix.mul_sum,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_sum]
    have h1 : ∀ s : ι,
        ((kron PA PB * kron (tracelessPart (A s)) (tracelessPart (B s))).trace).re =
          (PA * tracelessPart (A s)).trace.re * (PB * tracelessPart (B s)).trace.re := fun s => by
      rw [kron_mul, kron_trace,
        isHermitian_mul_trace_eq_re hPA_herm (tracelessPart_isHermitian (hA.1 s)),
        isHermitian_mul_trace_eq_re hPB_herm (tracelessPart_isHermitian (hB.1 s))]
      simp
    have h2 : ((kron PA PB * kron ((α : ℂ) • XA - ∑ s : ι,
        (((XB * tracelessPart (B s)).trace.re : ℝ) : ℂ) • tracelessPart (A s)) 1).trace).re =
        α * (PA * XA).trace.re - ∑ s : ι,
          (XB * tracelessPart (B s)).trace.re * (PA * tracelessPart (A s)).trace.re := by
      rw [kron_mul, kron_trace, Matrix.mul_one, hPB_tr, mul_one, Matrix.mul_sub,
        Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum]
      simp only [smul_eq_mul, Complex.sub_re, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]
    have h3 : ((kron PA PB * kron 1 (((α⁻¹ : ℝ) : ℂ) • XB - ∑ s : ι,
        (((XA * tracelessPart (A s)).trace.re : ℝ) : ℂ) • tracelessPart (B s))).trace).re =
        α⁻¹ * (PB * XB).trace.re - ∑ s : ι,
          (XA * tracelessPart (A s)).trace.re * (PB * tracelessPart (B s)).trace.re := by
      rw [kron_mul, kron_trace, Matrix.mul_one, hPA_tr, one_mul, Matrix.mul_sub,
        Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sum]
      simp only [smul_eq_mul, Complex.sub_re, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.ofReal_re, h1, h2, h3]
    unfold cmcLegendreQuad
    rw [hYA_sq, hYB_sq]
    have hcross : (∑ s : ι, (YA * tracelessPart (A s)).trace.re *
        (YB * tracelessPart (B s)).trace.re) =
        (∑ s : ι, (PA * tracelessPart (A s)).trace.re * (PB * tracelessPart (B s)).trace.re) -
        (∑ s : ι, (PA * tracelessPart (A s)).trace.re * (XB * tracelessPart (B s)).trace.re) -
        (∑ s : ι, (XA * tracelessPart (A s)).trace.re * (PB * tracelessPart (B s)).trace.re) +
        (∑ s : ι, (XA * tracelessPart (A s)).trace.re * (XB * tracelessPart (B s)).trace.re) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hy1 : (YA * tracelessPart (A s)).trace.re =
          (PA * tracelessPart (A s)).trace.re - (XA * tracelessPart (A s)).trace.re := by
        dsimp only [YA]; rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hPA_As s]
      have hy2 : (YB * tracelessPart (B s)).trace.re =
          (PB * tracelessPart (B s)).trace.re - (XB * tracelessPart (B s)).trace.re := by
        dsimp only [YB]; rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hPB_Bs s]
      rw [hy1, hy2]; ring
    rw [hcross]
    have hcomm_sum : (∑ s : ι, (XB * tracelessPart (B s)).trace.re *
        (PA * tracelessPart (A s)).trace.re) =
        ∑ s : ι, (PA * tracelessPart (A s)).trace.re * (XB * tracelessPart (B s)).trace.re :=
      Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [hcomm_sum]; ring
  rw [heq]
  exact hQ_nn

theorem partialTraceB_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceB ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hρ ⊢
  refine ⟨partialTraceB_isHermitian hρ.1, fun x => ?_⟩
  let v : β → α × β → ℂ := fun j p => if p.2 = j then x p.1 else 0
  have heq : star x ⬝ᵥ (partialTraceB ρ).mulVec x =
      ∑ j : β, star (v j) ⬝ᵥ ρ.mulVec (v j) := by
    have hLHS : star x ⬝ᵥ (partialTraceB ρ).mulVec x =
        ∑ i₁ : α, ∑ i₂ : α, ∑ j : β, star (x i₁) * (ρ (i₁, j) (i₂, j) * x i₂) := by
      simp only [dotProduct, Matrix.mulVec, partialTraceB_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    have hRHS : (∑ j : β, star (v j) ⬝ᵥ ρ.mulVec (v j)) =
        ∑ j : β, ∑ i₁ : α, ∑ i₂ : α, star (x i₁) * (ρ (i₁, j) (i₂, j) * x i₂) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    calc star x ⬝ᵥ (partialTraceB ρ).mulVec x
        = ∑ i₁ : α, ∑ i₂ : α, ∑ j : β, star (x i₁) * (ρ (i₁, j) (i₂, j) * x i₂) := hLHS
      _ = ∑ i₁ : α, ∑ j : β, ∑ i₂ : α, star (x i₁) * (ρ (i₁, j) (i₂, j) * x i₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : β, ∑ i₁ : α, ∑ i₂ : α, star (x i₁) * (ρ (i₁, j) (i₂, j) * x i₂) :=
          Finset.sum_comm
      _ = ∑ j : β, star (v j) ⬝ᵥ ρ.mulVec (v j) := hRHS.symm
  rw [heq]
  exact Finset.sum_nonneg fun j _ => hρ.2 (v j)

theorem partialTraceA_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceA ρ).PosSemidef := by
  rw [← partialTraceB_swapBipartite]
  exact partialTraceB_posSemidef (swapBipartite_posSemidef hρ)

theorem purity_le_one_of_isQuantumState {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : IsQuantumState σ) :
    (σ * σ).trace.re ≤ 1 := by
  let hH := hσ.1.isHermitian
  let U₀ : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  let lam : α → ℝ := hH.eigenvalues
  have hU₀ : U₀ ∈ Matrix.unitaryGroup α ℂ := hH.eigenvectorUnitary.2
  have hU₀_inv : U₀ᴴ * U₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU₀)
  have hσ_diag : σ = unitaryConj U₀ (Matrix.diagonal (fun p => (lam p : ℂ))) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U₀, lam, unitaryConj, Matrix.star_eq_conjTranspose, Function.comp_def] using hs
  have hlam_nn : ∀ p : α, 0 ≤ lam p := fun p => by
    let up : α → ℂ := fun x => U₀ x p
    have hnn := (Complex.le_def.mp (hσ.1.dotProduct_mulVec_nonneg up)).1
    have hdiag_eq : U₀ᴴ * σ * U₀ = Matrix.diagonal (fun r => (lam r : ℂ)) := by
      rw [hσ_diag]; unfold unitaryConj
      calc U₀ᴴ * (U₀ * Matrix.diagonal (fun r => (lam r : ℂ)) * U₀ᴴ) * U₀
          = (U₀ᴴ * U₀) * Matrix.diagonal (fun r => (lam r : ℂ)) * (U₀ᴴ * U₀) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r => (lam r : ℂ)) := by rw [hU₀_inv, Matrix.one_mul, Matrix.mul_one]
    have hpp : (U₀ᴴ * σ * U₀) p p = (lam p : ℂ) := by rw [hdiag_eq, Matrix.diagonal_apply_eq]
    have hquad : (U₀ᴴ * σ * U₀) p p = star up ⬝ᵥ σ.mulVec up := by
      simp only [up, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hquad] at hpp
    have hre := congrArg Complex.re hpp
    simp only [Complex.zero_re, Complex.ofReal_re] at hnn hre
    linarith
  have htr1 : (∑ p : α, lam p) = 1 := by
    have htc : σ.trace = (((∑ p : α, lam p) : ℝ) : ℂ) := by
      rw [hσ_diag]; unfold unitaryConj
      rw [Matrix.trace_mul_cycle, hU₀_inv, Matrix.one_mul, Matrix.trace_diagonal]
      push_cast; rfl
    have hre := congrArg Complex.re (htc.symm.trans hσ.2)
    rwa [Complex.ofReal_re, Complex.one_re] at hre
  have htr2 : (σ * σ).trace.re = ∑ p : α, (lam p) ^ 2 := by
    let D_mat := Matrix.diagonal (fun p => (lam p : ℂ))
    have hsq : σ * σ = U₀ * (D_mat * D_mat) * U₀ᴴ := by
      rw [hσ_diag]; unfold unitaryConj
      calc (U₀ * D_mat * U₀ᴴ) * (U₀ * D_mat * U₀ᴴ)
          = U₀ * D_mat * (U₀ᴴ * U₀) * D_mat * U₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = U₀ * (D_mat * D_mat) * U₀ᴴ := by
            rw [hU₀_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htc : (σ * σ).trace = (((∑ p : α, (lam p) ^ 2) : ℝ) : ℂ) := by
      rw [hsq, Matrix.trace_mul_cycle, hU₀_inv, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal]
      push_cast
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [htc, Complex.ofReal_re]
  rw [htr2, ← htr1]
  refine Finset.sum_le_sum fun p _ => ?_
  have hle1 : lam p ≤ 1 := by
    rw [← htr1]
    exact Finset.single_le_sum (fun q _ => hlam_nn q) (Finset.mem_univ p)
  nlinarith [hlam_nn p]

private theorem opt_alpha_sq_bound {S_cov PA PB : ℝ}
    (hS_nn : 0 ≤ S_cov) (hPA_nn : 0 ≤ PA) (hPB_nn : 0 ≤ PB)
    (hlin_bound : ∀ {α : ℝ}, 0 < α →
      S_cov ≤ (1 / 2 : ℝ) * α * PA + (1 / 2 : ℝ) * α⁻¹ * PB) :
    S_cov ^ 2 ≤ PA * PB := by
  by_cases hS0 : S_cov = 0
  · rw [hS0, zero_pow (by norm_num)]; exact mul_nonneg hPA_nn hPB_nn
  · have hS_pos : 0 < S_cov := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    by_cases hPA0 : PA = 0
    · exfalso
      let α₁ : ℝ := (PB + 1) / S_cov
      have hα₁ : 0 < α₁ := div_pos (by linarith) hS_pos
      have hb1 := hlin_bound hα₁
      rw [hPA0, mul_zero, zero_add,
        show α₁⁻¹ = S_cov / (PB + 1) by dsimp [α₁]; rw [inv_div]] at hb1
      have hdiff : S_cov - (1 / 2 : ℝ) * (S_cov / (PB + 1)) * PB =
          S_cov * (PB + 2) / (2 * (PB + 1)) := by
        field_simp [ne_of_gt (show 0 < PB + 1 by linarith)]; ring
      have hgt : 0 < S_cov - (1 / 2 : ℝ) * (S_cov / (PB + 1)) * PB := by
        rw [hdiff]; positivity
      linarith
    · by_cases hPB0 : PB = 0
      · exfalso
        let α₂ : ℝ := S_cov / (PA + 1)
        have hα₂ : 0 < α₂ := div_pos hS_pos (by linarith)
        have hb2 := hlin_bound hα₂
        rw [hPB0, mul_zero, add_zero] at hb2
        have hdiff : S_cov - (1 / 2 : ℝ) * (S_cov / (PA + 1)) * PA =
            S_cov * (PA + 2) / (2 * (PA + 1)) := by
          field_simp [ne_of_gt (show 0 < PA + 1 by linarith)]; ring
        have hgt : 0 < S_cov - (1 / 2 : ℝ) * (S_cov / (PA + 1)) * PA := by
          rw [hdiff]; positivity
        linarith
      · have hPA_pos : 0 < PA := lt_of_le_of_ne hPA_nn (Ne.symm hPA0)
        have hPB_pos : 0 < PB := lt_of_le_of_ne hPB_nn (Ne.symm hPB0)
        let α_opt : ℝ := Real.sqrt PB / Real.sqrt PA
        have hα_opt : 0 < α_opt :=
          div_pos (Real.sqrt_pos.mpr hPB_pos) (Real.sqrt_pos.mpr hPA_pos)
        have hb := hlin_bound hα_opt
        have hopt_eval : (1 / 2 : ℝ) * α_opt * PA + (1 / 2 : ℝ) * α_opt⁻¹ * PB =
            Real.sqrt PA * Real.sqrt PB := by
          dsimp only [α_opt]
          rw [inv_div]
          have hsA : Real.sqrt PA ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hPA_pos)
          have hsB : Real.sqrt PB ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hPB_pos)
          have hsqA : Real.sqrt PA * Real.sqrt PA = PA := Real.mul_self_sqrt hPA_nn
          have hsqB : Real.sqrt PB * Real.sqrt PB = PB := Real.mul_self_sqrt hPB_nn
          field_simp [hsA, hsB]
          nlinarith
        rw [hopt_eval] at hb
        calc S_cov ^ 2 ≤ (Real.sqrt PA * Real.sqrt PB) ^ 2 :=
              pow_le_pow_left₀ hS_nn hb 2
          _ = (Real.sqrt PA) ^ 2 * (Real.sqrt PB) ^ 2 := by ring
          _ = PA * PB := by rw [Real.sq_sqrt hPA_nn, Real.sq_sqrt hPB_nn]

/-- Exact zero-loss Legendre evaluation: if `0 ≤ (ρ * cmcLegendreWitness α XA XB A B).trace.re`
for `XA = tracelessPart ρ_A`, `XB = tracelessPart ρ_B`, and all `α > 0`, then any nonnegative
diagonal covariance sum satisfies `(∑ s, C_{s, s})^2 ≤ (1 - Tr(ρ_A^2))(1 - Tr(ρ_B^2))`. -/
theorem diag_sum_sq_le_of_cmcLegendreWitness_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hρ : IsQuantumState ρ)
    {A : ι → Matrix (Fin m) (Fin m) ℂ} {B : ι → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B)
    (hW_nn : ∀ {α : ℝ}, 0 < α →
      0 ≤ (ρ * cmcLegendreWitness α (tracelessPart (partialTraceB ρ))
        (tracelessPart (partialTraceA ρ)) A B).trace.re)
    (hS_nn : 0 ≤ ∑ s : ι, crossCovarianceMatrix ρ A B s s) :
    (∑ s : ι, crossCovarianceMatrix ρ A B s s) ^ 2 ≤
      (1 - (partialTraceB ρ * partialTraceB ρ).trace.re) *
        (1 - (partialTraceA ρ * partialTraceA ρ).trace.re) := by
  let ρA := partialTraceB ρ
  let ρB := partialTraceA ρ
  have hρA_st : IsQuantumState ρA :=
    ⟨partialTraceB_posSemidef hρ.1, by rw [partialTraceB_trace, hρ.2]⟩
  have hρB_st : IsQuantumState ρB :=
    ⟨partialTraceA_posSemidef hρ.1, by rw [partialTraceA_trace, hρ.2]⟩
  let PA : ℝ := 1 - (ρA * ρA).trace.re
  let PB : ℝ := 1 - (ρB * ρB).trace.re
  have hPA_nn : 0 ≤ PA := sub_nonneg.mpr (purity_le_one_of_isQuantumState hρA_st)
  have hPB_nn : 0 ≤ PB := sub_nonneg.mpr (purity_le_one_of_isQuantumState hρB_st)
  let XA := tracelessPart ρA
  let XB := tracelessPart ρB
  have hXA_tr0 : XA.trace = 0 := tracelessPart_trace_eq_zero hm hρA_st.1.isHermitian
  have hXB_tr0 : XB.trace = 0 := tracelessPart_trace_eq_zero hn hρB_st.1.isHermitian
  have hXA_sq : (XA * XA).trace.re = (ρA * ρA).trace.re - 1 / (m : ℝ) := by
    dsimp only [XA]
    rw [tracelessPart_mul_trace_re hm hρA_st.1.isHermitian, hρA_st.2]
    norm_num
  have hXB_sq : (XB * XB).trace.re = (ρB * ρB).trace.re - 1 / (n : ℝ) := by
    dsimp only [XB]
    rw [tracelessPart_mul_trace_re hn hρB_st.1.isHermitian, hρB_st.2]
    norm_num
  have hρA_XA : (ρA * XA).trace.re = (XA * XA).trace.re := by
    rw [Matrix.trace_mul_comm ρA XA, ← mul_tracelessPart_eq_of_trace_zero hXA_tr0]
  have hρB_XB : (ρB * XB).trace.re = (XB * XB).trace.re := by
    rw [Matrix.trace_mul_comm ρB XB, ← mul_tracelessPart_eq_of_trace_zero hXB_tr0]
  have hXA_As : ∀ s : ι, (XA * tracelessPart (A s)).trace.re = (ρA * tracelessPart (A s)).trace.re :=
    fun s => by
      rw [Matrix.trace_mul_comm XA,
        mul_tracelessPart_eq_of_trace_zero (tracelessPart_trace_eq_zero hm (hA.1 s)),
        Matrix.trace_mul_comm (tracelessPart (A s))]
  have hXB_Bs : ∀ s : ι, (XB * tracelessPart (B s)).trace.re = (ρB * tracelessPart (B s)).trace.re :=
    fun s => by
      rw [Matrix.trace_mul_comm XB,
        mul_tracelessPart_eq_of_trace_zero (tracelessPart_trace_eq_zero hn (hB.1 s)),
        Matrix.trace_mul_comm (tracelessPart (B s))]
  have hcov_shift : ∀ s : ι,
      (ρ * kron (tracelessPart (A s)) (tracelessPart (B s))).trace.re -
        (ρA * tracelessPart (A s)).trace.re * (ρB * tracelessPart (B s)).trace.re =
        crossCovarianceMatrix ρ A B s s := fun s => by
    let αs : ℝ := (A s).trace.re / (m : ℝ)
    let βs : ℝ := (B s).trace.re / (n : ℝ)
    have hkron : kron (tracelessPart (A s)) (tracelessPart (B s)) =
        kron (A s) (B s) - (βs : ℂ) • kron (A s) 1 - (αs : ℂ) • kron 1 (B s) +
          ((αs * βs : ℝ) : ℂ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      unfold tracelessPart
      simp only [kron_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, αs, βs]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [hi, hj, Complex.ofReal_mul] <;> ring
    have ha_val : (ρA * tracelessPart (A s)).trace.re = (ρA * A s).trace.re - αs := by
      dsimp only [αs]; unfold tracelessPart
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        hρA_st.2, smul_eq_mul, mul_one]; simp
    have hb_val : (ρB * tracelessPart (B s)).trace.re = (ρB * B s).trace.re - βs := by
      dsimp only [βs]; unfold tracelessPart
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        hρB_st.2, smul_eq_mul, mul_one]; simp
    rw [hkron, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, trace_mul_kron_one,
      trace_mul_one_kron, hρ.2, ha_val, hb_val, crossCovarianceMatrix_apply]
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ρA, ρB]
    ring
  let S_cov : ℝ := ∑ s : ι, crossCovarianceMatrix ρ A B s s
  have hlin_bound : ∀ {α : ℝ}, 0 < α →
      S_cov ≤ (1 / 2 : ℝ) * α * PA + (1 / 2 : ℝ) * α⁻¹ * PB := by
    intro α hα
    have hnn := hW_nn hα
    have heval : (ρ * cmcLegendreWitness α XA XB A B).trace.re =
        (1 / 2 : ℝ) * α * PA + (1 / 2 : ℝ) * α⁻¹ * PB - S_cov := by
      unfold cmcLegendreWitness cmcLegendreInteraction cmcLegendreConst cmcLegendreQuad
      dsimp only
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        hρ.2, smul_eq_mul, mul_one, Matrix.mul_add, Matrix.mul_add, Matrix.mul_sum,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_sum, trace_mul_kron_one,
        trace_mul_one_kron]
      have h2 : ((ρA * ((α : ℂ) • XA - ∑ s : ι,
          (((XB * tracelessPart (B s)).trace.re : ℝ) : ℂ) • tracelessPart (A s))).trace).re =
          α * (XA * XA).trace.re - ∑ s : ι,
            (ρA * tracelessPart (A s)).trace.re * (ρB * tracelessPart (B s)).trace.re := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_sum]
        simp only [smul_eq_mul, Complex.sub_re, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hρA_XA]
        congr 1
        refine Finset.sum_congr rfl fun s _ => by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hXB_Bs s]
          simp [Complex.mul_re, mul_comm]
      have h3 : ((ρB * (((α⁻¹ : ℝ) : ℂ) • XB - ∑ s : ι,
          (((XA * tracelessPart (A s)).trace.re : ℝ) : ℂ) • tracelessPart (B s))).trace).re =
          α⁻¹ * (XB * XB).trace.re - ∑ s : ι,
            (ρA * tracelessPart (A s)).trace.re * (ρB * tracelessPart (B s)).trace.re := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_sum]
        simp only [smul_eq_mul, Complex.sub_re, Complex.re_sum, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hρB_XB]
        congr 1
        refine Finset.sum_congr rfl fun s _ => by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hXA_As s]
          simp [Complex.mul_re]
      simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.ofReal_re, ρA, ρB] at h2 h3 ⊢
      rw [h2, h3, hXA_sq, hXB_sq]
      simp_rw [hXA_As, hXB_Bs]
      have hcov_sum : (∑ s : ι, (ρ * kron (tracelessPart (A s)) (tracelessPart (B s))).trace.re) =
          S_cov + ∑ s : ι, (ρA * tracelessPart (A s)).trace.re * (ρB * tracelessPart (B s)).trace.re := by
        dsimp only [S_cov]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        linarith only [hcov_shift s]
      dsimp only [PA, PB, ρA, ρB] at hcov_sum ⊢
      rw [hcov_sum]
      ring
    linarith only [hnn, heval]
  exact opt_alpha_sq_bound hS_nn hPA_nn hPB_nn hlin_bound

/-- Any block-positive operator `W` (nonnegative on all normalized pure product states) has
nonnegative real trace inner product with every separable state `ρ`. -/
theorem trace_mul_nonneg_of_isSeparableState {m n : ℕ}
    {ρ W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hρ : IsSeparableState ρ)
    (hW : ∀ {ψ : Fin m → ℂ} {φ : Fin n → ℂ},
      (∑ i : Fin m, Complex.normSq (ψ i)) = 1 →
      (∑ j : Fin n, Complex.normSq (φ j)) = 1 →
      0 ≤ (pureProductState ψ φ * W).trace.re) :
    0 ≤ (ρ * W).trace.re := by
  rcases hρ with ⟨k, p, ψ, φ, hp_nn, _, hψ, hφ, hρ_eq⟩
  rw [hρ_eq, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun t _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hp_nn t) (hW (hψ t) (hφ t))

/-- **Gittsovich–Gühne–Hyllus–Eisert Trace-Norm Covariance Matrix Criterion**
(*Phys. Rev. A* **78**, 052319 (2008), Proposition IV.2, Eq. (42)): every separable quantum state
`ρ` on `ℂ^m ⊗ ℂ^n` (`1 ≤ m, 1 ≤ n`) satisfies
`‖C(ρ, A, B)‖_Tr^2 ≤ (1 - Tr(ρ_A^2)) (1 - Tr(ρ_B^2))` for all Hilbert–Schmidt orthonormal
Hermitian observable families `A` and `B`. -/
theorem nuclearNorm_crossCovarianceMatrix_sq_le_of_isSeparableState
    {κA κB : Type*} [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hρ_st : IsQuantumState ρ) (hρ_sep : IsSeparableState ρ)
    {A : κA → Matrix (Fin m) (Fin m) ℂ} {B : κB → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B) :
    (nuclearNorm (crossCovarianceMatrix ρ A B)) ^ 2 ≤
      (1 - (partialTraceB ρ * partialTraceB ρ).trace.re) *
        (1 - (partialTraceA ρ * partialTraceA ρ).trace.re) := by
  rcases exists_orthonormal_diag_sum_eq_nuclearNorm ρ hA hB with ⟨S, A', B', hA', hB', hnorm⟩
  rw [hnorm]
  have hXA_h : (tracelessPart (partialTraceB ρ)).IsHermitian :=
    tracelessPart_isHermitian (partialTraceB_isHermitian hρ_st.1.isHermitian)
  have hXA_0 : (tracelessPart (partialTraceB ρ)).trace = 0 :=
    tracelessPart_trace_eq_zero hm (partialTraceB_isHermitian hρ_st.1.isHermitian)
  have hXB_h : (tracelessPart (partialTraceA ρ)).IsHermitian :=
    tracelessPart_isHermitian (partialTraceA_isHermitian hρ_st.1.isHermitian)
  have hXB_0 : (tracelessPart (partialTraceA ρ)).trace = 0 :=
    tracelessPart_trace_eq_zero hn (partialTraceA_isHermitian hρ_st.1.isHermitian)
  refine diag_sum_sq_le_of_cmcLegendreWitness_nonneg hm hn hρ_st hA' hB' ?_ ?_
  · intro α hα
    exact trace_mul_nonneg_of_isSeparableState hρ_sep fun hψ hφ =>
      cmcLegendreWitness_pureProductState_nonneg hm hn hα hXA_h hXA_0 hXB_h hXB_0 hA' hB' hψ hφ
  · rw [← hnorm]
    exact nuclearNorm_nonneg _

private theorem sum_tracelessPart_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 1 ≤ m) {A : ι → Matrix (Fin m) (Fin m) ℂ}
    (hA : IsOrthonormalHermitianFamily A) :
    (∑ s : ι, (tracelessPart (A s) * tracelessPart (A s)).trace.re) ≤ (m : ℝ) ^ 2 - 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let X : Fin m → Fin m → Matrix (Fin m) (Fin m) ℂ := fun a b =>
    Matrix.of (fun i j => if i = b ∧ j = a then (1 : ℂ) else 0) -
      (if a = b then ((1 / (m : ℝ) : ℝ) : ℂ) else 0) • 1
  have hAX : ∀ a b : Fin m, ∀ s : ι, (A s * X a b).trace = tracelessPart (A s) a b := by
    intro a b s
    dsimp only [X]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul]
    have he : (A s * Matrix.of (fun i j => if i = b ∧ j = a then (1 : ℂ) else 0)).trace =
        A s a b := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [hkb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hia
        refine Finset.sum_eq_zero fun k _ => by simp [hia]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hAs_tr : (A s).trace = ((A s).trace.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [isHermitian_trace_im_eq_zero (hA.1 s)]
    rw [he, hAs_tr, smul_eq_mul]
    unfold tracelessPart
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_one]
      push_cast; ring
    · simp [hab]
  have hnorm_sum : ∀ s : ι,
      (tracelessPart (A s) * tracelessPart (A s)).trace.re =
        ∑ a : Fin m, ∑ b : Fin m, Complex.normSq (tracelessPart (A s) a b) := fun s => by
    let Z := tracelessPart (A s)
    have hH : Z.IsHermitian := tracelessPart_isHermitian (hA.1 s)
    change (Z * Z).trace.re = ∑ a : Fin m, ∑ b : Fin m, Complex.normSq (Z a b)
    have hZZ : Z * Z = Zᴴ * Z := by rw [hH.eq]
    rw [hZZ]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hc : star (Z a b) * Z a b = (Complex.normSq (Z a b) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [hc, Complex.ofReal_re]
  have hX_norm : ∀ a b : Fin m,
      ((X a b)ᴴ * X a b).trace.re = if a = b then 1 - 1 / (m : ℝ) else 1 := fun a b => by
    let E : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of (fun i j => if i = b ∧ j = a then (1 : ℂ) else 0)
    have hEE : (Eᴴ * E).trace.re = 1 := by
      simp only [E, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Complex.re_sum]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [hkb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hia
        refine Finset.sum_eq_zero fun k _ => by simp [hia]
      · intro h; exact (h (Finset.mem_univ _)).elim
    by_cases hab : a = b
    · subst hab
      have hchange : X a a = E - ((1 / (m : ℝ) : ℝ) : ℂ) • 1 := by simp [X, E]
      rw [hchange]
      have hEh : Eᴴ = E := by
        ext i j; simp [E, Matrix.conjTranspose_apply, and_comm]
      have hE_tr : E.trace.re = 1 := by
        simp only [E, Matrix.trace, Matrix.diag, Matrix.of_apply, Complex.re_sum]
        rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hia; simp [hia]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hexp : (E - ((1 / (m : ℝ) : ℝ) : ℂ) • 1)ᴴ * (E - ((1 / (m : ℝ) : ℝ) : ℂ) • 1) =
          Eᴴ * E - ((2 / (m : ℝ) : ℝ) : ℂ) • E + ((1 / (m : ℝ) ^ 2 : ℝ) : ℂ) • 1 := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        simp only [Complex.star_def, Complex.conj_ofReal]
        ext i j
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        rw [hEh]; push_cast; ring
      have h1 : (1 : Matrix (Fin m) (Fin m) ℂ).trace.re = (m : ℝ) := by simp [Matrix.trace]
      rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
      simp only [↓reduceIte, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hEE, hE_tr, h1]
      field_simp [hm_ne]; ring
    · have hchange : X a b = E := by simp [X, E, hab]
      simp [hab, hchange, hEE]
  calc (∑ s : ι, (tracelessPart (A s) * tracelessPart (A s)).trace.re)
      = ∑ s : ι, ∑ a : Fin m, ∑ b : Fin m, Complex.normSq ((A s * X a b).trace) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hnorm_sum s]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hAX a b s]
    _ = ∑ a : Fin m, ∑ b : Fin m, ∑ s : ι, Complex.normSq ((A s * X a b).trace) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ a : Fin m, ∑ b : Fin m, ((X a b)ᴴ * X a b).trace.re :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => bessel_sum_normSq_trace_le hA _
    _ = (m : ℝ) ^ 2 - 1 := by
        simp_rw [hX_norm]
        have hrow : ∀ a : Fin m,
            (∑ b : Fin m, if a = b then 1 - 1 / (m : ℝ) else (1 : ℝ)) =
              (m : ℝ) - 1 / (m : ℝ) := fun a => by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          have her : (∑ b ∈ Finset.univ.erase a, if a = b then 1 - 1 / (m : ℝ) else (1 : ℝ)) =
              ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) :=
            Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1.symm]
          simp only [↓reduceIte, her, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_sub hm]
          push_cast; ring
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_ne]

private theorem frobenius_cap_scalar_bound
    {mR nR α ΔA ΔB S_u c₀ c M1 M2 M3 : ℝ}
    (hmR : 2 ≤ mR) (hnR : 2 ≤ nR) (h2n_ge : mR + 3 ≤ 2 * nR) (hα : 0 < α)
    (hΔA_nn : 0 ≤ ΔA) (hΔB_nn : 0 ≤ ΔB) (hS_u_nn : 0 ≤ S_u)
    (hc0 : c₀ = (1 / 2 : ℝ) * α * (1 - 1 / mR) + (1 / 2 : ℝ) * α⁻¹ * (1 - 1 / nR))
    (hc_eq : c = c₀ + (1 / 2 : ℝ) * (α * ΔA + α⁻¹ * ΔB + S_u))
    (hM1 : M1 ≤ mR ^ 2 - 1)
    (hM2 : M2 ≤ nR * (α ^ 2 * ΔA + α * S_u))
    (hM3 : M3 ≤ mR * ((α⁻¹) ^ 2 * ΔB + α⁻¹ * S_u)) :
    (mR * nR) * (mR * nR * c ^ 2 + (M1 + M2 + M3)) ≤ 3 * (mR * nR * c) ^ 2 := by
  have hm_pos : 0 < mR := by linarith
  have hn_pos : 0 < nR := by linarith
  suffices hM_cap : M1 + M2 + M3 ≤ 2 * mR * nR * c ^ 2 by
    have hmn_nn : 0 ≤ mR * nR := by positivity
    nlinarith
  have hlin_c0 : 2 * mR * nR * c₀ = (mR - 1) * nR * α + mR * (nR - 1) * α⁻¹ := by
    rw [hc0]; field_simp [ne_of_gt hm_pos, ne_of_gt hn_pos]
  have hc0_amgm : (mR - 1) * (nR - 1) ≤ mR * nR * c₀ ^ 2 := by
    have hdiff : 4 * mR * nR * (mR * nR * c₀ ^ 2 - (mR - 1) * (nR - 1)) =
        ((mR - 1) * nR * α - mR * (nR - 1) * α⁻¹) ^ 2 := by
      have ha_inv : α * α⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hα)
      calc 4 * mR * nR * (mR * nR * c₀ ^ 2 - (mR - 1) * (nR - 1))
          = (2 * mR * nR * c₀) ^ 2 - 4 * mR * nR * (mR - 1) * (nR - 1) * (α * α⁻¹) := by
            rw [ha_inv]; ring
        _ = ((mR - 1) * nR * α - mR * (nR - 1) * α⁻¹) ^ 2 := by rw [hlin_c0]; ring
    have hsq : 0 ≤ 4 * mR * nR * (mR * nR * c₀ ^ 2 - (mR - 1) * (nR - 1)) := by
      rw [hdiff]; exact sq_nonneg _
    have h4mn : 0 < 4 * mR * nR := by positivity
    linarith [nonneg_of_mul_nonneg_right hsq h4mn]
  have hconst_nn : mR ^ 2 - 1 ≤ 2 * mR * nR * c₀ ^ 2 := by
    have h1 : 2 * (mR - 1) * (nR - 1) - (mR ^ 2 - 1) = (mR - 1) * (2 * nR - mR - 3) := by ring
    have h2 : 0 ≤ (mR - 1) * (2 * nR - mR - 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hΔA_cap : nR * α ^ 2 * ΔA ≤ (2 * mR * nR * c₀) * (α * ΔA) := by
    rw [hlin_c0]
    have ha_inv : α⁻¹ * α = 1 := inv_mul_cancel₀ (ne_of_gt hα)
    have hid : ((mR - 1) * nR * α + mR * (nR - 1) * α⁻¹) * (α * ΔA) - nR * α ^ 2 * ΔA =
        ((mR - 2) * nR * α ^ 2 + mR * (nR - 1) * (α⁻¹ * α)) * ΔA := by ring
    have hnn : 0 ≤ ((mR - 2) * nR * α ^ 2 + mR * (nR - 1) * (α⁻¹ * α)) * ΔA := by
      rw [ha_inv]
      refine mul_nonneg ?_ hΔA_nn
      exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hn_pos)) (sq_nonneg α))
        (by nlinarith)
    linarith
  have hΔB_cap : mR * (α⁻¹) ^ 2 * ΔB ≤ (2 * mR * nR * c₀) * (α⁻¹ * ΔB) := by
    rw [hlin_c0]
    have ha_inv : α * α⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hα)
    have hid : ((mR - 1) * nR * α + mR * (nR - 1) * α⁻¹) * (α⁻¹ * ΔB) - mR * (α⁻¹) ^ 2 * ΔB =
        ((mR - 1) * nR * (α * α⁻¹) + mR * (nR - 2) * (α⁻¹) ^ 2) * ΔB := by ring
    have hnn : 0 ≤ ((mR - 1) * nR * (α * α⁻¹) + mR * (nR - 2) * (α⁻¹) ^ 2) * ΔB := by
      rw [ha_inv]
      refine mul_nonneg ?_ hΔB_nn
      exact add_nonneg (by nlinarith)
        (mul_nonneg (mul_nonneg (le_of_lt hm_pos) (by linarith)) (sq_nonneg α⁻¹))
    linarith
  have hSu_cap : (nR * α + mR * α⁻¹) * S_u ≤ (2 * mR * nR * c₀) * S_u := by
    rw [hlin_c0]
    refine mul_le_mul_of_nonneg_right ?_ hS_u_nn
    have hid : ((mR - 1) * nR * α + mR * (nR - 1) * α⁻¹) - (nR * α + mR * α⁻¹) =
        (mR - 2) * nR * α + mR * (nR - 2) * α⁻¹ := by ring
    have hnn : 0 ≤ (mR - 2) * nR * α + mR * (nR - 2) * α⁻¹ :=
      add_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hn_pos)) (le_of_lt hα))
        (mul_nonneg (mul_nonneg (le_of_lt hm_pos) (by linarith)) (inv_nonneg.mpr (le_of_lt hα)))
    linarith
  have hquad_c : 2 * mR * nR * c₀ ^ 2 + (2 * mR * nR * c₀) * (α * ΔA + α⁻¹ * ΔB + S_u) ≤
      2 * mR * nR * c ^ 2 := by
    have hid : 2 * mR * nR * c ^ 2 -
        (2 * mR * nR * c₀ ^ 2 + (2 * mR * nR * c₀) * (α * ΔA + α⁻¹ * ΔB + S_u)) =
        (1 / 2 : ℝ) * mR * nR * (α * ΔA + α⁻¹ * ΔB + S_u) ^ 2 := by
      rw [hc_eq]; ring
    have hsq_nn : 0 ≤ (1 / 2 : ℝ) * mR * nR * (α * ΔA + α⁻¹ * ΔB + S_u) ^ 2 := by positivity
    linarith
  linarith

/-- **Uniform Frobenius Witness Cap**: for all `2 ≤ m ≤ n` with `¬ (m = 2 ∧ n = 2)`, all `α > 0`,
and all traceless Hermitian `XA, XB`, `W = cmcLegendreWitness α XA XB A B` satisfies
`0 < W.trace.re` and `(m * n : ℝ) * (W * W).trace.re ≤ 3 * (W.trace.re) ^ 2`. -/
theorem cmcLegendreWitness_frobenius_le_three
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hne22 : ¬ (m = 2 ∧ n = 2))
    {α : ℝ} (hα : 0 < α)
    {XA : Matrix (Fin m) (Fin m) ℂ} {XB : Matrix (Fin n) (Fin n) ℂ}
    (hXA : XA.IsHermitian) (hXA0 : XA.trace = 0)
    (hXB : XB.IsHermitian) (hXB0 : XB.trace = 0)
    {A : ι → Matrix (Fin m) (Fin m) ℂ} {B : ι → Matrix (Fin n) (Fin n) ℂ}
    (hA : IsOrthonormalHermitianFamily A) (hB : IsOrthonormalHermitianFamily B) :
    0 < (cmcLegendreWitness α XA XB A B).trace.re ∧
      (m * n : ℝ) * (cmcLegendreWitness α XA XB A B * cmcLegendreWitness α XA XB A B).trace.re ≤
        3 * ((cmcLegendreWitness α XA XB A B).trace.re) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by have : 2 ≤ n := le_trans hm hmn; exact_mod_cast this
  have h2n_ge : (m : ℝ) + 3 ≤ 2 * (n : ℝ) := by
    have hnat : m + 3 ≤ 2 * n := by omega
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hmR]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  let a : ι → ℝ := fun s => (XA * tracelessPart (A s)).trace.re
  let b : ι → ℝ := fun s => (XB * tracelessPart (B s)).trace.re
  rcases cmcLegendreQuad_nonneg hα hXA hXA0 hXB hXB0 hA hB with ⟨hΔA_nn, hΔB_nn, hQ_decomp⟩
  let ΔA : ℝ := (XA * XA).trace.re - ∑ s : ι, (a s) ^ 2
  let ΔB : ℝ := (XB * XB).trace.re - ∑ s : ι, (b s) ^ 2
  let S_u : ℝ := ∑ s : ι, (Real.sqrt α * a s - (Real.sqrt α)⁻¹ * b s) ^ 2
  have hS_u_nn : 0 ≤ S_u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let c₀ : ℝ := (1 / 2 : ℝ) * α * (1 - 1 / (m : ℝ)) + (1 / 2 : ℝ) * α⁻¹ * (1 - 1 / (n : ℝ))
  let c : ℝ := cmcLegendreConst α XA XB A B
  have hc_eq : c = c₀ + (1 / 2 : ℝ) * (α * ΔA + α⁻¹ * ΔB + S_u) := by
    dsimp only [c, cmcLegendreConst, c₀, ΔA, ΔB, S_u, a, b]
    rw [hQ_decomp]; ring
  have hc0_pos : 0 < c₀ := by
    dsimp only [c₀]
    have h1 : 0 < 1 - 1 / (m : ℝ) := by rw [sub_pos, div_lt_one hm_pos]; linarith only [hmR]
    have h2 : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; linarith only [hnR]
    positivity
  have htail_nn : 0 ≤ α * ΔA + α⁻¹ * ΔB + S_u := by
    change 0 ≤ α * ((XA * XA).trace.re - ∑ s : ι, (a s) ^ 2) +
      α⁻¹ * ((XB * XB).trace.re - ∑ s : ι, (b s) ^ 2) + S_u
    have h1 : 0 ≤ α * ((XA * XA).trace.re - ∑ s : ι, (a s) ^ 2) :=
      mul_nonneg (le_of_lt hα) hΔA_nn
    have h2 : 0 ≤ α⁻¹ * ((XB * XB).trace.re - ∑ s : ι, (b s) ^ 2) :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt hα)) hΔB_nn
    exact add_nonneg (add_nonneg h1 h2) hS_u_nn
  have hc_pos : 0 < c := by rw [hc_eq]; linarith only [hc0_pos, htail_nn]
  let At0 : ι → Matrix (Fin m) (Fin m) ℂ := fun s => tracelessPart (A s)
  let Bt0 : ι → Matrix (Fin n) (Fin n) ℂ := fun s => tracelessPart (B s)
  have hAt0_tr : ∀ s, (At0 s).trace = 0 := fun s => tracelessPart_trace_eq_zero hm1 (hA.1 s)
  have hBt0_tr : ∀ s, (Bt0 s).trace = 0 := fun s => tracelessPart_trace_eq_zero hn1 (hB.1 s)
  let UA : Matrix (Fin m) (Fin m) ℂ := (α : ℂ) • XA - ∑ s : ι, (b s : ℂ) • At0 s
  let UB : Matrix (Fin n) (Fin n) ℂ := ((α⁻¹ : ℝ) : ℂ) • XB - ∑ s : ι, (a s : ℂ) • Bt0 s
  have hUA_tr : UA.trace = 0 := by
    dsimp only [UA]; rw [Matrix.trace_sub, Matrix.trace_smul, hXA0, smul_zero, zero_sub,
      neg_eq_zero, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [Matrix.trace_smul, hAt0_tr s, smul_zero]
  have hUB_tr : UB.trace = 0 := by
    dsimp only [UB]; rw [Matrix.trace_sub, Matrix.trace_smul, hXB0, smul_zero, zero_sub,
      neg_eq_zero, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [Matrix.trace_smul, hBt0_tr s, smul_zero]
  let M₁ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := ∑ s : ι, kron (At0 s) (Bt0 s)
  let M₂ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := kron UA 1
  let M₃ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := kron 1 UB
  let M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := cmcLegendreInteraction α XA XB A B
  have hM_eq : M = M₁ + M₂ + M₃ := rfl
  have hM_tr : M.trace = 0 := by
    rw [hM_eq, Matrix.trace_add, Matrix.trace_add]
    have ht1 : M₁.trace = 0 := by
      dsimp only [M₁]; rw [Matrix.trace_sum]
      exact Finset.sum_eq_zero fun s _ => by rw [kron_trace, hAt0_tr s, zero_mul]
    have ht2 : M₂.trace = 0 := by dsimp only [M₂]; rw [kron_trace, hUA_tr, zero_mul]
    have ht3 : M₃.trace = 0 := by dsimp only [M₃]; rw [kron_trace, hUB_tr, mul_zero]
    rw [ht1, ht2, ht3, add_zero, add_zero]
  have h1_tr : (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ).trace = (((m : ℝ) * (n : ℝ) : ℝ) : ℂ) := by
    simp [Matrix.trace, Fintype.card_prod]
  have hW_tr : (cmcLegendreWitness α XA XB A B).trace.re = (m : ℝ) * (n : ℝ) * c := by
    unfold cmcLegendreWitness
    rw [Matrix.trace_sub, Matrix.trace_smul, hM_tr, sub_zero, smul_eq_mul, h1_tr]
    change ((c : ℂ) * (((m : ℝ) * (n : ℝ) : ℝ) : ℂ)).re = (m : ℝ) * (n : ℝ) * c
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  refine ⟨by rw [hW_tr]; positivity, ?_⟩
  have hW_sq : (cmcLegendreWitness α XA XB A B * cmcLegendreWitness α XA XB A B).trace.re =
      (m : ℝ) * (n : ℝ) * c ^ 2 + (M * M).trace.re := by
    have hexp : cmcLegendreWitness α XA XB A B * cmcLegendreWitness α XA XB A B =
        ((c ^ 2 : ℝ) : ℂ) • 1 - ((2 * c : ℝ) : ℂ) • M + M * M := by
      unfold cmcLegendreWitness
      change ((c : ℂ) • 1 - M) * ((c : ℂ) • 1 - M) = _
      ext p q
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      push_cast; ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hM_tr,
      smul_zero, sub_zero, smul_eq_mul, h1_tr]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    ring
  have h12 : (M₁ * M₂).trace = 0 := by
    dsimp only [M₁, M₂]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [kron_mul, kron_trace, Matrix.mul_one, hBt0_tr s, mul_zero]
  have h13 : (M₁ * M₃).trace = 0 := by
    dsimp only [M₁, M₃]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [kron_mul, kron_trace, Matrix.mul_one, hAt0_tr s, zero_mul]
  have h23 : (M₂ * M₃).trace = 0 := by
    dsimp only [M₂, M₃]; rw [kron_mul, kron_trace, Matrix.mul_one, Matrix.one_mul, hUA_tr, zero_mul]
  have hM_orth : (M * M).trace.re =
      (M₁ * M₁).trace.re + (M₂ * M₂).trace.re + (M₃ * M₃).trace.re := by
    have hexp : M * M = (M₁ * M₁ + M₂ * M₂ + M₃ * M₃) +
        (M₁ * M₂ + M₂ * M₁ + M₁ * M₃ + M₃ * M₁ + M₂ * M₃ + M₃ * M₂) := by
      rw [hM_eq]; noncomm_ring
    rw [hexp, Matrix.trace_add]
    have hcross : (M₁ * M₂ + M₂ * M₁ + M₁ * M₃ + M₃ * M₁ + M₂ * M₃ + M₃ * M₂).trace = 0 := by
      simp only [Matrix.trace_add, Matrix.trace_mul_comm M₂ M₁, Matrix.trace_mul_comm M₃ M₁,
        Matrix.trace_mul_comm M₃ M₂, h12, h13, h23, add_zero]
    rw [hcross, add_zero, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
  have hM1_le : (M₁ * M₁).trace.re ≤ (m : ℝ) ^ 2 - 1 := by
    have hexp1 : (M₁ * M₁).trace.re =
        ∑ s : ι, ∑ t : ι, (At0 s * At0 t).trace.re * (Bt0 s * Bt0 t).trace.re := by
      dsimp only [M₁]
      rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [kron_mul, kron_trace,
        isHermitian_mul_trace_eq_re (tracelessPart_isHermitian (hA.1 s))
          (tracelessPart_isHermitian (hA.1 t)),
        isHermitian_mul_trace_eq_re (tracelessPart_isHermitian (hB.1 s))
          (tracelessPart_isHermitian (hB.1 t))]
      simp
    let BA : Matrix (Fin m) (Fin m) ℂ := ∑ s : ι, (((B s).trace.re : ℝ) : ℂ) • At0 s
    have hBA_herm : BA.IsHermitian := by
      change BAᴴ = BA; dsimp only [BA, At0]; rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun s _ => by
        rw [Matrix.conjTranspose_smul, (tracelessPart_isHermitian (hA.1 s)).eq]; simp
    have hBA_nn : 0 ≤ (BA * BA).trace.re := by
      have := trace_conjTranspose_mul_self_re_nonneg BA
      rwa [hBA_herm.eq] at this
    have hBA_exp : (BA * BA).trace.re =
        ∑ s : ι, ∑ t : ι, (B s).trace.re * (B t).trace.re * (At0 s * At0 t).trace.re := by
      dsimp only [BA]; rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      simp [Complex.mul_re]; ring
    have hB_gram : ∀ s t : ι,
        (Bt0 s * Bt0 t).trace.re =
          (if s = t then (1 : ℝ) else 0) - ((B s).trace.re * (B t).trace.re) / (n : ℝ) := by
      intro s t; dsimp only [Bt0]
      rw [tracelessPart_mul_trace_re hn1 (hB.1 s), hB.2 s t]
      split_ifs <;> simp
    have hM1_id : (M₁ * M₁).trace.re =
        (∑ s : ι, (At0 s * At0 s).trace.re) - (BA * BA).trace.re / (n : ℝ) := by
      rw [hexp1, hBA_exp]
      simp_rw [hB_gram]
      have hsplit : (∑ s : ι, ∑ t : ι,
          (At0 s * At0 t).trace.re *
            ((if s = t then (1 : ℝ) else 0) - ((B s).trace.re * (B t).trace.re) / (n : ℝ))) =
          (∑ s : ι, ∑ t : ι, (At0 s * At0 t).trace.re * (if s = t then (1 : ℝ) else 0)) -
            (∑ s : ι, ∑ t : ι,
              ((B s).trace.re * (B t).trace.re * (At0 s * At0 t).trace.re)) / (n : ℝ) := by
        rw [Finset.sum_div]
        simp_rw [Finset.sum_div]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsplit]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [hts.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsub_nn : 0 ≤ (BA * BA).trace.re / (n : ℝ) := div_nonneg hBA_nn (le_of_lt hn_pos)
    have hsumA := sum_tracelessPart_sq_le hm1 hA
    dsimp only [At0] at hM1_id
    linarith only [hM1_id, hsub_nn, hsumA]
  have hshift_sq_le : ∀ {d : ℕ} (hd : 1 ≤ d) (γ : ℝ)
      {X : Matrix (Fin d) (Fin d) ℂ} {G : ι → Matrix (Fin d) (Fin d) ℂ}
      (hG : IsOrthonormalHermitianFamily G) (v : ι → ℝ),
      let Y := (γ : ℂ) • X - ∑ s : ι, (v s : ℂ) • tracelessPart (G s)
      (Y * Y).trace.re ≤
        γ ^ 2 * (X * X).trace.re - 2 * γ * (∑ s : ι, (X * tracelessPart (G s)).trace.re * v s) +
          ∑ s : ι, (v s) ^ 2 := by
    intro d hd γ X G hG v Y
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    let S_G : Matrix (Fin d) (Fin d) ℂ := ∑ s : ι, (v s : ℂ) • tracelessPart (G s)
    have hSG_le : (S_G * S_G).trace.re ≤ ∑ s : ι, (v s) ^ 2 := by
      have hexp : (S_G * S_G).trace.re =
          ∑ s : ι, ∑ t : ι, v s * v t *
            ((if s = t then (1 : ℝ) else 0) - ((G s).trace.re * (G t).trace.re) / (d : ℝ)) := by
        dsimp only [S_G]
        rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [tracelessPart_mul_trace_re hd (hG.1 s), hG.2 s t]
        split_ifs <;> simp <;> ring
      have hid : (∑ s : ι, ∑ t : ι, v s * v t *
          ((if s = t then (1 : ℝ) else 0) - ((G s).trace.re * (G t).trace.re) / (d : ℝ))) =
          (∑ s : ι, (v s) ^ 2) - (∑ s : ι, v s * (G s).trace.re) ^ 2 / (d : ℝ) := by
        have hsq : (∑ s : ι, v s * (G s).trace.re) ^ 2 =
            ∑ s : ι, ∑ t : ι, (v s * (G s).trace.re) * (v t * (G t).trace.re) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
        rw [hsq, Finset.sum_div]
        simp_rw [Finset.sum_div]
        have h1 : (∑ s : ι, (v s) ^ 2) =
            ∑ s : ι, ∑ t : ι, v s * v t * (if s = t then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single s]
          · simp [sq]
          · intro t _ hts; simp [hts.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hexp, hid]
      exact sub_le_self _ (div_nonneg (sq_nonneg _) (le_of_lt hd_pos))
    have hY_exp : (Y * Y).trace.re =
        γ ^ 2 * (X * X).trace.re - 2 * γ * (X * S_G).trace.re + (S_G * S_G).trace.re := by
      change (((γ : ℂ) • X - S_G) * ((γ : ℂ) • X - S_G)).trace.re = _
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_mul_comm S_G X]
      simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hXSG : (X * S_G).trace.re = ∑ s : ι, (X * tracelessPart (G s)).trace.re * v s := by
      dsimp only [S_G]
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re, mul_comm]
    rw [hY_exp, hXSG]
    exact add_le_add le_rfl hSG_le
  have hsq_a : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
  have hsq_ai : ((Real.sqrt α)⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, hsq_a]
  have hmul_a : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
    mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hα))
  have hu_sum : S_u =
      α * (∑ s : ι, (a s) ^ 2) + α⁻¹ * (∑ s : ι, (b s) ^ 2) - 2 * ∑ s : ι, a s * b s := by
    dsimp only [S_u]
    have hpt : ∀ s : ι,
        (Real.sqrt α * a s - (Real.sqrt α)⁻¹ * b s) ^ 2 =
          α * (a s) ^ 2 + α⁻¹ * (b s) ^ 2 - 2 * (a s * b s) := fun s => by
      calc (Real.sqrt α * a s - (Real.sqrt α)⁻¹ * b s) ^ 2
          = (Real.sqrt α) ^ 2 * (a s) ^ 2 + ((Real.sqrt α)⁻¹) ^ 2 * (b s) ^ 2 -
              2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (a s * b s) := by ring
        _ = α * (a s) ^ 2 + α⁻¹ * (b s) ^ 2 - 2 * (a s * b s) := by
            rw [hsq_a, hsq_ai, hmul_a]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hUA_le : (UA * UA).trace.re ≤ α ^ 2 * ΔA + α * S_u := by
    have h1 := hshift_sq_le hm1 α (X := XA) hA b
    have h2 : α ^ 2 * (XA * XA).trace.re - 2 * α * (∑ s : ι, a s * b s) + (∑ s : ι, (b s) ^ 2) =
        α ^ 2 * ΔA + α * S_u := by
      dsimp only [ΔA]
      rw [hu_sum]
      have ha_inv : α * α⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hα)
      calc α ^ 2 * (XA * XA).trace.re - 2 * α * ∑ s : ι, a s * b s + ∑ s : ι, b s ^ 2
          = α ^ 2 * (XA * XA).trace.re - 2 * α * ∑ s : ι, a s * b s +
              (α * α⁻¹) * ∑ s : ι, b s ^ 2 := by rw [ha_inv, one_mul]
        _ = α ^ 2 * ((XA * XA).trace.re - ∑ s : ι, a s ^ 2) +
              α * (α * ∑ s : ι, a s ^ 2 + α⁻¹ * ∑ s : ι, b s ^ 2 - 2 * ∑ s : ι, a s * b s) := by
            ring
    dsimp only [UA, At0, a] at h1 ⊢
    linarith only [h1, h2]
  have hUB_le : (UB * UB).trace.re ≤ (α⁻¹) ^ 2 * ΔB + α⁻¹ * S_u := by
    have h1 := hshift_sq_le hn1 α⁻¹ (X := XB) hB a
    have h2 : (α⁻¹) ^ 2 * (XB * XB).trace.re - 2 * α⁻¹ * (∑ s : ι, b s * a s) +
        (∑ s : ι, (a s) ^ 2) = (α⁻¹) ^ 2 * ΔB + α⁻¹ * S_u := by
      dsimp only [ΔB]
      rw [hu_sum]
      have hcomm : (∑ s : ι, b s * a s) = ∑ s : ι, a s * b s :=
        Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [hcomm]
      have ha_inv : α⁻¹ * α = 1 := inv_mul_cancel₀ (ne_of_gt hα)
      calc (α⁻¹) ^ 2 * (XB * XB).trace.re - 2 * α⁻¹ * ∑ s : ι, a s * b s + ∑ s : ι, a s ^ 2
          = (α⁻¹) ^ 2 * (XB * XB).trace.re - 2 * α⁻¹ * ∑ s : ι, a s * b s +
              (α⁻¹ * α) * ∑ s : ι, a s ^ 2 := by rw [ha_inv, one_mul]
        _ = (α⁻¹) ^ 2 * ((XB * XB).trace.re - ∑ s : ι, b s ^ 2) +
              α⁻¹ * (α * ∑ s : ι, a s ^ 2 + α⁻¹ * ∑ s : ι, b s ^ 2 - 2 * ∑ s : ι, a s * b s) := by
            ring
    dsimp only [UB, Bt0, b] at h1 ⊢
    linarith only [h1, h2]
  have hM2_le : (M₂ * M₂).trace.re ≤ (n : ℝ) * (α ^ 2 * ΔA + α * S_u) := by
    dsimp only [M₂]
    rw [kron_mul, kron_trace, Matrix.mul_one]
    have h1n : (1 : Matrix (Fin n) (Fin n) ℂ).trace = (n : ℂ) := by simp [Matrix.trace]
    have hUA_h : UA.IsHermitian := by
      change UAᴴ = UA; dsimp only [UA, At0]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hXA.eq]
      simp only [Complex.star_def, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by
        rw [Matrix.conjTranspose_smul, (tracelessPart_isHermitian (hA.1 s)).eq]; simp
    rw [h1n, isHermitian_mul_trace_eq_re hUA_h hUA_h]
    have hc_re : (((UA * UA).trace.re : ℂ) * (n : ℂ)).re = (n : ℝ) * (UA * UA).trace.re := by
      simp [mul_comm]
    rw [hc_re]
    exact mul_le_mul_of_nonneg_left hUA_le (le_of_lt hn_pos)
  have hM3_le : (M₃ * M₃).trace.re ≤ (m : ℝ) * ((α⁻¹) ^ 2 * ΔB + α⁻¹ * S_u) := by
    dsimp only [M₃]
    rw [kron_mul, kron_trace, Matrix.mul_one]
    have h1m : (1 : Matrix (Fin m) (Fin m) ℂ).trace = (m : ℂ) := by simp [Matrix.trace]
    have hUB_h : UB.IsHermitian := by
      change UBᴴ = UB; dsimp only [UB, Bt0]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hXB.eq]
      simp only [Complex.star_def, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by
        rw [Matrix.conjTranspose_smul, (tracelessPart_isHermitian (hB.1 s)).eq]; simp
    rw [h1m, isHermitian_mul_trace_eq_re hUB_h hUB_h]
    have hc_re : ((m : ℂ) * ((UB * UB).trace.re : ℂ)).re = (m : ℝ) * (UB * UB).trace.re := by
      simp
    rw [hc_re]
    exact mul_le_mul_of_nonneg_left hUB_le (le_of_lt hm_pos)
  rw [hW_tr, hW_sq, hM_orth]
  have hgoal := frobenius_cap_scalar_bound hmR hnR h2n_ge hα hΔA_nn hΔB_nn hS_u_nn rfl hc_eq
    hM1_le hM2_le hM3_le
  exact_mod_cast hgoal

end TruthMines.AbsolutePPTSeparability
