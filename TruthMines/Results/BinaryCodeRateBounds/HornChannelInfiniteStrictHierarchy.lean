module

public import TruthMines.Results.BinaryCodeRateBounds.CertifiedRankThreeRateRecord

/-!
# Unconditional Infinite Strict Hierarchy of Real Orthogonal Horn–Channel Rate Bounds

Establishes unconditional positive-definiteness of global minimizers and strict level-by-level
decrease for the **real symmetric / orthogonal `O(r + 1)` subfamily** `κ_{ch, ℝ}^{[r]}(δ)`
(`hornChannelExponent r δ`, quantifying over real PSD pairs on `Fin (r + 1)`) of Gay, Jeronimo, and
Liu's Horn–channel hierarchy (`arXiv:2608.20287`, §8 after Eq. (103) and §9). Specifically, for
every relative distance `δ ∈ (0, 1 / 2)` and every hierarchy level `r ≥ 0`:

1. Every real global minimizer `(A*, B*) ∈ closedHornFeasible r δ` attaining
   `Φ_ch(A*, B*) = κ_{ch, ℝ}^{[r]}(δ)` is unconditionally strictly positive definite
   (`A*.PosDef ∧ B*.PosDef`).
2. `κ_{ch, ℝ}^{[r + 1]}(δ) < κ_{ch, ℝ}^{[r]}(δ)` (`StrictAnti (fun r => hornChannelExponent r δ)`).
3. In particular, `κ_{ch, ℝ}^{[2]}(δ) < κ_{ch, ℝ}^{[1]}(δ) < κ_{ch, ℝ}^{[0]}(δ) = M₁(δ)` across the
   entire open interval `(0, 1 / 2)`, complemented at `δ = 1 / 5` by the pure-kernel rational
   witness upper bound `κ_{ch, ℂ}^{[2]}(1 / 5) ≤ κ_{ch, ℝ}^{[2]}(1 / 5) < 11469 / 25000 = 0.45876`
   from `CertifiedRankThreeRateRecord.lean` and `Questions.lean`. Whether strict decrease and
   minimizer positive-definiteness persist over the full complex Hermitian family
   `𝓚_{r+1} ⊂ Herm_{r+1}(ℂ)²` (`arXiv:2608.20287`, Proposition 9.5) remains open and is registered
   in `Questions.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BinaryCodeRateBounds

open scoped BigOperators Matrix ComplexOrder
open Set

/-! ## Basis-free characterization of `spectralInvMat`, `spectralLogMat`, and `PosDef` helpers -/

theorem posDef_diagonal_real {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {d : Idx → ℝ} (hd : ∀ i : Idx, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diagonal_real d, fun x hx => ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  have hex : ∃ i : Idx, x i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hx (funext hzero)
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm_pos : 0 < x i₀ * (d i₀ * x i₀) := by
    have hsq : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
    nlinarith [hd i₀]
  refine lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (f := fun i : Idx => x i * (d i * x i)) (fun i _ => ?_)
      (Finset.mem_univ i₀))
  have hsq : 0 ≤ x i * x i := mul_self_nonneg (x i)
  nlinarith [hd i]

theorem posDef_smul_real {Idx : Type} [Fintype Idx]
    {M : Matrix Idx Idx ℝ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM.1
    simpa [Matrix.IsHermitian] using congrArg (fun r => c * r) (congrFun (congrFun hMt i) j)
  · have hpos := hM.2 hx
    simp only [star_trivial] at hpos ⊢
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hc hpos

theorem posDef_fromBlocks_zero {IdxA IdxB : Type} [Fintype IdxA] [Fintype IdxB]
    {MA : Matrix IdxA IdxA ℝ} {MB : Matrix IdxB IdxB ℝ}
    (hMA : MA.PosDef) (hMB : MB.PosDef) :
    (Matrix.fromBlocks MA (0 : Matrix IdxA IdxB ℝ) (0 : Matrix IdxB IdxA ℝ) MB).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hMA hMB ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose]
    have hAt : MAᵀ = MA := by simpa [Matrix.IsHermitian] using hMA.1
    have hBt : MBᵀ = MB := by simpa [Matrix.IsHermitian] using hMB.1
    simp [hAt, hBt]
  · let xA : IdxA → ℝ := fun i => x (Sum.inl i)
    let xB : IdxB → ℝ := fun j => x (Sum.inr j)
    have hsum_eq : star x ⬝ᵥ
        (Matrix.fromBlocks MA (0 : Matrix IdxA IdxB ℝ) (0 : Matrix IdxB IdxA ℝ) MB *ᵥ x) =
        (star xA ⬝ᵥ (MA *ᵥ xA)) + (star xB ⬝ᵥ (MB *ᵥ xB)) := by
      simp [xA, xB, star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hsum_eq]
    have hnot_both : ¬ (xA = 0 ∧ xB = 0) := by
      rintro ⟨hA0, hB0⟩
      apply hx; ext k; cases k with
      | inl i => exact congrFun hA0 i
      | inr j => exact congrFun hB0 j
    by_cases hA0 : xA = 0
    · have hB_ne : xB ≠ 0 := fun hB0 => hnot_both ⟨hA0, hB0⟩
      have hB_pos := hMB.2 hB_ne
      simp [hA0]
      simpa using hB_pos
    · have hA_pos := hMA.2 hA0
      by_cases hB0 : xB = 0
      · simp [hB0]; simpa using hA_pos
      · exact add_pos hA_pos (hMB.2 hB0)

theorem dotProduct_mulVec_left {Idx : Type} [Fintype Idx]
    (x : Idx → ℝ) (M : Matrix Idx Idx ℝ) (y : Idx → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct (Mᵀ *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec]
  have h : x ᵥ* M = Mᵀ *ᵥ x := by
    simpa using (Matrix.vecMul_transpose Mᵀ x)
  rw [h]

theorem posDef_conj_orthogonal {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M U : Matrix Idx Idx ℝ} (hUtU : Uᵀ * U = 1) (hM : M.PosDef) :
    (Uᵀ * M * U).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM.1
    simp [Matrix.transpose_mul, hMt, Matrix.mul_assoc]
  · have hUx_ne : U *ᵥ x ≠ 0 := by
      intro hzero
      apply hx
      calc
        x = (1 : Matrix Idx Idx ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (Uᵀ * U) *ᵥ x := by rw [hUtU]
        _ = Uᵀ *ᵥ (U *ᵥ x) := (Matrix.mulVec_mulVec x Uᵀ U).symm
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    have hpos := hM.2 hUx_ne
    simp only [star_trivial] at hpos ⊢
    have hquad : x ⬝ᵥ ((Uᵀ * M * U) *ᵥ x) = (U *ᵥ x) ⬝ᵥ (M *ᵥ (U *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_left,
        Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
    rwa [hquad]

theorem spectralInvMat_eq_of_mul_eq_one {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {Y M : Matrix Idx Idx ℝ} (hY : Y.PosDef) (hYM : Y * M = 1) :
    spectralInvMat hY = M := by
  obtain ⟨hL, _⟩ := spectralInvMat_mul_self hY
  calc
    spectralInvMat hY = spectralInvMat hY * 1 := (Matrix.mul_one _).symm
    _ = spectralInvMat hY * (Y * M) := by rw [hYM]
    _ = (spectralInvMat hY * Y) * M := (Matrix.mul_assoc _ _ _).symm
    _ = M := by rw [hL, Matrix.one_mul]

theorem spectralLogMat_eq_of_orth_diag {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {Y V : Matrix Idx Idx ℝ} {d : Idx → ℝ} (hY : Y.PosDef)
    (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    (hspecV : Y = V * Matrix.diagonal d * Vᵀ) :
    spectralLogMat hY = V * Matrix.diagonal (fun k => Real.log (d k)) * Vᵀ := by
  obtain ⟨hUtU, hUUt, hspecU⟩ := isHermitian_spectral_orth hY.isHermitian
  set U : Matrix Idx Idx ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  set β : Idx → ℝ := hY.isHermitian.eigenvalues
  set W : Matrix Idx Idx ℝ := Uᵀ * V
  have hinter : Matrix.diagonal β * W = W * Matrix.diagonal d := by
    have heq : U * Matrix.diagonal β * Uᵀ = V * Matrix.diagonal d * Vᵀ := by
      rw [← hspecU, ← hspecV]
    have hmul := congrArg (fun X => Uᵀ * X * V) heq
    dsimp [W] at hmul ⊢
    have hL : Uᵀ * (U * Matrix.diagonal β * Uᵀ) * V = Matrix.diagonal β * (Uᵀ * V) := by
      calc
        Uᵀ * (U * Matrix.diagonal β * Uᵀ) * V
            = (Uᵀ * U) * Matrix.diagonal β * (Uᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal β * (Uᵀ * V) := by rw [hUtU, Matrix.one_mul]
    have hR : Uᵀ * (V * Matrix.diagonal d * Vᵀ) * V = (Uᵀ * V) * Matrix.diagonal d := by
      calc
        Uᵀ * (V * Matrix.diagonal d * Vᵀ) * V
            = (Uᵀ * V) * Matrix.diagonal d * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = (Uᵀ * V) * Matrix.diagonal d := by rw [hVtV, Matrix.mul_one]
    rw [hL, hR] at hmul
    exact hmul
  have hlog_inter : Matrix.diagonal (fun i => Real.log (β i)) * W =
      W * Matrix.diagonal (fun k => Real.log (d k)) := by
    ext i k
    have hentry := congrFun (congrFun hinter i) k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry ⊢
    by_cases hw : W i k = 0
    · simp [hw]
    · have hbd : β i = d k := mul_right_cancel₀ hw (by linarith)
      rw [hbd, mul_comm]
  unfold spectralLogMat
  calc
    U * Matrix.diagonal (fun i => Real.log (β i)) * Uᵀ
        = U * Matrix.diagonal (fun i => Real.log (β i)) * (W * Vᵀ) := by
            dsimp [W]
            rw [Matrix.mul_assoc Uᵀ V Vᵀ, hVVt, Matrix.mul_one]
    _ = U * (Matrix.diagonal (fun i => Real.log (β i)) * W) * Vᵀ := by
            simp only [Matrix.mul_assoc]
    _ = (U * W) * Matrix.diagonal (fun k => Real.log (d k)) * Vᵀ := by
            rw [hlog_inter]; simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun k => Real.log (d k)) * Vᵀ := by
            dsimp [W]
            rw [← Matrix.mul_assoc U Uᵀ V, hUUt, Matrix.one_mul]

theorem spectralLogMat_diagonal {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {d : Idx → ℝ} (hD : (Matrix.diagonal d).PosDef) :
    spectralLogMat hD = Matrix.diagonal (fun k => Real.log (d k)) := by
  have h := spectralLogMat_eq_of_orth_diag hD (V := 1) (d := d)
    (by simp) (by simp) (by simp)
  simpa using h

theorem spectralInvMat_fromBlocks_smul {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {G : Matrix Idx Idx ℝ} (hG : G.PosDef) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) :
    let Y : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (c • G) 0 0 (Matrix.diagonal (fun _ : Fin 1 => ν))
    let hY : Y.PosDef := posDef_fromBlocks_zero (posDef_smul_real hG hc)
      (posDef_diagonal_real (fun _ => hν))
    spectralInvMat hY =
      Matrix.fromBlocks (c⁻¹ • spectralInvMat hG) 0 0
        (Matrix.diagonal (fun _ : Fin 1 => ν⁻¹)) := by
  intro Y hY
  apply spectralInvMat_eq_of_mul_eq_one hY
  dsimp [Y]
  rw [Matrix.fromBlocks_multiply]
  have htop : (c • G) * (c⁻¹ • spectralInvMat hG) = (1 : Matrix Idx Idx ℝ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (ne_of_gt hc),
      one_smul, (spectralInvMat_mul_self hG).2]
  have hbot : Matrix.diagonal (fun _ : Fin 1 => ν) * Matrix.diagonal (fun _ : Fin 1 => ν⁻¹) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (ne_of_gt hν)]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, htop, hbot]
  ext x y; cases x <;> cases y <;> simp [Matrix.one_apply]

theorem spectralLogMat_fromBlocks_smul {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {G : Matrix Idx Idx ℝ} (hG : G.PosDef) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) :
    let Y : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks (c • G) 0 0 (Matrix.diagonal (fun _ : Fin 1 => ν))
    let hY : Y.PosDef := posDef_fromBlocks_zero (posDef_smul_real hG hc)
      (posDef_diagonal_real (fun _ => hν))
    spectralLogMat hY =
      Matrix.fromBlocks (Real.log c • (1 : Matrix Idx Idx ℝ) + spectralLogMat hG) 0 0
        (Matrix.diagonal (fun _ : Fin 1 => Real.log ν)) := by
  intro Y hY
  obtain ⟨hUtU, hUUt, hspecG⟩ := isHermitian_spectral_orth hG.isHermitian
  set UG : Matrix Idx Idx ℝ := (hG.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  set evG : Idx → ℝ := hG.isHermitian.eigenvalues
  let V : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks UG 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let d : Idx ⊕ Fin 1 → ℝ := Sum.elim (fun i => c * evG i) (fun _ => ν)
  have hVtV : Vᵀ * V = 1 := by
    dsimp [V]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [hUtU, Matrix.fromBlocks_one]
  have hVVt : V * Vᵀ = 1 := by
    dsimp [V]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [hUUt, Matrix.fromBlocks_one]
  have hdiag_d : Matrix.diagonal d =
      Matrix.fromBlocks (Matrix.diagonal (fun i => c * evG i)) 0 0
        (Matrix.diagonal (fun _ : Fin 1 => ν)) := by
    ext x y; cases x <;> cases y <;> simp [d, Matrix.diagonal]
  have hspecY : Y = V * Matrix.diagonal d * Vᵀ := by
    dsimp [Y, V]
    rw [hdiag_d, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    congr 1
    have hsmul_diag : c • Matrix.diagonal evG = Matrix.diagonal (fun i => c * evG i) := by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.diagonal]
    calc
      c • G = c • (UG * Matrix.diagonal evG * UGᵀ) := congrArg (fun X => c • X) hspecG
      _ = (c • (UG * Matrix.diagonal evG)) * UGᵀ := (Matrix.smul_mul c _ UGᵀ).symm
      _ = (UG * (c • Matrix.diagonal evG)) * UGᵀ := by rw [Matrix.mul_smul]
      _ = UG * Matrix.diagonal (fun i => c * evG i) * UGᵀ := by rw [hsmul_diag]
  rw [spectralLogMat_eq_of_orth_diag hY hVtV hVVt hspecY]
  have hdiag_log : Matrix.diagonal (fun k => Real.log (d k)) =
      Matrix.fromBlocks (Matrix.diagonal (fun i => Real.log (c * evG i))) 0 0
        (Matrix.diagonal (fun _ : Fin 1 => Real.log ν)) := by
    ext x y; cases x <;> cases y <;> simp [d, Matrix.diagonal]
  dsimp [V]
  rw [hdiag_log, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  congr 1
  have hsplit : Matrix.diagonal (fun i => Real.log (c * evG i)) =
      Real.log c • (1 : Matrix Idx Idx ℝ) + Matrix.diagonal (fun i => Real.log (evG i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact Real.log_mul (ne_of_gt hc) (ne_of_gt (hG.eigenvalues_pos i))
    · simp [hij, Matrix.diagonal]
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hUUt]
  unfold spectralLogMat
  rfl

/-! ## Orthogonal conjugation invariance and PSD diagonal square-root uniqueness -/

theorem posSemidef_conj_orthogonal {Idx : Type} [Fintype Idx]
    {M U : Matrix Idx Idx ℝ} (hM : M.PosSemidef) :
    (Uᵀ * M * U).PosSemidef := by
  have hconj : Uᵀ * M * U = Uᴴ * M * U := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hconj]
  exact hM.conjTranspose_mul_mul_same U

theorem hornChannel_conj_orthogonal {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {A B U : Matrix Idx Idx ℝ} (_hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hpair : IsHornChannelSqrtPair A B) :
    IsHornChannelSqrtPair (Uᵀ * A * U) (Uᵀ * B * U) ∧
      hornChannelGamma (Uᵀ * A * U) (Uᵀ * B * U) = hornChannelGamma A B ∧
      hornChannelPhi (Uᵀ * A * U) (Uᵀ * B * U) = hornChannelPhi A B := by
  rcases hpair with ⟨hA, hB, htr⟩
  have hmul_conj : ∀ X Y : Matrix Idx Idx ℝ,
      (Uᵀ * X * U) * (Uᵀ * Y * U) = Uᵀ * (X * Y) * U := by
    intro X Y
    calc
      (Uᵀ * X * U) * (Uᵀ * Y * U) = Uᵀ * X * (U * Uᵀ) * Y * U := by
        simp only [Matrix.mul_assoc]
      _ = Uᵀ * (X * Y) * U := by rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_conj : ∀ X : Matrix Idx Idx ℝ, Matrix.trace (Uᵀ * X * U) = Matrix.trace X := by
    intro X
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
  have hadd_conj : ∀ X Y : Matrix Idx Idx ℝ,
      Uᵀ * X * U + Uᵀ * Y * U = Uᵀ * (X + Y) * U := by
    intro X Y
    rw [Matrix.mul_add, Matrix.add_mul]
  refine ⟨⟨posSemidef_conj_orthogonal hA, posSemidef_conj_orthogonal hB, ?_⟩, ?_, ?_⟩
  · rw [hmul_conj, hmul_conj, hadd_conj, htr_conj, htr]
  · unfold hornChannelGamma
    rw [hmul_conj, htr_conj]
  · unfold hornChannelPhi
    have hUt_orth : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa using hUUt
    have hS_conj : ∀ {X : Matrix Idx Idx ℝ} (hX : X.IsHermitian),
        vonNeumannEntropy (Uᵀ * X * U) = vonNeumannEntropy X := by
      intro X hX
      simpa using vonNeumannEntropy_conj_orthogonal hX hUt_orth
    rw [hmul_conj, hmul_conj, hadd_conj,
      hS_conj (posSemidef_sq_of_isHermitian hA.isHermitian).isHermitian,
      hS_conj (posSemidef_sq_of_isHermitian hB.isHermitian).isHermitian,
      hS_conj ((posSemidef_sq_of_isHermitian hA.isHermitian).add
        (posSemidef_sq_of_isHermitian hB.isHermitian)).isHermitian]

theorem posSemidef_eq_diagonal_sqrt_of_sq_eq_diagonal
    {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M : Matrix Idx Idx ℝ} (hM : M.PosSemidef) {a : Idx → ℝ}
    (_ha : ∀ i : Idx, 0 ≤ a i) (hsq : M * M = Matrix.diagonal a) :
    M = Matrix.diagonal (fun i => Real.sqrt (a i)) := by
  obtain ⟨hWtW, hWWt, hspec⟩ := isHermitian_spectral_orth hM.isHermitian
  set W : Matrix Idx Idx ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  set lam : Idx → ℝ := hM.isHermitian.eigenvalues
  have hMsq : M * M = W * Matrix.diagonal (fun k => (lam k) ^ 2) * Wᵀ := by
    conv_lhs => rw [hspec]
    have hmid : (W * Matrix.diagonal lam * Wᵀ) * (W * Matrix.diagonal lam * Wᵀ) =
        W * (Matrix.diagonal lam * (Wᵀ * W) * Matrix.diagonal lam) * Wᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, hWtW, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    simp_rw [sq]
  have hinter : W * Matrix.diagonal (fun k => (lam k) ^ 2) = Matrix.diagonal a * W := by
    have heq : W * Matrix.diagonal (fun k => (lam k) ^ 2) * Wᵀ = Matrix.diagonal a := by
      rw [← hMsq, hsq]
    have hmul := congrArg (fun X => X * W) heq
    rwa [Matrix.mul_assoc (W * Matrix.diagonal (fun k => (lam k) ^ 2)) Wᵀ W, hWtW,
      Matrix.mul_one] at hmul
  have hsqrt_inter : W * Matrix.diagonal lam =
      Matrix.diagonal (fun i => Real.sqrt (a i)) * W := by
    ext i k
    have hentry := congrFun (congrFun hinter i) k
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry ⊢
    by_cases hwik : W i k = 0
    · simp [hwik]
    · have hsq_eq : (lam k) ^ 2 = a i :=
        mul_left_cancel₀ hwik (by linarith)
      have hlam_eq : lam k = Real.sqrt (a i) := by
        rw [← hsq_eq, Real.sqrt_sq (hM.eigenvalues_nonneg k)]
      rw [hlam_eq, mul_comm]
  calc
    M = (W * Matrix.diagonal lam) * Wᵀ := hspec
    _ = Matrix.diagonal (fun i => Real.sqrt (a i)) * (W * Wᵀ) := by
          rw [hsqrt_inter, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => Real.sqrt (a i)) := by
          rw [hWWt, Matrix.mul_one]

/-- **Commuting vs. Off-Diagonal Dichotomy in the Eigenbasis of `A² + B²`**.
If `A² + B² = diag(g)` with `g ≥ 0`, then either `Φ_ch(A, B) ≥ M₁(δ)` (`firstMrrwRate δ`)
or there exist indices `i, j` with `g i ≠ g j` and `(B * B) i j ≠ 0`. -/
theorem exists_offDiag_or_ge_firstMrrwRate {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {A B : Matrix Idx Idx ℝ} {g : Idx → ℝ} {δ : ℝ}
    (hpair : IsHornChannelSqrtPair A B)
    (hg_nn : ∀ i : Idx, 0 ≤ g i)
    (hG_diag : A * A + B * B = Matrix.diagonal g)
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ))
    (hgam : 1 - (2 : ℝ) * δ ≤ hornChannelGamma A B) :
    firstMrrwRate δ ≤ hornChannelPhi A B ∨
      ∃ i j : Idx, g i ≠ g j ∧ (B * B) i j ≠ 0 := by
  by_cases hoff : ∃ i j : Idx, g i ≠ g j ∧ (B * B) i j ≠ 0
  · exact Or.inr hoff
  · left
    push Not at hoff
    rcases hpair with ⟨hA, hB, htr⟩
    have hsum_g : (∑ k : Idx, g k) = 1 := by
      rw [hG_diag, Matrix.trace_diagonal] at htr
      exact htr
    have hg_le_one : ∀ i : Idx, g i ≤ 1 := by
      intro i
      rw [← hsum_g]
      exact Finset.single_le_sum (fun k _ => hg_nn k) (Finset.mem_univ i)
    let gapFinset : Finset ℝ :=
      insert (1 : ℝ)
        (((Finset.univ ×ˢ Finset.univ).filter (fun p : Idx × Idx => g p.1 ≠ g p.2)).image
          (fun p : Idx × Idx => |g p.1 - g p.2|))
    let dmin : ℝ := gapFinset.min' (Finset.insert_nonempty _ _)
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy_im
      · exact one_pos
      · rcases Finset.mem_image.mp hy_im with ⟨⟨i, j⟩, hij, rfl⟩
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hij).2)
    have hdmin_le : ∀ i j : Idx, g i ≠ g j → dmin ≤ |g i - g j| := by
      intro i j hij
      refine Finset.min'_le gapFinset |g i - g j| (Finset.mem_insert_of_mem ?_)
      exact Finset.mem_image.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩,
        rfl⟩
    let C : ℝ := (2 : ℝ) / dmin
    let H : Matrix Idx Idx ℝ := B * B + C • Matrix.diagonal g
    have hBsq_psd : (B * B).PosSemidef := posSemidef_sq_of_isHermitian hB.isHermitian
    have hAsq_psd : (A * A).PosSemidef := posSemidef_sq_of_isHermitian hA.isHermitian
    have hH_herm : H.IsHermitian := by
      dsimp [H]
      have hCg : (C • Matrix.diagonal g).IsHermitian := by
        have hcd : C • Matrix.diagonal g = Matrix.diagonal (fun i => C * g i) := by
          ext i j; by_cases h : i = j <;> simp [h, Matrix.diagonal]
        rw [hcd]; exact isHermitian_diagonal_real _
      exact hBsq_psd.isHermitian.add hCg
    obtain ⟨hVtV, hVVt, hspecH⟩ := isHermitian_spectral_orth hH_herm
    set V : Matrix Idx Idx ℝ := (hH_herm.eigenvectorUnitary : Matrix Idx Idx ℝ)
    set μ : Idx → ℝ := hH_herm.eigenvalues
    have hHV : H * V = V * Matrix.diagonal μ := by
      have hm := congrArg (fun X => X * V) hspecH
      rwa [Matrix.mul_assoc (V * Matrix.diagonal μ) Vᵀ V, hVtV, Matrix.mul_one] at hm
    have hH_off : ∀ i k : Idx, g i ≠ g k → H i k = 0 := by
      intro i k hik
      have hne : i ≠ k := fun h => hik (by rw [h])
      dsimp [H]
      simp [hoff i k hik, Matrix.diagonal_apply_ne _ hne]
    have hcol_level : ∀ m i₀ : Idx, V i₀ m ≠ 0 →
        C * g i₀ ≤ μ m ∧ μ m ≤ C * g i₀ + 1 := by
      intro m i₀ hvi₀
      let w : Idx → ℝ := fun i => if g i = g i₀ then V i m else 0
      have hw_eig : H *ᵥ w = μ m • w := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
        by_cases hgi : g i = g i₀
        · simp only [w, hgi, ↓reduceIte]
          have hcol_eq : (∑ k : Idx, H i k * (if g k = g i₀ then V k m else 0)) =
              ∑ k : Idx, H i k * V k m := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            by_cases hgk : g k = g i₀
            · simp [hgk]
            · have hik : g i ≠ g k := by intro h; exact hgk (h.symm.trans hgi)
              simp [hgk, hH_off i k hik]
          rw [hcol_eq]
          have hentry := congrFun (congrFun hHV i) m
          rw [Matrix.mul_diagonal] at hentry
          simp only [Matrix.mul_apply] at hentry
          linarith
        · simp only [w, hgi, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          by_cases hgk : g k = g i₀
          · have hik : g i ≠ g k := by intro h; exact hgi (h.trans hgk)
            simp [hH_off i k hik]
          · simp [hgk]
      have hww_pos : 0 < dotProduct w w := by
        have hterm : 0 < w i₀ * w i₀ := by
          dsimp [w]; simp [mul_self_pos.mpr hvi₀]
        exact lt_of_lt_of_le hterm
          (Finset.single_le_sum (f := fun i : Idx => w i * w i)
            (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ i₀))
      have hquad_H : dotProduct w (H *ᵥ w) = μ m * dotProduct w w := by
        rw [hw_eig, dotProduct_smul, smul_eq_mul]
      have hquad_split : dotProduct w (H *ᵥ w) =
          dotProduct w ((B * B) *ᵥ w) + C * g i₀ * dotProduct w w := by
        dsimp [H]
        rw [Matrix.add_mulVec, dotProduct_add]
        congr 1
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp [w]
        by_cases hgi : g i = g i₀
        · simp [hgi]; ring
        · simp [hgi]
      have hB_nn : 0 ≤ dotProduct w ((B * B) *ᵥ w) := by
        simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hBsq_psd).2 w
      have hB_le : dotProduct w ((B * B) *ᵥ w) ≤ dotProduct w w := by
        have hA_nn : 0 ≤ dotProduct w ((A * A) *ᵥ w) := by
          simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAsq_psd).2 w
        have hsum_quad : dotProduct w ((A * A) *ᵥ w) + dotProduct w ((B * B) *ᵥ w) =
            g i₀ * dotProduct w w := by
          rw [← dotProduct_add, ← Matrix.add_mulVec, hG_diag]
          simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          dsimp [w]
          by_cases hgi : g i = g i₀
          · simp [hgi]; ring
          · simp [hgi]
        have hgi_le : g i₀ * dotProduct w w ≤ 1 * dotProduct w w :=
          mul_le_mul_of_nonneg_right (hg_le_one i₀) (le_of_lt hww_pos)
        linarith
      rw [hquad_H] at hquad_split
      constructor <;> nlinarith
    have hcol_nonempty : ∀ m : Idx, ∃ i₀ : Idx, V i₀ m ≠ 0 := by
      intro m
      by_contra hall
      push Not at hall
      have h1 : (Vᵀ * V) m m = 1 := by rw [hVtV]; simp
      simp [Matrix.mul_apply, hall] at h1
    let c : Idx → ℝ := fun m => g (Classical.choose (hcol_nonempty m))
    have hc_nn : ∀ m : Idx, 0 ≤ c m := fun m => hg_nn _
    have hdiag_g_V : Matrix.diagonal g * V = V * Matrix.diagonal c := by
      ext i m
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hvim : V i m = 0
      · simp [hvim]
      · set i₀ := Classical.choose (hcol_nonempty m)
        have hvi₀ : V i₀ m ≠ 0 := Classical.choose_spec (hcol_nonempty m)
        have h1 := hcol_level m i hvim
        have h2 := hcol_level m i₀ hvi₀
        have hg_eq : g i = g i₀ := by
          by_contra hne
          have hgap := hdmin_le i i₀ hne
          have hC_pos : 0 < C := div_pos (by norm_num) hdmin_pos
          have hmul_gap : C * dmin ≤ C * |g i - g i₀| :=
            mul_le_mul_of_nonneg_left hgap (le_of_lt hC_pos)
          have hCd : C * dmin = 2 := div_mul_cancel₀ 2 (ne_of_gt hdmin_pos)
          rw [hCd] at hmul_gap
          rcases le_or_gt (g i) (g i₀) with hle | hgt
          · rw [abs_of_nonpos (by linarith)] at hmul_gap; nlinarith
          · rw [abs_of_pos (by linarith)] at hmul_gap; nlinarith
        dsimp [c]
        change g i * V i m = V i m * g i₀
        rw [hg_eq, mul_comm]
    have hVt_g_V : Vᵀ * Matrix.diagonal g * V = Matrix.diagonal c := by
      rw [Matrix.mul_assoc, hdiag_g_V, ← Matrix.mul_assoc, hVtV, Matrix.one_mul]
    have hVt_H_V : Vᵀ * H * V = Matrix.diagonal μ := by
      rw [Matrix.mul_assoc, hHV, ← Matrix.mul_assoc, hVtV, Matrix.one_mul]
    let b : Idx → ℝ := fun m => μ m - C * c m
    let a : Idx → ℝ := fun m => c m - b m
    have hVt_Bsq_V : Vᵀ * (B * B) * V = Matrix.diagonal b := by
      have hB_eq : B * B = H - C • Matrix.diagonal g := by dsimp [H]; abel
      rw [hB_eq, Matrix.mul_sub, Matrix.sub_mul, hVt_H_V, Matrix.mul_smul, Matrix.smul_mul,
        hVt_g_V]
      ext m n; by_cases h : m = n <;> simp [h, b, Matrix.diagonal]
    have hVt_Asq_V : Vᵀ * (A * A) * V = Matrix.diagonal a := by
      have hA_eq : A * A = Matrix.diagonal g - B * B := by
        rw [← hG_diag]; abel
      rw [hA_eq, Matrix.mul_sub, Matrix.sub_mul, hVt_g_V, hVt_Bsq_V]
      ext m n; by_cases h : m = n <;> simp [h, a, Matrix.diagonal]
    obtain ⟨hpairV, hgamV, hphiV⟩ :=
      hornChannel_conj_orthogonal hVtV hVVt ⟨hA, hB, htr⟩
    set AV := Vᵀ * A * V
    set BV := Vᵀ * B * V
    have hAV_sq : AV * AV = Matrix.diagonal a := by
      dsimp [AV]
      calc
        (Vᵀ * A * V) * (Vᵀ * A * V) = Vᵀ * A * (V * Vᵀ) * A * V := by
          simp only [Matrix.mul_assoc]
        _ = Vᵀ * (A * A) * V := by rw [hVVt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal a := hVt_Asq_V
    have hBV_sq : BV * BV = Matrix.diagonal b := by
      dsimp [BV]
      calc
        (Vᵀ * B * V) * (Vᵀ * B * V) = Vᵀ * B * (V * Vᵀ) * B * V := by
          simp only [Matrix.mul_assoc]
        _ = Vᵀ * (B * B) * V := by rw [hVVt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal b := hVt_Bsq_V
    have ha_nn : ∀ m : Idx, 0 ≤ a m := by
      intro m
      have hpsd := posSemidef_sq_of_isHermitian hpairV.1.isHermitian
      rw [hAV_sq] at hpsd
      have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
        (fun k => if k = m then 1 else 0)
      simpa [dotProduct, Matrix.mulVec_diagonal] using hdot
    have hb_nn : ∀ m : Idx, 0 ≤ b m := by
      intro m
      have hpsd := posSemidef_sq_of_isHermitian hpairV.2.1.isHermitian
      rw [hBV_sq] at hpsd
      have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
        (fun k => if k = m then 1 else 0)
      simpa [dotProduct, Matrix.mulVec_diagonal] using hdot
    have hAV_diag := posSemidef_eq_diagonal_sqrt_of_sq_eq_diagonal hpairV.1 ha_nn hAV_sq
    have hBV_diag := posSemidef_eq_diagonal_sqrt_of_sq_eq_diagonal hpairV.2.1 hb_nn hBV_sq
    have hsum_ab : (∑ m : Idx, (a m + b m)) = 1 := by
      have htrV := hpairV.2.2
      rw [hAV_sq, hBV_sq, Matrix.trace_add, Matrix.trace_diagonal, Matrix.trace_diagonal,
        ← Finset.sum_add_distrib] at htrV
      exact htrV
    have hgam_ab : 1 - (2 : ℝ) * δ ≤ (2 : ℝ) * (∑ m : Idx, Real.sqrt (a m * b m)) := by
      rw [← hgamV] at hgam
      unfold hornChannelGamma at hgam
      rw [hAV_diag, hBV_diag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at hgam
      convert hgam using 2
      refine Finset.sum_congr rfl (fun m _ => ?_)
      exact Real.sqrt_mul (ha_nn m) (b m)
    have hbar := commuting_hornChannel_ge_firstMrrwRate a b ha_nn hb_nn hsum_ab
      hδ_pos hδ_lt hgam_ab
    rw [← hphiV]
    refine le_trans hbar (le_of_eq ?_)
    unfold hornChannelPhi
    have hGV_sq : AV * AV + BV * BV = Matrix.diagonal (fun m => a m + b m) := by
      rw [hAV_sq, hBV_sq]; ext m n; by_cases h : m = n <;> simp [h, Matrix.diagonal]
    rw [hGV_sq, hAV_sq, hBV_sq, vonNeumannEntropy_diagonal, vonNeumannEntropy_diagonal,
      vonNeumannEntropy_diagonal, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hw : a m + b m = 0
    · have ha0 : a m = 0 := by linarith [ha_nn m, hb_nn m]
      have hb0 : b m = 0 := by linarith [ha_nn m, hb_nn m]
      simp [ha0, hb0, shannonTerm_zero]
    · simp only [hw, ↓reduceIte]
      set wm : ℝ := a m + b m
      have hw_pos : 0 < wm := lt_of_le_of_ne (add_nonneg (ha_nn m) (hb_nn m)) (Ne.symm hw)
      set q := b m / wm
      have hbm : b m = wm * q := by
        dsimp only [q]; rw [mul_div_cancel₀ _ hw]
      have ham : a m = wm * (1 - q) := by
        have hsum_m : a m + b m = wm := rfl
        linarith [hbm]
      have hq_nn : 0 ≤ q := div_nonneg (hb_nn m) (le_of_lt hw_pos)
      have h_om_q_nn : 0 ≤ 1 - q := by
        have hq_le : q ≤ 1 := (div_le_one hw_pos).mpr (by dsimp [wm]; linarith [ha_nn m])
        linarith
      have hsh_a : shannonTerm (a m) =
          wm * shannonTerm (1 - q) - ((1 - q) * wm * Real.log wm) / Real.log (2 : ℝ) := by
        rw [ham, shannonTerm_mul_pos hw_pos h_om_q_nn]
      have hsh_b : shannonTerm (b m) =
          wm * shannonTerm q - (q * wm * Real.log wm) / Real.log (2 : ℝ) := by
        rw [hbm, shannonTerm_mul_pos hw_pos hq_nn]
      change wm * binaryEntropy q = shannonTerm (a m) + shannonTerm (b m) - shannonTerm wm
      rw [hsh_a, hsh_b]
      have h_sh : shannonTerm (1 - q) + shannonTerm q = binaryEntropy q := by
        have := shannonTerm_add_complement q
        linarith
      unfold shannonTerm at h_sh ⊢
      have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      rw [← h_sh]
      field_simp [hlog2_ne]; ring

/-! ## Universal skew-cubic Cayley orthogonal generator and Givens-Cayley perturbation -/

/-- Rational Cayley orthogonal matrix `I + (2τ/(1+τ²)) E + (2τ²/(1+τ²)) E²` associated to any
skew-symmetric partial-isometry generator `E` (`Eᵀ = -E`, `E³ = -E`). -/
noncomputable def skewCubicCayley {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (E : Matrix Idx Idx ℝ) (τ : ℝ) : Matrix Idx Idx ℝ :=
  (1 : Matrix Idx Idx ℝ) + (((2 : ℝ) * τ) / (1 + τ ^ 2)) • E +
    (((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)) • (E * E)

theorem skewCubicCayley_transpose_eq {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Matrix Idx Idx ℝ} (hskew : Eᵀ = -E) (τ : ℝ) :
    (skewCubicCayley E τ)ᵀ = skewCubicCayley E (-τ) := by
  unfold skewCubicCayley
  have hEsqT : (E * E)ᵀ = E * E := by
    rw [Matrix.transpose_mul, hskew, neg_mul_neg]
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_smul, hskew, hEsqT]
  have hs : ((2 : ℝ) * (-τ)) / (1 + (-τ) ^ 2) = -(((2 : ℝ) * τ) / (1 + τ ^ 2)) := by ring
  have ha : ((2 : ℝ) * (-τ) ^ 2) / (1 + (-τ) ^ 2) = ((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2) := by ring
  rw [hs, ha, smul_neg, neg_smul]

theorem skewCubicCayley_mul_neg_self {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Matrix Idx Idx ℝ} (hcubic : E * E * E = -E) (τ : ℝ) :
    skewCubicCayley E (-τ) * skewCubicCayley E τ = 1 := by
  unfold skewCubicCayley
  set s : ℝ := ((2 : ℝ) * τ) / (1 + τ ^ 2)
  set a : ℝ := ((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)
  have hs_neg : ((2 : ℝ) * (-τ)) / (1 + (-τ) ^ 2) = -s := by dsimp [s]; ring
  have ha_neg : ((2 : ℝ) * (-τ) ^ 2) / (1 + (-τ) ^ 2) = a := by dsimp [a]; ring
  rw [hs_neg, ha_neg]
  have hEE_E : (E * E) * E = -E := hcubic
  have hE_EE : E * (E * E) = -E := by rw [← Matrix.mul_assoc]; exact hcubic
  have hEE_EE : (E * E) * (E * E) = -(E * E) := by
    rw [← Matrix.mul_assoc, hcubic, Matrix.neg_mul]
  have hsa_rel : (2 : ℝ) * a - s ^ 2 - a ^ 2 = 0 := by
    dsimp [s, a]
    have hden : 1 + τ ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hden]; ring
  ext i j
  have hexp : ((1 : Matrix Idx Idx ℝ) + (-s) • E + a • (E * E)) *
      ((1 : Matrix Idx Idx ℝ) + s • E + a • (E * E)) =
      (1 : Matrix Idx Idx ℝ) + ((2 : ℝ) * a - s ^ 2 - a ^ 2) • (E * E) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hEE_E, hE_EE, hEE_EE, smul_neg]
    ext p q
    simp [Matrix.add_apply, Matrix.smul_apply]
    ring
  have hfinal := congrFun (congrFun hexp i) j
  rw [hsa_rel, zero_smul, add_zero] at hfinal
  exact hfinal

theorem skewCubicCayley_orth {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {E : Matrix Idx Idx ℝ} (hskew : Eᵀ = -E) (hcubic : E * E * E = -E) (τ : ℝ) :
    (skewCubicCayley E τ)ᵀ * skewCubicCayley E τ = 1 ∧
      skewCubicCayley E τ * (skewCubicCayley E τ)ᵀ = 1 := by
  constructor
  · rw [skewCubicCayley_transpose_eq hskew]
    exact skewCubicCayley_mul_neg_self hcubic τ
  · rw [skewCubicCayley_transpose_eq hskew]
    simpa using skewCubicCayley_mul_neg_self hcubic (-τ)

/-- Rank-one outer product `(u vᵀ)_{i,j} = u_i v_j`. -/
def rankOneOuter {Idx : Type} (u v : Idx → ℝ) : Matrix Idx Idx ℝ :=
  fun i j => u i * v j

theorem rankOneOuter_transpose {Idx : Type} (u v : Idx → ℝ) :
    (rankOneOuter u v)ᵀ = rankOneOuter v u := by
  ext i j; simp [rankOneOuter, mul_comm]

theorem rankOneOuter_mul_self {Idx : Type} [Fintype Idx] {v : Idx → ℝ}
    (hv : dotProduct v v = 1) :
    rankOneOuter v v * rankOneOuter v v = rankOneOuter v v := by
  ext i j
  simp only [Matrix.mul_apply, rankOneOuter]
  calc
    (∑ k : Idx, (v i * v k) * (v k * v j))
        = v i * (∑ k : Idx, v k * v k) * v j := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => by ring)
    _ = v i * v j := by
          have hsum : (∑ k : Idx, v k * v k) = 1 := hv
          rw [hsum, mul_one]

theorem trace_rankOneOuter_mul {Idx : Type} [Fintype Idx]
    (v : Idx → ℝ) (M : Matrix Idx Idx ℝ) :
    Matrix.trace (rankOneOuter v v * M) = dotProduct v (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneOuter,
    dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

/-- Standard basis indicator vector `e_{i₀}` on `Idx`. -/
def stdBasisVec {Idx : Type} [DecidableEq Idx] (i₀ : Idx) : Idx → ℝ :=
  fun i => if i = i₀ then 1 else 0

theorem rankOneOuter_mul_rankOneOuter {Idx : Type} [Fintype Idx]
    (u v w z : Idx → ℝ) :
    rankOneOuter u v * rankOneOuter w z = (dotProduct v w) • rankOneOuter u z := by
  ext i j
  simp only [Matrix.mul_apply, rankOneOuter, Matrix.smul_apply, dotProduct, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => by ring)

theorem dotProduct_stdBasisVec {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (a b : Idx) :
    dotProduct (stdBasisVec a) (stdBasisVec b) = if a = b then 1 else 0 := by
  simp only [dotProduct, stdBasisVec]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab]
  · intro k _ hka; simp [hka]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

theorem trace_rankOneOuter_stdBasisVec_mul {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (a b : Idx) (M : Matrix Idx Idx ℝ) :
    Matrix.trace (rankOneOuter (stdBasisVec a) (stdBasisVec b) * M) = M b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneOuter, stdBasisVec]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [hkb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  · intro i _ hia; simp [hia]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

/-- Elementary 2D skew generator `e_{i₀} e_{j₀}ᵀ - e_{j₀} e_{i₀}ᵀ` (`i₀ ≠ j₀`). -/
def givensSkew {Idx : Type} [DecidableEq Idx] (i₀ j₀ : Idx) : Matrix Idx Idx ℝ :=
  rankOneOuter (stdBasisVec i₀) (stdBasisVec j₀) -
    rankOneOuter (stdBasisVec j₀) (stdBasisVec i₀)

theorem givensSkew_skew_and_cubic {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {i₀ j₀ : Idx} (hne : i₀ ≠ j₀) :
    (givensSkew i₀ j₀)ᵀ = -givensSkew i₀ j₀ ∧
      givensSkew i₀ j₀ * givensSkew i₀ j₀ * givensSkew i₀ j₀ = -givensSkew i₀ j₀ := by
  constructor
  · unfold givensSkew
    rw [Matrix.transpose_sub, rankOneOuter_transpose, rankOneOuter_transpose]
    abel
  · have hsq : givensSkew i₀ j₀ * givensSkew i₀ j₀ =
        -(rankOneOuter (stdBasisVec i₀) (stdBasisVec i₀) +
          rankOneOuter (stdBasisVec j₀) (stdBasisVec j₀)) := by
      unfold givensSkew
      simp only [Matrix.sub_mul, Matrix.mul_sub, rankOneOuter_mul_rankOneOuter,
        dotProduct_stdBasisVec, hne, Ne.symm hne, ↓reduceIte, one_smul, zero_smul,
        sub_zero, zero_sub]
      abel
    rw [hsq]
    unfold givensSkew
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub, rankOneOuter_mul_rankOneOuter,
      dotProduct_stdBasisVec, hne, Ne.symm hne, ↓reduceIte, one_smul, zero_smul,
      add_zero, zero_add]
    abel

theorem trace_givensSkew_commutator_diagonal {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {i₀ j₀ : Idx} {L : Matrix Idx Idx ℝ} (hL : Lᵀ = L) (d : Idx → ℝ) :
    Matrix.trace ((givensSkew i₀ j₀ * L - L * givensSkew i₀ j₀) * Matrix.diagonal d) =
      (2 : ℝ) * L i₀ j₀ * (d i₀ - d j₀) := by
  have hsingle_L : ∀ a b : Idx,
      Matrix.trace (rankOneOuter (stdBasisVec a) (stdBasisVec b) * L * Matrix.diagonal d) =
        L b a * d a := by
    intro a b
    rw [Matrix.mul_assoc, trace_rankOneOuter_stdBasisVec_mul, Matrix.mul_diagonal]
  have hL_single : ∀ a b : Idx,
      Matrix.trace (L * rankOneOuter (stdBasisVec a) (stdBasisVec b) * Matrix.diagonal d) =
        L b a * d b := by
    intro a b
    calc
      Matrix.trace (L * rankOneOuter (stdBasisVec a) (stdBasisVec b) * Matrix.diagonal d)
          = Matrix.trace (L * (rankOneOuter (stdBasisVec a) (stdBasisVec b) * Matrix.diagonal d)) := by
              rw [Matrix.mul_assoc]
      _ = Matrix.trace ((rankOneOuter (stdBasisVec a) (stdBasisVec b) * Matrix.diagonal d) * L) :=
              Matrix.trace_mul_comm L _
      _ = Matrix.trace (rankOneOuter (stdBasisVec a) (stdBasisVec b) * (Matrix.diagonal d * L)) := by
              rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal d * L) b a := trace_rankOneOuter_stdBasisVec_mul a b _
      _ = L b a * d b := by rw [Matrix.diagonal_mul]; ring
  unfold givensSkew
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  rw [hsingle_L, hsingle_L, hL_single, hL_single]
  have hsym : L j₀ i₀ = L i₀ j₀ := by
    rw [← Matrix.transpose_apply L i₀ j₀, hL]
  rw [hsym]
  ring

theorem posDef_of_posSemidef_eigenvalues_pos {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M : Matrix Idx Idx ℝ} (hM : M.PosSemidef)
    (hpos : ∀ m : Idx, 0 < hM.isHermitian.eigenvalues m) :
    M.PosDef := by
  obtain ⟨_, hUUt, hspec⟩ := isHermitian_spectral_orth hM.isHermitian
  have hD : (Matrix.diagonal hM.isHermitian.eigenvalues).PosDef :=
    posDef_diagonal_real hpos
  have hU_orth : ((hM.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)ᵀ)ᵀ *
      (hM.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)ᵀ = 1 := by
    simpa using hUUt
  have hconj := posDef_conj_orthogonal hU_orth hD
  simpa [← hspec] using hconj

theorem dotProduct_pos_of_posSemidef_mulVec_ne_zero {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {B : Matrix Idx Idx ℝ} (hB : B.PosSemidef) {v : Idx → ℝ} (hBv : B *ᵥ v ≠ 0) :
    0 < dotProduct v (B *ᵥ v) := by
  obtain ⟨hUtU, hUUt, hspec⟩ := isHermitian_spectral_orth hB.isHermitian
  set U : Matrix Idx Idx ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
  set ev : Idx → ℝ := hB.isHermitian.eigenvalues
  let y : Idx → ℝ := Uᵀ *ᵥ v
  have hex : ∃ k : Idx, ev k * y k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hBv
    have hdiag_y : Matrix.diagonal ev *ᵥ y = 0 := by
      ext k; simp [Matrix.mulVec_diagonal, hall k]
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    dsimp [y] at hdiag_y
    rw [hdiag_y, Matrix.mulVec_zero]
  obtain ⟨k₀, hk₀⟩ := hex
  have hev_pos : 0 < ev k₀ :=
    lt_of_le_of_ne (hB.eigenvalues_nonneg k₀) (Ne.symm ( left_ne_zero_of_mul hk₀ ))
  have hy_ne : y k₀ ≠ 0 := right_ne_zero_of_mul hk₀
  have hquad : dotProduct v (B *ᵥ v) = ∑ k : Idx, ev k * (y k * y k) := by
    conv_lhs => rhs; rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_left,
      ← Matrix.mulVec_mulVec]
    dsimp [y]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hquad]
  have hterm_pos : 0 < ev k₀ * (y k₀ * y k₀) :=
    mul_pos hev_pos (mul_self_pos.mpr hy_ne)
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (f := fun k : Idx => ev k * (y k * y k))
      (fun k _ => mul_nonneg (hB.eigenvalues_nonneg k) (mul_self_nonneg (y k)))
      (Finset.mem_univ k₀))

/-- **Unconditional Left Positive-Definiteness of Global Minimizers (`A*.PosDef`)**.
When `A² + B² = diag(g)` has strictly positive diagonal (`∀ k, 0 < g k`) and `(B²) i₀ j₀ ≠ 0`
for some `g i₀ ≠ g j₀`, no global minimizer `(A, B)` of `Φ_ch` on `closedHornFeasible r δ` can have
a zero eigenvalue in `A`: otherwise adding `σ v vᵀ` along a zero eigenvector `v` of `A` yields
`+Θ(σ)` overlap gain at `O(σ² ln(1/σ))` entropy cost, which spent on a Givens-Cayley rotation
in `(i₀, j₀)` lowers `Φ_ch` by `-Θ(σ)`. -/
theorem minimizer_left_posDef_of_pos_diag_sum {r : ℕ} {δ : ℝ}
    {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} {g : Fin (r + 1) → ℝ}
    (hmem : (A, B) ∈ closedHornFeasible r δ)
    (hmin : ∀ A' B' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      (A', B') ∈ closedHornFeasible r δ → hornChannelPhi A B ≤ hornChannelPhi A' B')
    (hg_pos : ∀ k : Fin (r + 1), 0 < g k)
    (hG_diag : A * A + B * B = Matrix.diagonal g)
    {i₀ j₀ : Fin (r + 1)} (hg_ne : g i₀ ≠ g j₀) (hL_ne : (B * B) i₀ j₀ ≠ 0) :
    A.PosDef := by
  rcases hmem with ⟨⟨hA, hB, htr⟩, hgam⟩
  dsimp only at hA hB htr hgam
  by_contra hnot_pd
  have hex_zero : ∃ m₀ : Fin (r + 1), hA.isHermitian.eigenvalues m₀ = 0 := by
    by_contra hall_ne
    push Not at hall_ne
    exact hnot_pd (posDef_of_posSemidef_eigenvalues_pos hA (fun m =>
      lt_of_le_of_ne (hA.eigenvalues_nonneg m) (Ne.symm (hall_ne m))))
  obtain ⟨m₀, hm₀⟩ := hex_zero
  obtain ⟨hUAt, hUAu, hAspec⟩ := isHermitian_spectral_orth hA.isHermitian
  set UA : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
  set evA : Fin (r + 1) → ℝ := hA.isHermitian.eigenvalues
  let v : Fin (r + 1) → ℝ := fun i => UA i m₀
  have hvv : dotProduct v v = 1 := by
    have h1 : (UAᵀ * UA) m₀ m₀ = 1 := by rw [hUAt]; simp
    simpa [v, dotProduct, Matrix.mul_apply] using h1
  have hrank_eq : rankOneOuter v v =
      UA * Matrix.diagonal (fun m => if m = m₀ then (1 : ℝ) else 0) * UAᵀ := by
    ext i j
    simp [rankOneOuter, v, Matrix.mul_apply, Matrix.diagonal_apply]
  have hAv_zero : A * rankOneOuter v v = 0 ∧ rankOneOuter v v * A = 0 := by
    have h1 : A * rankOneOuter v v = 0 := by
      conv_lhs => lhs; rw [hAspec]
      rw [hrank_eq]
      have hmid : (UA * Matrix.diagonal evA * UAᵀ) *
          (UA * Matrix.diagonal (fun m => if m = m₀ then (1 : ℝ) else 0) * UAᵀ) =
          UA * (Matrix.diagonal evA * (UAᵀ * UA) *
            Matrix.diagonal (fun m => if m = m₀ then (1 : ℝ) else 0)) * UAᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hUAt, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have hzero_d : (fun m => evA m * (if m = m₀ then (1 : ℝ) else 0)) = fun _ => 0 := by
        ext m; by_cases h : m = m₀
        · subst h; simp [evA, hm₀]
        · simp [h]
      rw [hzero_d, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
    have h2 : rankOneOuter v v * A = 0 := by
      have hAt : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
      have htr1 := congrArg Matrix.transpose h1
      rwa [Matrix.transpose_mul, rankOneOuter_transpose, hAt, Matrix.transpose_zero] at htr1
    exact ⟨h1, h2⟩
  have hBv_ne : B *ᵥ v ≠ 0 := by
    intro hBv0
    have hBsq_v : (B * B) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hBv0, Matrix.mulVec_zero]
    have hAsq_v : (A * A) *ᵥ v = 0 := by
      have hAv0 : A *ᵥ v = 0 := by
        calc
          A *ᵥ v = A *ᵥ (rankOneOuter v v *ᵥ v) := by
            have hrv : rankOneOuter v v *ᵥ v = v := by
              ext i
              simp only [Matrix.mulVec, dotProduct, rankOneOuter]
              simp_rw [mul_assoc]
              rw [← Finset.mul_sum]
              have hv1 : (∑ j, v j * v j) = 1 := hvv
              rw [hv1, mul_one]
            rw [hrv]
          _ = (A * rankOneOuter v v) *ᵥ v := Matrix.mulVec_mulVec v A (rankOneOuter v v)
          _ = 0 := by rw [hAv_zero.1, Matrix.zero_mulVec]
      rw [← Matrix.mulVec_mulVec, hAv0, Matrix.mulVec_zero]
    have hgv : Matrix.diagonal g *ᵥ v = 0 := by
      rw [← hG_diag, Matrix.add_mulVec, hAsq_v, hBsq_v, add_zero]
    have hquad : dotProduct v (Matrix.diagonal g *ᵥ v) = 0 := by rw [hgv, dotProduct_zero]
    have hpos_g : 0 < dotProduct v (Matrix.diagonal g *ᵥ v) := by
      have hv_ne : v ≠ 0 := by
        intro hv0; rw [hv0, zero_dotProduct] at hvv; norm_num at hvv
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_diagonal_real hg_pos)).2 hv_ne
    linarith
  set β₀ : ℝ := dotProduct v (B *ᵥ v)
  have hβ₀_pos : 0 < β₀ := dotProduct_pos_of_posSemidef_mulVec_ne_zero hB hBv_ne
  have hij_ne : i₀ ≠ j₀ := fun h => hg_ne (by rw [h])
  let E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := givensSkew i₀ j₀
  obtain ⟨hE_skew, hE_cub⟩ := givensSkew_skew_and_cubic hij_ne
  have hBsq_sym : (B * B)ᵀ = B * B := by
    simpa [Matrix.IsHermitian] using (posSemidef_sq_of_isHermitian hB.isHermitian).isHermitian
  set slopeL : ℝ := Matrix.trace ((E * (B * B) - (B * B) * E) *
    Matrix.diagonal (fun k => Real.log (g k)))
  have hslopeL_eq : slopeL = (2 : ℝ) * (B * B) i₀ j₀ * (Real.log (g i₀) - Real.log (g j₀)) :=
    trace_givensSkew_commutator_diagonal hBsq_sym (fun k => Real.log (g k))
  have hslopeL_ne : slopeL ≠ 0 := by
    rw [hslopeL_eq]
    refine mul_ne_zero (mul_ne_zero (by norm_num) hL_ne) (sub_ne_zero.mpr ?_)
    intro hlog_eq
    have hgi_eq : g i₀ = g j₀ := by
      have hexp_eq := congrArg Real.exp hlog_eq
      rwa [Real.exp_log (hg_pos i₀), Real.exp_log (hg_pos j₀)] at hexp_eq
    exact hg_ne hgi_eq
  let sgn : ℝ := if 0 < slopeL then -1 else 1
  have hsgn_slope : sgn * slopeL = -|slopeL| := by
    dsimp [sgn]
    by_cases hpos : 0 < slopeL
    · simp only [hpos, ↓reduceIte]; rw [abs_of_pos hpos]; ring
    · simp only [hpos, ↓reduceIte]
      have hneg : slopeL < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hslopeL_ne
      rw [abs_of_neg hneg]; ring
  set γ : ℝ := hornChannelGamma A B
  set gamDir : ℝ := (4 : ℝ) * Matrix.trace (A * (E * B - B * E))
  let c₀ : ℝ := β₀ / (|sgn * gamDir| + 1)
  have hc₀_pos : 0 < c₀ := div_pos hβ₀_pos (by positivity)
  let τ : ℝ → ℝ := fun σ => c₀ * sgn * σ
  let Asig : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    fun σ => A + σ • rankOneOuter v v
  let Rmat : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    fun σ => skewCubicCayley E (τ σ)
  let Ah : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    fun σ => (Real.sqrt (1 + σ ^ 2))⁻¹ • Asig σ
  let Bh : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    fun σ => (Real.sqrt (1 + σ ^ 2))⁻¹ • (Rmat σ * B * (Rmat σ)ᵀ)
  -- Express Rmat σ - 1 = σ • Rrem σ with Rrem continuous at 0 and Rrem 0 = (2 * c₀ * sgn) • E
  let Rrem : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun σ =>
    (((2 : ℝ) * c₀ * sgn) / (1 + (τ σ) ^ 2)) • E +
      (((2 : ℝ) * (c₀ * sgn) ^ 2 * σ) / (1 + (τ σ) ^ 2)) • (E * E)
  have hR_sub : ∀ σ : ℝ, Rmat σ = 1 + σ • Rrem σ := by
    intro σ
    dsimp [Rmat, skewCubicCayley, Rrem, τ]
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply]
    ring
  have hRrem_zero : Rrem 0 = ((2 : ℝ) * c₀ * sgn) • E := by
    dsimp [Rrem, τ]; simp
  have hRrem_cont : Continuous Rrem := by
    have hτ_cont : Continuous τ := (continuous_const.mul continuous_id)
    have hden_cont : Continuous (fun σ : ℝ => 1 + (τ σ) ^ 2) :=
      continuous_const.add (hτ_cont.pow 2)
    have hc1 : Continuous (fun σ : ℝ => ((2 : ℝ) * c₀ * sgn) / (1 + (τ σ) ^ 2)) :=
      continuous_const.div hden_cont (fun _ => ne_of_gt (by positivity))
    have hc2 : Continuous (fun σ : ℝ => ((2 : ℝ) * (c₀ * sgn) ^ 2 * σ) / (1 + (τ σ) ^ 2)) :=
      (continuous_const.mul continuous_id).div hden_cont (fun _ => ne_of_gt (by positivity))
    exact (hc1.smul continuous_const).add (hc2.smul continuous_const)
  have htr_cont : Continuous (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ => Matrix.trace M) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
  -- Overlap quotient `gamQuot σ` satisfying `(1 + σ²) * Γ_ch(Ah σ, Bh σ) - γ = σ * gamQuot σ`
  let BconjRem : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun σ =>
    Rrem σ * B + B * (Rrem σ)ᵀ + σ • (Rrem σ * B * (Rrem σ)ᵀ)
  have hBconj_eq : ∀ σ : ℝ, Rmat σ * B * (Rmat σ)ᵀ = B + σ • BconjRem σ := by
    intro σ
    rw [hR_sub σ, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    dsimp [BconjRem]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
  let gamQuot : ℝ → ℝ := fun σ =>
    (2 : ℝ) * Matrix.trace (A * BconjRem σ) +
      (2 : ℝ) * Matrix.trace (rankOneOuter v v * (Rmat σ * B * (Rmat σ)ᵀ)) - σ * γ
  have hgam_rel : ∀ σ : ℝ, 0 < σ →
      (1 + σ ^ 2) * hornChannelGamma (Ah σ) (Bh σ) - (1 + σ ^ 2) * γ = σ * gamQuot σ := by
    intro σ _
    unfold hornChannelGamma
    dsimp [Ah, Bh]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have hsc : (Real.sqrt (1 + σ ^ 2))⁻¹ * (Real.sqrt (1 + σ ^ 2))⁻¹ = (1 + σ ^ 2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [hsc]
    have hcancel : (1 + σ ^ 2) * ((2 : ℝ) * ((1 + σ ^ 2)⁻¹ *
        Matrix.trace (Asig σ * (Rmat σ * B * (Rmat σ)ᵀ)))) =
        (2 : ℝ) * Matrix.trace (Asig σ * (Rmat σ * B * (Rmat σ)ᵀ)) := by
      have hne : 1 + σ ^ 2 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hne]
    rw [hcancel]
    dsimp [Asig]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hB_exp : Matrix.trace (A * (Rmat σ * B * (Rmat σ)ᵀ)) =
        Matrix.trace (A * B) + σ * Matrix.trace (A * BconjRem σ) := by
      rw [hBconj_eq σ, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul]
    rw [hB_exp]
    dsimp [gamQuot, γ, hornChannelGamma]
    ring
  have hgamQuot_cont : Continuous gamQuot := by
    have hBc_cont : Continuous BconjRem :=
      ((hRrem_cont.mul continuous_const).add
        (continuous_const.mul hRrem_cont.matrix_transpose)).add
        (continuous_id.smul ((hRrem_cont.mul continuous_const).mul hRrem_cont.matrix_transpose))
    have hR_cont : Continuous Rmat := by
      have : Rmat = fun σ => 1 + σ • Rrem σ := funext hR_sub
      rw [this]; exact continuous_const.add (continuous_id.smul hRrem_cont)
    exact (((continuous_const.mul (htr_cont.comp (continuous_const.mul hBc_cont))).add
      (continuous_const.mul (htr_cont.comp (continuous_const.mul
        ((hR_cont.mul continuous_const).mul hR_cont.matrix_transpose))))).sub
      (continuous_id.mul continuous_const))
  have hgamQuot_zero : β₀ ≤ gamQuot 0 := by
    dsimp [gamQuot, BconjRem]
    have hR0 : Rmat 0 = 1 := by rw [hR_sub 0]; simp
    rw [hRrem_zero, hR0, Matrix.transpose_smul, hE_skew]
    simp only [zero_smul, add_zero, zero_mul, sub_zero, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one, trace_rankOneOuter_mul]
    have hlin : (2 : ℝ) * Matrix.trace (A * ((((2 : ℝ) * c₀ * sgn) • E) * B +
        B * (((2 : ℝ) * c₀ * sgn) • (-E)))) = c₀ * (sgn * gamDir) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_neg, Matrix.mul_neg,
        ← sub_eq_add_neg, ← smul_sub, Matrix.trace_smul, smul_eq_mul]
      dsimp [gamDir]; ring
    rw [hlin]
    have habs : -|sgn * gamDir| ≤ sgn * gamDir := neg_abs_le (sgn * gamDir)
    have hc₀_mul : c₀ * |sgn * gamDir| < β₀ := by
      dsimp [c₀]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [hβ₀_pos, abs_nonneg (sgn * gamDir)]
    have hprod_ge : -β₀ < c₀ * (sgn * gamDir) := by
      have := mul_le_mul_of_nonneg_left habs (le_of_lt hc₀_pos)
      linarith
    dsimp [β₀] at hprod_ge ⊢
    linarith
  -- Sum perturbation `X σ - Y = σ • deltaG σ` where `Y = Matrix.diagonal g`
  let Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.diagonal g
  have hY_pd : Y.PosDef := posDef_diagonal_real hg_pos
  let LconjRem : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun σ =>
    Rrem σ * (B * B) + (B * B) * (Rrem σ)ᵀ + σ • (Rrem σ * (B * B) * (Rrem σ)ᵀ)
  have hLconj_eq : ∀ σ : ℝ,
      (Rmat σ * B * (Rmat σ)ᵀ) * (Rmat σ * B * (Rmat σ)ᵀ) =
        B * B + σ • LconjRem σ := by
    intro σ
    obtain ⟨hRtR, _⟩ := skewCubicCayley_orth hE_skew hE_cub (τ σ)
    have hsqR : (Rmat σ * B * (Rmat σ)ᵀ) * (Rmat σ * B * (Rmat σ)ᵀ) =
        Rmat σ * (B * B) * (Rmat σ)ᵀ := by
      dsimp [Rmat]
      calc
        (skewCubicCayley E (τ σ) * B * (skewCubicCayley E (τ σ))ᵀ) *
            (skewCubicCayley E (τ σ) * B * (skewCubicCayley E (τ σ))ᵀ)
            = skewCubicCayley E (τ σ) * B *
                ((skewCubicCayley E (τ σ))ᵀ * skewCubicCayley E (τ σ)) * B *
                (skewCubicCayley E (τ σ))ᵀ := by simp only [Matrix.mul_assoc]
        _ = skewCubicCayley E (τ σ) * (B * B) * (skewCubicCayley E (τ σ))ᵀ := by
              rw [hRtR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsqR, hR_sub σ, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
    dsimp [LconjRem]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
  have hAsig_sq : ∀ σ : ℝ, Asig σ * Asig σ = A * A + (σ ^ 2) • rankOneOuter v v := by
    intro σ
    dsimp [Asig]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hAv_zero.1, hAv_zero.2, smul_zero, add_zero, zero_add,
      rankOneOuter_mul_self hvv]
    rw [← sq σ]
  let deltaG : ℝ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun σ =>
    (1 + σ ^ 2)⁻¹ • (LconjRem σ + σ • (rankOneOuter v v - Y))
  have hX_sub_Y : ∀ σ : ℝ,
      (Ah σ * Ah σ + Bh σ * Bh σ) - Y = σ • deltaG σ := by
    intro σ
    dsimp [Ah, Bh]
    have hsc : (Real.sqrt (1 + σ ^ 2))⁻¹ * (Real.sqrt (1 + σ ^ 2))⁻¹ = (1 + σ ^ 2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc, ← smul_add,
      hAsig_sq σ, hLconj_eq σ]
    have hsum : (A * A + (σ ^ 2) • rankOneOuter v v) + (B * B + σ • LconjRem σ) =
        Y + σ • (LconjRem σ + σ • rankOneOuter v v) := by
      have hAB_Y : A * A + B * B = Y := hG_diag
      ext i j
      have hijY := congrFun (congrFun hAB_Y i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hijY ⊢
      nlinarith
    rw [hsum]
    dsimp [deltaG]
    have hne : 1 + σ ^ 2 ≠ 0 := ne_of_gt (by positivity)
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hne]; ring
  have hdeltaG_cont : Continuous deltaG := by
    have hLc_cont : Continuous LconjRem :=
      ((hRrem_cont.mul continuous_const).add
        (continuous_const.mul hRrem_cont.matrix_transpose)).add
        (continuous_id.smul ((hRrem_cont.mul continuous_const).mul hRrem_cont.matrix_transpose))
    have hinv_cont : Continuous (fun σ : ℝ => (1 + σ ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀
        (fun x => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)))
    exact hinv_cont.smul (hLc_cont.add (continuous_id.smul continuous_const))
  have hdeltaG_zero_log :
      Matrix.trace (deltaG 0 * spectralLogMat hY_pd) = -((2 : ℝ) * c₀ * |slopeL|) := by
    rw [spectralLogMat_diagonal hY_pd]
    dsimp [deltaG, LconjRem]
    rw [hRrem_zero, Matrix.transpose_smul, hE_skew]
    simp only [sq, mul_zero, add_zero, inv_one, one_smul, zero_smul]
    have hlin : ((2 : ℝ) * c₀ * sgn) • E * (B * B) +
        (B * B) * (((2 : ℝ) * c₀ * sgn) • (-E)) =
        ((2 : ℝ) * c₀ * sgn) • (E * (B * B) - (B * B) * E) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, smul_neg, ← sub_eq_add_neg, ← smul_sub]
    rw [hlin, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    change ((2 : ℝ) * c₀ * sgn) * slopeL = -((2 : ℝ) * c₀ * |slopeL|)
    calc
      ((2 : ℝ) * c₀ * sgn) * slopeL = (2 : ℝ) * c₀ * (sgn * slopeL) := by ring
      _ = -((2 : ℝ) * c₀ * |slopeL|) := by rw [hsgn_slope]; ring
  -- Full entropy upper-bound quotient `phiUpperQuot σ` continuous at `0` with `phiUpperQuot 0 < 0`
  let log2 : ℝ := Real.log (2 : ℝ)
  have hlog2_pos : 0 < log2 := Real.log_pos (by norm_num)
  let shQuot : ℝ → ℝ := fun σ => -(2 : ℝ) * (σ * Real.log σ) / log2
  have hshQuot_cont : Continuous shQuot :=
    ((continuous_const.mul Real.continuous_mul_log).div_const _)
  have hshQuot_zero : shQuot 0 = 0 := by simp [shQuot]
  let phiUpperQuot : ℝ → ℝ := fun σ =>
    ((-σ) / (1 + σ ^ 2)) * (vonNeumannEntropy (A * A) + vonNeumannEntropy (B * B)) +
      (1 + σ ^ 2)⁻¹ * shQuot σ + σ / log2 +
      Matrix.trace (deltaG σ * spectralLogMat hY_pd) / log2 +
      (σ * Matrix.trace (deltaG σ * spectralInvMat hY_pd * deltaG σ)) / log2
  have hphiQ_cont : Continuous phiUpperQuot := by
    have hinv_cont : Continuous (fun σ : ℝ => (1 + σ ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀
        (fun x => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)))
    have hrat_cont : Continuous (fun σ : ℝ => (-σ) / (1 + σ ^ 2)) :=
      continuous_id.neg.div (continuous_const.add (continuous_pow 2))
        (fun x => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)))
    have ht1 : Continuous (fun σ : ℝ =>
        Matrix.trace (deltaG σ * spectralLogMat hY_pd) / log2) :=
      (htr_cont.comp (hdeltaG_cont.mul continuous_const)).div_const _
    have ht2 : Continuous (fun σ : ℝ =>
        (σ * Matrix.trace (deltaG σ * spectralInvMat hY_pd * deltaG σ)) / log2) :=
      (continuous_id.mul (htr_cont.comp ((hdeltaG_cont.mul continuous_const).mul hdeltaG_cont))).div_const _
    exact ((((hrat_cont.mul continuous_const).add (hinv_cont.mul hshQuot_cont)).add
      (continuous_id.div_const _)).add ht1).add ht2
  have hphiQ_zero_neg : phiUpperQuot 0 < 0 := by
    dsimp [phiUpperQuot]
    rw [hshQuot_zero, hdeltaG_zero_log]
    simp only [neg_zero, zero_div, zero_mul, mul_zero, add_zero, zero_add]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos (mul_pos (by norm_num) hc₀_pos) (abs_pos.mpr hslopeL_ne)))
      hlog2_pos
  -- Choose small `σ > 0` where `0 < gamQuot σ` and `phiUpperQuot σ < 0`
  have hev_gam : ∀ᶠ σ in nhds (0 : ℝ), 0 < gamQuot σ :=
    hgamQuot_cont.continuousAt.eventually (Ioi_mem_nhds (lt_of_lt_of_le hβ₀_pos hgamQuot_zero))
  have hev_phi : ∀ᶠ σ in nhds (0 : ℝ), phiUpperQuot σ < 0 :=
    hphiQ_cont.continuousAt.eventually (Iio_mem_nhds hphiQ_zero_neg)
  obtain ⟨r0, hr0_pos, hr0_ball⟩ := Metric.eventually_nhds_iff.mp (hev_gam.and hev_phi)
  let σ : ℝ := min (r0 / (2 : ℝ)) ((1 : ℝ) / (2 : ℝ))
  have hσ_pos : 0 < σ := lt_min (half_pos hr0_pos) (by norm_num)
  have hσ_dist : dist σ 0 < r0 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0_pos)
  obtain ⟨hgamQ_pos, hphiQ_neg⟩ := hr0_ball hσ_dist
  -- Verify `(Ah σ, Bh σ) ∈ closedHornFeasible r δ`
  have hAsig_psd : (Asig σ).PosSemidef := by
    have hr_psd : (rankOneOuter v v).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          rankOneOuter_transpose]
      · simp only [star_trivial, dotProduct, Matrix.mulVec, rankOneOuter]
        have hsq_x : (∑ i, x i * ∑ j, (v i * v j) * x j) = (∑ i, x i * v i) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsq_x]; exact sq_nonneg _
    exact hA.add (hr_psd.smul (le_of_lt hσ_pos))
  have hR_orth := skewCubicCayley_orth hE_skew hE_cub (τ σ)
  have hBh_unscaled_psd : (Rmat σ * B * (Rmat σ)ᵀ).PosSemidef := by
    have hc : Rmat σ * B * (Rmat σ)ᵀ = ((Rmat σ)ᵀ)ᵀ * B * (Rmat σ)ᵀ := by simp
    rw [hc]; exact posSemidef_conj_orthogonal hB
  have hAh_psd : (Ah σ).PosSemidef :=
    hAsig_psd.smul (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hBh_psd : (Bh σ).PosSemidef :=
    hBh_unscaled_psd.smul (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have htr_AhBh : Matrix.trace (Ah σ * Ah σ + Bh σ * Bh σ) = 1 := by
    have hsub := congrArg Matrix.trace (hX_sub_Y σ)
    rw [Matrix.trace_sub] at hsub
    have htrY : Matrix.trace Y = 1 := by dsimp [Y]; rw [← hG_diag]; exact htr
    have htr_dG : Matrix.trace (deltaG σ) = 0 := by
      dsimp [deltaG]
      rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
        htrY, smul_eq_mul, smul_eq_mul]
      have htr_rv : Matrix.trace (rankOneOuter v v) = 1 := by
        have h1 := trace_rankOneOuter_mul v (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
        rwa [Matrix.mul_one, Matrix.one_mulVec, hvv] at h1
      have htr_Lc : Matrix.trace (LconjRem σ) = 0 := by
        have hLc_tr := congrArg Matrix.trace (hLconj_eq σ)
        have hsqR : (Rmat σ * B * (Rmat σ)ᵀ) * (Rmat σ * B * (Rmat σ)ᵀ) =
            Rmat σ * (B * B) * (Rmat σ)ᵀ := by
          dsimp [Rmat]
          calc
            _ = skewCubicCayley E (τ σ) * B *
                ((skewCubicCayley E (τ σ))ᵀ * skewCubicCayley E (τ σ)) * B *
                (skewCubicCayley E (τ σ))ᵀ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hR_orth.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hsqR, Matrix.trace_mul_comm (Rmat σ * (B * B)) _, ← Matrix.mul_assoc,
          hR_orth.1, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hLc_tr
        have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
        exact mul_left_cancel₀ hσ_ne (by linarith)
      rw [htr_Lc, htr_rv]; ring
    rw [Matrix.trace_smul, htr_dG, smul_zero, htrY] at hsub
    linarith
  have hgam_AhBh : 1 - (2 : ℝ) * δ ≤ hornChannelGamma (Ah σ) (Bh σ) := by
    have hrel := hgam_rel σ hσ_pos
    have hprod_pos : 0 < σ * gamQuot σ := mul_pos hσ_pos hgamQ_pos
    have hgt : (1 + σ ^ 2) * γ < (1 + σ ^ 2) * hornChannelGamma (Ah σ) (Bh σ) := by linarith
    have h1s : 0 < 1 + σ ^ 2 := by positivity
    have hγ_lt : γ < hornChannelGamma (Ah σ) (Bh σ) :=
      lt_of_mul_lt_mul_left hgt (le_of_lt h1s)
    exact le_trans hgam (le_of_lt hγ_lt)
  have hmem_AhBh : (Ah σ, Bh σ) ∈ closedHornFeasible r δ :=
    ⟨⟨hAh_psd, hBh_psd, htr_AhBh⟩, hgam_AhBh⟩
  -- Compute entropy of `Asig σ * Asig σ` and `Bh σ * Bh σ`
  have hS_Asig_sq :
      vonNeumannEntropy (Asig σ * Asig σ) = vonNeumannEntropy (A * A) + shannonTerm (σ ^ 2) := by
    have hAsq_spec : A * A = UA * Matrix.diagonal (fun m => (evA m) ^ 2) * UAᵀ := by
      conv_lhs => rw [hAspec]
      have hmid : (UA * Matrix.diagonal evA * UAᵀ) * (UA * Matrix.diagonal evA * UAᵀ) =
          UA * (Matrix.diagonal evA * (UAᵀ * UA) * Matrix.diagonal evA) * UAᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hUAt, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      simp_rw [sq]
    have hAsig_spec : Asig σ * Asig σ =
        UA * Matrix.diagonal (fun m => if m = m₀ then σ ^ 2 else (evA m) ^ 2) * UAᵀ := by
      rw [hAsig_sq σ, hAsq_spec, hrank_eq]
      have hdiag_sum : Matrix.diagonal (fun m => (evA m) ^ 2) +
          (σ ^ 2) • Matrix.diagonal (fun m => if m = m₀ then (1 : ℝ) else 0) =
          Matrix.diagonal (fun m => if m = m₀ then σ ^ 2 else (evA m) ^ 2) := by
        ext m n
        by_cases hmn : m = n
        · subst hmn
          by_cases hm : m = m₀
          · subst hm; simp [evA, hm₀]
          · simp [hm]
        · simp [hmn]
      calc
        UA * Matrix.diagonal (fun m => (evA m) ^ 2) * UAᵀ +
            (σ ^ 2) • (UA * Matrix.diagonal (fun m => if m = m₀ then (1 : ℝ) else 0) * UAᵀ)
            = UA * (Matrix.diagonal (fun m => (evA m) ^ 2) +
                (σ ^ 2) • Matrix.diagonal (fun m => if m = m₀ then (1 : ℝ) else 0)) * UAᵀ := by
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = UA * Matrix.diagonal (fun m => if m = m₀ then σ ^ 2 else (evA m) ^ 2) * UAᵀ := by
              rw [hdiag_sum]
    rw [hAsig_spec, vonNeumannEntropy_conj_orthogonal (isHermitian_diagonal_real _) hUAt,
      vonNeumannEntropy_diagonal, hAsq_spec,
      vonNeumannEntropy_conj_orthogonal (isHermitian_diagonal_real _) hUAt,
      vonNeumannEntropy_diagonal]
    have hdiff_sum : (∑ m : Fin (r + 1), shannonTerm (if m = m₀ then σ ^ 2 else (evA m) ^ 2)) -
        (∑ m : Fin (r + 1), shannonTerm ((evA m) ^ 2)) = shannonTerm (σ ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m₀]
      · simp [evA, hm₀, shannonTerm_zero]
      · intro m _ hm; simp [hm]
      · intro h; exact False.elim (h (Finset.mem_univ m₀))
    linarith
  have hsh_sq : shannonTerm (σ ^ 2) = σ * shQuot σ := by
    unfold shannonTerm
    dsimp [shQuot, log2]
    rw [Real.log_pow]
    ring
  have hS_AB_sum :
      vonNeumannEntropy (Ah σ * Ah σ) + vonNeumannEntropy (Bh σ * Bh σ) -
        (vonNeumannEntropy (A * A) + vonNeumannEntropy (B * B)) ≤
      σ * (((-σ) / (1 + σ ^ 2)) * (vonNeumannEntropy (A * A) + vonNeumannEntropy (B * B)) +
        (1 + σ ^ 2)⁻¹ * shQuot σ + σ / log2) := by
    have hsc : (Real.sqrt (1 + σ ^ 2))⁻¹ * (Real.sqrt (1 + σ ^ 2))⁻¹ = (1 + σ ^ 2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hAh_sq : Ah σ * Ah σ = (1 + σ ^ 2)⁻¹ • (Asig σ * Asig σ) := by
      dsimp [Ah]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc]
    have hBh_sq : Bh σ * Bh σ = (1 + σ ^ 2)⁻¹ • (Rmat σ * (B * B) * (Rmat σ)ᵀ) := by
      dsimp [Bh]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc]
      congr 1
      dsimp [Rmat]
      calc
        _ = skewCubicCayley E (τ σ) * B *
            ((skewCubicCayley E (τ σ))ᵀ * skewCubicCayley E (τ σ)) * B *
            (skewCubicCayley E (τ σ))ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hR_orth.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hc_pos : 0 < (1 + σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    have hAsig_sq_psd : (Asig σ * Asig σ).PosSemidef :=
      posSemidef_sq_of_isHermitian hAsig_psd.isHermitian
    have hRB_psd : (Rmat σ * (B * B) * (Rmat σ)ᵀ).PosSemidef := by
      have hc : Rmat σ * (B * B) * (Rmat σ)ᵀ = ((Rmat σ)ᵀ)ᵀ * (B * B) * (Rmat σ)ᵀ := by simp
      rw [hc]; exact posSemidef_conj_orthogonal (posSemidef_sq_of_isHermitian hB.isHermitian)
    rw [hAh_sq, hBh_sq, vonNeumannEntropy_smul_posSemidef hAsig_sq_psd hc_pos,
      vonNeumannEntropy_smul_posSemidef hRB_psd hc_pos,
      vonNeumannEntropy_conj_orthogonal (posSemidef_sq_of_isHermitian hB.isHermitian).isHermitian
        hR_orth.1,
      hS_Asig_sq, hsh_sq]
    have htr_sum : Matrix.trace (Asig σ * Asig σ) +
        Matrix.trace (Rmat σ * (B * B) * (Rmat σ)ᵀ) = 1 + σ ^ 2 := by
      rw [hAsig_sq σ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm (Rmat σ * (B * B)) _, ← Matrix.mul_assoc, hR_orth.1, Matrix.one_mul]
      have htr_rv : Matrix.trace (rankOneOuter v v) = 1 := by
        have h1 := trace_rankOneOuter_mul v (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
        rwa [Matrix.mul_one, Matrix.one_mulVec, hvv] at h1
      rw [Matrix.trace_add] at htr
      rw [htr_rv]
      linarith
    have hlog_inv : Real.log ((1 + σ ^ 2)⁻¹) = -Real.log (1 + σ ^ 2) := Real.log_inv _
    have hlog_le : Real.log (1 + σ ^ 2) ≤ σ ^ 2 := by
      have h := Real.log_le_sub_one_of_pos (x := 1 + σ ^ 2) (by positivity)
      linarith
    have h1s_ne : 1 + σ ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hlog2_ne : log2 ≠ 0 := ne_of_gt hlog2_pos
    change _ ≤ _
    dsimp [log2] at hlog2_pos hlog2_ne ⊢
    rw [hlog_inv]
    have htail_eq :
        -(Matrix.trace (Asig σ * Asig σ) * (1 + σ ^ 2)⁻¹ * (-Real.log (1 + σ ^ 2))) /
            Real.log (2 : ℝ) -
          (Matrix.trace (Rmat σ * (B * B) * (Rmat σ)ᵀ) * (1 + σ ^ 2)⁻¹ *
            (-Real.log (1 + σ ^ 2))) / Real.log (2 : ℝ) =
        Real.log (1 + σ ^ 2) / Real.log (2 : ℝ) := by
      have hnum :
          -(Matrix.trace (Asig σ * Asig σ) * (1 + σ ^ 2)⁻¹ * (-Real.log (1 + σ ^ 2))) -
            (Matrix.trace (Rmat σ * (B * B) * (Rmat σ)ᵀ) * (1 + σ ^ 2)⁻¹ *
              (-Real.log (1 + σ ^ 2))) =
          (Matrix.trace (Asig σ * Asig σ) + Matrix.trace (Rmat σ * (B * B) * (Rmat σ)ᵀ)) *
            (1 + σ ^ 2)⁻¹ * Real.log (1 + σ ^ 2) := by ring
      rw [← sub_div, hnum, htr_sum, mul_inv_cancel₀ h1s_ne, one_mul]
    have hcoeff : ((1 + σ ^ 2)⁻¹ - 1) = σ * ((-σ) / (1 + σ ^ 2)) := by
      field_simp [h1s_ne]; ring
    have halg :
        (1 + σ ^ 2)⁻¹ * (vonNeumannEntropy (A * A) + σ * shQuot σ) -
          (Matrix.trace (Asig σ * Asig σ) * (1 + σ ^ 2)⁻¹ * (-Real.log (1 + σ ^ 2))) /
            Real.log (2 : ℝ) +
          ((1 + σ ^ 2)⁻¹ * vonNeumannEntropy (B * B) -
            (Matrix.trace (Rmat σ * (B * B) * (Rmat σ)ᵀ) * (1 + σ ^ 2)⁻¹ *
              (-Real.log (1 + σ ^ 2))) / Real.log (2 : ℝ)) -
          (vonNeumannEntropy (A * A) + vonNeumannEntropy (B * B)) =
        σ * (((-σ) / (1 + σ ^ 2)) * (vonNeumannEntropy (A * A) + vonNeumannEntropy (B * B)) +
          (1 + σ ^ 2)⁻¹ * shQuot σ) + Real.log (1 + σ ^ 2) / Real.log (2 : ℝ) := by
      linear_combination htail_eq +
        (vonNeumannEntropy (A * A) + vonNeumannEntropy (B * B)) * hcoeff
    rw [halg]
    have hdiv_le : Real.log (1 + σ ^ 2) / Real.log (2 : ℝ) ≤ σ * (σ / Real.log (2 : ℝ)) := by
      have hd := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
      convert hd using 1; ring
    linarith
  -- Apply Klein–Bogoliubov equal-trace lower bound to `X = Ah σ * Ah σ + Bh σ * Bh σ` vs `Y`
  have hX_psd : (Ah σ * Ah σ + Bh σ * Bh σ).PosSemidef :=
    (posSemidef_sq_of_isHermitian hAh_psd.isHermitian).add
      (posSemidef_sq_of_isHermitian hBh_psd.isHermitian)
  have htr_XY : Matrix.trace (Ah σ * Ah σ + Bh σ * Bh σ) = Matrix.trace Y := by
    rw [htr_AhBh]; dsimp [Y]; rw [← hG_diag, htr]
  obtain ⟨hkb_lb, _⟩ := klein_bogoliubov_equal_trace_sandwich hX_psd hY_pd htr_XY
  have hS_G_diff :
      -vonNeumannEntropy (Ah σ * Ah σ + Bh σ * Bh σ) + vonNeumannEntropy Y ≤
        σ * (Matrix.trace (deltaG σ * spectralLogMat hY_pd) / log2 +
          (σ * Matrix.trace (deltaG σ * spectralInvMat hY_pd * deltaG σ)) / log2) := by
    rw [hX_sub_Y σ] at hkb_lb
    have h1 : Matrix.trace ((σ • deltaG σ) * spectralLogMat hY_pd) =
        σ * Matrix.trace (deltaG σ * spectralLogMat hY_pd) := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h2 : Matrix.trace ((σ • deltaG σ) * spectralInvMat hY_pd * (σ • deltaG σ)) =
        σ * (σ * Matrix.trace (deltaG σ * spectralInvMat hY_pd * deltaG σ)) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [h1, h2] at hkb_lb
    dsimp [log2]
    have hrw1 : (σ * Matrix.trace (deltaG σ * spectralLogMat hY_pd)) / Real.log (2 : ℝ) =
        σ * (Matrix.trace (deltaG σ * spectralLogMat hY_pd) / Real.log (2 : ℝ)) := by ring
    have hrw2 : (σ * (σ * Matrix.trace (deltaG σ * spectralInvMat hY_pd * deltaG σ))) /
        Real.log (2 : ℝ) =
        σ * ((σ * Matrix.trace (deltaG σ * spectralInvMat hY_pd * deltaG σ)) /
          Real.log (2 : ℝ)) := by ring
    linarith
  have hphi_diff :
      hornChannelPhi (Ah σ) (Bh σ) - hornChannelPhi A B ≤ σ * phiUpperQuot σ := by
    unfold hornChannelPhi
    have hY_eq : A * A + B * B = Y := hG_diag
    rw [hY_eq]
    dsimp [phiUpperQuot]
    linarith
  have hstrict_lt : hornChannelPhi (Ah σ) (Bh σ) < hornChannelPhi A B := by
    have hneg_prod : σ * phiUpperQuot σ < 0 := mul_neg_of_pos_of_neg hσ_pos hphiQ_neg
    linarith
  have hge := hmin (Ah σ) (Bh σ) hmem_AhBh
  linarith

theorem minimizer_both_posDef_of_pos_diag_sum {r : ℕ} {δ : ℝ}
    {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ} {g : Fin (r + 1) → ℝ}
    (hmem : (A, B) ∈ closedHornFeasible r δ)
    (hmin : ∀ A' B' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      (A', B') ∈ closedHornFeasible r δ → hornChannelPhi A B ≤ hornChannelPhi A' B')
    (hg_pos : ∀ k : Fin (r + 1), 0 < g k)
    (hG_diag : A * A + B * B = Matrix.diagonal g)
    {i₀ j₀ : Fin (r + 1)} (hg_ne : g i₀ ≠ g j₀) (hL_ne : (B * B) i₀ j₀ ≠ 0) :
    A.PosDef ∧ B.PosDef := by
  have hA_pd := minimizer_left_posDef_of_pos_diag_sum hmem hmin hg_pos hG_diag hg_ne hL_ne
  have hsym_pair : ∀ X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      (X, Y) ∈ closedHornFeasible r δ → (Y, X) ∈ closedHornFeasible r δ := by
    rintro X Y ⟨⟨hX, hY, htrXY⟩, hgamXY⟩
    dsimp only at hX hY htrXY hgamXY
    refine ⟨⟨hY, hX, by dsimp only; rw [add_comm (Y * Y) (X * X)]; exact htrXY⟩, ?_⟩
    dsimp only
    unfold hornChannelGamma at hgamXY ⊢
    rwa [Matrix.trace_mul_comm Y X]
  have hsym_phi : ∀ X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      hornChannelPhi Y X = hornChannelPhi X Y := by
    intro X Y; unfold hornChannelPhi; rw [add_comm (Y * Y) (X * X)]; ring
  have hBA_min : ∀ B' A' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      (B', A') ∈ closedHornFeasible r δ → hornChannelPhi B A ≤ hornChannelPhi B' A' := by
    intro B' A' hmem'
    rw [hsym_phi A B, hsym_phi A' B']
    exact hmin A' B' (hsym_pair B' A' hmem')
  have hK_ne : (A * A) i₀ j₀ ≠ 0 := by
    have hij_ne : i₀ ≠ j₀ := fun h => hg_ne (by rw [h])
    have hsum_ij := congrFun (congrFun hG_diag i₀) j₀
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij_ne] at hsum_ij
    intro hA0
    apply hL_ne
    linarith
  have hB_pd := minimizer_left_posDef_of_pos_diag_sum (hsym_pair A B hmem) hBA_min
    hg_pos (by rw [add_comm (B * B) (A * A)]; exact hG_diag) hg_ne hK_ne
  exact ⟨hA_pd, hB_pd⟩

/-! ## Smooth PSD entropy perturbation bound and Schur-complement strict positivity -/

theorem posDef_trace_pos {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]
    {K : Matrix Idx Idx ℝ} (hK : K.PosDef) :
    0 < Matrix.trace K := by
  have htr : Matrix.trace K = ∑ i : Idx, hK.isHermitian.eigenvalues i := by
    simpa using hK.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]
  obtain ⟨i₀⟩ := ‹Nonempty Idx›
  exact lt_of_lt_of_le (hK.eigenvalues_pos i₀)
    (Finset.single_le_sum (fun i _ => le_of_lt (hK.eigenvalues_pos i)) (Finset.mem_univ i₀))

theorem posDef_entropy_perturbation_upper {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    [Nonempty Idx] {K₀ K Δ : Matrix Idx Idx ℝ} {τ : ℝ}
    (hK₀ : K₀.PosDef) (hK : K.PosSemidef) (hK_tr_pos : 0 < Matrix.trace K)
    (hrel : K = K₀ + (τ ^ 2) • Δ) :
    vonNeumannEntropy K - vonNeumannEntropy K₀ ≤
      (τ ^ 2) * ((Matrix.trace Δ / Matrix.trace K₀) * vonNeumannEntropy K₀ -
        Matrix.trace ((Δ - (Matrix.trace Δ / Matrix.trace K₀) • K₀) * spectralLogMat hK₀) /
          Real.log (2 : ℝ) -
        Matrix.trace Δ / Real.log (2 : ℝ)) := by
  have htr₀_pos : 0 < Matrix.trace K₀ := posDef_trace_pos hK₀
  have htr₀_ne : Matrix.trace K₀ ≠ 0 := ne_of_gt htr₀_pos
  set α : ℝ := Matrix.trace K / Matrix.trace K₀
  have hα_pos : 0 < α := div_pos hK_tr_pos htr₀_pos
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  let Kn : Matrix Idx Idx ℝ := α⁻¹ • K
  have hKn_psd : Kn.PosSemidef := hK.smul (le_of_lt (inv_pos.mpr hα_pos))
  have hK_eq : K = α • Kn := by
    dsimp [Kn]; rw [smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
  have hKn_tr : Matrix.trace Kn = Matrix.trace K₀ := by
    dsimp [Kn, α]
    rw [Matrix.trace_smul, smul_eq_mul]
    field_simp [htr₀_ne, ne_of_gt hK_tr_pos]
  obtain ⟨_, hkb_ub⟩ := klein_bogoliubov_equal_trace_sandwich hKn_psd hK₀ hKn_tr
  have hS_Kn : vonNeumannEntropy Kn ≤
      vonNeumannEntropy K₀ -
        Matrix.trace ((Kn - K₀) * spectralLogMat hK₀) / Real.log (2 : ℝ) := by linarith
  have hS_K : vonNeumannEntropy K =
      α * vonNeumannEntropy Kn -
        (Matrix.trace K₀ * α * Real.log α) / Real.log (2 : ℝ) := by
    rw [hK_eq, vonNeumannEntropy_smul_posSemidef hKn_psd hα_pos, hKn_tr]
  have hα_sub : α - 1 = (τ ^ 2) * (Matrix.trace Δ / Matrix.trace K₀) := by
    dsimp [α]
    have htrK : Matrix.trace K = Matrix.trace K₀ + (τ ^ 2) * Matrix.trace Δ := by
      rw [hrel, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [htrK]; field_simp [htr₀_ne]; ring
  have hα_diff_mat : α • (Kn - K₀) = (τ ^ 2) • (Δ - (Matrix.trace Δ / Matrix.trace K₀) • K₀) := by
    rw [smul_sub, ← hK_eq, hrel]
    have h1 : α • K₀ = K₀ + (α - 1) • K₀ := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h1, hα_sub]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hmul_S : α * vonNeumannEntropy Kn ≤
      α * vonNeumannEntropy K₀ -
        (τ ^ 2) * (Matrix.trace ((Δ - (Matrix.trace Δ / Matrix.trace K₀) • K₀) *
          spectralLogMat hK₀) / Real.log (2 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hS_Kn (le_of_lt hα_pos)
    have htr_sc : α * (Matrix.trace ((Kn - K₀) * spectralLogMat hK₀) / Real.log (2 : ℝ)) =
        Matrix.trace ((α • (Kn - K₀)) * spectralLogMat hK₀) / Real.log (2 : ℝ) := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
    rw [mul_sub, htr_sc, hα_diff_mat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hm
    convert hm using 1; ring
  have hlog_bound :
      -((Matrix.trace K₀ * α * Real.log α) / Real.log (2 : ℝ)) ≤
        -((τ ^ 2) * (Matrix.trace Δ / Real.log (2 : ℝ))) := by
    have hinv_log := Real.log_le_sub_one_of_pos (inv_pos.mpr hα_pos)
    rw [Real.log_inv] at hinv_log
    have hmul_α := mul_le_mul_of_nonneg_left hinv_log (le_of_lt hα_pos)
    have hcancel : α * (α⁻¹ - 1) = 1 - α := by field_simp [hα_ne]
    rw [hcancel] at hmul_α
    have hmul_tr := mul_le_mul_of_nonneg_left hmul_α (le_of_lt htr₀_pos)
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hmul_tr (le_of_lt hlog2_pos)
    have h1 : Matrix.trace K₀ * (α * -Real.log α) / Real.log (2 : ℝ) =
        -((Matrix.trace K₀ * α * Real.log α) / Real.log (2 : ℝ)) := by ring
    have h2 : Matrix.trace K₀ * (1 - α) / Real.log (2 : ℝ) =
        -((τ ^ 2) * (Matrix.trace Δ / Real.log (2 : ℝ))) := by
      have h1a : 1 - α = -((τ ^ 2) * (Matrix.trace Δ / Matrix.trace K₀)) := by linarith
      rw [h1a]; field_simp [htr₀_ne, ne_of_gt hlog2_pos]
    rw [h1, h2] at hdiv
    exact hdiv
  rw [hS_K]
  have hα_S0 : α * vonNeumannEntropy K₀ - vonNeumannEntropy K₀ =
      (τ ^ 2) * ((Matrix.trace Δ / Matrix.trace K₀) * vonNeumannEntropy K₀) := by
    calc
      α * vonNeumannEntropy K₀ - vonNeumannEntropy K₀ = (α - 1) * vonNeumannEntropy K₀ := by ring
      _ = (τ ^ 2) * ((Matrix.trace Δ / Matrix.trace K₀) * vonNeumannEntropy K₀) := by
            rw [hα_sub]; ring
  linarith

theorem schur_eigvec_coeff_pos {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {A B : Matrix Idx Idx ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hG : (A * A + B * B).PosDef) {v : Idx → ℝ} {β : ℝ}
    (hvv : dotProduct v v = 1) (hβ : 0 < β)
    (heig : (B * B) *ᵥ v = (β ^ 2) • v) :
    0 < dotProduct v (spectralInvMat hG *ᵥ v) ∧
      β ^ 2 * dotProduct v (spectralInvMat hG *ᵥ v) < 1 := by
  set G := A * A + B * B
  let y : Idx → ℝ := spectralInvMat hG *ᵥ v
  have hGy : G *ᵥ y = v := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, (spectralInvMat_mul_self hG).2, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := by
    intro hv0; rw [hv0, zero_dotProduct] at hvv; norm_num at hvv
  have hy_ne : y ≠ 0 := by
    intro hy0; rw [hy0, Matrix.mulVec_zero] at hGy; exact hv_ne hGy.symm
  have hvy_pos : 0 < dotProduct v y := by
    rw [← hGy]
    have hsym_G : dotProduct (G *ᵥ y) y = dotProduct y (G *ᵥ y) := dotProduct_comm _ _
    rw [hsym_G]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hy_ne
  have hAy_ne : A *ᵥ y ≠ 0 := by
    intro hAy0
    have hquad : dotProduct y (A *ᵥ y) = 0 := by rw [hAy0, dotProduct_zero]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hy_ne
    simp only [star_trivial] at hpos
    linarith
  have hAy_pos : 0 < dotProduct y ((A * A) *ᵥ y) := by
    have hAt : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
    have hquad : dotProduct y ((A * A) *ᵥ y) = dotProduct (A *ᵥ y) (A *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_left, hAt]
    rw [hquad]
    have hex : ∃ i : Idx, (A *ᵥ y) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hAy_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
      (Finset.single_le_sum (f := fun i => (A *ᵥ y) i * (A *ᵥ y) i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ i₀))
  have hBy_lt_vy : dotProduct (B *ᵥ y) (B *ᵥ y) < dotProduct v y := by
    have hBt : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB.isHermitian
    have hBquad : dotProduct y ((B * B) *ᵥ y) = dotProduct (B *ᵥ y) (B *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_left, hBt]
    have hsum : dotProduct y ((A * A) *ᵥ y) + dotProduct y ((B * B) *ᵥ y) = dotProduct v y := by
      rw [← dotProduct_add, ← Matrix.add_mulVec]
      change dotProduct y (G *ᵥ y) = dotProduct v y
      rw [hGy, dotProduct_comm]
    linarith
  set ξ : ℝ := β ^ 2 * dotProduct v y
  have hξ_pos : 0 < ξ := mul_pos (sq_pos_of_pos hβ) hvy_pos
  have hBv_By : dotProduct (B *ᵥ v) (B *ᵥ y) = ξ := by
    have hBt : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB.isHermitian
    calc
      dotProduct (B *ᵥ v) (B *ᵥ y) = dotProduct (Bᵀ *ᵥ (B *ᵥ v)) y :=
        dotProduct_mulVec_left _ _ _
      _ = dotProduct ((B * B) *ᵥ v) y := by
        rw [hBt, Matrix.mulVec_mulVec]
      _ = ξ := by rw [heig, smul_dotProduct, smul_eq_mul]
  have hBv_Bv : dotProduct (B *ᵥ v) (B *ᵥ v) = β ^ 2 := by
    have hBt : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB.isHermitian
    calc
      dotProduct (B *ᵥ v) (B *ᵥ v) = dotProduct v ((B * B) *ᵥ v) := by
        rw [dotProduct_mulVec_left, hBt, Matrix.mulVec_mulVec, dotProduct_comm]
      _ = β ^ 2 := by rw [heig, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  have hcs : ξ ^ 2 / β ^ 2 ≤ dotProduct (B *ᵥ y) (B *ᵥ y) := by
    have hnn : 0 ≤ ∑ i : Idx, ((ξ / β ^ 2) * (B *ᵥ v) i - (B *ᵥ y) i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexp : (∑ i : Idx, ((ξ / β ^ 2) * (B *ᵥ v) i - (B *ᵥ y) i) ^ 2) =
        (ξ / β ^ 2) ^ 2 * dotProduct (B *ᵥ v) (B *ᵥ v) -
          (2 : ℝ) * (ξ / β ^ 2) * dotProduct (B *ᵥ v) (B *ᵥ y) +
          dotProduct (B *ᵥ y) (B *ᵥ y) := by
      simp only [dotProduct]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hexp, hBv_Bv, hBv_By] at hnn
    have hβ_ne : β ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hβ)
    have hsimp : (ξ / β ^ 2) ^ 2 * β ^ 2 - (2 : ℝ) * (ξ / β ^ 2) * ξ = -(ξ ^ 2 / β ^ 2) := by
      field_simp [hβ_ne]; ring
    linarith
  have hlt : ξ ^ 2 / β ^ 2 < ξ / β ^ 2 := by
    have hξ_div : dotProduct v y = ξ / β ^ 2 := by
      dsimp [ξ]; field_simp [ne_of_gt (sq_pos_of_pos hβ)]
    linarith
  have hξ_sq_lt : ξ ^ 2 < ξ := by
    have hm := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hβ)
    have hβ_ne : β ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hβ)
    have h1 : ξ ^ 2 / β ^ 2 * β ^ 2 = ξ ^ 2 := div_mul_cancel₀ _ hβ_ne
    have h2 : ξ / β ^ 2 * β ^ 2 = ξ := div_mul_cancel₀ _ hβ_ne
    rwa [h1, h2] at hm
  refine ⟨hvy_pos, ?_⟩
  nlinarith

/-! ## Block skew-Cayley rank-opening generator on `Idx ⊕ Fin 1` -/

def colMat {Idx : Type} (u : Idx → ℝ) : Matrix Idx (Fin 1) ℝ :=
  fun i _ => u i

def rowMat {Idx : Type} (u : Idx → ℝ) : Matrix (Fin 1) Idx ℝ :=
  fun _ j => u j

@[simp] theorem colMat_transpose {Idx : Type} (u : Idx → ℝ) :
    (colMat u)ᵀ = rowMat u := rfl

@[simp] theorem rowMat_transpose {Idx : Type} (u : Idx → ℝ) :
    (rowMat u)ᵀ = colMat u := rfl

theorem colMat_mul_rowMat {Idx : Type} (u v : Idx → ℝ) :
    colMat u * rowMat v = rankOneOuter u v := by
  ext i j
  simp [colMat, rowMat, rankOneOuter, Matrix.mul_apply]

theorem rowMat_mul_colMat {Idx : Type} [Fintype Idx] (u v : Idx → ℝ) :
    rowMat u * colMat v = Matrix.diagonal (fun _ : Fin 1 => dotProduct u v) := by
  ext i j
  fin_cases i; fin_cases j
  simp [rowMat, colMat, dotProduct, Matrix.mul_apply]

def blockSkew {Idx : Type} (v : Idx → ℝ) : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 (-colMat v) (rowMat v) 0

theorem blockSkew_sq {Idx : Type} [Fintype Idx] {v : Idx → ℝ} (hvv : dotProduct v v = 1) :
    blockSkew v * blockSkew v =
      Matrix.fromBlocks (-rankOneOuter v v) 0 0 (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  unfold blockSkew
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
    neg_zero, colMat_mul_rowMat, rowMat_mul_colMat, hvv, Matrix.diagonal_one]

theorem blockSkew_skew_and_cubic {Idx : Type} [Fintype Idx] {v : Idx → ℝ}
    (hvv : dotProduct v v = 1) :
    (blockSkew v)ᵀ = -blockSkew v ∧
      blockSkew v * blockSkew v * blockSkew v = -blockSkew v := by
  constructor
  · unfold blockSkew
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    simp
  · rw [blockSkew_sq hvv]
    unfold blockSkew
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, neg_zero]
    have hrv : rankOneOuter v v * colMat v = colMat v := by
      ext i j; fin_cases j
      simp only [Matrix.mul_apply, rankOneOuter, colMat]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      have hv1 : (∑ k, v k * v k) = 1 := hvv
      rw [hv1, mul_one]
    rw [hrv]

/-- Explicit block Cayley orthogonal matrix on `Idx ⊕ Fin 1` for arbitrary `z : Idx → ℝ`
(requiring no unit-norm division). -/
noncomputable def cayleyBlockOrth {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (z : Idx → ℝ) : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
  let nz : ℝ := dotProduct z z
  let cz : ℝ := (2 : ℝ) / (1 + nz)
  let dz : ℝ := (1 - nz) / (1 + nz)
  Matrix.fromBlocks ((1 : Matrix Idx Idx ℝ) - cz • rankOneOuter z z) (-cz • colMat z)
    (cz • rowMat z) (Matrix.diagonal (fun _ : Fin 1 => dz))

theorem cayleyBlockOrth_orth {Idx : Type} [Fintype Idx] [DecidableEq Idx] (z : Idx → ℝ) :
    (cayleyBlockOrth z)ᵀ * cayleyBlockOrth z = 1 ∧
      cayleyBlockOrth z * (cayleyBlockOrth z)ᵀ = 1 := by
  set nz : ℝ := dotProduct z z
  have hnz_nn : 0 ≤ nz :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
  have hden : 1 + nz ≠ 0 := ne_of_gt (by linarith)
  set cz : ℝ := (2 : ℝ) / (1 + nz)
  set dz : ℝ := (1 - nz) / (1 + nz)
  have hzz : rankOneOuter z z * rankOneOuter z z = nz • rankOneOuter z z := by
    ext i j
    simp only [Matrix.mul_apply, rankOneOuter, Matrix.smul_apply, smul_eq_mul]
    calc
      (∑ k : Idx, (z i * z k) * (z k * z j))
          = (∑ k : Idx, z k * z k) * (z i * z j) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun k _ => by ring)
      _ = nz * (z i * z j) := rfl
  have hzc : rankOneOuter z z * colMat z = nz • colMat z := by
    ext i j; fin_cases j
    simp only [Matrix.mul_apply, rankOneOuter, colMat, Matrix.smul_apply, smul_eq_mul]
    calc
      (∑ k : Idx, (z i * z k) * z k) = (∑ k : Idx, z k * z k) * z i := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun k _ => by ring)
      _ = nz * z i := rfl
  have hrz : rowMat z * rankOneOuter z z = nz • rowMat z := by
    have ht := congrArg Matrix.transpose hzc
    rwa [Matrix.transpose_mul, rankOneOuter_transpose, colMat_transpose,
      Matrix.transpose_smul, colMat_transpose] at ht
  have hc1 : -(2 : ℝ) * cz + cz ^ 2 * nz + cz ^ 2 = 0 := by
    dsimp [cz]; field_simp [hden]; ring
  have hc2 : -cz + cz ^ 2 * nz + cz * dz = 0 := by
    dsimp [cz, dz]; field_simp [hden]; ring
  have hc3 : cz ^ 2 * nz + dz ^ 2 = 1 := by
    dsimp [cz, dz]; field_simp [hden]; ring
  have hT : (cayleyBlockOrth z)ᵀ =
      Matrix.fromBlocks ((1 : Matrix Idx Idx ℝ) - cz • rankOneOuter z z) (cz • colMat z)
        (-cz • rowMat z) (Matrix.diagonal (fun _ : Fin 1 => dz)) := by
    unfold cayleyBlockOrth
    rw [Matrix.fromBlocks_transpose]
    simp [nz, cz, dz, Matrix.transpose_sub, Matrix.transpose_smul, rankOneOuter_transpose,
      neg_smul]
  have hcheck : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      Matrix.fromBlocks ((1 : Matrix Idx Idx ℝ) - cz • rankOneOuter z z) ((sgn * cz) • colMat z)
          ((-sgn * cz) • rowMat z) (Matrix.diagonal (fun _ : Fin 1 => dz)) *
        Matrix.fromBlocks ((1 : Matrix Idx Idx ℝ) - cz • rankOneOuter z z) ((-sgn * cz) • colMat z)
          ((sgn * cz) • rowMat z) (Matrix.diagonal (fun _ : Fin 1 => dz)) = 1 := by
    intro sgn hsgn
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzz, colMat_mul_rowMat]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (rankOneOuter z z i j) * hc1 +
        (cz ^ 2 * rankOneOuter z z i j) * hsgn
    · simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hzc]
      ext i j; fin_cases j
      simp [colMat, Matrix.mul_diagonal]
      linear_combination (sgn * z i) * hc2
    · simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hrz]
      ext i j; fin_cases i
      simp [rowMat, Matrix.diagonal_mul]
      linear_combination (sgn * z j) * hc2
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, rowMat_mul_colMat,
        Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      change (-sgn * cz * (-sgn * cz)) * nz + dz * dz = 1
      linear_combination hc3 + (cz ^ 2 * nz) * hsgn
  constructor
  · rw [hT]
    simpa [cayleyBlockOrth, nz, cz, dz, neg_smul] using hcheck 1 (by norm_num)
  · rw [hT]
    simpa [cayleyBlockOrth, nz, cz, dz, neg_smul] using hcheck (-1) (by norm_num)

theorem trace_fromBlocks_sum {IdxA IdxB : Type} [Fintype IdxA] [Fintype IdxB]
    (P : Matrix IdxA IdxA ℝ) (Q : Matrix IdxA IdxB ℝ)
    (R : Matrix IdxB IdxA ℝ) (S : Matrix IdxB IdxB ℝ) :
    Matrix.trace (Matrix.fromBlocks P Q R S) = Matrix.trace P + Matrix.trace S := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem fromBlocks_sub_eq {IdxA IdxB : Type}
    (P1 P2 : Matrix IdxA IdxA ℝ) (Q1 Q2 : Matrix IdxA IdxB ℝ)
    (R1 R2 : Matrix IdxB IdxA ℝ) (S1 S2 : Matrix IdxB IdxB ℝ) :
    Matrix.fromBlocks P1 Q1 R1 S1 - Matrix.fromBlocks P2 Q2 R2 S2 =
      Matrix.fromBlocks (P1 - P2) (Q1 - Q2) (R1 - R2) (S1 - S2) := by
  ext x y; cases x <;> cases y <;> rfl

theorem trace_fromBlocks_mul_diagBlocks {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (M11 D11 : Matrix Idx Idx ℝ) (M12 : Matrix Idx (Fin 1) ℝ)
    (M21 : Matrix (Fin 1) Idx ℝ) (m22 d22 : ℝ) :
    Matrix.trace (Matrix.fromBlocks M11 M12 M21 (Matrix.diagonal (fun _ : Fin 1 => m22)) *
      Matrix.fromBlocks D11 0 0 (Matrix.diagonal (fun _ : Fin 1 => d22))) =
      Matrix.trace (M11 * D11) + m22 * d22 := by
  rw [Matrix.fromBlocks_multiply, trace_fromBlocks_sum]
  simp [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

theorem trace_sym_fromBlocks_quad_diagBlocks {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (M11 J11 : Matrix Idx Idx ℝ) (w : Idx → ℝ) (m22 j22 : ℝ) :
    let M := Matrix.fromBlocks M11 (colMat w) (rowMat w)
      (Matrix.diagonal (fun _ : Fin 1 => m22))
    let J := Matrix.fromBlocks J11 0 0 (Matrix.diagonal (fun _ : Fin 1 => j22))
    Matrix.trace (M * J * M) =
      Matrix.trace (M11 * J11 * M11) + dotProduct w (J11 *ᵥ w) +
        j22 * dotProduct w w + j22 * m22 ^ 2 := by
  intro M J
  dsimp [M, J]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, trace_fromBlocks_sum]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  have hcol_diag : colMat w * Matrix.diagonal (fun _ : Fin 1 => j22) = j22 • colMat w := by
    ext i k; fin_cases k; simp [colMat, Matrix.mul_diagonal, mul_comm]
  have htr_top : Matrix.trace (M11 * J11 * M11 +
      (colMat w * Matrix.diagonal (fun _ : Fin 1 => j22)) * rowMat w) =
      Matrix.trace (M11 * J11 * M11) + j22 * dotProduct w w := by
    rw [hcol_diag, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      colMat_mul_rowMat, smul_eq_mul]
    have htr_ww : Matrix.trace (rankOneOuter w w) = dotProduct w w := by
      simpa [Matrix.mul_one, Matrix.one_mulVec] using trace_rankOneOuter_mul w 1
    rw [htr_ww]
  have htr_bot : Matrix.trace (rowMat w * J11 * colMat w +
      Matrix.diagonal (fun _ : Fin 1 => m22) * Matrix.diagonal (fun _ : Fin 1 => j22) *
        Matrix.diagonal (fun _ : Fin 1 => m22)) =
      dotProduct w (J11 *ᵥ w) + j22 * m22 ^ 2 := by
    rw [Matrix.trace_add, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_one]
    have hrJc : Matrix.trace (rowMat w * J11 * colMat w) = dotProduct w (J11 *ᵥ w) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
        rowMat, colMat, dotProduct, Matrix.mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))
    rw [hrJc]; ring
  rw [htr_top, htr_bot]; ring

/-- **Cayley–Schur Rank-Opening Theorem (`exists_rank_opening_strict_decrease`)**.
For every strictly positive-definite feasible square-root pair `(A, B)` on a nonempty finite index
type `Idx` and every `δ ∈ (0, 1 / 2)`, opening one additional orthogonal coordinate in `Idx ⊕ Fin 1`
via a rational Cayley rotation (coupled with a `c₁ τ²` coherence boost when `Γ_ch = 1 - 2 δ`)
strictly increases `Γ_ch` above `1 - 2 δ` while strictly lowering `Φ_ch` below `Φ_ch(A, B)`. -/
private theorem fromBlocks_congr_sym {IdxA IdxB : Type}
    {TL TL' : Matrix IdxA IdxA ℝ} {TR TR' : Matrix IdxA IdxB ℝ}
    {BL BL' : Matrix IdxB IdxA ℝ} {BR BR' : Matrix IdxB IdxB ℝ}
    (hsym : (Matrix.fromBlocks TL TR BL BR)ᵀ = Matrix.fromBlocks TL TR BL BR)
    (hTL : TL = TL') (hTR : TR = TR') (hBL_eq : TR'ᵀ = BL') (hBR : BR = BR') :
    Matrix.fromBlocks TL TR BL BR = Matrix.fromBlocks TL' TR' BL' BR' := by
  have hBL : BL = BL' := by
    rw [← hBL_eq]
    ext k j
    have hs := congrFun (congrFun hsym (Sum.inr k)) (Sum.inl j)
    simpa [hTR] using hs.symm
  rw [hTL, hTR, hBL, hBR]

/-- Coherence-boosted rank-opened family `(At τ, Bt τ)` and `(Aopen τ, Bopen τ)` with smooth
`O(τ²)` square perturbations `dK, dL` and strictly feasible overlap `Γ_ch > 1 - 2 δ` on `(0, rGam)`. -/
private theorem exists_coherence_perturbed_family {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {A B : Matrix Idx Idx ℝ} {δ : ℝ}
    (hpair : IsHornChannelSqrtPair A B)
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ))
    (hgam : 1 - (2 : ℝ) * δ ≤ hornChannelGamma A B)
    (hB_pd : B.PosDef)
    {v : Idx → ℝ} {β : ℝ} (hβ_pos : 0 < β) (hvv : dotProduct v v = 1) (hBv : B *ᵥ v = β • v) :
    ∃ (At Bt dK dL : ℝ → Matrix Idx Idx ℝ) (rGam : ℝ),
      0 < rGam ∧
      Continuous dK ∧
      Continuous dL ∧
      (∀ τ : ℝ, IsHornChannelSqrtPair (At τ) (Bt τ)) ∧
      (∀ τ : ℝ, IsHornChannelSqrtPair
        (Matrix.fromBlocks (At τ) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (cayleyBlockOrth (τ • v) *
          Matrix.fromBlocks (Bt τ) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) *
          (cayleyBlockOrth (τ • v))ᵀ)) ∧
      (∀ τ : ℝ, At τ * At τ = A * A + (τ ^ 2) • dK τ) ∧
      (∀ τ : ℝ, Bt τ * Bt τ = B * B + (τ ^ 2) • dL τ) ∧
      (∀ τ : ℝ, 0 < τ → τ < rGam →
        1 - (2 : ℝ) * δ < hornChannelGamma
          (Matrix.fromBlocks (At τ) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (cayleyBlockOrth (τ • v) *
            Matrix.fromBlocks (Bt τ) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) *
            (cayleyBlockOrth (τ • v))ᵀ)) := by
  rcases hpair with ⟨hA, hB, htr⟩
  set K₀ : Matrix Idx Idx ℝ := A * A
  set L₀ : Matrix Idx Idx ℝ := B * B
  set γ : ℝ := hornChannelGamma A B
  have hγ_le_one : γ ≤ 1 := hornChannelGamma_le_one ⟨hA, hB, htr⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by linarith) hgam
  let c₁ : ℝ := if γ < 1 then ((4 : ℝ) * β * dotProduct v (A *ᵥ v) + 1) / (1 - γ ^ 2) else 0
  have hc₁_nn : 0 ≤ c₁ := by
    dsimp [c₁]
    by_cases hlt1 : γ < 1
    · simp only [hlt1, ↓reduceIte]
      have hvAv_nn : 0 ≤ dotProduct v (A *ᵥ v) := by
        simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
      have hden_pos : 0 < 1 - γ ^ 2 := by nlinarith
      exact div_nonneg (by positivity) (le_of_lt hden_pos)
    · simp [hlt1]
  let tFun : ℝ → ℝ := fun τ => c₁ * τ ^ 2
  let NFun : ℝ → ℝ := fun τ => 1 + (tFun τ) ^ 2 + (2 : ℝ) * (tFun τ) * γ
  have hNFun_pos : ∀ τ : ℝ, 0 < NFun τ := by
    intro τ; dsimp [NFun, tFun]; have : 0 ≤ c₁ * τ ^ 2 := mul_nonneg hc₁_nn (sq_nonneg τ)
    nlinarith
  let scFun : ℝ → ℝ := fun τ => (Real.sqrt (NFun τ))⁻¹
  let At : ℝ → Matrix Idx Idx ℝ := fun τ => scFun τ • (A + tFun τ • B)
  let Bt : ℝ → Matrix Idx Idx ℝ := fun τ => scFun τ • (B + tFun τ • A)
  let Urot : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := fun τ => cayleyBlockOrth (τ • v)
  let Aopen : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
    fun τ => Matrix.fromBlocks (At τ) 0 0 0
  let Bopen : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
    fun τ => Urot τ * Matrix.fromBlocks (Bt τ) 0 0 0 * (Urot τ)ᵀ
  let nRem : ℝ → ℝ := fun τ => c₁ ^ 2 * τ ^ 2 + (2 : ℝ) * c₁ * γ
  have hNFun_eq : ∀ τ : ℝ, NFun τ = 1 + τ ^ 2 * nRem τ := by
    intro τ; dsimp [NFun, tFun, nRem]; ring
  let dK : ℝ → Matrix Idx Idx ℝ := fun τ =>
    (NFun τ)⁻¹ • (c₁ • (A * B + B * A) + (c₁ ^ 2 * τ ^ 2) • L₀ - nRem τ • K₀)
  let dL : ℝ → Matrix Idx Idx ℝ := fun τ =>
    (NFun τ)⁻¹ • (c₁ • (B * A + A * B) + (c₁ ^ 2 * τ ^ 2) • K₀ - nRem τ • L₀)
  have hdK_c : Continuous dK := by
    have ht_c : Continuous tFun := continuous_const.mul (continuous_pow 2)
    have hN_c : Continuous NFun :=
      (continuous_const.add (ht_c.pow 2)).add ((continuous_const.mul ht_c).mul continuous_const)
    have hNinv_c : Continuous (fun τ => (NFun τ)⁻¹) :=
      hN_c.inv₀ (fun τ => ne_of_gt (hNFun_pos τ))
    have hnR_c : Continuous nRem :=
      (continuous_const.mul (continuous_pow 2)).add continuous_const
    exact hNinv_c.smul ((continuous_const.add
      ((continuous_const.mul (continuous_pow 2)).smul continuous_const)).sub
      (hnR_c.smul continuous_const))
  have hdL_c : Continuous dL := by
    have ht_c : Continuous tFun := continuous_const.mul (continuous_pow 2)
    have hN_c : Continuous NFun :=
      (continuous_const.add (ht_c.pow 2)).add ((continuous_const.mul ht_c).mul continuous_const)
    have hNinv_c : Continuous (fun τ => (NFun τ)⁻¹) :=
      hN_c.inv₀ (fun τ => ne_of_gt (hNFun_pos τ))
    have hnR_c : Continuous nRem :=
      (continuous_const.mul (continuous_pow 2)).add continuous_const
    exact hNinv_c.smul ((continuous_const.add
      ((continuous_const.mul (continuous_pow 2)).smul continuous_const)).sub
      (hnR_c.smul continuous_const))
  have hAt_sq : ∀ τ : ℝ, At τ * At τ = K₀ + (τ ^ 2) • dK τ := by
    intro τ
    dsimp [At, dK]
    have hsc : (scFun τ) * (scFun τ) = (NFun τ)⁻¹ := by
      dsimp [scFun]; rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hNFun_pos τ))]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc]
    have hexp : (A + tFun τ • B) * (A + tFun τ • B) =
        K₀ + (τ ^ 2) • (c₁ • (A * B + B * A) + (c₁ ^ 2 * τ ^ 2) • L₀) := by
      dsimp [tFun, K₀, L₀]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp]
    have hN_ne : NFun τ ≠ 0 := ne_of_gt (hNFun_pos τ)
    have hNeq := hNFun_eq τ
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hN_ne]
    rw [hNeq]; ring
  have hBt_sq : ∀ τ : ℝ, Bt τ * Bt τ = L₀ + (τ ^ 2) • dL τ := by
    intro τ
    dsimp [Bt, dL]
    have hsc : (scFun τ) * (scFun τ) = (NFun τ)⁻¹ := by
      dsimp [scFun]; rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hNFun_pos τ))]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc]
    have hexp : (B + tFun τ • A) * (B + tFun τ • A) =
        L₀ + (τ ^ 2) • (c₁ • (B * A + A * B) + (c₁ ^ 2 * τ ^ 2) • K₀) := by
      dsimp [tFun, K₀, L₀]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp]
    have hN_ne : NFun τ ≠ 0 := ne_of_gt (hNFun_pos τ)
    have hNeq := hNFun_eq τ
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hN_ne]
    rw [hNeq]; ring
  have hAtBt_pair : ∀ τ : ℝ, IsHornChannelSqrtPair (At τ) (Bt τ) := by
    intro τ
    have hsc_nn : 0 ≤ scFun τ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have ht_nn : 0 ≤ tFun τ := mul_nonneg hc₁_nn (sq_nonneg τ)
    refine ⟨(hA.add (hB.smul ht_nn)).smul hsc_nn,
      (hB.add (hA.smul ht_nn)).smul hsc_nn, ?_⟩
    rw [hAt_sq τ, hBt_sq τ]
    have hdKL_tr : Matrix.trace (dK τ + dL τ) = 0 := by
      dsimp [dK, dL]
      rw [← smul_add, Matrix.trace_smul, smul_eq_mul]
      have hexp : (c₁ • (A * B + B * A) + (c₁ ^ 2 * τ ^ 2) • L₀ - nRem τ • K₀) +
          (c₁ • (B * A + A * B) + (c₁ ^ 2 * τ ^ 2) • K₀ - nRem τ • L₀) =
          ((2 : ℝ) * c₁) • (A * B + B * A) + (c₁ ^ 2 * τ ^ 2 - nRem τ) • (K₀ + L₀) := by
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hexp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr,
        Matrix.trace_add, Matrix.trace_mul_comm B A, smul_eq_mul, smul_eq_mul]
      dsimp [nRem, γ, hornChannelGamma]
      ring
    have hsum : (K₀ + (τ ^ 2) • dK τ) + (L₀ + (τ ^ 2) • dL τ) =
        (K₀ + L₀) + (τ ^ 2) • (dK τ + dL τ) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsum, Matrix.trace_add, htr, Matrix.trace_smul, hdKL_tr, smul_zero, add_zero]
  have hopen_pair : ∀ τ : ℝ, IsHornChannelSqrtPair (Aopen τ) (Bopen τ) := by
    intro τ
    obtain ⟨hAt_p, hBt_p, htr_t⟩ := hAtBt_pair τ
    obtain ⟨hUtU, _⟩ := cayleyBlockOrth_orth (τ • v)
    have hAop_psd : (Aopen τ).PosSemidef := posSemidef_fromBlocks_zero hAt_p
    have hBop_psd : (Bopen τ).PosSemidef := by
      dsimp [Bopen]
      have hc : Urot τ * Matrix.fromBlocks (Bt τ) 0 0 0 * (Urot τ)ᵀ =
          ((Urot τ)ᵀ)ᵀ * Matrix.fromBlocks (Bt τ) 0 0 0 * (Urot τ)ᵀ := by simp
      rw [hc]; exact posSemidef_conj_orthogonal (posSemidef_fromBlocks_zero hBt_p)
    have hAop_sq : Aopen τ * Aopen τ = Matrix.fromBlocks (At τ * At τ) 0 0 0 := by
      dsimp [Aopen]; rw [Matrix.fromBlocks_multiply]; simp
    have hBop_sq : Bopen τ * Bopen τ =
        Urot τ * Matrix.fromBlocks (Bt τ * Bt τ) 0 0 0 * (Urot τ)ᵀ := by
      dsimp [Bopen]
      calc
        _ = Urot τ * Matrix.fromBlocks (Bt τ) 0 0 0 * ((Urot τ)ᵀ * Urot τ) *
            Matrix.fromBlocks (Bt τ) 0 0 0 * (Urot τ)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Urot τ * (Matrix.fromBlocks (Bt τ) 0 0 0 * Matrix.fromBlocks (Bt τ) 0 0 0) *
            (Urot τ)ᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.fromBlocks_multiply]; simp
    refine ⟨hAop_psd, hBop_psd, ?_⟩
    rw [Matrix.trace_add, hAop_sq, hBop_sq, trace_fromBlocks_sum, Matrix.trace_zero, add_zero,
      Matrix.trace_mul_comm (_ * _) (Urot τ)ᵀ, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      trace_fromBlocks_sum, Matrix.trace_zero, add_zero, ← Matrix.trace_add, htr_t]
  have hUrot_blocks : ∀ τ : ℝ,
      let aU : ℝ := ((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)
      let sU : ℝ := ((2 : ℝ) * τ) / (1 + τ ^ 2)
      let cU : ℝ := (1 - τ ^ 2) / (1 + τ ^ 2)
      Urot τ = Matrix.fromBlocks ((1 : Matrix Idx Idx ℝ) - aU • rankOneOuter v v)
        (-sU • colMat v) (sU • rowMat v) (Matrix.diagonal (fun _ : Fin 1 => cU)) := by
    intro τ aU sU cU
    dsimp [Urot, cayleyBlockOrth]
    have hnv : dotProduct (τ • v) (τ • v) = τ ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul]; ring
    have hro : rankOneOuter (τ • v) (τ • v) = (τ ^ 2) • rankOneOuter v v := by
      ext i j; simp [rankOneOuter]; ring
    have hcm : colMat (τ • v) = τ • colMat v := by ext i k; simp [colMat]
    have hrm : rowMat (τ • v) = τ • rowMat v := by ext k j; simp [rowMat]
    rw [hnv, hro, hcm, hrm, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1; congr 1; dsimp [aU]; ring
    · congr 1; dsimp [sU]; ring
    · congr 1; dsimp [sU]; ring
  have hgam_open_pos : ∃ rGam : ℝ, 0 < rGam ∧
      ∀ τ : ℝ, 0 < τ → τ < rGam → 1 - (2 : ℝ) * δ < hornChannelGamma (Aopen τ) (Bopen τ) := by
    have hgam_formula : ∀ τ : ℝ,
        hornChannelGamma (Aopen τ) (Bopen τ) =
          (2 : ℝ) * Matrix.trace (At τ *
            (((1 : Matrix Idx Idx ℝ) - (((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)) • rankOneOuter v v) *
              Bt τ *
              ((1 : Matrix Idx Idx ℝ) - (((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)) • rankOneOuter v v))) := by
      intro τ
      unfold hornChannelGamma
      dsimp [Aopen, Bopen]
      rw [hUrot_blocks τ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, trace_fromBlocks_sum]
      simp [Matrix.transpose_sub, Matrix.transpose_smul, rankOneOuter_transpose, Matrix.mul_assoc]
    by_cases hγ_lt : γ < 1
    · let bRem : ℝ → Matrix Idx Idx ℝ := fun τ =>
        ((((2 : ℝ) / (1 + τ ^ 2)) ^ 2 * τ ^ 2) •
            (rankOneOuter v v * (B + tFun τ • A) * rankOneOuter v v)) -
          (((2 : ℝ) / (1 + τ ^ 2)) •
            (rankOneOuter v v * (B + tFun τ • A) + (B + tFun τ • A) * rankOneOuter v v))
      have hgam_diff : ∀ τ : ℝ,
          NFun τ * (hornChannelGamma (Aopen τ) (Bopen τ) - γ) =
            (τ ^ 2) * ((2 : ℝ) * c₁ * (1 - γ ^ 2) +
              (2 : ℝ) * Matrix.trace ((A + tFun τ • B) * bRem τ)) := by
        intro τ
        rw [hgam_formula τ]
        dsimp [At, Bt]
        have hsc : (scFun τ) * (scFun τ) = (NFun τ)⁻¹ := by
          dsimp [scFun]; rw [← mul_inv, Real.mul_self_sqrt (le_of_lt (hNFun_pos τ))]
        set P : Matrix Idx Idx ℝ := (1 : Matrix Idx Idx ℝ) -
          (((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)) • rankOneOuter v v
        have hsmul_in : (scFun τ • (A + tFun τ • B)) * (P * (scFun τ • (B + tFun τ • A)) * P) =
            (NFun τ)⁻¹ • ((A + tFun τ • B) * (P * (B + tFun τ • A) * P)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc]
        rw [hsmul_in, Matrix.trace_smul, smul_eq_mul]
        have hN_ne : NFun τ ≠ 0 := ne_of_gt (hNFun_pos τ)
        have hP_exp : P * (B + tFun τ • A) * P = (B + tFun τ • A) + (τ ^ 2) • bRem τ := by
          dsimp [P, bRem]
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hAB_t : (2 : ℝ) * Matrix.trace ((A + tFun τ • B) * (B + tFun τ • A)) -
            NFun τ * γ = (τ ^ 2) * ((2 : ℝ) * c₁ * (1 - γ ^ 2)) := by
          dsimp [NFun, tFun]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
          rw [Matrix.trace_add] at htr
          have hB_tr : Matrix.trace (B * B) = 1 - Matrix.trace (A * A) := by linarith
          have hAB_tr : Matrix.trace (A * B) = γ / (2 : ℝ) := by
            dsimp [γ, hornChannelGamma]; ring
          rw [Matrix.trace_mul_comm B A, hB_tr, hAB_tr]
          ring
        rw [hP_exp, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]
        have hmulN : NFun τ * ((2 : ℝ) * ((NFun τ)⁻¹ *
            (Matrix.trace ((A + tFun τ • B) * (B + tFun τ • A)) +
              τ ^ 2 * Matrix.trace ((A + tFun τ • B) * bRem τ))) - γ) =
            ((2 : ℝ) * Matrix.trace ((A + tFun τ • B) * (B + tFun τ • A)) - NFun τ * γ) +
              (τ ^ 2) * ((2 : ℝ) * Matrix.trace ((A + tFun τ • B) * bRem τ)) := by
          field_simp [hN_ne]; ring
        rw [hmulN, hAB_t]; ring
      let qFn : ℝ → ℝ := fun τ =>
        (2 : ℝ) * c₁ * (1 - γ ^ 2) + (2 : ℝ) * Matrix.trace ((A + tFun τ • B) * bRem τ)
      have htr_c : Continuous (fun M : Matrix Idx Idx ℝ => Matrix.trace M) := by
        unfold Matrix.trace Matrix.diag
        exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
      have hq_cont : Continuous qFn := by
        have ht_c : Continuous tFun := continuous_const.mul (continuous_pow 2)
        have hr_c : Continuous (fun τ : ℝ => (2 : ℝ) / (1 + τ ^ 2)) :=
          continuous_const.div (continuous_const.add (continuous_pow 2))
            (fun x => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)))
        have hBt_c : Continuous (fun τ : ℝ => B + tFun τ • A) :=
          continuous_const.add (ht_c.smul continuous_const)
        have hbRem_c : Continuous bRem := by
          dsimp [bRem]
          exact (((hr_c.pow 2).mul (continuous_pow 2)).smul
              ((continuous_const.mul hBt_c).mul continuous_const)).sub
            (hr_c.smul ((continuous_const.mul hBt_c).add (hBt_c.mul continuous_const)))
        exact continuous_const.add
          (continuous_const.mul (htr_c.comp ((continuous_const.add (ht_c.smul continuous_const)).mul
            hbRem_c)))
      have hq_zero : qFn 0 = (2 : ℝ) := by
        dsimp [qFn, bRem, tFun]
        have h02 : (0 : ℝ) ^ 2 = 0 := by norm_num
        simp only [h02, mul_zero, add_zero, div_one, zero_smul, zero_sub]
        have hc₁_val : c₁ * (1 - γ ^ 2) = (4 : ℝ) * β * dotProduct v (A *ᵥ v) + 1 := by
          dsimp [c₁]; simp only [hγ_lt, ↓reduceIte]
          exact div_mul_cancel₀ _ (ne_of_gt (by nlinarith))
        have htr_b0 : Matrix.trace (A * (-((2 : ℝ) • (rankOneOuter v v * B + B * rankOneOuter v v)))) =
            -((4 : ℝ) * β * dotProduct v (A *ᵥ v)) := by
          rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            Matrix.mul_add, Matrix.trace_add]
          have h1 : Matrix.trace (A * (rankOneOuter v v * B)) = β * dotProduct v (A *ᵥ v) := by
            rw [Matrix.trace_mul_comm A _, Matrix.mul_assoc, trace_rankOneOuter_mul,
              ← Matrix.mulVec_mulVec, dotProduct_mulVec_left]
            have hBt : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB_pd.isHermitian
            rw [hBt, hBv, smul_dotProduct, smul_eq_mul]
          have h2 : Matrix.trace (A * (B * rankOneOuter v v)) = β * dotProduct v (A *ᵥ v) := by
            calc
              Matrix.trace (A * (B * rankOneOuter v v))
                  = Matrix.trace ((A * B) * rankOneOuter v v) := by rw [← Matrix.mul_assoc]
              _ = Matrix.trace (rankOneOuter v v * (A * B)) := Matrix.trace_mul_comm _ _
              _ = dotProduct v ((A * B) *ᵥ v) := trace_rankOneOuter_mul v (A * B)
              _ = β * dotProduct v (A *ᵥ v) := by
                    rw [← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul, dotProduct_smul,
                      smul_eq_mul]
          rw [h1, h2]; ring
        have hrew : (2 : ℝ) * c₁ * (1 - γ ^ 2) = (2 : ℝ) * (c₁ * (1 - γ ^ 2)) := by ring
        rw [hrew, hc₁_val, htr_b0]; ring
      have hev : ∀ᶠ τ in nhds (0 : ℝ), (0 : ℝ) < qFn τ :=
        hq_cont.continuousAt.eventually (Ioi_mem_nhds (by rw [hq_zero]; norm_num))
      obtain ⟨rG, hrG_pos, hrG_ball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨rG, hrG_pos, fun τ hτ_pos hτ_lt => ?_⟩
      have hdist : dist τ 0 < rG := by rwa [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
      have hq_pos : 0 < qFn τ := hrG_ball hdist
      have hdiff := hgam_diff τ
      change NFun τ * (hornChannelGamma (Aopen τ) (Bopen τ) - γ) = (τ ^ 2) * qFn τ at hdiff
      have hrhs_pos : 0 < (τ ^ 2) * qFn τ := mul_pos (sq_pos_of_pos hτ_pos) hq_pos
      rw [← hdiff] at hrhs_pos
      have hsub_pos : 0 < hornChannelGamma (Aopen τ) (Bopen τ) - γ :=
        pos_of_mul_pos_right hrhs_pos (le_of_lt (hNFun_pos τ))
      linarith
    · have hγ_eq_one : γ = 1 := le_antisymm hγ_le_one (le_of_not_gt hγ_lt)
      have hstrict0 : 1 - (2 : ℝ) * δ < hornChannelGamma (Aopen 0) (Bopen 0) := by
        rw [hgam_formula 0]
        have hAt0 : At 0 = A := by dsimp [At, scFun, NFun, tFun, c₁]; simp [hγ_lt]
        have hBt0 : Bt 0 = B := by dsimp [Bt, scFun, NFun, tFun, c₁]; simp [hγ_lt]
        have hP0 : (1 : Matrix Idx Idx ℝ) -
            (((2 : ℝ) * 0 ^ 2) / (1 + 0 ^ 2)) • rankOneOuter v v = 1 := by simp
        rw [hAt0, hBt0, hP0, Matrix.one_mul, Matrix.mul_one]
        change 1 - (2 : ℝ) * δ < γ
        rw [hγ_eq_one]; linarith
      have htr_c : Continuous (fun M : Matrix Idx Idx ℝ => Matrix.trace M) := by
        unfold Matrix.trace Matrix.diag
        exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
      have hgam_cont : Continuous (fun τ : ℝ => hornChannelGamma (Aopen τ) (Bopen τ)) := by
        have hfn : (fun τ : ℝ => hornChannelGamma (Aopen τ) (Bopen τ)) = fun τ =>
            (2 : ℝ) * Matrix.trace (At τ *
              (((1 : Matrix Idx Idx ℝ) - (((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)) • rankOneOuter v v) *
                Bt τ *
                ((1 : Matrix Idx Idx ℝ) - (((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)) • rankOneOuter v v))) :=
          funext hgam_formula
        rw [hfn]
        have ht_c : Continuous tFun := continuous_const.mul (continuous_pow 2)
        have hN_c : Continuous NFun :=
          (continuous_const.add (ht_c.pow 2)).add ((continuous_const.mul ht_c).mul continuous_const)
        have hsc_c : Continuous scFun :=
          (Real.continuous_sqrt.comp hN_c).inv₀ (fun τ => ne_of_gt (Real.sqrt_pos.mpr (hNFun_pos τ)))
        have hAt_c : Continuous At :=
          hsc_c.smul (continuous_const.add (ht_c.smul continuous_const))
        have hBt_c : Continuous Bt :=
          hsc_c.smul (continuous_const.add (ht_c.smul continuous_const))
        have haU_c : Continuous (fun τ : ℝ => ((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)) :=
          (continuous_const.mul (continuous_pow 2)).div
            (continuous_const.add (continuous_pow 2)) (fun _ => ne_of_gt (by positivity))
        have hP_c : Continuous (fun τ : ℝ =>
            (1 : Matrix Idx Idx ℝ) - (((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)) • rankOneOuter v v) :=
          continuous_const.sub (haU_c.smul continuous_const)
        exact continuous_const.mul (htr_c.comp (hAt_c.mul ((hP_c.mul hBt_c).mul hP_c)))
      have hev : ∀ᶠ τ in nhds (0 : ℝ), 1 - (2 : ℝ) * δ < hornChannelGamma (Aopen τ) (Bopen τ) :=
        hgam_cont.continuousAt.eventually (Ioi_mem_nhds hstrict0)
      obtain ⟨rG, hrG_pos, hrG_ball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨rG, hrG_pos, fun τ hτ_pos hτ_lt => ?_⟩
      have hdist : dist τ 0 < rG := by rwa [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
      exact hrG_ball hdist
  obtain ⟨rGam, hrGam_pos, hrGam_ok⟩ := hgam_open_pos
  exact ⟨At, Bt, dK, dL, rGam, hrGam_pos, hdK_c, hdL_c,
    hAtBt_pair, hopen_pair, hAt_sq, hBt_sq, hrGam_ok⟩

/-- Exact `(τ², τ + τ³, τ² + τ⁴)` block decomposition of `Aopen τ * Aopen τ + Bopen τ * Bopen τ`
with continuous remainder families `(mOneRem, wCubRem, mTwoRem)`. -/
private theorem exists_cayley_schur_block_expansion {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {A B : Matrix Idx Idx ℝ} (hL₀_pd : (B * B).PosDef)
    {v : Idx → ℝ} {β : ℝ} (hvv : dotProduct v v = 1)
    (hL₀v_col : (B * B) * colMat v = (β ^ 2) • colMat v)
    {At Bt dK dL : ℝ → Matrix Idx Idx ℝ}
    (hdK_c : Continuous dK) (hdL_c : Continuous dL)
    (hAtBt_pair : ∀ τ : ℝ, IsHornChannelSqrtPair (At τ) (Bt τ))
    (hAt_sq : ∀ τ : ℝ, At τ * At τ = A * A + (τ ^ 2) • dK τ)
    (hBt_sq : ∀ τ : ℝ, Bt τ * Bt τ = B * B + (τ ^ 2) • dL τ) :
    ∃ (mOneRem : ℝ → Matrix Idx Idx ℝ) (wCubRem : ℝ → Idx → ℝ) (mTwoRem : ℝ → ℝ),
      Continuous mOneRem ∧
      Continuous wCubRem ∧
      Continuous mTwoRem ∧
      ∀ τ : ℝ,
        let Aopen : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := Matrix.fromBlocks (At τ) 0 0 0
        let Bopen : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
          cayleyBlockOrth (τ • v) * Matrix.fromBlocks (Bt τ) 0 0 0 * (cayleyBlockOrth (τ • v))ᵀ
        Aopen * Aopen + Bopen * Bopen =
          Matrix.fromBlocks
            ((A * A + B * B) + (τ ^ 2) • mOneRem τ)
            (τ • colMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • colMat (wCubRem τ))
            (τ • rowMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • rowMat (wCubRem τ))
            (Matrix.diagonal (fun _ : Fin 1 => (4 : ℝ) * β ^ 2 * τ ^ 2 + τ ^ 4 * mTwoRem τ)) := by
  let K₀ : Matrix Idx Idx ℝ := A * A
  let L₀ : Matrix Idx Idx ℝ := B * B
  let G : Matrix Idx Idx ℝ := K₀ + L₀
  change L₀.PosDef at hL₀_pd
  change L₀ * colMat v = (β ^ 2) • colMat v at hL₀v_col
  let mOneRem : ℝ → Matrix Idx Idx ℝ := fun τ =>
    let r : ℝ := (2 : ℝ) / (1 + τ ^ 2)
    let P : Matrix Idx Idx ℝ := 1 - (τ ^ 2 * r) • rankOneOuter v v
    dK τ + P * dL τ * P - ((4 : ℝ) * β ^ 2 / (1 + τ ^ 2) ^ 2) • rankOneOuter v v
  let wCubRem : ℝ → Idx → ℝ := fun τ =>
    let r : ℝ := (2 : ℝ) / (1 + τ ^ 2)
    let P : Matrix Idx Idx ℝ := 1 - (τ ^ 2 * r) • rankOneOuter v v
    ((-(6 : ℝ) * β ^ 2 - (2 : ℝ) * β ^ 2 * τ ^ 2) / (1 + τ ^ 2) ^ 2) • v +
      r • (P *ᵥ (dL τ *ᵥ v))
  let mTwoRem : ℝ → ℝ := fun τ =>
    (-((4 : ℝ) * β ^ 2 * ((2 : ℝ) + τ ^ 2))) / (1 + τ ^ 2) ^ 2 +
      ((4 : ℝ) / (1 + τ ^ 2) ^ 2) * dotProduct v (dL τ *ᵥ v)
  have hmv_helper : ∀ {M : ℝ → Matrix Idx Idx ℝ} {u : ℝ → Idx → ℝ},
      Continuous M → Continuous u → Continuous (fun τ : ℝ => M τ *ᵥ u τ) := by
    intro M u hM hu
    exact continuous_pi (fun i => continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp hM)).mul ((continuous_apply j).comp hu)))
  have hdp_helper : ∀ {u w : ℝ → Idx → ℝ},
      Continuous u → Continuous w → Continuous (fun τ : ℝ => dotProduct (u τ) (w τ)) := by
    intro u w hu hw
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hw))
  have hr_c : Continuous (fun τ : ℝ => (2 : ℝ) / (1 + τ ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2))
      (fun _ => ne_of_gt (by positivity))
  have hP_c : Continuous (fun τ : ℝ =>
      (1 : Matrix Idx Idx ℝ) - (τ ^ 2 * ((2 : ℝ) / (1 + τ ^ 2))) • rankOneOuter v v) :=
    continuous_const.sub (((continuous_pow 2).mul hr_c).smul continuous_const)
  have hm1_c : Continuous mOneRem := by
    have hc4 : Continuous (fun τ : ℝ => ((4 : ℝ) * β ^ 2) / (1 + τ ^ 2) ^ 2) :=
      continuous_const.div ((continuous_const.add (continuous_pow 2)).pow 2)
        (fun _ => ne_of_gt (by positivity))
    exact (hdK_c.add ((hP_c.mul hdL_c).mul hP_c)).sub (hc4.smul continuous_const)
  have hw3_c : Continuous wCubRem := by
    have hcf : Continuous (fun τ : ℝ =>
        (-(6 : ℝ) * β ^ 2 - (2 : ℝ) * β ^ 2 * τ ^ 2) / (1 + τ ^ 2) ^ 2) :=
      (continuous_const.sub (continuous_const.mul (continuous_pow 2))).div
        ((continuous_const.add (continuous_pow 2)).pow 2) (fun _ => ne_of_gt (by positivity))
    exact (hcf.smul continuous_const).add
      (hr_c.smul (hmv_helper hP_c (hmv_helper hdL_c continuous_const)))
  have hm2_c : Continuous mTwoRem := by
    have hc1 : Continuous (fun τ : ℝ =>
        (-((4 : ℝ) * β ^ 2 * ((2 : ℝ) + τ ^ 2))) / (1 + τ ^ 2) ^ 2) :=
      ((continuous_const.mul (continuous_const.add (continuous_pow 2))).neg).div
        ((continuous_const.add (continuous_pow 2)).pow 2) (fun _ => ne_of_gt (by positivity))
    have hc2 : Continuous (fun τ : ℝ => (4 : ℝ) / (1 + τ ^ 2) ^ 2) :=
      continuous_const.div ((continuous_const.add (continuous_pow 2)).pow 2)
        (fun _ => ne_of_gt (by positivity))
    exact hc1.add (hc2.mul (hdp_helper continuous_const (hmv_helper hdL_c continuous_const)))
  have hUrot_blocks : ∀ τ : ℝ,
      let aU : ℝ := ((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)
      let sU : ℝ := ((2 : ℝ) * τ) / (1 + τ ^ 2)
      let cU : ℝ := (1 - τ ^ 2) / (1 + τ ^ 2)
      cayleyBlockOrth (τ • v) = Matrix.fromBlocks ((1 : Matrix Idx Idx ℝ) - aU • rankOneOuter v v)
        (-sU • colMat v) (sU • rowMat v) (Matrix.diagonal (fun _ : Fin 1 => cU)) := by
    intro τ aU sU cU
    dsimp [cayleyBlockOrth]
    have hnv : dotProduct (τ • v) (τ • v) = τ ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul]; ring
    have hro : rankOneOuter (τ • v) (τ • v) = (τ ^ 2) • rankOneOuter v v := by
      ext i j; simp [rankOneOuter]; ring
    have hcm : colMat (τ • v) = τ • colMat v := by ext i k; simp [colMat]
    have hrm : rowMat (τ • v) = τ • rowMat v := by ext k j; simp [rowMat]
    rw [hnv, hro, hcm, hrm, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1; congr 1; dsimp [aU]; ring
    · congr 1; dsimp [sU]; ring
    · congr 1; dsimp [sU]; ring
  refine ⟨mOneRem, wCubRem, mTwoRem, hm1_c, hw3_c, hm2_c, fun τ => ?_⟩
  dsimp only
  set Urot : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := cayleyBlockOrth (τ • v)
  set Aopen : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := Matrix.fromBlocks (At τ) 0 0 0
  set Bopen : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
    Urot * Matrix.fromBlocks (Bt τ) 0 0 0 * Urotᵀ
  obtain ⟨hUtU, _⟩ := cayleyBlockOrth_orth (τ • v)
  have hAop_sq : Aopen * Aopen = Matrix.fromBlocks (At τ * At τ) 0 0 0 := by
    dsimp [Aopen]; rw [Matrix.fromBlocks_multiply]; simp
  have hBop_sq : Bopen * Bopen =
      Urot * Matrix.fromBlocks (Bt τ * Bt τ) 0 0 0 * Urotᵀ := by
    dsimp [Bopen]
    calc
      _ = Urot * Matrix.fromBlocks (Bt τ) 0 0 0 * (Urotᵀ * Urot) *
          Matrix.fromBlocks (Bt τ) 0 0 0 * Urotᵀ := by simp only [Matrix.mul_assoc]
      _ = Urot * (Matrix.fromBlocks (Bt τ) 0 0 0 * Matrix.fromBlocks (Bt τ) 0 0 0) *
          Urotᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.fromBlocks_multiply]; simp
  have hX_sym : (Aopen * Aopen + Bopen * Bopen)ᵀ = Aopen * Aopen + Bopen * Bopen := by
    obtain ⟨hAt_p, hBt_p, _⟩ := hAtBt_pair τ
    have hAop_p : Aopen.PosSemidef := posSemidef_fromBlocks_zero hAt_p
    have hBop_p : Bopen.PosSemidef := by
      dsimp [Bopen]
      have hc : Urot * Matrix.fromBlocks (Bt τ) 0 0 0 * Urotᵀ =
          (Urotᵀ)ᵀ * Matrix.fromBlocks (Bt τ) 0 0 0 * Urotᵀ := by simp
      rw [hc]; exact posSemidef_conj_orthogonal (posSemidef_fromBlocks_zero hBt_p)
    have h1 : (Aopen * Aopen)ᵀ = Aopen * Aopen := by
      simpa [Matrix.IsHermitian] using (posSemidef_sq_of_isHermitian hAop_p.isHermitian).isHermitian
    have h2 : (Bopen * Bopen)ᵀ = Bopen * Bopen := by
      simpa [Matrix.IsHermitian] using (posSemidef_sq_of_isHermitian hBop_p.isHermitian).isHermitian
    rw [Matrix.transpose_add, h1, h2]
  generalize hM_def : Aopen * Aopen + Bopen * Bopen = M at hX_sym ⊢
  rw [hAop_sq, hBop_sq, hAt_sq τ, hBt_sq τ] at hM_def
  dsimp [Urot] at hM_def
  rw [hUrot_blocks τ, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add] at hM_def
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hM_def
  rw [← hM_def] at hX_sym ⊢
  have hden : 1 + τ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  set r : ℝ := (2 : ℝ) / (1 + τ ^ 2)
  set aU : ℝ := ((2 : ℝ) * τ ^ 2) / (1 + τ ^ 2)
  set sU : ℝ := ((2 : ℝ) * τ) / (1 + τ ^ 2)
  have haU_eq : aU = τ ^ 2 * r := by dsimp [aU, r]; ring
  have hsU_eq : sU = τ * r := by dsimp [sU, r]; ring
  set P : Matrix Idx Idx ℝ := (1 : Matrix Idx Idx ℝ) - aU • rankOneOuter v v
  have hP_T : Pᵀ = P := by
    dsimp [P]; rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      rankOneOuter_transpose]
  have hPL₀P : P * L₀ * P = L₀ - (sU ^ 2 * β ^ 2) • rankOneOuter v v := by
    dsimp [P]
    have hrv_L₀ : rankOneOuter v v * L₀ = (β ^ 2) • rankOneOuter v v := by
      have hL₀t : L₀ᵀ = L₀ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hL₀_pd.isHermitian
      have hcol : L₀ * rankOneOuter v v = (β ^ 2) • rankOneOuter v v := by
        rw [← colMat_mul_rowMat, ← Matrix.mul_assoc, hL₀v_col, Matrix.smul_mul,
          colMat_mul_rowMat]
      have ht := congrArg Matrix.transpose hcol
      rwa [Matrix.transpose_mul, rankOneOuter_transpose, hL₀t, Matrix.transpose_smul,
        rankOneOuter_transpose] at ht
    have hL₀_rv : L₀ * rankOneOuter v v = (β ^ 2) • rankOneOuter v v := by
      rw [← colMat_mul_rowMat, ← Matrix.mul_assoc, hL₀v_col, Matrix.smul_mul, colMat_mul_rowMat]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hrv_L₀, hL₀_rv, rankOneOuter_mul_self hvv]
    have hsa : -(2 : ℝ) * aU + aU ^ 2 = -(sU ^ 2) := by
      dsimp [aU, sU]; field_simp [hden]; ring
    ext i j; simp [Matrix.sub_apply, Matrix.smul_apply]
    linear_combination (β ^ 2 * rankOneOuter v v i j) * hsa
  have hPL₀_col : P * L₀ * (sU • colMat v) = (sU * (1 - aU) * β ^ 2) • colMat v := by
    dsimp [P]
    have hrv : rankOneOuter v v * colMat v = colMat v := by
      rw [← colMat_mul_rowMat, Matrix.mul_assoc, rowMat_mul_colMat, hvv, Matrix.diagonal_one,
        Matrix.mul_one]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc, hL₀v_col, hrv]
    ext i k; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdL_col : P * ((τ ^ 2) • dL τ) * (sU • colMat v) =
      (τ ^ 3) • colMat (r • (P *ᵥ (dL τ *ᵥ v))) := by
    rw [hsU_eq]
    have hassoc_col : (P * dL τ) * colMat v = colMat (P *ᵥ (dL τ *ᵥ v)) := by
      ext i k; fin_cases k
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, colMat]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hassoc_col]
    ext i k; fin_cases k; simp only [Matrix.smul_apply, colMat, Pi.smul_apply, smul_eq_mul]; ring
  have hlead : sU * (1 - aU) * β ^ 2 =
      τ * ((2 : ℝ) * β ^ 2) +
        (τ ^ 3) * ((-(6 : ℝ) * β ^ 2 - (2 : ℝ) * β ^ 2 * τ ^ 2) / (1 + τ ^ 2) ^ 2) := by
    dsimp [sU, aU]; field_simp [hden]; ring
  have hTR_T : (τ • colMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • colMat (wCubRem τ))ᵀ =
      τ • rowMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • rowMat (wCubRem τ) := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      colMat_transpose, colMat_transpose]
  refine fromBlocks_congr_sym hX_sym ?_ ?_ hTR_T ?_
  · rw [hP_T, Matrix.mul_add, Matrix.add_mul, hPL₀P, Matrix.mul_smul, Matrix.smul_mul]
    dsimp [G, K₀, L₀, mOneRem]
    rw [← haU_eq]
    have hs2 : sU ^ 2 * β ^ 2 = (τ ^ 2) * ((4 : ℝ) * β ^ 2 / (1 + τ ^ 2) ^ 2) := by
      dsimp [sU]; field_simp [hden]; ring
    rw [hs2]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [Matrix.transpose_smul, rowMat_transpose, Matrix.mul_add, Matrix.add_mul,
      hPL₀_col, hlead, hdL_col]
    dsimp [wCubRem]; rw [← haU_eq]
    ext i k; fin_cases k
    simp only [colMat, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · rw [Matrix.transpose_smul, rowMat_transpose, Matrix.mul_add, Matrix.add_mul]
    have h1 : (sU • rowMat v) * L₀ * (sU • colMat v) =
        Matrix.diagonal (fun _ : Fin 1 => sU ^ 2 * β ^ 2) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
        hL₀v_col, rowMat_mul_colMat, hvv]
      ext i k; fin_cases i; fin_cases k; simp [Matrix.diagonal]; ring
    have h2 : (sU • rowMat v) * ((τ ^ 2) • dL τ) * (sU • colMat v) =
        Matrix.diagonal (fun _ : Fin 1 => (τ ^ 4 * ((4 : ℝ) / (1 + τ ^ 2) ^ 2)) *
          dotProduct v (dL τ *ᵥ v)) := by
      have hrdL : (rowMat v * dL τ * colMat v) =
          Matrix.diagonal (fun _ : Fin 1 => dotProduct v (dL τ *ᵥ v)) := by
        ext i k; fin_cases i; fin_cases k
        simp only [Matrix.mul_apply, rowMat, colMat, dotProduct, Matrix.mulVec,
          Matrix.diagonal_apply_eq]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hrdL]
      dsimp [sU]
      ext i k; fin_cases i; fin_cases k
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      field_simp [hden]; ring
    rw [h1, h2]
    ext i k; fin_cases i; fin_cases k
    dsimp [mTwoRem, sU]
    simp only [Matrix.diagonal_apply_eq]
    field_simp [hden]; ring

/-- Schur-complement Cayley congruence decomposition `(Qmat τ)ᵀ * X τ * Qmat τ - Ymat τ` with
exact `(τ², τ³, τ⁴)` block factors and continuous remainders `(remTopLeft, remTopRight, remBotRight)`. -/
private theorem exists_cayley_schur_remainder_decomposition {Idx : Type} [Fintype Idx]
    [DecidableEq Idx] {G : Matrix Idx Idx ℝ} (hG_pd : G.PosDef)
    {v : Idx → ℝ} {β : ℝ}
    {X : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ}
    {mOneRem : ℝ → Matrix Idx Idx ℝ} {wCubRem : ℝ → Idx → ℝ} {mTwoRem : ℝ → ℝ}
    (hm1_c : Continuous mOneRem) (hw3_c : Continuous wCubRem) (hm2_c : Continuous mTwoRem)
    (hX_T : ∀ τ : ℝ, (X τ)ᵀ = X τ)
    (hX_blocks : ∀ τ : ℝ,
      X τ = Matrix.fromBlocks
        (G + (τ ^ 2) • mOneRem τ)
        (τ • colMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • colMat (wCubRem τ))
        (τ • rowMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • rowMat (wCubRem τ))
        (Matrix.diagonal (fun _ : Fin 1 => (4 : ℝ) * β ^ 2 * τ ^ 2 + τ ^ 4 * mTwoRem τ))) :
    let z₀ : Idx → ℝ := (β ^ 2) • (spectralInvMat hG_pd *ᵥ v)
    let cSchur : ℝ := β ^ 2 * (1 - β ^ 2 * dotProduct v (spectralInvMat hG_pd *ᵥ v))
    ∃ (remTopLeft : ℝ → Matrix Idx Idx ℝ) (remTopRight : ℝ → Idx → ℝ) (remBotRight : ℝ → ℝ),
      Continuous remTopLeft ∧
      Continuous remTopRight ∧
      Continuous remBotRight ∧
      ∀ τ : ℝ,
        let Qmat : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := cayleyBlockOrth (τ • z₀)
        let νFun : ℝ := (4 : ℝ) * cSchur * τ ^ 2
        let Ymat : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
          Matrix.fromBlocks ((1 - νFun) • G) 0 0 (Matrix.diagonal (fun _ : Fin 1 => νFun))
        Qmatᵀ * X τ * Qmat - Ymat =
          Matrix.fromBlocks
            ((τ ^ 2) • remTopLeft τ)
            (colMat ((τ ^ 3) • remTopRight τ))
            (rowMat ((τ ^ 3) • remTopRight τ))
            (Matrix.diagonal (fun _ : Fin 1 => (τ ^ 4) * remBotRight τ)) := by
  intro z₀ cSchur
  let vGinvv : ℝ := dotProduct v (spectralInvMat hG_pd *ᵥ v)
  let ξ : ℝ := β ^ 2 * vGinvv
  let nz₀ : ℝ := dotProduct z₀ z₀
  have hnz₀_nn : 0 ≤ nz₀ := Finset.sum_nonneg (fun i _ => mul_self_nonneg (z₀ i))
  have hGz₀ : G * colMat z₀ = (β ^ 2) • colMat v := by
    ext i k; fin_cases k
    have hvec : G *ᵥ z₀ = (β ^ 2) • v := by
      dsimp [z₀]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, (spectralInvMat_mul_self hG_pd).2,
        Matrix.one_mulVec]
    have hi := congrFun hvec i
    simpa [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  have hv_dot_z₀ : dotProduct v z₀ = ξ := by
    dsimp [z₀, ξ, vGinvv]; rw [dotProduct_smul, smul_eq_mul]
  let czQ : ℝ → ℝ := fun τ => (2 : ℝ) / (1 + nz₀ * τ ^ 2)
  let dzQ : ℝ → ℝ := fun τ => (1 - nz₀ * τ ^ 2) / (1 + nz₀ * τ ^ 2)
  let Bq : ℝ → Matrix Idx Idx ℝ := fun τ => czQ τ • rankOneOuter z₀ z₀
  let xpOneRem : ℝ → Idx → ℝ := fun τ =>
    ((-(2 : ℝ) * nz₀ * β ^ 2) / (1 + nz₀ * τ ^ 2)) • v -
      czQ τ • (mOneRem τ *ᵥ z₀) + dzQ τ • wCubRem τ
  let xpTwoQuad : ℝ → ℝ := fun τ =>
    -(2 : ℝ) * β ^ 2 * czQ τ * ξ + (4 : ℝ) * β ^ 2 * dzQ τ +
      τ ^ 2 * (-(czQ τ * dotProduct (wCubRem τ) z₀) + dzQ τ * mTwoRem τ)
  let remTopLeft : ℝ → Matrix Idx Idx ℝ := fun τ =>
    let wv : Idx → ℝ := ((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ
    let Pq : Matrix Idx Idx ℝ := 1 - (τ ^ 2) • Bq τ
    mOneRem τ - Bq τ * (G + (τ ^ 2) • mOneRem τ) -
      (G + (τ ^ 2) • mOneRem τ) * Bq τ +
      (τ ^ 2) • (Bq τ * (G + (τ ^ 2) • mOneRem τ) * Bq τ) +
      czQ τ • (colMat z₀ * rowMat wv * Pq + Pq * colMat wv * rowMat z₀) +
      (τ ^ 2 * (czQ τ) ^ 2 * ((4 : ℝ) * β ^ 2 + τ ^ 2 * mTwoRem τ)) • rankOneOuter z₀ z₀ +
      ((4 : ℝ) * cSchur) • G
  let remTopRight : ℝ → Idx → ℝ := fun τ =>
    ((1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) *ᵥ xpOneRem τ +
      (czQ τ * xpTwoQuad τ) • z₀
  let remBotRight : ℝ → ℝ := fun τ =>
    -(czQ τ * dotProduct z₀ (xpOneRem τ)) +
      ((4 : ℝ) * β ^ 2 * nz₀ * (ξ * ((3 : ℝ) + nz₀ * τ ^ 2) - (4 : ℝ))) /
        (1 + nz₀ * τ ^ 2) ^ 2 +
      dzQ τ * (-(czQ τ * dotProduct (wCubRem τ) z₀) + dzQ τ * mTwoRem τ)
  have hmv_helper : ∀ {M : ℝ → Matrix Idx Idx ℝ} {u : ℝ → Idx → ℝ},
      Continuous M → Continuous u → Continuous (fun τ : ℝ => M τ *ᵥ u τ) := by
    intro M u hM hu
    exact continuous_pi (fun i => continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp hM)).mul ((continuous_apply j).comp hu)))
  have hdp_helper : ∀ {u w : ℝ → Idx → ℝ},
      Continuous u → Continuous w → Continuous (fun τ : ℝ => dotProduct (u τ) (w τ)) := by
    intro u w hu hw
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hw))
  have hdenQ_c : Continuous (fun τ : ℝ => 1 + nz₀ * τ ^ 2) :=
    continuous_const.add (continuous_const.mul (continuous_pow 2))
  have hczQ_c : Continuous czQ :=
    continuous_const.div hdenQ_c (fun _ => ne_of_gt (by nlinarith))
  have hdzQ_c : Continuous dzQ :=
    (continuous_const.sub (continuous_const.mul (continuous_pow 2))).div hdenQ_c
      (fun _ => ne_of_gt (by nlinarith))
  have hBq_c : Continuous Bq := hczQ_c.smul continuous_const
  have hxp1_c : Continuous xpOneRem := by
    have hc0 : Continuous (fun τ : ℝ => (-(2 : ℝ) * nz₀ * β ^ 2) / (1 + nz₀ * τ ^ 2)) :=
      continuous_const.div hdenQ_c (fun _ => ne_of_gt (by nlinarith))
    exact ((hc0.smul continuous_const).sub (hczQ_c.smul (hmv_helper hm1_c continuous_const))).add
      (hdzQ_c.smul hw3_c)
  have hxp2_c : Continuous xpTwoQuad :=
    (((continuous_const.mul hczQ_c).mul continuous_const).add
      (continuous_const.mul hdzQ_c)).add
      ((continuous_pow 2).mul ((hczQ_c.mul (hdp_helper hw3_c continuous_const)).neg.add
        (hdzQ_c.mul hm2_c)))
  have hremTL_c : Continuous remTopLeft := by
    have hwv_c : Continuous (fun τ : ℝ => ((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) :=
      continuous_const.add ((continuous_pow 2).smul hw3_c)
    have hPq_c : Continuous (fun τ : ℝ => (1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) :=
      continuous_const.sub ((continuous_pow 2).smul hBq_c)
    have hGm_c : Continuous (fun τ : ℝ => G + (τ ^ 2) • mOneRem τ) :=
      continuous_const.add ((continuous_pow 2).smul hm1_c)
    have hro_zwv : Continuous (fun τ : ℝ =>
        colMat z₀ * rowMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ)) := by
      have hfn : (fun τ : ℝ => colMat z₀ * rowMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ)) =
          fun τ => rankOneOuter z₀ (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) :=
        funext (fun _ => colMat_mul_rowMat _ _)
      rw [hfn]
      exact continuous_pi (fun i => continuous_pi (fun j =>
        continuous_const.mul ((continuous_apply j).comp hwv_c)))
    have hro_wvz : Continuous (fun τ : ℝ =>
        colMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) * rowMat z₀) := by
      have hfn : (fun τ : ℝ => colMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) * rowMat z₀) =
          fun τ => rankOneOuter (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) z₀ :=
        funext (fun _ => colMat_mul_rowMat _ _)
      rw [hfn]
      exact continuous_pi (fun i => continuous_pi (fun j =>
        ((continuous_apply i).comp hwv_c).mul continuous_const))
    have hmid_c : Continuous (fun τ : ℝ =>
        colMat z₀ * rowMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) *
            ((1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) +
          ((1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) *
            colMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) * rowMat z₀) := by
      have hfn : (fun τ : ℝ =>
          colMat z₀ * rowMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) *
              ((1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) +
            ((1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) *
              colMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) * rowMat z₀) =
          fun τ => (colMat z₀ * rowMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ)) *
              ((1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) +
            ((1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) *
              (colMat (((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ) * rowMat z₀) :=
        funext (fun _ => by simp only [Matrix.mul_assoc])
      rw [hfn]
      exact (hro_zwv.mul hPq_c).add (hPq_c.mul hro_wvz)
    have hsc_c : Continuous (fun τ : ℝ =>
        τ ^ 2 * (czQ τ) ^ 2 * ((4 : ℝ) * β ^ 2 + τ ^ 2 * mTwoRem τ)) :=
      ((continuous_pow 2).mul (hczQ_c.pow 2)).mul
        (continuous_const.add ((continuous_pow 2).mul hm2_c))
    exact ((((((hm1_c.sub (hBq_c.mul hGm_c)).sub (hGm_c.mul hBq_c)).add
      ((continuous_pow 2).smul ((hBq_c.mul hGm_c).mul hBq_c))).add
      (hczQ_c.smul hmid_c)).add (hsc_c.smul continuous_const)).add continuous_const)
  have hremTR_c : Continuous remTopRight := by
    have hPq_c : Continuous (fun τ : ℝ => (1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) :=
      continuous_const.sub ((continuous_pow 2).smul hBq_c)
    exact (hmv_helper hPq_c hxp1_c).add ((hczQ_c.mul hxp2_c).smul continuous_const)
  have hremBR_c : Continuous remBotRight := by
    have hrat_c : Continuous (fun τ : ℝ =>
        ((4 : ℝ) * β ^ 2 * nz₀ * (ξ * ((3 : ℝ) + nz₀ * τ ^ 2) - (4 : ℝ))) /
          (1 + nz₀ * τ ^ 2) ^ 2) :=
      (continuous_const.mul ((continuous_const.mul
        (continuous_const.add (continuous_const.mul (continuous_pow 2)))).sub
        continuous_const)).div
        (hdenQ_c.pow 2) (fun _ => ne_of_gt (sq_pos_of_pos (by nlinarith)))
    exact ((hczQ_c.mul (hdp_helper continuous_const hxp1_c)).neg.add hrat_c).add
      (hdzQ_c.mul ((hczQ_c.mul (hdp_helper hw3_c continuous_const)).neg.add
        (hdzQ_c.mul hm2_c)))
  refine ⟨remTopLeft, remTopRight, remBotRight, hremTL_c, hremTR_c, hremBR_c, fun τ => ?_⟩
  dsimp only
  set Qmat : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := cayleyBlockOrth (τ • z₀)
  set νFun : ℝ := (4 : ℝ) * cSchur * τ ^ 2
  set Ymat : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((1 - νFun) • G) 0 0 (Matrix.diagonal (fun _ : Fin 1 => νFun))
  have hQ_eq : Qmat =
      Matrix.fromBlocks ((1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ)
        (-(τ * czQ τ) • colMat z₀) ((τ * czQ τ) • rowMat z₀)
        (Matrix.diagonal (fun _ : Fin 1 => dzQ τ)) := by
    dsimp [Qmat, cayleyBlockOrth, Bq, czQ, dzQ]
    have hnz_t : dotProduct (τ • z₀) (τ • z₀) = nz₀ * τ ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; dsimp [nz₀]; ring
    have hro : rankOneOuter (τ • z₀) (τ • z₀) = (τ ^ 2) • rankOneOuter z₀ z₀ := by
      ext i j; simp [rankOneOuter]; ring
    have hcm : colMat (τ • z₀) = τ • colMat z₀ := by ext i k; simp [colMat]
    have hrm : rowMat (τ • z₀) = τ • rowMat z₀ := by ext k j; simp [rowMat]
    rw [hnz_t, hro, hcm, hrm, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1; rw [smul_smul]; congr 1; ring
    · congr 1; ring
    · congr 1; ring
  have hBq_T : (Bq τ)ᵀ = Bq τ := by
    ext i j; simp [Bq, rankOneOuter, mul_comm]
  have hdenQ : 1 + nz₀ * τ ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  have hxp1 : (G + (τ ^ 2) • mOneRem τ) * (-(τ * czQ τ) • colMat z₀) +
      (τ • colMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • colMat (wCubRem τ)) *
        Matrix.diagonal (fun _ : Fin 1 => dzQ τ) =
      colMat ((τ ^ 3) • xpOneRem τ) := by
    rw [Matrix.add_mul, Matrix.mul_smul, hGz₀, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul]
    have hcd1 : colMat (((2 : ℝ) * β ^ 2) • v) * Matrix.diagonal (fun _ : Fin 1 => dzQ τ) =
        ((2 : ℝ) * β ^ 2 * dzQ τ) • colMat v := by
      ext i k; fin_cases k; simp [colMat, Matrix.mul_diagonal]; ring
    have hcd2 : colMat (wCubRem τ) * Matrix.diagonal (fun _ : Fin 1 => dzQ τ) =
        dzQ τ • colMat (wCubRem τ) := by
      ext i k; fin_cases k; simp [colMat, Matrix.mul_diagonal, mul_comm]
    have hm1z : mOneRem τ * colMat z₀ = colMat (mOneRem τ *ᵥ z₀) := by
      ext i k; fin_cases k; simp [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [Matrix.smul_mul, Matrix.smul_mul, hcd1, hcd2, hm1z]
    have hcancel : (-(τ * czQ τ)) * β ^ 2 + τ * ((2 : ℝ) * β ^ 2 * dzQ τ) =
        (τ ^ 3) * ((-(2 : ℝ) * nz₀ * β ^ 2) / (1 + nz₀ * τ ^ 2)) := by
      dsimp [czQ, dzQ]; field_simp [hdenQ]; ring
    dsimp [xpOneRem]
    ext i k; fin_cases k
    simp only [Matrix.add_apply, Matrix.smul_apply, colMat, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (v i) * hcancel
  have hxp2 : (τ • rowMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • rowMat (wCubRem τ)) *
        (-(τ * czQ τ) • colMat z₀) +
      Matrix.diagonal (fun _ : Fin 1 => (4 : ℝ) * β ^ 2 * τ ^ 2 + τ ^ 4 * mTwoRem τ) *
        Matrix.diagonal (fun _ : Fin 1 => dzQ τ) =
      Matrix.diagonal (fun _ : Fin 1 => (τ ^ 2) * xpTwoQuad τ) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      rowMat_mul_colMat, rowMat_mul_colMat, Matrix.diagonal_mul_diagonal]
    have hv2z : dotProduct (((2 : ℝ) * β ^ 2) • v) z₀ = (2 : ℝ) * β ^ 2 * ξ := by
      rw [smul_dotProduct, hv_dot_z₀, smul_eq_mul]
    rw [hv2z]
    ext i k; fin_cases i; fin_cases k
    dsimp [xpTwoQuad]
    simp only [Matrix.diagonal_apply_eq]
    ring
  have hLHS_sym : (Qmatᵀ * X τ * Qmat - Ymat)ᵀ = Qmatᵀ * X τ * Qmat - Ymat := by
    have hY_T : Ymatᵀ = Ymat := by
      dsimp [Ymat]
      have hGt : Gᵀ = G := by simpa [Matrix.IsHermitian] using hG_pd.isHermitian
      rw [Matrix.fromBlocks_transpose]
      simp [Matrix.transpose_smul, hGt]
    rw [Matrix.transpose_sub, hY_T, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hX_T τ, Matrix.mul_assoc]
  generalize hM_def : Qmatᵀ * X τ * Qmat - Ymat = M at hLHS_sym ⊢
  conv at hM_def => lhs; lhs; lhs; lhs; rw [hQ_eq]
  conv at hM_def => lhs; lhs; rhs; rw [hQ_eq]
  conv at hM_def => lhs; lhs; lhs; rhs; rw [hX_blocks τ]
  dsimp [Ymat] at hM_def
  rw [Matrix.fromBlocks_transpose, Matrix.mul_assoc, Matrix.fromBlocks_multiply,
    hxp1, hxp2, Matrix.fromBlocks_multiply, fromBlocks_sub_eq] at hM_def
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hBq_T,
    colMat_transpose, rowMat_transpose, Matrix.diagonal_transpose, sub_zero] at hM_def
  rw [← hM_def] at hLHS_sym ⊢
  refine fromBlocks_congr_sym hLHS_sym ?_ ?_ (colMat_transpose _) ?_
  · set wv : Idx → ℝ := ((2 : ℝ) * β ^ 2) • v + (τ ^ 2) • wCubRem τ
    have hcol_wv : τ • colMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • colMat (wCubRem τ) =
        τ • colMat wv := by
      ext i k; fin_cases k; dsimp [wv]; simp [colMat]; ring
    have hrow_wv : τ • rowMat (((2 : ℝ) * β ^ 2) • v) + (τ ^ 3) • rowMat (wCubRem τ) =
        τ • rowMat wv := by
      ext k j; fin_cases k; dsimp [wv]; simp [rowMat]; ring
    rw [hcol_wv, hrow_wv]
    have hbot_z : ((τ * czQ τ) • colMat z₀) *
        ((τ • rowMat wv) * (1 - (τ ^ 2) • Bq τ) +
          Matrix.diagonal (fun _ : Fin 1 => (4 : ℝ) * β ^ 2 * τ ^ 2 + τ ^ 4 * mTwoRem τ) *
            ((τ * czQ τ) • rowMat z₀)) =
        (τ ^ 2) • (czQ τ • (colMat z₀ * rowMat wv * (1 - (τ ^ 2) • Bq τ)) +
          (τ ^ 2 * (czQ τ) ^ 2 * ((4 : ℝ) * β ^ 2 + τ ^ 2 * mTwoRem τ)) •
            rankOneOuter z₀ z₀) := by
      have hdiag_r : Matrix.diagonal (fun _ : Fin 1 =>
          (4 : ℝ) * β ^ 2 * τ ^ 2 + τ ^ 4 * mTwoRem τ) * ((τ * czQ τ) • rowMat z₀) =
          (((4 : ℝ) * β ^ 2 * τ ^ 2 + τ ^ 4 * mTwoRem τ) * (τ * czQ τ)) • rowMat z₀ := by
        ext k j; fin_cases k; simp [rowMat, Matrix.diagonal_mul]; ring
      rw [Matrix.mul_add, hdiag_r]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
        colMat_mul_rowMat]
      ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    rw [hbot_z]
    dsimp [remTopLeft, νFun, cSchur, ξ, vGinvv]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Matrix.mul_assoc, colMat_mul_rowMat]
    rw [Matrix.mul_assoc (Bq τ) (colMat _) (rowMat z₀), colMat_mul_rowMat]
    ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, wv]; ring
  · have h1 : (1 - (τ ^ 2) • Bq τ) * colMat ((τ ^ 3) • xpOneRem τ) =
        colMat ((τ ^ 3) • (((1 : Matrix Idx Idx ℝ) - (τ ^ 2) • Bq τ) *ᵥ xpOneRem τ)) := by
      ext i k; fin_cases k
      simp [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have h2 : ((τ * czQ τ) • colMat z₀) *
        Matrix.diagonal (fun _ : Fin 1 => (τ ^ 2) * xpTwoQuad τ) =
        colMat ((τ ^ 3) • ((czQ τ * xpTwoQuad τ) • z₀)) := by
      ext i k; fin_cases k; simp [colMat, Matrix.mul_diagonal]; ring
    rw [h1, h2]
    dsimp [remTopRight]
    ext i k; fin_cases k; simp [colMat]; ring
  · have h1 : (-(τ * czQ τ) • rowMat z₀) * colMat ((τ ^ 3) • xpOneRem τ) =
        Matrix.diagonal (fun _ : Fin 1 => -(τ ^ 4 * czQ τ * dotProduct z₀ (xpOneRem τ))) := by
      have hsm : colMat ((τ ^ 3) • xpOneRem τ) = (τ ^ 3) • colMat (xpOneRem τ) := by
        ext i k; simp [colMat]
      rw [hsm, Matrix.smul_mul, Matrix.mul_smul, rowMat_mul_colMat]
      ext i k; fin_cases i; fin_cases k; simp [Matrix.diagonal]; ring
    rw [h1, Matrix.diagonal_mul_diagonal]
    ext i k; fin_cases i; fin_cases k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq]
    dsimp [xpTwoQuad, remBotRight, νFun, cSchur, ξ, vGinvv, czQ, dzQ]
    field_simp [hdenQ]; ring

theorem exists_rank_opening_strict_decrease {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    [Nonempty Idx] {A B : Matrix Idx Idx ℝ} {δ : ℝ}
    (hpair : IsHornChannelSqrtPair A B)
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ))
    (hgam : 1 - (2 : ℝ) * δ ≤ hornChannelGamma A B)
    (hA_pd : A.PosDef) (hB_pd : B.PosDef) :
    ∃ A' B' : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ,
      IsHornChannelSqrtPair A' B' ∧
      1 - (2 : ℝ) * δ < hornChannelGamma A' B' ∧
      hornChannelPhi A' B' < hornChannelPhi A B := by
  have htr : Matrix.trace (A * A + B * B) = 1 := hpair.2.2
  set K₀ : Matrix Idx Idx ℝ := A * A
  set L₀ : Matrix Idx Idx ℝ := B * B
  set G : Matrix Idx Idx ℝ := K₀ + L₀
  have hK₀_pd : K₀.PosDef := by
    obtain ⟨_, hUUt, hspec⟩ := isHermitian_spectral_orth hA_pd.isHermitian
    set U : Matrix Idx Idx ℝ := (hA_pd.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
    have hUtU := (isHermitian_spectral_orth hA_pd.isHermitian).1
    have hsq : K₀ = U * Matrix.diagonal (fun i => (hA_pd.isHermitian.eigenvalues i) ^ 2) * Uᵀ := by
      dsimp [K₀]; conv_lhs => rw [hspec]
      have hmid : (U * Matrix.diagonal hA_pd.isHermitian.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal hA_pd.isHermitian.eigenvalues * Uᵀ) =
          U * (Matrix.diagonal hA_pd.isHermitian.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal hA_pd.isHermitian.eigenvalues) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp_rw [sq]
    have hU_orth : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa using hUUt
    have hD_pd : (Matrix.diagonal (fun i => (hA_pd.isHermitian.eigenvalues i) ^ 2)).PosDef :=
      posDef_diagonal_real (fun i => sq_pos_of_pos (hA_pd.eigenvalues_pos i))
    simpa [← hsq] using posDef_conj_orthogonal hU_orth hD_pd
  have hL₀_pd : L₀.PosDef := by
    obtain ⟨_, hUUt, hspec⟩ := isHermitian_spectral_orth hB_pd.isHermitian
    set U : Matrix Idx Idx ℝ := (hB_pd.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
    have hUtU := (isHermitian_spectral_orth hB_pd.isHermitian).1
    have hsq : L₀ = U * Matrix.diagonal (fun i => (hB_pd.isHermitian.eigenvalues i) ^ 2) * Uᵀ := by
      dsimp [L₀]; conv_lhs => rw [hspec]
      have hmid : (U * Matrix.diagonal hB_pd.isHermitian.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal hB_pd.isHermitian.eigenvalues * Uᵀ) =
          U * (Matrix.diagonal hB_pd.isHermitian.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal hB_pd.isHermitian.eigenvalues) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp_rw [sq]
    have hU_orth : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa using hUUt
    have hD_pd : (Matrix.diagonal (fun i => (hB_pd.isHermitian.eigenvalues i) ^ 2)).PosDef :=
      posDef_diagonal_real (fun i => sq_pos_of_pos (hB_pd.eigenvalues_pos i))
    simpa [← hsq] using posDef_conj_orthogonal hU_orth hD_pd
  have hG_pd : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(hK₀_pd.posSemidef.add hL₀_pd.posSemidef).isHermitian, fun x hx => ?_⟩
    simp only [G, Matrix.add_mulVec, dotProduct_add]
    exact add_pos ((Matrix.posDef_iff_dotProduct_mulVec.mp hK₀_pd).2 hx)
      ((Matrix.posDef_iff_dotProduct_mulVec.mp hL₀_pd).2 hx)
  obtain ⟨v, β, hβ_pos, hvv, hBv⟩ :
      ∃ (v : Idx → ℝ) (β : ℝ), 0 < β ∧ dotProduct v v = 1 ∧ B *ᵥ v = β • v := by
    obtain ⟨m₀⟩ := ‹Nonempty Idx›
    obtain ⟨hUBt, _, hBspec⟩ := isHermitian_spectral_orth hB_pd.isHermitian
    let UB : Matrix Idx Idx ℝ := (hB_pd.isHermitian.eigenvectorUnitary : Matrix Idx Idx ℝ)
    let evB : Idx → ℝ := hB_pd.isHermitian.eigenvalues
    refine ⟨fun i => UB i m₀, evB m₀, hB_pd.eigenvalues_pos m₀, ?_, ?_⟩
    · have h1 : (UBᵀ * UB) m₀ m₀ = 1 := by rw [hUBt]; simp
      simpa [dotProduct, Matrix.mul_apply] using h1
    · have hBU : B * UB = UB * Matrix.diagonal evB := by
        have hm := congrArg (fun X => X * UB) hBspec
        rwa [Matrix.mul_assoc (UB * Matrix.diagonal evB) UBᵀ UB, hUBt, Matrix.mul_one] at hm
      ext i
      have hentry := congrFun (congrFun hBU i) m₀
      rw [Matrix.mul_diagonal] at hentry
      simp only [Matrix.mul_apply] at hentry
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hentry
  have hBsq_v : L₀ *ᵥ v = (β ^ 2) • v := by
    dsimp [L₀]
    rw [← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul, hBv, smul_smul, ← sq]
  have hL₀v_col : L₀ * colMat v = (β ^ 2) • colMat v := by
    ext i k; fin_cases k
    have hi := congrFun hBsq_v i
    simpa [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  obtain ⟨_, hξ_lt_one⟩ := schur_eigvec_coeff_pos hA_pd hB_pd hG_pd hvv hβ_pos hBsq_v
  let cSchur : ℝ := β ^ 2 * (1 - β ^ 2 * dotProduct v (spectralInvMat hG_pd *ᵥ v))
  have hcSchur_pos : 0 < cSchur := mul_pos (sq_pos_of_pos hβ_pos) (by linarith)
  obtain ⟨At, Bt, dK, dL, rGam, hrGam_pos, hdK_c, hdL_c,
      hAtBt_pair, hopen_pair, hAt_sq, hBt_sq, hrGam_ok⟩ :=
    exists_coherence_perturbed_family hpair hδ_pos hδ_lt hgam hB_pd hβ_pos hvv hBv
  obtain ⟨mOneRem, wCubRem, mTwoRem, hm1_c, hw3_c, hm2_c, hX_blocks⟩ :=
    exists_cayley_schur_block_expansion hL₀_pd hvv hL₀v_col hdK_c hdL_c
      hAtBt_pair hAt_sq hBt_sq
  let Urot : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := fun τ => cayleyBlockOrth (τ • v)
  let Aopen : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
    fun τ => Matrix.fromBlocks (At τ) 0 0 0
  let Bopen : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
    fun τ => Urot τ * Matrix.fromBlocks (Bt τ) 0 0 0 * (Urot τ)ᵀ
  let X : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ :=
    fun τ => Aopen τ * Aopen τ + Bopen τ * Bopen τ
  have hX_T : ∀ τ : ℝ, (X τ)ᵀ = X τ := by
    intro τ
    have hAop : (Aopen τ).PosSemidef := (hopen_pair τ).1
    have hBop : (Bopen τ).PosSemidef := (hopen_pair τ).2.1
    have h1 : (Aopen τ * Aopen τ)ᵀ = Aopen τ * Aopen τ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (posSemidef_sq_of_isHermitian hAop.isHermitian).isHermitian
    have h2 : (Bopen τ * Bopen τ)ᵀ = Bopen τ * Bopen τ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (posSemidef_sq_of_isHermitian hBop.isHermitian).isHermitian
    dsimp [X]; rw [Matrix.transpose_add, h1, h2]
  obtain ⟨remTopLeft, remTopRight, remBotRight, hremTL_c, hremTR_c, hremBR_c, hQXY_blocks⟩ :=
    exists_cayley_schur_remainder_decomposition hG_pd hm1_c hw3_c hm2_c hX_T hX_blocks
  let z₀ : Idx → ℝ := (β ^ 2) • (spectralInvMat hG_pd *ᵥ v)
  let Qmat : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := fun τ => cayleyBlockOrth (τ • z₀)
  let νFun : ℝ → ℝ := fun τ => (4 : ℝ) * cSchur * τ ^ 2
  let Ymat : ℝ → Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := fun τ =>
    Matrix.fromBlocks ((1 - νFun τ) • G) 0 0 (Matrix.diagonal (fun _ : Fin 1 => νFun τ))
  let log2 : ℝ := Real.log (2 : ℝ)
  have hlog2_pos : 0 < log2 := Real.log_pos (by norm_num)
  let rK : ℝ → ℝ := fun τ =>
    (Matrix.trace (dK τ) / Matrix.trace K₀) * vonNeumannEntropy K₀ -
      Matrix.trace ((dK τ - (Matrix.trace (dK τ) / Matrix.trace K₀) • K₀) *
        spectralLogMat hK₀_pd) / log2 -
      Matrix.trace (dK τ) / log2
  let rL : ℝ → ℝ := fun τ =>
    (Matrix.trace (dL τ) / Matrix.trace L₀) * vonNeumannEntropy L₀ -
      Matrix.trace ((dL τ - (Matrix.trace (dL τ) / Matrix.trace L₀) • L₀) *
        spectralLogMat hL₀_pd) / log2 -
      Matrix.trace (dL τ) / log2
  let tauSqLogNu : ℝ → ℝ := fun τ =>
    ((4 : ℝ) * cSchur)⁻¹ * (νFun τ * Real.log (νFun τ))
  let rG : ℝ → ℝ := fun τ =>
    (4 : ℝ) * cSchur * vonNeumannEntropy G +
      (Real.log (1 - νFun τ) * Matrix.trace (remTopLeft τ) +
        Matrix.trace (remTopLeft τ * spectralLogMat hG_pd) +
        tauSqLogNu τ * remBotRight τ) / log2 +
      (τ ^ 2 * (1 - νFun τ)⁻¹ *
          Matrix.trace (remTopLeft τ * spectralInvMat hG_pd * remTopLeft τ) +
        τ ^ 4 * (1 - νFun τ)⁻¹ *
          dotProduct (remTopRight τ) (spectralInvMat hG_pd *ᵥ remTopRight τ) +
        τ ^ 2 * ((4 : ℝ) * cSchur)⁻¹ * dotProduct (remTopRight τ) (remTopRight τ) +
        τ ^ 4 * ((4 : ℝ) * cSchur)⁻¹ * (remBotRight τ) ^ 2) / log2
  let Rtot : ℝ → ℝ := fun τ => rK τ + rL τ + rG τ
  have htr_c : Continuous (fun M : Matrix Idx Idx ℝ => Matrix.trace M) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (continuous_apply i))
  have hmv_helper : ∀ {M : ℝ → Matrix Idx Idx ℝ} {u : ℝ → Idx → ℝ},
      Continuous M → Continuous u → Continuous (fun τ : ℝ => M τ *ᵥ u τ) := by
    intro M u hM hu
    exact continuous_pi (fun i => continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp ((continuous_apply i).comp hM)).mul ((continuous_apply j).comp hu)))
  have hdp_helper : ∀ {u w : ℝ → Idx → ℝ},
      Continuous u → Continuous w → Continuous (fun τ : ℝ => dotProduct (u τ) (w τ)) := by
    intro u w hu hw
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hw))
  have hRtot_contAt : ContinuousAt Rtot 0 := by
    have htdK : Continuous (fun τ => Matrix.trace (dK τ)) := htr_c.comp hdK_c
    have hrK_c : Continuous rK :=
      ((((htdK.div_const _).mul continuous_const).sub
        ((htr_c.comp ((hdK_c.sub ((htdK.div_const _).smul continuous_const)).mul
          continuous_const)).div_const _)).sub (htdK.div_const _))
    have htdL : Continuous (fun τ => Matrix.trace (dL τ)) := htr_c.comp hdL_c
    have hrL_c : Continuous rL :=
      ((((htdL.div_const _).mul continuous_const).sub
        ((htr_c.comp ((hdL_c.sub ((htdL.div_const _).smul continuous_const)).mul
          continuous_const)).div_const _)).sub (htdL.div_const _))
    have hν_c : Continuous νFun := continuous_const.mul (continuous_pow 2)
    have htsl_c : Continuous tauSqLogNu :=
      continuous_const.mul (Real.continuous_mul_log.comp hν_c)
    have h1mν_ca : ContinuousAt (fun τ => 1 - νFun τ) 0 :=
      (continuous_const.sub hν_c).continuousAt
    have h1mν_ne0 : 1 - νFun 0 ≠ 0 := by simp [νFun]
    have hlog1mν_ca : ContinuousAt (fun τ => Real.log (1 - νFun τ)) 0 :=
      h1mν_ca.log h1mν_ne0
    have hinv1mν_ca : ContinuousAt (fun τ => (1 - νFun τ)⁻¹) 0 :=
      h1mν_ca.inv₀ h1mν_ne0
    have hlin_ca : ContinuousAt (fun τ =>
        (Real.log (1 - νFun τ) * Matrix.trace (remTopLeft τ) +
          Matrix.trace (remTopLeft τ * spectralLogMat hG_pd) +
          tauSqLogNu τ * remBotRight τ) / log2) 0 :=
      (((hlog1mν_ca.mul (htr_c.comp hremTL_c).continuousAt).add
        (htr_c.comp (hremTL_c.mul continuous_const)).continuousAt).add
        (htsl_c.mul hremBR_c).continuousAt).div_const _
    have hq1_ca : ContinuousAt (fun τ =>
        τ ^ 2 * (1 - νFun τ)⁻¹ *
          Matrix.trace (remTopLeft τ * spectralInvMat hG_pd * remTopLeft τ)) 0 :=
      (((continuous_pow 2).continuousAt.mul hinv1mν_ca).mul
        (htr_c.comp ((hremTL_c.mul continuous_const).mul hremTL_c)).continuousAt)
    have hq2_ca : ContinuousAt (fun τ =>
        τ ^ 4 * (1 - νFun τ)⁻¹ *
          dotProduct (remTopRight τ) (spectralInvMat hG_pd *ᵥ remTopRight τ)) 0 :=
      (((continuous_pow 4).continuousAt.mul hinv1mν_ca).mul
        (hdp_helper hremTR_c (hmv_helper continuous_const hremTR_c)).continuousAt)
    have hq3_ca : ContinuousAt (fun τ =>
        τ ^ 2 * ((4 : ℝ) * cSchur)⁻¹ * dotProduct (remTopRight τ) (remTopRight τ)) 0 :=
      (((continuous_pow 2).mul continuous_const).mul (hdp_helper hremTR_c hremTR_c)).continuousAt
    have hq4_ca : ContinuousAt (fun τ =>
        τ ^ 4 * ((4 : ℝ) * cSchur)⁻¹ * (remBotRight τ) ^ 2) 0 :=
      (((continuous_pow 4).mul continuous_const).mul (hremBR_c.pow 2)).continuousAt
    have hrG_ca : ContinuousAt rG 0 :=
      (continuousAt_const.add hlin_ca).add
        ((((hq1_ca.add hq2_ca).add hq3_ca).add hq4_ca).div_const _)
    exact (hrK_c.continuousAt.add hrL_c.continuousAt).add hrG_ca
  obtain ⟨Mbnd, _hMbnd_pos, hR0_lt⟩ : ∃ M : ℝ, 0 < M ∧ Rtot 0 < M :=
    ⟨max (Rtot 0 + 1) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)⟩
  have htrK_ca : ContinuousAt (fun τ : ℝ => Matrix.trace (At τ * At τ)) 0 := by
    have hfn : (fun τ : ℝ => Matrix.trace (At τ * At τ)) =
        fun τ => Matrix.trace (K₀ + (τ ^ 2) • dK τ) :=
      funext (fun τ => congrArg Matrix.trace (hAt_sq τ))
    rw [hfn]
    exact (htr_c.comp (continuous_const.add ((continuous_pow 2).smul hdK_c))).continuousAt
  have htrL_ca : ContinuousAt (fun τ : ℝ => Matrix.trace (Bt τ * Bt τ)) 0 := by
    have hfn : (fun τ : ℝ => Matrix.trace (Bt τ * Bt τ)) =
        fun τ => Matrix.trace (L₀ + (τ ^ 2) • dL τ) :=
      funext (fun τ => congrArg Matrix.trace (hBt_sq τ))
    rw [hfn]
    exact (htr_c.comp (continuous_const.add ((continuous_pow 2).smul hdL_c))).continuousAt
  have htrK0_pos : 0 < Matrix.trace (At 0 * At 0) := by
    rw [hAt_sq 0]; simpa [K₀] using posDef_trace_pos hK₀_pd
  have htrL0_pos : 0 < Matrix.trace (Bt 0 * Bt 0) := by
    rw [hBt_sq 0]; simpa [L₀] using posDef_trace_pos hL₀_pd
  have hev_all : ∀ᶠ τ in nhds (0 : ℝ),
      Rtot τ < Mbnd ∧ 0 < Matrix.trace (At τ * At τ) ∧ 0 < Matrix.trace (Bt τ * Bt τ) :=
    (hRtot_contAt.eventually (Iio_mem_nhds hR0_lt)).and
      ((htrK_ca.eventually (Ioi_mem_nhds htrK0_pos)).and
        (htrL_ca.eventually (Ioi_mem_nhds htrL0_pos)))
  obtain ⟨rCont, hrCont_pos, hrCont_ball⟩ := Metric.eventually_nhds_iff.mp hev_all
  have hc4_pos : 0 < (4 : ℝ) * cSchur := mul_pos (by norm_num : (0 : ℝ) < 4) hcSchur_pos
  have hc8_pos : 0 < (8 : ℝ) * cSchur := mul_pos (by norm_num : (0 : ℝ) < 8) hcSchur_pos
  obtain ⟨nuCap, hnuCap_pos, hnuCap_le_half, hnuCap_le_exp⟩ :
      ∃ nc : ℝ, 0 < nc ∧ nc ≤ (1 : ℝ) / (2 : ℝ) ∧
        nc ≤ Real.exp (-(((Mbnd + 1) * log2) / ((4 : ℝ) * cSchur))) / (2 : ℝ) :=
    ⟨min ((1 : ℝ) / (2 : ℝ))
      (Real.exp (-(((Mbnd + 1) * log2) / ((4 : ℝ) * cSchur))) / (2 : ℝ)),
      lt_min (by norm_num : (0 : ℝ) < (1 : ℝ) / (2 : ℝ)) (half_pos (Real.exp_pos _)),
      min_le_left _ _, min_le_right _ _⟩
  let τ : ℝ :=
    min (min rGam rCont / (2 : ℝ))
      (Real.sqrt (nuCap / ((8 : ℝ) * cSchur)))
  have hτ_pos : 0 < τ :=
    lt_min (half_pos (lt_min hrGam_pos hrCont_pos))
      (Real.sqrt_pos.mpr (div_pos hnuCap_pos hc8_pos))
  have hτ_lt_gam : τ < rGam :=
    lt_of_le_of_lt (min_le_left _ _)
      (lt_of_lt_of_le (half_lt_self (lt_min hrGam_pos hrCont_pos)) (min_le_left _ _))
  have hτ_lt_cont : τ < rCont :=
    lt_of_le_of_lt (min_le_left _ _)
      (lt_of_lt_of_le (half_lt_self (lt_min hrGam_pos hrCont_pos)) (min_le_right _ _))
  have hτ_dist : dist τ 0 < rCont := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
  obtain ⟨hRtot_lt, htrAt_pos, htrBt_pos⟩ := hrCont_ball hτ_dist
  have hν_pos : 0 < νFun τ := mul_pos hc4_pos (sq_pos_of_pos hτ_pos)
  have hν_lt_cap : νFun τ < nuCap := by
    have hτ_le_sq : τ ≤ Real.sqrt (nuCap / ((8 : ℝ) * cSchur)) := min_le_right _ _
    have hsq_le : τ ^ 2 ≤ nuCap / ((8 : ℝ) * cSchur) := by
      have hm := mul_le_mul hτ_le_sq hτ_le_sq (le_of_lt hτ_pos) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt (le_of_lt (div_pos hnuCap_pos hc8_pos))] at hm
      simpa [sq] using hm
    dsimp [νFun]
    have hm := mul_le_mul_of_nonneg_left hsq_le (le_of_lt hc4_pos)
    have hsimp : ((4 : ℝ) * cSchur) * (nuCap / ((8 : ℝ) * cSchur)) = nuCap / (2 : ℝ) := by
      field_simp [ne_of_gt hcSchur_pos]; ring
    rw [hsimp] at hm
    linarith
  have hν_lt_one : νFun τ < 1 :=
    lt_trans hν_lt_cap (lt_of_le_of_lt hnuCap_le_half (by norm_num : (1 : ℝ) / (2 : ℝ) < 1))
  have h1mν_pos : 0 < 1 - νFun τ := by linarith
  have hsh_dom : (τ ^ 2) * (Mbnd + 1) < shannonTerm (νFun τ) := by
    have hν_lt_exp : νFun τ < Real.exp (-(((Mbnd + 1) * log2) / ((4 : ℝ) * cSchur))) := by
      have hcap_le := hnuCap_le_exp
      have hexp_pos := Real.exp_pos (-(((Mbnd + 1) * log2) / ((4 : ℝ) * cSchur)))
      linarith
    have hlog_lt : Real.log (νFun τ) < -(((Mbnd + 1) * log2) / ((4 : ℝ) * cSchur)) := by
      have hl := Real.log_lt_log hν_pos hν_lt_exp
      rwa [Real.log_exp] at hl
    unfold shannonTerm
    change (τ ^ 2) * (Mbnd + 1) < -(νFun τ * Real.log (νFun τ)) / log2
    rw [lt_div_iff₀ hlog2_pos]
    dsimp [νFun]
    have hmul := mul_lt_mul_of_pos_left hlog_lt hν_pos
    dsimp [νFun] at hmul
    have hrhs : ((4 : ℝ) * cSchur * τ ^ 2) * (-(((Mbnd + 1) * log2) / ((4 : ℝ) * cSchur))) =
        -((τ ^ 2) * (Mbnd + 1) * log2) := by
      field_simp [ne_of_gt hcSchur_pos]
    rw [hrhs] at hmul
    linarith
  refine ⟨Aopen τ, Bopen τ, hopen_pair τ, hrGam_ok τ hτ_pos hτ_lt_gam, ?_⟩
  have hS_Aopen : vonNeumannEntropy (Aopen τ * Aopen τ) - vonNeumannEntropy K₀ ≤
      (τ ^ 2) * rK τ := by
    have hAop_sq : Aopen τ * Aopen τ = Matrix.fromBlocks (At τ * At τ) 0 0 0 := by
      dsimp [Aopen]; rw [Matrix.fromBlocks_multiply]; simp
    have hAt_sq_psd : (At τ * At τ).PosSemidef :=
      posSemidef_sq_of_isHermitian (hAtBt_pair τ).1.isHermitian
    have hZ : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by ext a b; simp
    rw [hAop_sq, vonNeumannEntropy_fromBlocks_zero hAt_sq_psd.isHermitian hZ,
      vonNeumannEntropy_zero, add_zero]
    exact posDef_entropy_perturbation_upper hK₀_pd hAt_sq_psd htrAt_pos (hAt_sq τ)
  have hS_Bopen : vonNeumannEntropy (Bopen τ * Bopen τ) - vonNeumannEntropy L₀ ≤
      (τ ^ 2) * rL τ := by
    obtain ⟨hUtU, _⟩ := cayleyBlockOrth_orth (τ • v)
    have hBop_sq : Bopen τ * Bopen τ =
        Urot τ * Matrix.fromBlocks (Bt τ * Bt τ) 0 0 0 * (Urot τ)ᵀ := by
      dsimp [Bopen]
      calc
        _ = Urot τ * Matrix.fromBlocks (Bt τ) 0 0 0 * ((Urot τ)ᵀ * Urot τ) *
            Matrix.fromBlocks (Bt τ) 0 0 0 * (Urot τ)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Urot τ * (Matrix.fromBlocks (Bt τ) 0 0 0 * Matrix.fromBlocks (Bt τ) 0 0 0) *
            (Urot τ)ᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.fromBlocks_multiply]; simp
    have hBt_sq_psd : (Bt τ * Bt τ).PosSemidef :=
      posSemidef_sq_of_isHermitian (hAtBt_pair τ).2.1.isHermitian
    have hZ : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by ext a b; simp
    have hBlk_herm : (Matrix.fromBlocks (Bt τ * Bt τ) 0 0
        (0 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose]
      have hT : (Bt τ * Bt τ)ᵀ = Bt τ * Bt τ := by
        simpa [Matrix.IsHermitian] using hBt_sq_psd.isHermitian
      simp [hT]
    rw [hBop_sq, vonNeumannEntropy_conj_orthogonal hBlk_herm hUtU,
      vonNeumannEntropy_fromBlocks_zero hBt_sq_psd.isHermitian hZ,
      vonNeumannEntropy_zero, add_zero]
    exact posDef_entropy_perturbation_upper hL₀_pd hBt_sq_psd htrBt_pos (hBt_sq τ)
  have hS_Gopen : -vonNeumannEntropy (X τ) + vonNeumannEntropy G ≤
      (τ ^ 2) * rG τ - shannonTerm (νFun τ) := by
    obtain ⟨_, hQQt⟩ := cayleyBlockOrth_orth (τ • z₀)
    obtain ⟨hAop_p, hBop_p, hX_tr1⟩ := hopen_pair τ
    have hX_psd : (X τ).PosSemidef :=
      (posSemidef_sq_of_isHermitian hAop_p.isHermitian).add
        (posSemidef_sq_of_isHermitian hBop_p.isHermitian)
    set Xq : Matrix (Idx ⊕ Fin 1) (Idx ⊕ Fin 1) ℝ := (Qmat τ)ᵀ * X τ * Qmat τ
    have hXq_psd : Xq.PosSemidef := posSemidef_conj_orthogonal hX_psd
    have hQt_orth : ((Qmat τ)ᵀ)ᵀ * (Qmat τ)ᵀ = 1 := by simpa using hQQt
    have hSX_eq : vonNeumannEntropy Xq = vonNeumannEntropy (X τ) :=
      vonNeumannEntropy_conj_orthogonal hX_psd.isHermitian hQt_orth
    have hY_pd : (Ymat τ).PosDef :=
      posDef_fromBlocks_zero (posDef_smul_real hG_pd h1mν_pos)
        (posDef_diagonal_real (fun _ => hν_pos))
    have htr_Xq_Y : Matrix.trace Xq = Matrix.trace (Ymat τ) := by
      have htrXq : Matrix.trace Xq = 1 := by
        dsimp [Xq]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQt, Matrix.one_mul, hX_tr1]
      have htrY : Matrix.trace (Ymat τ) = 1 := by
        dsimp [Ymat]
        rw [trace_fromBlocks_sum, Matrix.trace_smul, Matrix.trace_diagonal, Fin.sum_univ_one,
          htr, smul_eq_mul]
        ring
      rw [htrXq, htrY]
    obtain ⟨hkb_lb, _⟩ := klein_bogoliubov_equal_trace_sandwich hXq_psd hY_pd htr_Xq_Y
    have hlogY : spectralLogMat hY_pd =
        Matrix.fromBlocks (Real.log (1 - νFun τ) • (1 : Matrix Idx Idx ℝ) + spectralLogMat hG_pd)
          0 0 (Matrix.diagonal (fun _ : Fin 1 => Real.log (νFun τ))) :=
      spectralLogMat_fromBlocks_smul hG_pd h1mν_pos hν_pos
    have hinvY : spectralInvMat hY_pd =
        Matrix.fromBlocks ((1 - νFun τ)⁻¹ • spectralInvMat hG_pd)
          0 0 (Matrix.diagonal (fun _ : Fin 1 => (νFun τ)⁻¹)) :=
      spectralInvMat_fromBlocks_smul hG_pd h1mν_pos hν_pos
    have hlin_eq : Matrix.trace ((Xq - Ymat τ) * spectralLogMat hY_pd) =
        (τ ^ 2) * (Real.log (1 - νFun τ) * Matrix.trace (remTopLeft τ) +
          Matrix.trace (remTopLeft τ * spectralLogMat hG_pd) +
          tauSqLogNu τ * remBotRight τ) := by
      dsimp [Xq]
      rw [hQXY_blocks τ, hlogY, trace_fromBlocks_mul_diagBlocks]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add,
        Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
      dsimp [tauSqLogNu, νFun]
      have hcS_ne : (4 : ℝ) * cSchur ≠ 0 := ne_of_gt hc4_pos
      field_simp [hcS_ne]
    have hquad_eq : Matrix.trace ((Xq - Ymat τ) * spectralInvMat hY_pd * (Xq - Ymat τ)) =
        (τ ^ 2) * (τ ^ 2 * (1 - νFun τ)⁻¹ *
            Matrix.trace (remTopLeft τ * spectralInvMat hG_pd * remTopLeft τ) +
          τ ^ 4 * (1 - νFun τ)⁻¹ *
            dotProduct (remTopRight τ) (spectralInvMat hG_pd *ᵥ remTopRight τ) +
          τ ^ 2 * ((4 : ℝ) * cSchur)⁻¹ * dotProduct (remTopRight τ) (remTopRight τ) +
          τ ^ 4 * ((4 : ℝ) * cSchur)⁻¹ * (remBotRight τ) ^ 2) := by
      dsimp [Xq]
      rw [hQXY_blocks τ, hinvY, trace_sym_fromBlocks_quad_diagBlocks]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      dsimp [νFun]
      have hcS_ne : (4 : ℝ) * cSchur ≠ 0 := ne_of_gt hc4_pos
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
      field_simp [hcS_ne, hτ_ne]
    have hSY_lb : (1 - νFun τ) * vonNeumannEntropy G + shannonTerm (νFun τ) ≤
        vonNeumannEntropy (Ymat τ) := by
      dsimp [Ymat]
      rw [vonNeumannEntropy_fromBlocks_zero
          (posDef_smul_real hG_pd h1mν_pos).isHermitian (isHermitian_diagonal_real _),
        vonNeumannEntropy_smul_posSemidef hG_pd.posSemidef h1mν_pos,
        vonNeumannEntropy_diagonal, Fin.sum_univ_one]
      have hlog_neg : Real.log (1 - νFun τ) < 0 :=
        Real.log_neg h1mν_pos (by linarith)
      have hprod_neg : Matrix.trace G * (1 - νFun τ) * Real.log (1 - νFun τ) < 0 := by
        rw [htr, one_mul]
        exact mul_neg_of_pos_of_neg h1mν_pos hlog_neg
      have hdiv_neg : (Matrix.trace G * (1 - νFun τ) * Real.log (1 - νFun τ)) /
          Real.log (2 : ℝ) < 0 :=
        div_neg_of_neg_of_pos hprod_neg hlog2_pos
      linarith
    rw [hlin_eq, hquad_eq, hSX_eq] at hkb_lb
    have hSG_Y : vonNeumannEntropy G - vonNeumannEntropy (Ymat τ) ≤
        (τ ^ 2) * ((4 : ℝ) * cSchur * vonNeumannEntropy G) - shannonTerm (νFun τ) := by
      have hν_SG : νFun τ * vonNeumannEntropy G =
          (τ ^ 2) * ((4 : ℝ) * cSchur * vonNeumannEntropy G) := by dsimp [νFun]; ring
      linarith
    dsimp [rG, log2]
    have hrw_div : ∀ a : ℝ, ((τ ^ 2) * a) / Real.log (2 : ℝ) =
        (τ ^ 2) * (a / Real.log (2 : ℝ)) := fun a => by ring
    rw [hrw_div, hrw_div] at hkb_lb
    linarith
  have hphi_diff : hornChannelPhi (Aopen τ) (Bopen τ) - hornChannelPhi A B ≤
      (τ ^ 2) * Rtot τ - shannonTerm (νFun τ) := by
    unfold hornChannelPhi
    change vonNeumannEntropy (Aopen τ * Aopen τ) + vonNeumannEntropy (Bopen τ * Bopen τ) -
        vonNeumannEntropy (X τ) -
        (vonNeumannEntropy K₀ + vonNeumannEntropy L₀ - vonNeumannEntropy G) ≤ _
    dsimp [Rtot]
    linarith
  have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
  have hmul_R : (τ ^ 2) * Rtot τ < (τ ^ 2) * Mbnd :=
    mul_lt_mul_of_pos_left hRtot_lt hτ2_pos
  linarith

/-! ## Unconditional Infinite Strict Real Orthogonal Horn–Channel Hierarchy -/

/-- **Unconditional Positive-Definiteness and Strict Step Decrease (`hornChannel_step_and_posDef`)**.
By strong induction on the hierarchy level `r ≥ 0`, for every `δ ∈ (0, 1 / 2)`:
1. Every global minimizer `(A*, B*) ∈ closedHornFeasible r δ` attaining `Φ_ch(A*, B*) = κ_ch^{[r]}(δ)`
   is unconditionally strictly positive definite (`A*.PosDef ∧ B*.PosDef`).
2. `κ_ch^{[r + 1]}(δ) < κ_ch^{[r]}(δ)`. -/
theorem hornChannel_step_and_posDef {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ)) (r : ℕ) :
    (∀ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      (A, B) ∈ closedHornFeasible r δ →
      hornChannelPhi A B = hornChannelExponent r δ →
      A.PosDef ∧ B.PosDef) ∧
    hornChannelExponent (r + 1) δ < hornChannelExponent r δ := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hlt_prev : ∀ m : ℕ, m < r → hornChannelExponent r δ < hornChannelExponent m δ := by
      intro m hmr
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmr
      clear hmr
      induction k with
      | zero =>
          simpa using (ih m (Nat.lt_succ_self m)).2
      | succ k ihk =>
          have hmk : m + k + 1 < m + (k + 1) + 1 := by omega
          have hstep := (ih (m + k + 1) hmk).2
          have hprev := ihk (fun j hj => ih j (by omega))
          exact lt_trans hstep hprev
    have hpd_all : ∀ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
        (A, B) ∈ closedHornFeasible r δ →
        hornChannelPhi A B = hornChannelExponent r δ →
        A.PosDef ∧ B.PosDef := by
      intro A B hmem hphi_eq
      obtain ⟨_, _, _, _, hmin_exp⟩ := exists_hornChannel_global_minimizer r hδ_pos hδ_lt
      have hmin : ∀ A' B' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
          (A', B') ∈ closedHornFeasible r δ → hornChannelPhi A B ≤ hornChannelPhi A' B' := by
        intro A' B' hm'; rw [hphi_eq]; exact hmin_exp A' B' hm'
      -- Conjugate `(A, B)` into the eigenbasis `U` of `G = A * A + B * B`
      set G : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := A * A + B * B
      have hG_psd : G.PosSemidef :=
        (posSemidef_sq_of_isHermitian hmem.1.1.isHermitian).add
          (posSemidef_sq_of_isHermitian hmem.1.2.1.isHermitian)
      obtain ⟨hUtU, hUUt, hGspec⟩ := isHermitian_spectral_orth hG_psd.isHermitian
      set U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
        (hG_psd.isHermitian.eigenvectorUnitary : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
      set g : Fin (r + 1) → ℝ := hG_psd.isHermitian.eigenvalues
      have hg_nn : ∀ k : Fin (r + 1), 0 ≤ g k := hG_psd.eigenvalues_nonneg
      obtain ⟨hpairU, hgamU, hphiU⟩ := hornChannel_conj_orthogonal hUtU hUUt hmem.1
      set AU := Uᵀ * A * U
      set BU := Uᵀ * B * U
      have hG_diag : AU * AU + BU * BU = Matrix.diagonal g := by
        dsimp [AU, BU]
        have hmul_U : ∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
            (Uᵀ * X * U) * (Uᵀ * X * U) = Uᵀ * (X * X) * U := by
          intro X
          calc
            (Uᵀ * X * U) * (Uᵀ * X * U) = Uᵀ * X * (U * Uᵀ) * X * U := by
              simp only [Matrix.mul_assoc]
            _ = Uᵀ * (X * X) * U := by rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hmul_U, hmul_U, ← Matrix.add_mul, ← Matrix.mul_add]
        change Uᵀ * G * U = Matrix.diagonal g
        conv_lhs => lhs; rhs; rw [hGspec]
        calc
          Uᵀ * (U * Matrix.diagonal g * Uᵀ) * U
              = (Uᵀ * U) * Matrix.diagonal g * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal g := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
      have hmemU : (AU, BU) ∈ closedHornFeasible r δ :=
        ⟨hpairU, by dsimp only; rw [hgamU]; exact hmem.2⟩
      have hminU : ∀ A' B' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
          (A', B') ∈ closedHornFeasible r δ → hornChannelPhi AU BU ≤ hornChannelPhi A' B' := by
        intro A' B' hm'; rw [hphiU]; exact hmin A' B' hm'
      -- Step I: Every eigenvalue `g k` of `G` is strictly positive (no rank-deficiency in `G`)
      have hg_pos : ∀ k : Fin (r + 1), 0 < g k := by
        intro k₀
        by_contra hnot_pos
        have hgk₀ : g k₀ = 0 := le_antisymm (le_of_not_gt hnot_pos) (hg_nn k₀)
        let P : Fin (r + 1) → Prop := fun k => 0 < g k
        have hsum_g : (∑ k : Fin (r + 1), g k) = 1 := by
          have htrU := hpairU.2.2
          rwa [hG_diag, Matrix.trace_diagonal] at htrU
        have hpos_nonempty : ∃ k₁ : Fin (r + 1), P k₁ := by
          by_contra hall0
          push Not at hall0
          have hall_eq : ∀ k, g k = 0 := fun k => le_antisymm (le_of_not_gt (hall0 k)) (hg_nn k)
          simp [hall_eq] at hsum_g
        obtain ⟨k₁, hk₁⟩ := hpos_nonempty
        let IdxPos := {k : Fin (r + 1) // P k}
        let IdxZero := {k : Fin (r + 1) // ¬ P k}
        have hcard_sum : Fintype.card IdxPos + Fintype.card IdxZero = r + 1 := by
          have hc := Fintype.card_congr (Equiv.sumCompl P)
          rwa [Fintype.card_sum, Fintype.card_fin] at hc
        have hcard_pos_ge : 1 ≤ Fintype.card IdxPos :=
          Fintype.card_pos_iff.mpr ⟨⟨k₁, hk₁⟩⟩
        have hcard_zero_ge : 1 ≤ Fintype.card IdxZero :=
          Fintype.card_pos_iff.mpr ⟨⟨k₀, hnot_pos⟩⟩
        let m : ℕ := Fintype.card IdxPos - 1
        have hcard_eq_m : Fintype.card IdxPos = m + 1 := by omega
        have hmr : m < r := by omega
        -- Every entry of `AU` and `BU` touching `IdxZero` vanishes
        have hzero_row : ∀ (k : Fin (r + 1)), ¬ P k →
            ∀ j : Fin (r + 1), AU k j = 0 ∧ AU j k = 0 ∧ BU k j = 0 ∧ BU j k = 0 := by
          intro k hk j
          have hgk : g k = 0 := le_antisymm (le_of_not_gt hk) (hg_nn k)
          have hdiag_k := congrFun (congrFun hG_diag k) k
          simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, hgk] at hdiag_k
          have hAUt : AUᵀ = AU := by simpa [Matrix.IsHermitian] using hpairU.1.isHermitian
          have hBUt : BUᵀ = BU := by simpa [Matrix.IsHermitian] using hpairU.2.1.isHermitian
          have hAsq_k : (AU * AU) k k = ∑ l, (AU k l) ^ 2 := by
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [← Matrix.transpose_apply AU l k, hAUt, sq]
          have hBsq_k : (BU * BU) k k = ∑ l, (BU k l) ^ 2 := by
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [← Matrix.transpose_apply BU l k, hBUt, sq]
          have hAsq_nn : 0 ≤ (AU * AU) k k := by
            rw [hAsq_k]; exact Finset.sum_nonneg (fun l _ => sq_nonneg _)
          have hBsq_nn : 0 ≤ (BU * BU) k k := by
            rw [hBsq_k]; exact Finset.sum_nonneg (fun l _ => sq_nonneg _)
          have hAj_sq : (AU k j) ^ 2 ≤ (AU * AU) k k := by
            rw [hAsq_k]; exact Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ j)
          have hBj_sq : (BU k j) ^ 2 ≤ (BU * BU) k k := by
            rw [hBsq_k]; exact Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ j)
          have hAkj : AU k j = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
          have hBkj : BU k j = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
          have hAjk : AU j k = 0 := by rw [← Matrix.transpose_apply AU k j, hAUt, hAkj]
          have hBjk : BU j k = 0 := by rw [← Matrix.transpose_apply BU k j, hBUt, hBkj]
          exact ⟨hAkj, hAjk, hBkj, hBjk⟩
        -- Extract `(Apos, Bpos)` on `IdxPos` and reindex to `Fin (m + 1)`
        let eSplit : IdxPos ⊕ IdxZero ≃ Fin (r + 1) := Equiv.sumCompl P
        let Apos : Matrix IdxPos IdxPos ℝ := fun i j => AU i.1 j.1
        let Bpos : Matrix IdxPos IdxPos ℝ := fun i j => BU i.1 j.1
        have hAU_re : Matrix.reindex eSplit.symm eSplit.symm AU =
            Matrix.fromBlocks Apos 0 0 0 := by
          ext x y
          rcases x with i | i <;> rcases y with j | j
          · rfl
          · exact (hzero_row j.1 j.2 i.1).2.1
          · exact (hzero_row i.1 i.2 j.1).1
          · exact (hzero_row i.1 i.2 j.1).1
        have hBU_re : Matrix.reindex eSplit.symm eSplit.symm BU =
            Matrix.fromBlocks Bpos 0 0 0 := by
          ext x y
          rcases x with i | i <;> rcases y with j | j
          · rfl
          · exact (hzero_row j.1 j.2 i.1).2.2.2
          · exact (hzero_row i.1 i.2 j.1).2.2.1
          · exact (hzero_row i.1 i.2 j.1).2.2.1
        have hApos_psd : Apos.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun x => ?_⟩
          · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
            ext i j
            have hAUt : AUᵀ = AU := by simpa [Matrix.IsHermitian] using hpairU.1.isHermitian
            exact congrFun (congrFun hAUt i.1) j.1
          · let xExt : Fin (r + 1) → ℝ := fun k => if hk : P k then x ⟨k, hk⟩ else 0
            have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpairU.1).2 xExt
            convert h using 1
            simp only [star_trivial, dotProduct, Matrix.mulVec]
            have hre := Equiv.sum_comp eSplit
              (fun k => xExt k * ∑ l, AU k l * xExt l)
            rw [← hre, Fintype.sum_sum_type]
            have hz2 : (∑ z : IdxZero, xExt (eSplit (Sum.inr z)) *
                ∑ l, AU (eSplit (Sum.inr z)) l * xExt l) = 0 :=
              Finset.sum_eq_zero (fun z _ => by
                have hxz : xExt z.1 = 0 := by simp [xExt, z.2]
                exact mul_eq_zero_of_left hxz _)
            rw [hz2, add_zero]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hxi : xExt (eSplit (Sum.inl i)) = x i := by
              change xExt i.1 = x i; simp [xExt, i.2]
            rw [hxi]; congr 1
            have hre2 := Equiv.sum_comp eSplit (fun l => AU (eSplit (Sum.inl i)) l * xExt l)
            rw [← hre2, Fintype.sum_sum_type]
            have hz2' : (∑ z : IdxZero, AU (eSplit (Sum.inl i)) (eSplit (Sum.inr z)) *
                xExt (eSplit (Sum.inr z))) = 0 :=
              Finset.sum_eq_zero (fun z _ => by
                have hxz : xExt z.1 = 0 := by simp [xExt, z.2]
                exact mul_eq_zero_of_right _ hxz)
            rw [hz2', add_zero]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have hxj : xExt (eSplit (Sum.inl j)) = x j := by
              change xExt j.1 = x j; simp [xExt, j.2]
            rw [hxj]; rfl
        have hBpos_psd : Bpos.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun x => ?_⟩
          · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
            ext i j
            have hBUt : BUᵀ = BU := by simpa [Matrix.IsHermitian] using hpairU.2.1.isHermitian
            exact congrFun (congrFun hBUt i.1) j.1
          · let xExt : Fin (r + 1) → ℝ := fun k => if hk : P k then x ⟨k, hk⟩ else 0
            have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpairU.2.1).2 xExt
            convert h using 1
            simp only [star_trivial, dotProduct, Matrix.mulVec]
            have hre := Equiv.sum_comp eSplit
              (fun k => xExt k * ∑ l, BU k l * xExt l)
            rw [← hre, Fintype.sum_sum_type]
            have hz2 : (∑ z : IdxZero, xExt (eSplit (Sum.inr z)) *
                ∑ l, BU (eSplit (Sum.inr z)) l * xExt l) = 0 :=
              Finset.sum_eq_zero (fun z _ => by
                have hxz : xExt z.1 = 0 := by simp [xExt, z.2]
                exact mul_eq_zero_of_left hxz _)
            rw [hz2, add_zero]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hxi : xExt (eSplit (Sum.inl i)) = x i := by
              change xExt i.1 = x i; simp [xExt, i.2]
            rw [hxi]; congr 1
            have hre2 := Equiv.sum_comp eSplit (fun l => BU (eSplit (Sum.inl i)) l * xExt l)
            rw [← hre2, Fintype.sum_sum_type]
            have hz2' : (∑ z : IdxZero, BU (eSplit (Sum.inl i)) (eSplit (Sum.inr z)) *
                xExt (eSplit (Sum.inr z))) = 0 :=
              Finset.sum_eq_zero (fun z _ => by
                have hxz : xExt z.1 = 0 := by simp [xExt, z.2]
                exact mul_eq_zero_of_right _ hxz)
            rw [hz2', add_zero]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have hxj : xExt (eSplit (Sum.inl j)) = x j := by
              change xExt j.1 = x j; simp [xExt, j.2]
            rw [hxj]; rfl
        have hmul_re : ∀ (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
            (Xp Yp : Matrix IdxPos IdxPos ℝ),
            Matrix.reindex eSplit.symm eSplit.symm X = Matrix.fromBlocks Xp 0 0 0 →
            Matrix.reindex eSplit.symm eSplit.symm Y = Matrix.fromBlocks Yp 0 0 0 →
            Matrix.reindex eSplit.symm eSplit.symm (X * Y) =
              Matrix.fromBlocks (Xp * Yp) 0 0 0 := by
          intro X Y Xp Yp hX hY
          have hprod : Matrix.reindex eSplit.symm eSplit.symm (X * Y) =
              Matrix.reindex eSplit.symm eSplit.symm X *
                Matrix.reindex eSplit.symm eSplit.symm Y := by
            ext a b
            simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
              Matrix.mul_apply]
            exact (Equiv.sum_comp eSplit (fun k => X (eSplit a) k * Y k (eSplit b))).symm
          rw [hprod, hX, hY, Matrix.fromBlocks_multiply]
          simp
        have htr_re_eq : ∀ (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
            (Xp : Matrix IdxPos IdxPos ℝ),
            Matrix.reindex eSplit.symm eSplit.symm X = Matrix.fromBlocks Xp 0 0 0 →
            Matrix.trace Xp = Matrix.trace X := by
          intro X Xp hX
          have htr1 : Matrix.trace (Matrix.reindex eSplit.symm eSplit.symm X) =
              Matrix.trace X := by
            simp [Matrix.trace, ← Equiv.sum_comp eSplit]
          rw [hX, trace_fromBlocks_sum, Matrix.trace_zero, add_zero] at htr1
          exact htr1
        have hS_re_eq : ∀ (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
            (Xp : Matrix IdxPos IdxPos ℝ),
            X.IsHermitian → Xp.IsHermitian →
            Matrix.reindex eSplit.symm eSplit.symm X = Matrix.fromBlocks Xp 0 0 0 →
            vonNeumannEntropy Xp = vonNeumannEntropy X := by
          intro X Xp hXh hXph hX
          have hZ : (0 : Matrix IdxZero IdxZero ℝ).IsHermitian := by ext a b; simp
          have hs := vonNeumannEntropy_reindex eSplit.symm hXh
          rw [hX, vonNeumannEntropy_fromBlocks_zero hXph hZ, vonNeumannEntropy_zero,
            add_zero] at hs
          exact hs
        let eFin : IdxPos ≃ Fin (m + 1) :=
          Fintype.equivOfCardEq (by rw [hcard_eq_m, Fintype.card_fin])
        let Am : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.reindex eFin eFin Apos
        let Bm : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.reindex eFin eFin Bpos
        have hmul_fin : ∀ Xp Yp : Matrix IdxPos IdxPos ℝ,
            Matrix.reindex eFin eFin Xp * Matrix.reindex eFin eFin Yp =
              Matrix.reindex eFin eFin (Xp * Yp) := by
          intro Xp Yp; ext a b
          simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp eFin.symm (fun i => Xp (eFin.symm a) i * Yp i (eFin.symm b))
        have htr_fin : ∀ Xp : Matrix IdxPos IdxPos ℝ,
            Matrix.trace (Matrix.reindex eFin eFin Xp) = Matrix.trace Xp := by
          intro Xp; simp [Matrix.trace, ← Equiv.sum_comp eFin.symm]
        have hmem_m : (Am, Bm) ∈ closedHornFeasible m δ := by
          refine ⟨⟨posSemidef_reindex eFin hApos_psd, posSemidef_reindex eFin hBpos_psd, ?_⟩, ?_⟩
          · dsimp only [Am, Bm]
            change Matrix.trace (Am * Am + Bm * Bm) = 1
            dsimp only [Am, Bm]
            rw [hmul_fin, hmul_fin, Matrix.trace_add, htr_fin, htr_fin,
              htr_re_eq _ _ (hmul_re _ _ _ _ hAU_re hAU_re),
              htr_re_eq _ _ (hmul_re _ _ _ _ hBU_re hBU_re), ← Matrix.trace_add, hpairU.2.2]
          · dsimp only
            unfold hornChannelGamma
            dsimp only [Am, Bm]
            rw [hmul_fin, htr_fin, htr_re_eq _ _ (hmul_re _ _ _ _ hAU_re hBU_re)]
            exact hmemU.2
        have hphi_m : hornChannelPhi Am Bm = hornChannelExponent r δ := by
          unfold hornChannelPhi
          dsimp only [Am, Bm]
          have hAp2 := (posSemidef_sq_of_isHermitian hApos_psd.isHermitian).isHermitian
          have hBp2 := (posSemidef_sq_of_isHermitian hBpos_psd.isHermitian).isHermitian
          have hGp2 := hAp2.add hBp2
          have hAU2 := (posSemidef_sq_of_isHermitian hpairU.1.isHermitian).isHermitian
          have hBU2 := (posSemidef_sq_of_isHermitian hpairU.2.1.isHermitian).isHermitian
          have hGU2 := hAU2.add hBU2
          have hadd_fin : Matrix.reindex eFin eFin (Apos * Apos) +
              Matrix.reindex eFin eFin (Bpos * Bpos) =
              Matrix.reindex eFin eFin (Apos * Apos + Bpos * Bpos) := by
            ext a b; simp
          have hadd_re : Matrix.reindex eSplit.symm eSplit.symm (AU * AU + BU * BU) =
              Matrix.fromBlocks (Apos * Apos + Bpos * Bpos) 0 0 0 := by
            have h1 := hmul_re _ _ _ _ hAU_re hAU_re
            have h2 := hmul_re _ _ _ _ hBU_re hBU_re
            ext a b
            have e1 := congrFun (congrFun h1 a) b
            have e2 := congrFun (congrFun h2 a) b
            rcases a with i | i <;> rcases b with j | j <;>
              simp [Matrix.reindex_apply] at e1 e2 ⊢ <;> linarith
          rw [hmul_fin, hmul_fin, hadd_fin,
            vonNeumannEntropy_reindex eFin hAp2,
            vonNeumannEntropy_reindex eFin hBp2,
            vonNeumannEntropy_reindex eFin hGp2,
            hS_re_eq _ _ hAU2 hAp2 (hmul_re _ _ _ _ hAU_re hAU_re),
            hS_re_eq _ _ hBU2 hBp2 (hmul_re _ _ _ _ hBU_re hBU_re),
            hS_re_eq _ _ hGU2 hGp2 hadd_re]
          change hornChannelPhi AU BU = hornChannelExponent r δ
          rw [hphiU, hphi_eq]
        have hge_m := hornChannelExponent_le_of_closed_feasible hδ_pos hδ_lt hmem_m
        have hlt_m := hlt_prev m hmr
        linarith
      -- Step II: Deduce `AU.PosDef ∧ BU.PosDef`, then pull back along `U` to `A.PosDef ∧ B.PosDef`
      have hAUBU_pd : AU.PosDef ∧ BU.PosDef := by
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have hAU0_nn : 0 ≤ AU 0 0 := by
            have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpairU.1).2 (fun _ => (1 : ℝ))
            simpa [dotProduct, Matrix.mulVec] using h
          have hBU0_nn : 0 ≤ BU 0 0 := by
            have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpairU.2.1).2 (fun _ => (1 : ℝ))
            simpa [dotProduct, Matrix.mulVec] using h
          have hAU_diag : AU = Matrix.diagonal (fun _ : Fin 1 => AU 0 0) := by
            ext i j; fin_cases i; fin_cases j; rfl
          have hBU_diag : BU = Matrix.diagonal (fun _ : Fin 1 => BU 0 0) := by
            ext i j; fin_cases i; fin_cases j; rfl
          have hgam_pos : 0 < (2 : ℝ) * (AU 0 0 * BU 0 0) := by
            have hgU := hmemU.2
            unfold hornChannelGamma at hgU
            rw [hAU_diag, hBU_diag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
              Fin.sum_univ_one] at hgU
            linarith
          have hAU0_pos : 0 < AU 0 0 := by nlinarith
          have hBU0_pos : 0 < BU 0 0 := by nlinarith
          exact ⟨by rw [hAU_diag]; exact posDef_diagonal_real (fun _ => hAU0_pos),
            by rw [hBU_diag]; exact posDef_diagonal_real (fun _ => hBU0_pos)⟩
        · have hphiU_lt_m1 : hornChannelPhi AU BU < firstMrrwRate δ := by
            rw [hphiU, hphi_eq, ← hornChannelExponent_zero_eq_firstMrrwRate hδ_pos hδ_lt]
            exact hlt_prev 0 hr_pos
          rcases exists_offDiag_or_ge_firstMrrwRate hpairU hg_nn hG_diag hδ_pos hδ_lt hmemU.2 with
            hge_m1 | ⟨i₀, j₀, hg_ne, hL_ne⟩
          · exfalso; linarith
          · exact minimizer_both_posDef_of_pos_diag_sum hmemU hminU hg_pos hG_diag hg_ne hL_ne
      have hU_back : ∀ X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
          (Uᵀ)ᵀ * (Uᵀ * X * U) * Uᵀ = X := by
        intro X
        simp only [Matrix.transpose_transpose]
        calc
          U * (Uᵀ * X * U) * Uᵀ = (U * Uᵀ) * X * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
      have hUt_orth : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa using hUUt
      exact ⟨by rw [← hU_back A]; exact posDef_conj_orthogonal hUt_orth hAUBU_pd.1,
        by rw [← hU_back B]; exact posDef_conj_orthogonal hUt_orth hAUBU_pd.2⟩
    -- Step III: Apply `exists_rank_opening_strict_decrease` to a global minimizer at level `r`
    refine ⟨hpd_all, ?_⟩
    obtain ⟨A, B, hmem, hphi_eq, _⟩ := exists_hornChannel_global_minimizer r hδ_pos hδ_lt
    obtain ⟨hA_pd, hB_pd⟩ := hpd_all A B hmem hphi_eq
    obtain ⟨Aop, Bop, hpair_op, hgam_op, hphi_lt⟩ :=
      exists_rank_opening_strict_decrease hmem.1 hδ_pos hδ_lt hmem.2 hA_pd hB_pd
    let e : Fin (r + 1) ⊕ Fin 1 ≃ Fin (r + 2) := finSumFinEquiv
    let Are : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ := Matrix.reindex e e Aop
    let Bre : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ := Matrix.reindex e e Bop
    have hmul_e : ∀ X Y : Matrix (Fin (r + 1) ⊕ Fin 1) (Fin (r + 1) ⊕ Fin 1) ℝ,
        Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := by
      intro X Y; ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm (fun k => X (e.symm i) k * Y k (e.symm j))
    have htr_e : ∀ X : Matrix (Fin (r + 1) ⊕ Fin 1) (Fin (r + 1) ⊕ Fin 1) ℝ,
        Matrix.trace (Matrix.reindex e e X) = Matrix.trace X := by
      intro X; simp [Matrix.trace, ← Equiv.sum_comp e.symm]
    have hadd_e : ∀ X Y : Matrix (Fin (r + 1) ⊕ Fin 1) (Fin (r + 1) ⊕ Fin 1) ℝ,
        Matrix.reindex e e X + Matrix.reindex e e Y = Matrix.reindex e e (X + Y) := by
      intro X Y; ext i j; simp
    have hpair_re : IsHornChannelSqrtPair Are Bre := by
      refine ⟨posSemidef_reindex e hpair_op.1, posSemidef_reindex e hpair_op.2.1, ?_⟩
      dsimp only [Are, Bre]
      rw [hmul_e, hmul_e, hadd_e, htr_e, hpair_op.2.2]
    have hgam_re : 1 - (2 : ℝ) * δ < hornChannelGamma Are Bre := by
      unfold hornChannelGamma at hgam_op ⊢
      dsimp only [Are, Bre]
      rwa [hmul_e, htr_e]
    have hphi_re : hornChannelPhi Are Bre = hornChannelPhi Aop Bop := by
      unfold hornChannelPhi
      dsimp only [Are, Bre]
      have hA2 := (posSemidef_sq_of_isHermitian hpair_op.1.isHermitian).isHermitian
      have hB2 := (posSemidef_sq_of_isHermitian hpair_op.2.1.isHermitian).isHermitian
      rw [hmul_e, hmul_e, hadd_e,
        vonNeumannEntropy_reindex e hA2,
        vonNeumannEntropy_reindex e hB2,
        vonNeumannEntropy_reindex e (hA2.add hB2)]
    have hle := hornChannelExponent_le_of_open_feasible hδ_pos hδ_lt hpair_re hgam_re
    rw [hphi_re] at hle
    rw [← hphi_eq]
    exact lt_of_le_of_lt hle hphi_lt

/-- **Unconditional Positive-Definiteness of Real Global Minimizers (`hornChannel_global_minimizer_posDef`)**.
Every real global minimizer `(A*, B*) ∈ closedHornFeasible r δ` attaining
`Φ_ch(A*, B*) = κ_{ch, ℝ}^{[r]}(δ)` is unconditionally strictly positive definite, discharging the
positive-definiteness hypothesis within the real symmetric / orthogonal `O(r + 1)` subfamily of
Gay, Jeronimo, and Liu (`arXiv:2608.20287`, §8 & Proposition 9.5). -/
theorem hornChannel_global_minimizer_posDef {r : ℕ} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ))
    {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hmem : (A, B) ∈ closedHornFeasible r δ)
    (hphi : hornChannelPhi A B = hornChannelExponent r δ) :
    A.PosDef ∧ B.PosDef :=
  (hornChannel_step_and_posDef hδ_pos hδ_lt r).1 A B hmem hphi

/-- **Unconditional Stepwise Strict Decrease of the Real Hierarchy (`hornChannelExponent_succ_lt`)**.
For every `r ≥ 0` and every `δ ∈ (0, 1 / 2)`, `κ_{ch, ℝ}^{[r + 1]}(δ) < κ_{ch, ℝ}^{[r]}(δ)`
unconditionally. -/
theorem hornChannelExponent_succ_lt (r : ℕ) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ)) :
    hornChannelExponent (r + 1) δ < hornChannelExponent r δ :=
  (hornChannel_step_and_posDef hδ_pos hδ_lt r).2

/-- **Unconditional Infinite Strict Real Hierarchy Theorem (`hornChannelExponent_strictAnti`)**.
For every relative distance `δ ∈ (0, 1 / 2)`, the real orthogonal Horn–channel rate-bound sequence
`r ↦ κ_{ch, ℝ}^{[r]}(δ)` is unconditionally strictly decreasing (`StrictAnti`) across all `r ∈ ℕ`. -/
theorem hornChannelExponent_strictAnti {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ)) :
    StrictAnti (fun r : ℕ => hornChannelExponent r δ) :=
  strictAnti_nat_of_succ_lt (fun r => hornChannelExponent_succ_lt r hδ_pos hδ_lt)

/-- **Unconditional Strict Separation of the Real Rank-Three Bound Below Real Rank-Two and First MRRW**.
For every `δ ∈ (0, 1 / 2)`, `κ_{ch, ℝ}^{[2]}(δ) < κ_{ch, ℝ}^{[1]}(δ) < κ_{ch, ℝ}^{[0]}(δ) = M₁(δ)`. -/
theorem hornChannel_rank_three_lt_honeycomb {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / (2 : ℝ)) :
    hornChannelExponent 2 δ < hornChannelExponent 1 δ ∧
      hornChannelExponent 1 δ < firstMrrwRate δ := by
  refine ⟨hornChannelExponent_succ_lt 1 hδ_pos hδ_lt, ?_⟩
  rw [← hornChannelExponent_zero_eq_firstMrrwRate hδ_pos hδ_lt]
  exact hornChannelExponent_succ_lt 0 hδ_pos hδ_lt

end TruthMines.Results.BinaryCodeRateBounds

