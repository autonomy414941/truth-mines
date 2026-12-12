import TruthMines.BinaryCodeRateBounds.HornChannelSpectralCore

/-!
# Realification of complex Horn channels in twice the dimension

Replacing a complex matrix by the matrix of its action on real and imaginary
parts repeats each Hermitian eigenvalue twice. The factor 1/√2 on the square
roots restores the trace and the overlap. In the entropy potential, the
corrections from scaling cancel by additivity of trace.
-/

set_option autoImplicit false

namespace TruthMines.BinaryCodeRateBounds

open scoped Matrix ComplexOrder

/-- A complex positive-semidefinite square-root pair `(A, B)` representing a Hermitian pair
`(K, L) = (A², B²) ∈ 𝓚_m ⊂ Herm_m(ℂ)²` (Gay–Jeronimo–Liu `arXiv:2608.20287`, §8). -/
def IsComplexHornChannelSqrtPair {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℂ) : Prop :=
  A.PosSemidef ∧ B.PosSemidef ∧ Matrix.trace (A * A + B * B) = 1

/-- Unnormalized von Neumann entropy `S(M) = -tr(M log₂ M)` of a complex matrix `M`. -/
noncomputable def complexVonNeumannEntropy {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (M : Matrix Idx Idx ℂ) : ℝ :=
  if hM : M.IsHermitian then ∑ i : Idx, shannonTerm (hM.eigenvalues i) else 0

/-- Complex Horn–channel entropy potential `Φ_ch(A², B²) = S(A²) + S(B²) - S(A² + B²)`. -/
noncomputable def complexHornChannelPhi {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    (A B : Matrix Idx Idx ℂ) : ℝ :=
  complexVonNeumannEntropy (A * A) + complexVonNeumannEntropy (B * B) -
    complexVonNeumannEntropy (A * A + B * B)

/-- Complex Horn–channel overlap statistic `Γ_ch(A², B²) = 2 Re tr(A B)`. -/
def complexHornChannelGamma {Idx : Type} [Fintype Idx] (A B : Matrix Idx Idx ℂ) : ℝ :=
  (2 : ℝ) * (Matrix.trace (A * B)).re

/-- Full complex Hermitian level-`r` Horn–channel rate exponent `κ_{ch, ℂ}^{[r]}(δ)`
(Gay–Jeronimo–Liu `arXiv:2608.20287`, Definition 8.2), taking the infimum over
`(r + 1) × (r + 1)` complex PSD pairs with `Γ_ch > 1 - 2 δ`. -/
noncomputable def complexHornChannelExponent (r : ℕ) (δ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ,
    IsComplexHornChannelSqrtPair A B ∧ 1 - (2 : ℝ) * δ < complexHornChannelGamma A B ∧
      v = complexHornChannelPhi A B}

namespace Realification

open Matrix

variable {ι κ : Type}

private def block (A : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)

private theorem block_add (A B : Matrix ι ι ℂ) : block (A + B) = block A + block B := by
  ext i j
  cases i <;> cases j <;> simp [block, add_comm]

private theorem block_star (A : Matrix ι ι ℂ) : block Aᴴ = (block A)ᵀ := by
  ext i j
  cases i <;> cases j <;> simp [block]

private theorem block_one [DecidableEq ι] : block (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [block, one_apply] <;> split <;> simp

private theorem block_diag [DecidableEq ι] (a : ι → ℝ) :
    block (diagonal (fun i => (a i : ℂ))) = diagonal (Sum.elim a a) := by
  ext i j
  cases i <;> cases j <;> simp [block, diagonal_apply]

variable [Fintype ι]

private theorem block_mul (A B : Matrix ι ι ℂ) : block (A * B) = block A * block B := by
  ext i j
  cases i <;> cases j <;>
    simp [block, mul_apply, Fintype.sum_sum_type, Complex.re_sum, Complex.im_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] <;> ring

private theorem block_trace (A : Matrix ι ι ℂ) : (block A).trace = 2 * A.trace.re := by
  simp [block, trace, diag, Fintype.sum_sum_type, Complex.re_sum, two_mul]

variable [DecidableEq ι]

private theorem block_spectral {A : Matrix ι ι ℂ} (h : A.PosSemidef) :
    (block A).PosSemidef ∧ vonNeumannEntropy (block A) = 2 * complexVonNeumannEntropy A := by
  let V : Matrix ι ι ℂ := h.isHermitian.eigenvectorUnitary
  let a := h.isHermitian.eigenvalues
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  have ho : (block V)ᵀ * block V = 1 := by rw [← block_star, ← block_mul, hV, block_one]
  have hs := h.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  change A = V * diagonal (fun i => (a i : ℂ)) * Vᴴ at hs
  have hb := congrArg block hs
  rw [block_mul, block_mul, block_diag, block_star] at hb
  have hd : (diagonal (Sum.elim a a)).PosSemidef :=
    PosSemidef.diagonal (by rintro (i|i) <;> exact h.eigenvalues_nonneg i)
  rw [hb]
  refine ⟨by simpa using hd.mul_mul_conjTranspose_same (block V), ?_⟩
  rw [vonNeumannEntropy_conj_orthogonal hd.isHermitian ho, vonNeumannEntropy_diagonal]
  simp [Fintype.sum_sum_type, complexVonNeumannEntropy, h.isHermitian, a, two_mul]

variable [Fintype κ] [DecidableEq κ] (e : ι ⊕ ι ≃ κ)

private noncomputable def double (A : Matrix ι ι ℂ) : Matrix κ κ ℝ :=
  reindex e e (block A)

private theorem double_add (A B : Matrix ι ι ℂ) :
    double e (A + B) = double e A + double e B := by
  unfold double
  rw [block_add]
  exact map_add (reindexAlgEquiv ℝ ℝ e) _ _

omit [DecidableEq ι] [DecidableEq κ] in
private theorem double_trace (A : Matrix ι ι ℂ) : (double e A).trace = 2 * A.trace.re := by
  rw [← block_trace]
  exact e.symm.sum_comp (fun i => block A i i)

private theorem double_spectral {A : Matrix ι ι ℂ} (h : A.PosSemidef) :
    (double e A).PosSemidef ∧ vonNeumannEntropy (double e A) = 2 * complexVonNeumannEntropy A := by
  obtain ⟨hp, hs⟩ := block_spectral h
  exact ⟨posSemidef_reindex e hp, (vonNeumannEntropy_reindex e hp.isHermitian).trans hs⟩

private noncomputable def root (A : Matrix ι ι ℂ) : Matrix κ κ ℝ :=
  Real.sqrt (1 / 2) • double e A

private theorem root_mul (A B : Matrix ι ι ℂ) :
    root e A * root e B = (1 / 2 : ℝ) • double e (A * B) := by
  rw [root, root, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  unfold double
  rw [block_mul]
  exact congrArg ((1 / 2 : ℝ) • ·) (map_mul (reindexAlgEquiv ℝ ℝ e) _ _).symm

/-- Every normalized complex pair admits a normalized real pair with identical
overlap and entropy potential in twice the dimension. -/
theorem realize (e : ι ⊕ ι ≃ κ) {A B : Matrix ι ι ℂ} (h : IsComplexHornChannelSqrtPair A B) :
    ∃ R S : Matrix κ κ ℝ, IsHornChannelSqrtPair R S ∧
      complexHornChannelGamma A B = hornChannelGamma R S ∧
      complexHornChannelPhi A B = hornChannelPhi R S := by
  obtain ⟨hA, hB, htr⟩ := h
  refine ⟨root e A, root e B, ⟨(double_spectral e hA).1.smul (Real.sqrt_nonneg _),
    (double_spectral e hB).1.smul (Real.sqrt_nonneg _), ?_⟩, ?_, ?_⟩
  · rw [root_mul, root_mul, ← smul_add, ← double_add, trace_smul, double_trace, htr]
    norm_num
  · rw [complexHornChannelGamma, hornChannelGamma, root_mul, trace_smul, double_trace,
      smul_eq_mul]
    ring
  · have hAA : (A * A).PosSemidef := by
      simpa only [hA.isHermitian.eq] using posSemidef_conjTranspose_mul_self A
    have hBB : (B * B).PosSemidef := by
      simpa only [hB.isHermitian.eq] using posSemidef_conjTranspose_mul_self B
    obtain ⟨hp, ha⟩ := double_spectral e hAA
    obtain ⟨hq, hb⟩ := double_spectral e hBB
    obtain ⟨hs, hc⟩ := double_spectral e (hAA.add hBB)
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    rw [hornChannelPhi, complexHornChannelPhi, root_mul, root_mul, ← smul_add, ← double_add,
      vonNeumannEntropy_smul_posSemidef hp hhalf, vonNeumannEntropy_smul_posSemidef hq hhalf,
      vonNeumannEntropy_smul_posSemidef hs hhalf, ha, hb, hc, double_add, trace_add]
    ring

end Realification

end TruthMines.BinaryCodeRateBounds
