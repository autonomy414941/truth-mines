/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.EndpointLocality
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.EndpointBounds
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.PathEstimate
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Normalized history, uniqueness and full-space endpoint gap

The inverse-square lower bound holds on the orthogonal complement of the
history in the entire clock-and-data Hilbert space. In particular, the result
does not assume the vector has support on legal unary clock words.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

private def normalization (T : ℕ) : ℝ := (√((T : ℝ) + 1))⁻¹

private theorem normalization_pos (T : ℕ) : 0 < normalization T :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- A legal slice of an arbitrary history is the corresponding propagated
input, divided by the square root of the number of legal clock words. -/
theorem historyOf_legal (G : Circuit T n) (w : Data n → ℂ) (t : Fin (T + 1)) :
    dataSlice (historyOf G w) (unary t) =
      (√((T : ℝ) + 1))⁻¹ • (circuitPrefix G t *ᵥ w) := by
  classical
  funext j
  change (normalization T) •
    (∑ s : Fin (T + 1), if unary t = unary s then (circuitPrefix G s *ᵥ w) j else 0)
    = (normalization T) • (circuitPrefix G t *ᵥ w) j
  congr 1
  rw [sum_eq_single t]
  · simp
  · intro s _ h
    have h' : unary t ≠ unary s := fun h' => h ((unary_injective T h').symm)
    simp [h']
  · simp

private theorem history_legal (G : Circuit T n) (t : Fin (T + 1)) :
    dataSlice (history G) (unary t) = normalization T • (circuitPrefix G t *ᵥ inputZero n) :=
  historyOf_legal G (inputZero n) t

/-- An arbitrary history has no amplitudes on illegal clock words. -/
theorem historyOf_illegal (G : Circuit T n) (w : Data n → ℂ) (x : Clock T) (hx : ¬ IsLegal x) :
    dataSlice (historyOf G w) x = 0 := by
  classical
  have h (t : Fin (T + 1)) : x ≠ unary t := fun ht => hx ⟨t, ht⟩
  funext j
  simp [historyOf, dataSlice, h]

private theorem history_illegal (G : Circuit T n) (x : Clock T) (hx : ¬ IsLegal x) :
    dataSlice (history G) x = 0 :=
  historyOf_illegal G (inputZero n) x hx


private theorem overlap_inputZero (φ : Data n → ℂ) : overlap (inputZero n) φ = φ (zeroWord n) := by
  classical
  simp only [overlap, dotProduct, Pi.star_apply]
  rw [sum_eq_single (zeroWord n)]
  · simp [inputZero]
  · intro y _ hy
    simp [inputZero, hy]
  · simp

private theorem inputZero_norm : vectorNormSq (inputZero n) = 1 := by
  have h := overlap_inputZero (inputZero n)
  rw [overlap_self] at h
  apply Complex.ofReal_injective
  simpa [inputZero] using h

/-- The normalized history embedding preserves the norm of any input. -/
theorem historyOf_norm (G : Circuit T n) (w : Data n → ℂ) :
    vectorNormSq (historyOf G w) = vectorNormSq w := by
  classical
  have hbad : illegalMass (historyOf G w) = 0 := by
    unfold illegalMass
    refine sum_eq_zero fun x _ => ?_
    by_cases h : IsLegal x
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, historyOf_illegal G w x h]
      simp [vectorNormSq]
  rw [mass_decomposition G, hbad, zero_add]
  simp only [gauge_norm, historyOf_legal, vectorNormSq_smul_real,
    vectorNormSq_unitary (prefix_unitary G _)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hN : 0 < (T : ℝ) + 1 := by positivity
  rw [inv_pow, Real.sq_sqrt hN.le, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]

theorem history_norm (G : Circuit T n) : vectorNormSq (history G) = 1 :=
  (historyOf_norm G (inputZero n)).trans inputZero_norm

/-- The normalized history distributes its squared mass uniformly on the
legal unary words, and assigns no mass to any illegal word. -/
theorem history_slice_mass (G : Circuit T n) (x : Clock T) :
    vectorNormSq (dataSlice (history G) x) =
      (by classical exact if IsLegal x then ((T : ℝ) + 1)⁻¹ else 0) := by
  classical
  by_cases h : IsLegal x
  · rw [ite_eq_left h]
    rcases h with ⟨t, rfl⟩
    rw [history_legal, vectorNormSq_smul_real, vectorNormSq_unitary (prefix_unitary G t),
      inputZero_norm, mul_one, normalization, inv_pow, Real.sq_sqrt (by positivity)]
  · rw [ite_eq_right h, history_illegal G x h]
    simp [vectorNormSq]

private theorem overlap_real_smul_left {ι : Type*} [Fintype ι]
    (a : ℝ) (x y : ι → ℂ) :
    overlap (a • x) y = (a : ℂ) * overlap x y := by
  simp only [overlap, dotProduct, Pi.star_apply, Pi.smul_apply, Complex.real_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal, mul_sum]
  exact sum_congr rfl fun j _ => by ring

private theorem history_overlap (G : Circuit T n) (ψ : Basis T n → ℂ) :
    overlap (history G) ψ = (normalization T : ℂ) * ∑ t, gauge G ψ t (zeroWord n) := by
  classical
  let f (x : Clock T) := overlap (dataSlice (history G) x) (dataSlice ψ x)
  have hf : overlap (history G) ψ = ∑ x : Clock T, f x := by
    simp only [overlap, dotProduct, Fintype.sum_prod_type, f, dataSlice, Pi.star_apply]
  have hz : (∑ x : Clock T, f x) = ∑ x : Clock T, if IsLegal x then f x else 0 := by
    refine sum_congr rfl fun x _ => ?_
    by_cases h : IsLegal x
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      simp [f, history_illegal G x h, overlap, dotProduct]
  rw [hf, hz, sum_legal, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  change overlap (dataSlice (history G) (unary t)) (dataSlice ψ (unary t)) = _
  rw [history_legal, overlap_real_smul_left, overlap_mulVec_left, overlap_inputZero]
  rfl

private theorem historyOf_transition (G : Circuit T n) (w : Data n → ℂ) (k : Fin T) :
    (G k).onRegisterᴴ *ᵥ dataSlice (historyOf G w) (unary k.succ) =
      dataSlice (historyOf G w) (unary k.castSucc) := by
  have hU : (G k).onRegisterᴴ * (G k).onRegister = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Gate.onRegister_unitary _)
  simp only [historyOf_legal, prefix_succ, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [← mul_assoc, hU, one_mul]

private theorem propagationDifference_historyOf_zero (G : Circuit T n)
    (w : Data n → ℂ) (k : Fin T) : propagationDifference G k *ᵥ historyOf G w = 0 := by
  classical
  funext p
  rcases p with ⟨x, y⟩
  change dataSlice (propagationDifference G k *ᵥ historyOf G w) x y = 0
  rw [propagation_slice]
  by_cases hg : LowerGuard k x
  · rw [ite_eq_left hg]
    by_cases hx : IsLegal x
    · rcases hx with ⟨t, rfl⟩
      have ht := (lowerGuard_unary k t).mp hg
      subst t
      rw [raise_unary, historyOf_transition, sub_self]
      rfl
    · have hy : ¬ IsLegal (raise k x) := by
        rintro ⟨t, ht⟩
        exact hx ⟨k.castSucc, (guarded_raise_unary k x hg t ht).2⟩
      rw [historyOf_illegal G w x hx, historyOf_illegal G w (raise k x) hy,
        Matrix.mulVec_zero, sub_zero]
      rfl
  · rw [ite_eq_right hg]
    rfl

/-- Every propagation term annihilates the history of any input. -/
theorem propagationTerm_historyOf_zero (G : Circuit T n) (w : Data n → ℂ) (k : Fin T) :
    propagationTerm G k *ᵥ historyOf G w = 0 := by
  rw [propagationTerm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    propagationDifference_historyOf_zero, Matrix.mulVec_zero, smul_zero]

/-- Every physical clock penalty annihilates the history of any input. -/
theorem clockPenalty_historyOf_zero (G : Circuit T n) (w : Data n → ℂ) (j : Fin (T - 1)) :
    clockPenalty n j *ᵥ historyOf G w = 0 := by
  classical
  funext p
  rcases p with ⟨x, y⟩
  rw [clockPenalty, Matrix.mulVec_diagonal]
  by_cases h : Violation j x
  · have hx : ¬ IsLegal x := by
      rintro ⟨t, rfl⟩
      exact unary_no_violation j t h
    have hd := congrFun (historyOf_illegal G w x hx) y
    simp [h, dataSlice] at hd ⊢
    exact hd
  · simp [h]

/-- The input check at site j annihilates the history of inputs with a
zero bit at that site. -/
theorem inputPenalty_historyOf_zero (hT : 0 < T) (G : Circuit T n)
    (w : Data n → ℂ) (j : Fin n) (hw : ∀ y, y j = 1 → w y = 0) :
    inputPenalty hT j *ᵥ historyOf G w = 0 := by
  classical
  funext p
  rcases p with ⟨x, y⟩
  rw [inputPenalty, endpointBitPenalty, Matrix.mulVec_diagonal]
  by_cases h : x ⟨0, hT⟩ = 0 ∧ y j = 1
  · by_cases hx : IsLegal x
    · rcases hx with ⟨t, rfl⟩
      have ht : t = 0 := by
        apply Fin.ext
        change t.val = 0
        by_contra hn
        have h' : 0 < t.val := Nat.pos_of_ne_zero hn
        have hc := h.1
        simp [unary, h'] at hc
      subst t
      have hz := congrFun (historyOf_legal G w 0) y
      simp [dataSlice, prefix_zero, hw y h.2] at hz
      simpa [h] using hz
    · have hz := congrFun (historyOf_illegal G w x hx) y
      simpa [h, dataSlice] using hz
  · simp [h]

theorem endpoint_annihilates_history (hT : 0 < T) (G : Circuit T n) :
    endpointHamiltonian hT G *ᵥ history G = 0 := by
  classical
  unfold endpointHamiltonian
  rw [Matrix.sum_mulVec]
  refine sum_eq_zero fun q _ => ?_
  rcases q with j | j | k
  · exact clockPenalty_historyOf_zero G (inputZero n) j
  · apply inputPenalty_historyOf_zero hT G (inputZero n) j
    intro y h
    have hy : y ≠ zeroWord n := by
      rintro rfl
      simp at h
    simp [inputZero, hy]
  · exact propagationTerm_historyOf_zero G (inputZero n) k

/-- The full-space Rayleigh gap above the initialized history. -/
theorem endpoint_gap (hT : 0 < T) (G : Circuit T n) (ψ : Basis T n → ℂ)
    (hψ : overlap (history G) ψ = 0) :
    vectorNormSq ψ / (4 * ((T : ℝ) + 1) ^ 2) ≤ energy (endpointHamiltonian hT G) ψ := by
  rw [history_overlap] at hψ
  have hmean := (mul_eq_zero.mp hψ).resolve_left
    (Complex.ofReal_ne_zero.mpr (normalization_pos T).ne')
  let N := (T : ℝ) + 1
  let C := 4 * N ^ 2
  let I := illegalMass ψ
  let A := inputError G ψ
  let B := stepError G ψ
  have hp : ∑ t, vectorNormSq (gauge G ψ t) ≤ N * (2 * A + 2 * (T : ℝ) * B) :=
    initializedPath_bound (zeroWord n) (gauge G ψ) hmean
  have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg T)
  have hN0 : 0 ≤ N := by linarith
  have hNN : N ≤ N * N := by
    simpa using mul_le_mul_of_nonneg_left hN hN0
  have hC : 0 < C := by dsimp [C]; positivity
  have hI : I ≤ C * I := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ C by dsimp [C]; nlinarith) (illegalMass_nonneg ψ)
  have hA : 2 * N * A ≤ C * A :=
    mul_le_mul_of_nonneg_right (show 2 * N ≤ C by dsimp [C]; nlinarith) (inputError_nonneg G ψ)
  have hTle : (T : ℝ) ≤ N := by dsimp [N]; linarith
  have hB : 2 * N * (T : ℝ) * B ≤ (C * (1 / 2)) * B := by
    apply mul_le_mul_of_nonneg_right _ (stepError_nonneg G ψ)
    have hm := mul_le_mul_of_nonneg_left hTle hN0
    dsimp [C]
    nlinarith only [hm]
  change vectorNormSq ψ / C ≤ _
  apply (div_le_iff₀ hC).mpr
  rw [mul_comm _ C, mass_decomposition G ψ]
  calc
    _ ≤ I + N * (2 * A + 2 * (T : ℝ) * B) := add_le_add le_rfl hp
    _ ≤ C * (I + A + (1 / 2) * B) := by nlinarith only [hI, hA, hB]
    _ ≤ _ := mul_le_mul_of_nonneg_left (total_energy_bound hT G ψ) hC.le

/-- A native Hermitian eigenvector basis is normalized in the amplitude
convention used for the physical Rayleigh quotient. -/
theorem vectorNormSq_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Op ι} (hM : M.IsHermitian) (j : ι) :
    vectorNormSq (⇑(hM.eigenvectorBasis j)) = 1 := by
  rw [vectorNormSq_eq_norm]
  change ‖WithLp.toLp 2 (WithLp.ofLp (hM.eigenvectorBasis j))‖ ^ 2 = 1
  rw [WithLp.toLp_ofLp, hM.eigenvectorBasis.orthonormal.1 j, one_pow]

/-- Every nonzero entry of Mathlib's Hermitian eigenvalue list has the same
inverse-square lower bound. This is the spectral form of the Rayleigh estimate. -/
theorem endpoint_eigenvalue_gap (hT : 0 < T) (G : Circuit T n) (j : Basis T n)
    (hj : (endpointHamiltonian_posSemidef hT G).isHermitian.eigenvalues j ≠ 0) :
    1 / (4 * ((T : ℝ) + 1) ^ 2) ≤
      (endpointHamiltonian_posSemidef hT G).isHermitian.eigenvalues j := by
  let H := endpointHamiltonian hT G
  let hH : H.IsHermitian := (endpointHamiltonian_posSemidef hT G).isHermitian
  let v : Basis T n → ℂ := ⇑(hH.eigenvectorBasis j)
  let μ := hH.eigenvalues j
  have he : H *ᵥ v = (μ : ℂ) • v := by
    calc
      H *ᵥ v = μ • v := hH.mulVec_eigenvectorBasis j
      _ = (μ : ℂ) • v := by
        funext p
        simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have hz : H *ᵥ history G = 0 := endpoint_annihilates_history hT G
  have hp := overlap_mulVec_left H (history G) v
  have hzero : overlap (0 : Basis T n → ℂ) v = 0 := by
    rw [overlap_eq_inner]
    simp
  rw [hz, hzero, hH.eq, he, overlap_smul_right] at hp
  have ho : overlap (history G) v = 0 :=
    (mul_eq_zero.mp hp.symm).resolve_left (Complex.ofReal_ne_zero.mpr hj)
  have hn : vectorNormSq v = 1 := vectorNormSq_eigenvectorBasis hH j
  have hr : energy H v = μ := (hH.eigenvalues_eq j).symm
  have hgap := endpoint_gap hT G v ho
  change vectorNormSq v / _ ≤ energy H v at hgap
  simpa only [hn, hr] using hgap

/-- Every zero eigenvector of the physical endpoint is proportional to the history. -/
theorem endpoint_kernel (hT : 0 < T) (G : Circuit T n) (ψ : Basis T n → ℂ) :
    endpointHamiltonian hT G *ᵥ ψ = 0 ↔ ∃ z : ℂ, ψ = z • history G := by
  constructor
  · intro h
    let z := overlap (history G) ψ
    let φ := ψ - z • history G
    have hφ : overlap (history G) φ = 0 := by
      simp only [φ, overlap_sub_right, overlap_smul_right, overlap_self, history_norm,
        Complex.ofReal_one, mul_one, z, sub_self]
    have hk : endpointHamiltonian hT G *ᵥ φ = 0 := by
      simp [φ, Matrix.mulVec_sub, Matrix.mulVec_smul, h, endpoint_annihilates_history]
    have hg := endpoint_gap hT G φ hφ
    have henergy : energy (endpointHamiltonian hT G) φ = 0 := by
      simp [energy, overlap, hk]
    rw [henergy] at hg
    have hc : 0 < 4 * ((T : ℝ) + 1) ^ 2 := by positivity
    have hz : vectorNormSq φ = 0 :=
      le_antisymm (by simpa using (div_le_iff₀ hc).mp hg) (vectorNormSq_nonneg φ)
    exact ⟨z, sub_eq_zero.mp ((vectorNormSq_eq_zero φ).mp hz)⟩
  · rintro ⟨z, rfl⟩
    rw [Matrix.mulVec_smul, endpoint_annihilates_history, smul_zero]

/-- The standard initialized five-local circuit-to-Hamiltonian construction,
including normalization, one-dimensional kernel, and a whole-register gap. -/
theorem initializedEndpoint (hT : 0 < T) (G : Circuit T n) :
    (∀ q : TermIndex T n, (endpointTerm hT G q).PosSemidef ∧
      IsLocal 5 (endpointTerm hT G q)) ∧
    (endpointHamiltonian hT G).PosSemidef ∧
    vectorNormSq (history G) = 1 ∧
    (∀ ψ : Basis T n → ℂ,
      endpointHamiltonian hT G *ᵥ ψ = 0 ↔ ∃ z : ℂ, ψ = z • history G) ∧
    ∀ ψ : Basis T n → ℂ, overlap (history G) ψ = 0 →
      vectorNormSq ψ / (4 * ((T : ℝ) + 1) ^ 2) ≤ energy (endpointHamiltonian hT G) ψ := by
  exact ⟨fun q => ⟨endpointTerm_posSemidef hT G q, endpointTerm_local hT G q⟩,
    endpointHamiltonian_posSemidef hT G, history_norm G, endpoint_kernel hT G, endpoint_gap hT G⟩

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
