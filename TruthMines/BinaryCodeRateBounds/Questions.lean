import TruthMines.Frontier
import TruthMines.BinaryCodeRateBounds.HornChannelRealification
import TruthMines.BinaryCodeRateBounds.HermitianPairTransfer
import TruthMines.BinaryCodeRateBounds.MovingSubspaceFiniteBounds
import TruthMines.BinaryCodeRateBounds.ClassicalQuantumPrettyGoodBarriers
import TruthMines.BinaryCodeRateBounds.CertifiedRankThreeRateRecord
import TruthMines.BinaryCodeRateBounds.HornChannelInfiniteStrictHierarchy

/-!
# Named Questions and Frontier for Binary Code Asymptotic Rate–Distance Bounds

For the Horn–channel exponents of Gay–Jeronimo–Liu (arXiv:2608.20287, §8),
the real and complex values coincide through size three. Strict decrease
in the real hierarchy therefore gives strict complex steps through size four.
In arbitrary size, realification gives a strict complex improvement from
size m to any size greater than 2m. The full adjacent-step question remains
open, starting at four to five rows.

Also registers the moving-subspace harmonic leakage dichotomy, block-isometric
classical–quantum channel embedding, commuting barriers, certified rank-three
upper bound, and the asymptotic binary Gilbert–Varshamov conjecture.
-/

set_option autoImplicit false

namespace TruthMines.BinaryCodeRateBounds

open scoped BigOperators Matrix Polynomial ComplexOrder

/-! ## Complex Hermitian Horn–channel hierarchy and the `O(r + 1) ⊂ U(r + 1)` domination bound -/

private theorem shannonTerm_nonneg_of_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ shannonTerm x := by
  unfold shannonTerm
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hnum : 0 ≤ -(x * Real.log x) := by
    have hmul : x * Real.log x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
    linarith
  exact div_nonneg hnum hlog2.le

private theorem shannonTerm_le_inv_log_two {x : ℝ} (hx0 : 0 ≤ x) :
    shannonTerm x ≤ 1 / Real.log (2 : ℝ) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [shannonTerm_zero]
    exact div_nonneg (by norm_num) hlog2.le
  · unfold shannonTerm
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
    have hlog_inv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog_inv
    have hmul : x * (-Real.log x) ≤ x * (x⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog_inv hx_pos.le
    have hsimp : x * (x⁻¹ - 1) = 1 - x := by
      rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hx_pos), mul_one]
    linarith

private theorem posSemidef_sq_of_isHermitian_complex {Idx : Type} [Fintype Idx]
    {A : Matrix Idx Idx ℂ} (hA : A.IsHermitian) : (A * A).PosSemidef := by
  have hconj : Aᴴ * A = A * A := by rw [hA.eq]
  rw [← hconj]
  exact Matrix.posSemidef_conjTranspose_mul_self A

private theorem complexHornChannelExponent_bddBelow (r : ℕ) (δ : ℝ) :
    BddBelow {v : ℝ | ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ,
      IsComplexHornChannelSqrtPair A B ∧ 1 - (2 : ℝ) * δ < complexHornChannelGamma A B ∧
        v = complexHornChannelPhi A B} := by
  refine ⟨-((r + 1 : ℝ) / Real.log (2 : ℝ)), ?_⟩
  rintro v ⟨A, B, ⟨hA, hB, htr⟩, _, rfl⟩
  have hAA : (A * A).PosSemidef := posSemidef_sq_of_isHermitian_complex hA.isHermitian
  have hBB : (B * B).PosSemidef := posSemidef_sq_of_isHermitian_complex hB.isHermitian
  have hAB : (A * A + B * B).PosSemidef := hAA.add hBB
  have htr_re : ((A * A).trace).re + ((B * B).trace).re = 1 := by
    have hadd : (A * A + B * B).trace = (A * A).trace + (B * B).trace := Matrix.trace_add _ _
    have hre := congrArg Complex.re htr
    rw [hadd, Complex.add_re, Complex.one_re] at hre
    exact hre
  have htrA_eq : ((A * A).trace).re = ∑ i : Fin (r + 1), hAA.isHermitian.eigenvalues i := by
    have h := congrArg Complex.re hAA.isHermitian.trace_eq_sum_eigenvalues
    simpa using h
  have htrB_eq : ((B * B).trace).re = ∑ i : Fin (r + 1), hBB.isHermitian.eigenvalues i := by
    have h := congrArg Complex.re hBB.isHermitian.trace_eq_sum_eigenvalues
    simpa using h
  have htrA_nn : 0 ≤ ((A * A).trace).re := by
    rw [htrA_eq]
    exact Finset.sum_nonneg (fun i _ => hAA.eigenvalues_nonneg i)
  have htrB_nn : 0 ≤ ((B * B).trace).re := by
    rw [htrB_eq]
    exact Finset.sum_nonneg (fun i _ => hBB.eigenvalues_nonneg i)
  have hSA : 0 ≤ complexVonNeumannEntropy (A * A) := by
    unfold complexVonNeumannEntropy
    simp only [hAA.isHermitian, ↓reduceDIte]
    refine Finset.sum_nonneg (fun i _ => shannonTerm_nonneg_of_unit (hAA.eigenvalues_nonneg i) ?_)
    have hle : hAA.isHermitian.eigenvalues i ≤ ∑ j : Fin (r + 1), hAA.isHermitian.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hAA.eigenvalues_nonneg j) (Finset.mem_univ i)
    linarith
  have hSB : 0 ≤ complexVonNeumannEntropy (B * B) := by
    unfold complexVonNeumannEntropy
    simp only [hBB.isHermitian, ↓reduceDIte]
    refine Finset.sum_nonneg (fun i _ => shannonTerm_nonneg_of_unit (hBB.eigenvalues_nonneg i) ?_)
    have hle : hBB.isHermitian.eigenvalues i ≤ ∑ j : Fin (r + 1), hBB.isHermitian.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hBB.eigenvalues_nonneg j) (Finset.mem_univ i)
    linarith
  have hSAB : complexVonNeumannEntropy (A * A + B * B) ≤ (r + 1 : ℝ) / Real.log (2 : ℝ) := by
    unfold complexVonNeumannEntropy
    simp only [hAB.isHermitian, ↓reduceDIte]
    calc
      ∑ i : Fin (r + 1), shannonTerm (hAB.isHermitian.eigenvalues i)
          ≤ ∑ _ : Fin (r + 1), (1 / Real.log (2 : ℝ)) :=
            Finset.sum_le_sum (fun i _ => shannonTerm_le_inv_log_two (hAB.eigenvalues_nonneg i))
      _ = (r + 1 : ℝ) / Real.log (2 : ℝ) := by
            simp [Finset.sum_const, div_eq_mul_inv]
  unfold complexHornChannelPhi
  linarith

private def mapRealToComplex {Idx : Type} (M : Matrix Idx Idx ℝ) : Matrix Idx Idx ℂ :=
  M.map Complex.ofRealHom

private theorem mapRealToComplex_conjTranspose {Idx : Type} (M : Matrix Idx Idx ℝ) :
    (mapRealToComplex M)ᴴ = mapRealToComplex Mᵀ := by
  ext i j
  simp [mapRealToComplex, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private theorem mapRealToComplex_isHermitian {Idx : Type} {M : Matrix Idx Idx ℝ}
    (hM : M.IsHermitian) : (mapRealToComplex M).IsHermitian := by
  have hMt : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM
  rw [Matrix.IsHermitian, mapRealToComplex_conjTranspose, hMt]

private theorem mapRealToComplex_posSemidef {Idx : Type} [Fintype Idx] [DecidableEq Idx]
    {M : Matrix Idx Idx ℝ} (hM : M.PosSemidef) : (mapRealToComplex M).PosSemidef := by
  obtain ⟨S, hS, hSS⟩ := posSemidef_exists_sqrt hM
  have hSH : (mapRealToComplex S).IsHermitian := mapRealToComplex_isHermitian hS.isHermitian
  have hmul : mapRealToComplex M = (mapRealToComplex S)ᴴ * mapRealToComplex S := by
    rw [hSH.eq, ← hSS]
    simp [mapRealToComplex, Matrix.map_mul]
  rw [hmul]
  exact Matrix.posSemidef_conjTranspose_mul_self (mapRealToComplex S)

private theorem complexVonNeumannEntropy_mapRealToComplex {Idx : Type} [Fintype Idx]
    [DecidableEq Idx] {M : Matrix Idx Idx ℝ} (hM : M.IsHermitian) :
    complexVonNeumannEntropy (mapRealToComplex M) = vonNeumannEntropy M := by
  have hMC : (mapRealToComplex M).IsHermitian := mapRealToComplex_isHermitian hM
  unfold complexVonNeumannEntropy
  simp only [hMC, ↓reduceDIte]
  rw [vonNeumannEntropy_of_isHermitian hM]
  obtain ⟨hUtU, _, hspec⟩ := isHermitian_spectral_orth hM
  set U : Matrix Idx Idx ℝ := (hM.eigenvectorUnitary : Matrix Idx Idx ℝ)
  have hcharM : M.charpoly = (Matrix.diagonal hM.eigenvalues).charpoly := by
    calc
      M.charpoly = (U * Matrix.diagonal hM.eigenvalues * Uᵀ).charpoly := by rw [← hspec]
      _ = (Uᵀ * (U * Matrix.diagonal hM.eigenvalues)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((Uᵀ * U) * Matrix.diagonal hM.eigenvalues).charpoly := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal hM.eigenvalues).charpoly := by rw [hUtU, Matrix.one_mul]
  have hcharMC : (mapRealToComplex M).charpoly =
      ∏ i : Idx, (Polynomial.X - Polynomial.C (Complex.ofReal (hM.eigenvalues i))) := by
    calc
      (mapRealToComplex M).charpoly =
          Polynomial.map Complex.ofRealHom M.charpoly := Matrix.charpoly_map M Complex.ofRealHom
      _ = Polynomial.map Complex.ofRealHom (Matrix.diagonal hM.eigenvalues).charpoly := by
            rw [hcharM]
      _ = Polynomial.map Complex.ofRealHom
            (∏ i : Idx, (Polynomial.X - Polynomial.C (hM.eigenvalues i))) := by
            rw [Matrix.charpoly_diagonal]
      _ = ∏ i : Idx, (Polynomial.X - Polynomial.C (Complex.ofReal (hM.eigenvalues i))) := by
            simp [Polynomial.map_prod]
  have hprod_ne : (∏ i : Idx,
      (Polynomial.X - Polynomial.C (Complex.ofReal (hM.eigenvalues i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)
  have hroots_diag : (∏ i : Idx,
      (Polynomial.X - Polynomial.C (Complex.ofReal (hM.eigenvalues i)))).roots =
      Multiset.map (fun i : Idx => Complex.ofReal (hM.eigenvalues i)) Finset.univ.val := by
    rw [Polynomial.roots_prod _ _ hprod_ne]
    simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots_MC : (mapRealToComplex M).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ hMC.eigenvalues) Finset.univ.val :=
    hMC.roots_charpoly_eq_eigenvalues
  have heq_roots : Multiset.map (RCLike.ofReal ∘ hMC.eigenvalues) Finset.univ.val =
      Multiset.map (fun i : Idx => Complex.ofReal (hM.eigenvalues i)) Finset.univ.val := by
    rw [← hroots_MC, hcharMC, hroots_diag]
  have heq_re : Multiset.map hMC.eigenvalues Finset.univ.val =
      Multiset.map hM.eigenvalues Finset.univ.val := by
    have hmap := congrArg (Multiset.map Complex.re) heq_roots
    simpa [Multiset.map_map, Function.comp_def] using hmap
  have hsum_eq : (Multiset.map shannonTerm (Multiset.map hMC.eigenvalues Finset.univ.val)).sum =
      (Multiset.map shannonTerm (Multiset.map hM.eigenvalues Finset.univ.val)).sum :=
    congrArg (fun s : Multiset ℝ => (s.map shannonTerm).sum) heq_re
  rw [Multiset.map_map, Multiset.map_map] at hsum_eq
  exact hsum_eq

private theorem trace_mapRealToComplex {Idx : Type} [Fintype Idx] (M : Matrix Idx Idx ℝ) :
    (mapRealToComplex M).trace = Complex.ofReal M.trace := by
  simp [mapRealToComplex, Matrix.trace, Matrix.diag, Complex.ofReal_sum]

private theorem embed_real_pair {r : ℕ} {R S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (h : IsHornChannelSqrtPair R S) :
    IsComplexHornChannelSqrtPair (mapRealToComplex R) (mapRealToComplex S) ∧
    complexHornChannelGamma (mapRealToComplex R) (mapRealToComplex S) = hornChannelGamma R S ∧
    complexHornChannelPhi (mapRealToComplex R) (mapRealToComplex S) = hornChannelPhi R S := by
  obtain ⟨hR, hS, htr⟩ := h
  have mul (X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) :
      mapRealToComplex X * mapRealToComplex Y = mapRealToComplex (X * Y) := by
    simp [mapRealToComplex, Matrix.map_mul]
  have add : mapRealToComplex (R * R) + mapRealToComplex (S * S) =
      mapRealToComplex (R * R + S * S) := by simp [mapRealToComplex, Matrix.map_add]
  refine ⟨⟨mapRealToComplex_posSemidef hR, mapRealToComplex_posSemidef hS, ?_⟩, ?_, ?_⟩
  · rw [mul, mul, add, trace_mapRealToComplex, htr, Complex.ofReal_one]
  · unfold complexHornChannelGamma hornChannelGamma
    rw [mul, trace_mapRealToComplex, Complex.ofReal_re]
  · have hRR := (posSemidef_sq_of_isHermitian hR.isHermitian).isHermitian
    have hSS := (posSemidef_sq_of_isHermitian hS.isHermitian).isHermitian
    unfold complexHornChannelPhi hornChannelPhi
    rw [mul, mul, add, complexVonNeumannEntropy_mapRealToComplex hRR,
      complexVonNeumannEntropy_mapRealToComplex hSS,
      complexVonNeumannEntropy_mapRealToComplex (hRR.add hSS)]

/-- At every level the complex infimum is bounded above by the real infimum. -/
theorem complexHornChannelExponent_le_real (r : ℕ) {δ : ℝ} (hδ_pos : 0 < δ) :
    complexHornChannelExponent r δ ≤ hornChannelExponent r δ := by
  unfold complexHornChannelExponent hornChannelExponent
  refine csInf_le_csInf (complexHornChannelExponent_bddBelow r δ) ?_ ?_
  · obtain ⟨R, S, h, hγ⟩ := exists_openHornFeasible_sample r hδ_pos
    exact ⟨_, R, S, h, hγ, rfl⟩
  · rintro v ⟨R, S, h, hγ, rfl⟩
    obtain ⟨hp, hg, hf⟩ := embed_real_pair h
    exact ⟨_, _, hp, hγ.trans_eq hg.symm, hf.symm⟩

/-! ## The attainable region in arbitrary finite dimension -/

private def doubledIndex (r : ℕ) :
    Fin (r + 1) ⊕ Fin (r + 1) ≃ Fin (2 * r + 1 + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- With no dimension cap, the real and complex attainable regions coincide
point by point, including their overlap coordinates. -/
theorem finiteHornChannel_attainable_iff (γ φ : ℝ) :
    (∃ (r : ℕ) (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ),
      IsComplexHornChannelSqrtPair A B ∧ complexHornChannelGamma A B = γ ∧
        complexHornChannelPhi A B = φ) ↔
    (∃ (r : ℕ) (R S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ),
      IsHornChannelSqrtPair R S ∧ hornChannelGamma R S = γ ∧ hornChannelPhi R S = φ) := by
  constructor
  · rintro ⟨r, A, B, h, rfl, rfl⟩
    obtain ⟨R, S, hp, hg, hf⟩ := Realification.realize (doubledIndex r) h
    exact ⟨_, R, S, hp, hg.symm, hf.symm⟩
  · rintro ⟨r, R, S, h, rfl, rfl⟩
    obtain ⟨hp, hg, hf⟩ := embed_real_pair h
    exact ⟨r, _, _, hp, hg, hf⟩

/-- Twice as many real rows suffice to match the complex bound. -/
theorem hornChannelExponent_double_le_complex (r : ℕ) {δ : ℝ} (hδ : 0 < δ) (hlt : δ < 1 / 2) :
    hornChannelExponent (2 * r + 1) δ ≤ complexHornChannelExponent r δ := by
  unfold complexHornChannelExponent
  apply le_csInf
  · obtain ⟨R, S, h, hγ⟩ := exists_openHornFeasible_sample r hδ
    obtain ⟨hp, hg, _⟩ := embed_real_pair h
    exact ⟨_, _, _, hp, hγ.trans_eq hg.symm, rfl⟩
  · rintro v ⟨A, B, h, hγ, rfl⟩
    obtain ⟨R, S, hp, hg, hf⟩ := Realification.realize (doubledIndex r) h
    exact (hornChannelExponent_le_of_open_feasible hδ hlt hp (hγ.trans_eq hg)).trans_eq hf.symm

/-- No finite size can stabilize the complex hierarchy. Every size strictly
larger than twice the source size improves the exponent. -/
theorem complexHornChannelExponent_lt_of_double_lt {r s : ℕ} (hrs : 2 * r + 1 < s)
    {δ : ℝ} (hδ : 0 < δ) (hlt : δ < 1 / 2) :
    complexHornChannelExponent s δ < complexHornChannelExponent r δ :=
  lt_of_le_of_lt (complexHornChannelExponent_le_real s hδ)
    ((hornChannelExponent_strictAnti hδ hlt hrs).trans_le
      (hornChannelExponent_double_le_complex r hδ hlt))

/-- There is a strict adjacent step with source size in every interval [m, 2m]. -/
theorem exists_complexHornChannel_strict_step (r : ℕ) {δ : ℝ} (hδ : 0 < δ) (hlt : δ < 1 / 2) :
    ∃ k : ℕ, r ≤ k ∧ k ≤ 2 * r + 1 ∧
      complexHornChannelExponent (k + 1) δ < complexHornChannelExponent k δ := by
  by_contra! h
  have hle (s : ℕ) (hrs : r ≤ s) (hs : s ≤ 2 * r + 2) :
      complexHornChannelExponent r δ ≤ complexHornChannelExponent s δ := by
    induction s, hrs using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (ih (by omega)).trans (h k hk (by omega))
  exact (complexHornChannelExponent_lt_of_double_lt (Nat.lt_succ_self (2 * r + 1)) hδ hlt).not_ge
    (hle _ (by omega) le_rfl)

/-! ## Exact transfer through size three and the strict step to size four -/

private theorem entropy_of_matching_spectrum {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hc : M.charpoly = (mapRealToComplex N).charpoly) :
    complexVonNeumannEntropy M = vonNeumannEntropy N := by
  have hC := mapRealToComplex_isHermitian hN
  have he := (hM.eigenvalues_eq_eigenvalues_iff hC).mpr hc
  rw [← complexVonNeumannEntropy_mapRealToComplex hN]
  simp only [complexVonNeumannEntropy, hM, hC, ↓reduceDIte, he]

private theorem posDef_of_matching_square {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hc : (A * A).charpoly = (mapRealToComplex (R * R)).charpoly)
    (hR : R.PosDef) : A.PosDef := by
  have hd : (A * A).det = (mapRealToComplex (R * R)).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, hc]
  have he : (mapRealToComplex (R * R)).det = ((R * R).det : ℂ) :=
    (Complex.ofRealHom.map_det _).symm
  have hn := hR.posSemidef.posDef_iff_det_ne_zero.mp hR
  apply hA.posDef_iff_det_ne_zero.mpr
  intro hz
  rw [he, Matrix.det_mul, Matrix.det_mul, hz, zero_mul] at hd
  exact mul_ne_zero hn hn (Complex.ofReal_eq_zero.mp hd.symm)

/-- Through size three, complex feasible pairs transfer to real feasible pairs
at the same overlap and entropy cost. The transfer preserves nonsingularity
in the direction needed to rule out singular complex minimizers. -/
theorem complexHornChannel_realization {r : ℕ} (hr : r ≤ 2)
    {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (h : IsComplexHornChannelSqrtPair A B) :
    ∃ R S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ,
      IsHornChannelSqrtPair R S ∧ complexHornChannelGamma A B = hornChannelGamma R S ∧
      complexHornChannelPhi A B = hornChannelPhi R S ∧
      (R.PosDef → A.PosDef) ∧ (S.PosDef → B.PosDef) := by
  obtain ⟨hA, hB, htr⟩ := h
  obtain ⟨R, S, hR, hS, hcA, hcB, hc, hov⟩ := HermitianPair.real_realization hr hA hB
  simp only [← Matrix.map_mul] at hcA hcB hc hov
  have hadd : (R * R).map Complex.ofRealHom + (S * S).map Complex.ofRealHom =
      mapRealToComplex (R * R + S * S) := by simp [mapRealToComplex, Matrix.map_add]
  rw [hadd] at hc
  have htrace : (A * A + B * B).trace = (mapRealToComplex (R * R + S * S)).trace := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, hc]
  rw [htr, trace_mapRealToComplex] at htrace
  have hRR := (posSemidef_sq_of_isHermitian hR.isHermitian).isHermitian
  have hSS := (posSemidef_sq_of_isHermitian hS.isHermitian).isHermitian
  have hAA := (posSemidef_sq_of_isHermitian_complex hA.isHermitian).isHermitian
  have hBB := (posSemidef_sq_of_isHermitian_complex hB.isHermitian).isHermitian
  refine ⟨R, S, ⟨hR, hS, Complex.ofReal_injective (by simpa using htrace.symm)⟩, ?_, ?_,
    posDef_of_matching_square hA hcA, posDef_of_matching_square hB hcB⟩
  · unfold complexHornChannelGamma hornChannelGamma
    change (A * B).trace = (mapRealToComplex (R * S)).trace at hov
    rw [hov, trace_mapRealToComplex, Complex.ofReal_re]
  · unfold complexHornChannelPhi hornChannelPhi
    rw [entropy_of_matching_spectrum hAA hRR hcA, entropy_of_matching_spectrum hBB hSS hcB,
      entropy_of_matching_spectrum (hAA.add hBB) (hRR.add hSS) hc]

/-- Equality of the two optimization problems through three rows.
Both directions preserve the strict overlap constraint exactly. -/
theorem complexHornChannelExponent_eq_real {r : ℕ} (hr : r ≤ 2) (δ : ℝ) :
    complexHornChannelExponent r δ = hornChannelExponent r δ := by
  unfold complexHornChannelExponent hornChannelExponent
  apply congrArg sInf
  ext v
  constructor
  · rintro ⟨A, B, h, hγ, rfl⟩
    obtain ⟨R, S, hp, hg, hf, _⟩ := complexHornChannel_realization hr h
    exact ⟨R, S, hp, hγ.trans_eq hg, hf⟩
  · rintro ⟨R, S, h, hγ, rfl⟩
    obtain ⟨hp, hg, hf⟩ := embed_real_pair h
    exact ⟨_, _, hp, hγ.trans_eq hg.symm, hf.symm⟩

/-- The infimum with a strict overlap constraint is attained on the closed
feasible set through size three, for every interior relative distance. -/
theorem exists_complexHornChannel_minimizer {r : ℕ} (hr : r ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hlt : δ < 1 / 2) :
    ∃ A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, IsComplexHornChannelSqrtPair A B ∧
      1 - 2 * δ ≤ complexHornChannelGamma A B ∧
      complexHornChannelPhi A B = complexHornChannelExponent r δ ∧
      ∀ X Y : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, IsComplexHornChannelSqrtPair X Y →
        1 - 2 * δ ≤ complexHornChannelGamma X Y →
          complexHornChannelExponent r δ ≤ complexHornChannelPhi X Y := by
  obtain ⟨R, S, ⟨hp, hg⟩, hf, hm⟩ := exists_hornChannel_global_minimizer r hδ hlt
  obtain ⟨hp', hg', hf'⟩ := embed_real_pair hp
  rw [complexHornChannelExponent_eq_real hr]
  refine ⟨_, _, hp', hg.trans_eq hg'.symm, hf'.trans hf, ?_⟩
  intro X Y h hγ
  obtain ⟨T, W, htw, hγ', hφ, _⟩ := complexHornChannel_realization hr h
  exact (hm T W ⟨htw, hγ.trans_eq hγ'⟩).trans_eq hφ.symm

/-- All closed complex minimizers through size three are positive definite. -/
theorem complexHornChannel_minimizer_posDef {r : ℕ} (hr : r ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hlt : δ < 1 / 2)
    {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (h : IsComplexHornChannelSqrtPair A B)
    (hg : 1 - 2 * δ ≤ complexHornChannelGamma A B)
    (hf : complexHornChannelPhi A B = complexHornChannelExponent r δ) :
    A.PosDef ∧ B.PosDef := by
  obtain ⟨R, S, hp, hγ, hφ, hA, hB⟩ := complexHornChannel_realization hr h
  rw [hφ, complexHornChannelExponent_eq_real hr] at hf
  obtain ⟨hR, hS⟩ := hornChannel_global_minimizer_posDef hδ hlt ⟨hp, hg.trans_eq hγ⟩ hf
  exact ⟨hA hR, hB hS⟩

/-- Strict improvement in the full complex hierarchy at each of the first
three steps. At the final step only the source needs a real realization. -/
theorem complexHornChannelExponent_succ_lt {r : ℕ} (hr : r ≤ 2)
    {δ : ℝ} (hδ : 0 < δ) (hlt : δ < 1 / 2) :
    complexHornChannelExponent (r + 1) δ < complexHornChannelExponent r δ := by
  rw [complexHornChannelExponent_eq_real hr]
  exact lt_of_le_of_lt (complexHornChannelExponent_le_real _ hδ)
    (hornChannelExponent_succ_lt r hδ hlt)

/-- **Certified Rational Rank-Three Upper Bound on the Full Complex Hermitian Horn–Channel Rate**:
`κ_{ch, ℂ}^{[2]}(1 / 5) = κ_{ch, ℝ}^{[2]}(1 / 5) < 11469 / 25000 = 0.45876`. -/
theorem complexHornChannel_rank_three_one_fifth_lt_record :
    complexHornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) < (11469 : ℝ) / (25000 : ℝ) :=
  (complexHornChannelExponent_eq_real (r := 2) le_rfl _).trans_lt
    hornChannel_rank_three_one_fifth_lt_record

/-! ## Settled questions -/

/-- **Exact Harmonic Leakage Dichotomy for Moving-Subspace Code Bounds (Barg `arXiv:2609.01860`)**:
In Barg's moving-subspace projection framework on `{±1}ⁿ`, the upward and downward shell transition
weights satisfy `p_{i, i+1} + p_{i, i-1} = 1` if and only if the harmonic degree is `k = 0`, and
are strictly sub-stochastic (`p_{i, i+1} + p_{i, i-1} < 1`) at every shell whenever `1 ≤ k ≤ n`. -/
@[open_question, search_keys "moving subspace projection bound binary codes" "Barg 2026 MRRW tridiagonal substochastic" "harmonic degree k moving subspace"]
def MovingSubspaceHarmonicSubstochasticDichotomy : Prop :=
  ∀ n k i : ℕ, 0 < n → k ≤ n → i ≤ n →
    ((movingTransitionUp n k i + movingTransitionDown n k i = 1 ↔ k = 0) ∧
      (1 ≤ k → movingTransitionUp n k i + movingTransitionDown n k i < 1))

theorem movingSubspaceHarmonicSubstochasticDichotomy_proved :
    MovingSubspaceHarmonicSubstochasticDichotomy := by
  intro n k i hn hk hi
  exact ⟨movingTransition_conservative_iff_ground_harmonic hn hk hi,
    fun hk_pos => movingTransition_strictly_substochastic_of_pos_harmonic hn hk_pos hk hi⟩

/-- **Exact Block-Isometric Embedding of Real Horn–Channel Pairs into Output-Symmetric CQ Channels
(Alrabiah–Guruswami `arXiv:2608.09347` §1.2 & Gay–Jeronimo–Liu `arXiv:2608.20287` §8)**:
For every finite dimension `m` and every real square-root pair `(A, B)` on `Fin m` with
`tr(A² + B²) = 1` and commuting reflexive pseudoinverses `(Ainv, Binv)`, the `2m`-dimensional
block cq channel `(blockChannelZero A B, blockChannelOne A B)` is output-symmetric under
`diag(I, -I)` and satisfies `tr(σ_zero M_invSq σ_one M_invSq) = (1 - 2 tr(A B)) / 2`. -/
@[open_question, search_keys "binary code rate bounds classical-quantum channels" "Horn-channel hierarchy pretty good measurement" "output-symmetric four-dimensional cq channel honeycomb"]
def BlockIsometricHornToCqChannelEmbedding : Prop :=
  ∀ (m : ℕ) (A B Ainv Binv : Matrix (Fin m) (Fin m) ℝ),
    Matrix.trace (A * A) + Matrix.trace (B * B) = 1 →
    A * Ainv = Ainv * A → A * Ainv * A = A →
    B * Binv = Binv * B → B * Binv * B = B →
    blockSymmetryInvolution (Fin m) * blockChannelZero A B * blockSymmetryInvolution (Fin m) =
      blockChannelOne A B ∧
    Matrix.trace (blockChannelZero A B * blockSumInvSqrt Ainv Binv *
      blockChannelOne A B * blockSumInvSqrt Ainv Binv) =
      (1 - (2 : ℝ) * Matrix.trace (A * B)) / (2 : ℝ)

theorem blockIsometricHornToCqChannelEmbedding_proved :
    BlockIsometricHornToCqChannelEmbedding := by
  intro m A B Ainv Binv htr hAc hAm hBc hBm
  exact ⟨blockChannel_output_symmetric A B,
    blockChannel_pgm_error_eq_half_sub_overlap A B Ainv Binv htr hAc hAm hBc hBm⟩

/-- **Infinite-Dimensional Commuting Horn–Channel First-MRRW Barrier**:
Across every finite dimension `m ≥ 1`, every commuting positive-semidefinite Horn–channel pair on
`Fin m` with `Γ_ch ≥ 1 - 2 δ` (`0 < δ < 1 / 2`) satisfies `Φ_ch ≥ firstMrrwRate δ`, proving that
non-commutativity (`K L ≠ L K`) is strictly necessary to improve upon the first MRRW bound at any
level of the infinite Horn–channel hierarchy. -/
@[open_question, search_keys "Horn-channel hierarchy commuting barrier" "MRRW first bound commuting operators" "Gay Jeronimo Liu honeycomb hierarchy"]
def CommutingHornChannelFirstMrrwBarrier : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℝ) (δ : ℝ),
    (∀ i : Fin m, 0 ≤ a i) → (∀ i : Fin m, 0 ≤ b i) →
    (∑ i : Fin m, (a i + b i)) = 1 →
    0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    1 - (2 : ℝ) * δ ≤ (2 : ℝ) * (∑ i : Fin m, Real.sqrt (a i * b i)) →
    firstMrrwRate δ ≤
      ∑ i : Fin m,
        (if a i + b i = 0 then 0 else (a i + b i) * binaryEntropy (b i / (a i + b i)))

theorem commutingHornChannelFirstMrrwBarrier_proved :
    CommutingHornChannelFirstMrrwBarrier := by
  intro m a b δ ha hb htr hδp hδl hgam
  exact commuting_hornChannel_ge_firstMrrwRate a b ha hb htr hδp hδl hgam

/-- **Classical Commuting CQ-Channel Elias–Bassalygo Barrier (`arXiv:2608.09347` §1.1)**:
Across every finite dimension `m ≥ 1`, every commuting binary-input cq channel on `Fin m` with PGM
bit-error rate at most `δ ∈ (0, 1 / 2)` has uniform-prior Holevo capacity at least
`eliasBassalygoRate δ = 1 - H(J(δ))`. -/
@[open_question, search_keys "pretty good criterion classical channel barrier" "Elias-Bassalygo bound pretty good measurement" "Alrabiah Guruswami cq channel optimization"]
def ClassicalCommutingCqEliasBassalygoBarrier : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℝ) (δ : ℝ),
    (∀ i : Fin m, 0 ≤ a i) → (∀ i : Fin m, 0 ≤ b i) →
    (∑ i : Fin m, a i) = 1 → (∑ i : Fin m, b i) = 1 →
    0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    (∑ i : Fin m, if a i + b i = 0 then 0 else (a i * b i) / (a i + b i)) ≤ δ →
    eliasBassalygoRate δ ≤
      1 - ∑ i : Fin m,
        (if a i + b i = 0 then 0 else ((a i + b i) / (2 : ℝ)) * binaryEntropy (b i / (a i + b i)))

theorem classicalCommutingCqEliasBassalygoBarrier_proved :
    ClassicalCommutingCqEliasBassalygoBarrier := by
  intro m a b δ ha hb htra htrb hδp hδl hpe
  exact commuting_cq_holevo_ge_eliasBassalygoRate a b ha hb htra htrb hδp hδl hpe

/-- **Unconditional Infinite Strict Decrease of the Real Orthogonal Horn–Channel Hierarchy**:
Within the real symmetric / orthogonal `O(r + 1)` subfamily (`arXiv:2608.20287`, §8 after Eq. (103)),
for every relative distance `δ ∈ (0, 1 / 2)` and every hierarchy level `r ∈ ℕ`, every real
global minimizer `(A*, B*) ∈ closedHornFeasible r δ` is strictly positive definite
(`A*.PosDef ∧ B*.PosDef`), and the real Horn–channel rate-bound sequence
`r ↦ κ_{ch, ℝ}^{[r]}(δ)` (`hornChannelExponent r δ`) is unconditionally strictly decreasing
(`StrictAnti`), strictly separating `κ_{ch, ℝ}^{[2]}(δ) < κ_{ch, ℝ}^{[1]}(δ) < κ_{ch, ℝ}^{[0]}(δ) = firstMrrwRate δ`. -/
@[open_question, search_keys "real orthogonal Horn-channel hierarchy strict decrease" "O(m) subfamily Horn channel positive definite minimizer" "strictly decreasing real Horn channel rate bounds MRRW"]
def UnconditionalInfiniteStrictRealHornChannelHierarchy : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    (∀ (r : ℕ) (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ),
      (A, B) ∈ closedHornFeasible r δ →
      hornChannelPhi A B = hornChannelExponent r δ →
      A.PosDef ∧ B.PosDef) ∧
    StrictAnti (fun r : ℕ => hornChannelExponent r δ)

theorem unconditionalInfiniteStrictRealHornChannelHierarchy_proved :
    UnconditionalInfiniteStrictRealHornChannelHierarchy := by
  intro δ hδp hδl
  exact ⟨fun r _ _ hmem hphi => hornChannel_global_minimizer_posDef hδp hδl hmem hphi,
    hornChannelExponent_strictAnti hδp hδl⟩

/-- **Certified Rational Rank-Three Horn–Channel Rate Bound at Relative Distance One-Fifth
(`arXiv:2608.20287` Table 3)**:
At relative minimum distance `δ = 1 / 5`, both the full complex Hermitian and real orthogonal
rank-three Horn–channel rate bounds satisfy the exact rational certificate
`κ_{ch, ℂ}^{[2]}(1 / 5) ≤ κ_{ch, ℝ}^{[2]}(1 / 5) < 11469 / 25000 = 0.45876`, strictly improving
upon MRRW-1 (`0.468995594`), MRRW-2 (`0.461359604`), Alrabiah–Guruswami 2MQC (`0.459676098`), and
Gay–Jeronimo–Liu's first honeycomb bound `κ_HC(1 / 5)` (`0.458906624`). -/
@[open_question, search_keys "certified rank-three Horn-channel rate bound delta one fifth" "kappa_ch rank 3 honeycomb binary code rate bound" "rational certificate improving MRRW2 and honeycomb bound"]
def CertifiedRankThreeHornChannelRecordOneFifth : Prop :=
  complexHornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) ≤
      hornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) ∧
    hornChannelExponent 2 ((1 : ℝ) / (5 : ℝ)) < (11469 : ℝ) / (25000 : ℝ) ∧
    (117248 : ℝ) / (250000 : ℝ) < firstMrrwRate ((1 : ℝ) / (5 : ℝ))

theorem certifiedRankThreeHornChannelRecordOneFifth_proved :
    CertifiedRankThreeHornChannelRecordOneFifth :=
  ⟨complexHornChannelExponent_le_real 2 (by norm_num),
    hornChannel_rank_three_one_fifth_lt_record,
    firstMrrwRate_one_fifth_gt_benchmark⟩

/-! ## Open frontier questions -/

/-- **Gay–Jeronimo–Liu Complex Hermitian Horn–Channel Strict Hierarchy Question
(`arXiv:2608.20287`, §8, Proposition 8.6)**:
Over the full complex Hermitian family `𝓚_{r+1} ⊂ Herm_{r+1}(ℂ)²`, is the complex Horn–channel
rate-bound sequence `r ↦ κ_{ch, ℂ}^{[r]}(δ)` strictly decreasing (`StrictAnti`) for every
`δ ∈ (0, 1 / 2)`? -/
@[open_question, search_keys "Gay Jeronimo Liu Proposition 8.6" "complex Hermitian Horn-channel hierarchy strict decrease" "arXiv:2608.20287 Section 8"]
def ComplexHornChannelStrictHierarchyConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    StrictAnti (fun r : ℕ => complexHornChannelExponent r δ)

/-- The remaining problem starts at four to five rows. It suffices to treat
the case where the complex source does at least as well as the real target,
which would require a strict advantage over the real source. -/
theorem complexHornChannelStrictHierarchyConjecture_iff :
    ComplexHornChannelStrictHierarchyConjecture ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ r : ℕ, 3 ≤ r →
        complexHornChannelExponent r δ ≤ hornChannelExponent (r + 1) δ →
        complexHornChannelExponent (r + 1) δ < complexHornChannelExponent r δ := by
  constructor
  · intro h δ hδ hlt r _ _
    exact h δ hδ hlt (Nat.lt_succ_self r)
  · intro h δ hδ hlt
    apply strictAnti_nat_of_succ_lt
    intro r
    rcases Nat.lt_or_ge r 3 with hr | hr
    · exact complexHornChannelExponent_succ_lt (Nat.le_of_lt_succ hr) hδ hlt
    · rcases le_or_gt (complexHornChannelExponent r δ) (hornChannelExponent (r + 1) δ) with hle | hgt
      · exact h δ hδ hlt r hr hle
      · exact lt_of_le_of_lt (complexHornChannelExponent_le_real _ hδ) hgt

/-- **Asymptotic Binary Gilbert–Varshamov Rate Conjecture**:
Does every asymptotic family of binary codes of relative minimum distance `δ ∈ (0, 1 / 2)` have
rate bounded above by the Gilbert–Varshamov curve `1 - H(δ)`? -/
@[open_question, search_keys "asymptotic Gilbert-Varshamov conjecture binary codes" "R_2(delta) = 1 - H_2(delta)" "GV vs MRRW gap binary error-correcting codes"]
def AsymptoticBinaryGilbertVarshamovConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / (2 : ℝ) →
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ C : Finset (BinaryWord n),
          IsMinDistCode C (Nat.ceil (δ * (n : ℝ))) →
            (C.card : ℝ) ≤ (2 : ℝ) ^ ((1 - binaryEntropy δ + ε) * (n : ℝ))

end TruthMines.BinaryCodeRateBounds
