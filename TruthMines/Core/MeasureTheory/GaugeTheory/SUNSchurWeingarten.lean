module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphFourier
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# `SU(N)` Center Embeddings, `𝔰𝔲(N)` Exponential Curves, and Fundamental Schur–Weingarten Moments

Shared Haar-moment and Lie-exponential foundations on
`SUN N := Matrix.specialUnitaryGroup (Fin N) ℂ` with normalized bi-invariant probability Haar
measure `sunHaar N`, consolidating the `𝔰𝔲(N)` exponential map from the 4D plaquette-correlation
package, connecting the `SU(N)` fundamental representation to `CompactGraphFourier`, and
generalizing the `SU(3)` center embedding and fundamental Haar moment calculus to arbitrary `N`
(Schur 1905; Weyl, *The Classical Groups* (1939); Creutz, *J. Math. Phys.* **19** (1978),
2043–2046, Eqs. (22)–(23), p. 2045; Collins–Śniady, *Commun. Math. Phys.* **264** (2006),
773–795):

1. **Cyclic Center Embedding `ℤ_N ↪ SU(N)` via `ZMod.stdAddChar`**:
   - `centerPhase N k : SUN N` (`ZMod.stdAddChar k • 1`), `centerPhase_zero`, `centerPhase_mul`,
     and `centerPhase_inv`.
2. **Determinant-`1` `𝔰𝔲(N)` Exponential Curves, Fundamental Irreducibility, and Adjoint Schur
   Annihilation**:
   - `trace_hermitianBasis`, `det_unitaryExp_eq_one_of_trace_eq_zero`, and `sunExp B hBH hBtr t`;
   - Algebraic irreducibility `instIsIrreducibleSUNFundamental` of
     `CompactGraph.sunUnitaryInclusion N` and
     `sunFundamentalIrrepModel : CompactGraph.IrrepModel (SUN N)`;
   - `integral_sunHaar_conj_entry_eq_zero` (`∫_{SU(N)} (g X g⁻¹)_{ab} dμ = 0` whenever
     `Tr(X) = 0`), derived directly from `CompactGraph.averagedMatrix_eq_trace_smul`.
3. **Fundamental-Representation `SU(N)` Schur–Weingarten Orthogonality and Trace Contractions**:
   - Matrix-coefficient orthogonality `integral_sunHaar_entry_mul_conj_eq`
     (`∫_{SU(N)} g_{ij} conj(g_{kl}) dμ = δ_{ik} δ_{jl} / N` for all `N ≥ 1`; Creutz 1978,
     Eqs. (22)–(23), p. 2045), derived directly from `CompactGraph.schurCoefficients_self`;
   - First-moment vanishing `integral_sunHaar_trace_mul_eq_zero` (`∫_{SU(N)} Tr(g J) dμ = 0` for
     `N ≥ 2`) and `integral_sunHaar_entry_eq_zero`;
   - Second-moment trace pairing, sewing, and splitting identities derived by trace contraction
     (`integral_sunHaar_trace_mul_conj_trace_eq`, `integral_sunHaar_trace_mul_trace_inv`,
     `integral_sunHaar_trace_conj`), `integral_sunHaar_normSq_trace_mul_eq`, `sum_normSq_sun_eq`,
     and unit `L²` norm `integral_sunHaar_normSq_trace_mul_sun_eq_one` of right translates of the
     fundamental character.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Cyclic Center Embedding `ℤ_N ↪ SU(N)` via `ZMod.stdAddChar` -/

/-- Embedding of the cyclic center `ℤ_N` into `SU(N)` via `k ↦ ZMod.stdAddChar k • I_N`. -/
noncomputable def centerPhase (N : ℕ) [NeZero N] (k : ZMod N) : SUN N :=
  ⟨(ZMod.stdAddChar k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · have hnorm : star (ZMod.stdAddChar k) * ZMod.stdAddChar k = 1 := by
        rw [TruthMines.Core.LinearAlgebra.complex_star_mul_eq_norm_sq, ZMod.stdAddChar_apply,
          Circle.norm_coe]
        norm_num
      rw [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hnorm, one_smul]
    · have hpow : (ZMod.stdAddChar k) ^ N = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
          AddChar.map_zero_eq_one]
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hpow]⟩

theorem centerPhase_zero (N : ℕ) [NeZero N] : centerPhase N 0 = 1 := by
  apply Subtype.ext
  simp [centerPhase, AddChar.map_zero_eq_one]

theorem centerPhase_mul (N : ℕ) [NeZero N] (j k : ZMod N) :
    centerPhase N (j + k) = centerPhase N j * centerPhase N k := by
  apply Subtype.ext
  ext a b
  change (ZMod.stdAddChar (j + k) • (1 : Matrix (Fin N) (Fin N) ℂ)) a b =
    ((ZMod.stdAddChar j • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (ZMod.stdAddChar k • (1 : Matrix (Fin N) (Fin N) ℂ))) a b
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, AddChar.map_add_eq_mul]

theorem centerPhase_inv (N : ℕ) [NeZero N] (k : ZMod N) :
    (centerPhase N k)⁻¹ = centerPhase N (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← centerPhase_mul, add_neg_cancel, centerPhase_zero]

/-! ## Section 2: Determinant-`1` `𝔰𝔲(N)` Exponential Curves and Fundamental Irreducibility -/

/-- Trace of the orthonormal `N × N` Hermitian basis matrices `TruthMines.Core.LinearAlgebra.hermitianBasis N`. -/
theorem trace_hermitianBasis (N : ℕ) (α : Fin N × Fin N) :
    (TruthMines.Core.LinearAlgebra.hermitianBasis N α).trace = if α.1 = α.2 then 1 else 0 := by
  have h := TruthMines.Core.LinearAlgebra.hsInner_hermitianBasis_eq N α (1 : Matrix (Fin N) (Fin N) ℂ)
  have hhs : TruthMines.Core.LinearAlgebra.hsInner (TruthMines.Core.LinearAlgebra.hermitianBasis N α) 1 =
      (TruthMines.Core.LinearAlgebra.hermitianBasis N α).trace := by
    unfold TruthMines.Core.LinearAlgebra.hsInner
    rw [(TruthMines.Core.LinearAlgebra.hermitianBasis_isHermitian N α).eq, mul_one]
  rw [hhs] at h
  rcases α with ⟨i, j⟩
  dsimp only at h ⊢
  split_ifs with hdiag
  · subst hdiag
    simp [h]
  · by_cases hlt : i < j
    · have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) j i = 0 :=
        Matrix.one_apply_ne (Ne.symm (ne_of_lt hlt))
      have h2 : (1 : Matrix (Fin N) (Fin N) ℂ) i j = 0 :=
        Matrix.one_apply_ne (ne_of_lt hlt)
      simp [h, hdiag, hlt, h1, h2]
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hdiag)
      have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) j i = 0 :=
        Matrix.one_apply_ne (ne_of_lt hgt)
      have h2 : (1 : Matrix (Fin N) (Fin N) ℂ) i j = 0 :=
        Matrix.one_apply_ne (Ne.symm (ne_of_lt hgt))
      simp [h, hdiag, hlt, h1, h2]

/-- For every Hermitian matrix `B` with `Tr(B) = 0`, `exp(t i B)` has determinant `1`. -/
theorem det_unitaryExp_eq_one_of_trace_eq_zero {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) :
    (TruthMines.Core.LinearAlgebra.unitaryExp B t).det = 1 := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hBH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hUUh : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hBH.eigenvectorUnitary.2
  let z : ℂ := (t : ℂ) * Complex.I
  have hsmul : t • (Complex.I • B) = z • B := by
    ext i j; simp [z, Complex.real_smul, mul_assoc]
  unfold TruthMines.Core.LinearAlgebra.unitaryExp
  have hsum : (∑ k : Fin N, (hBH.eigenvalues k : ℂ)) = B.trace := by
    simpa using hBH.trace_eq_sum_eigenvalues.symm
  rw [hsmul, TruthMines.Core.LinearAlgebra.exp_smul_isHermitian_eq_conj_diagonal hBH z,
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUUh,
    Matrix.det_one, one_mul, Matrix.det_diagonal, ← Complex.exp_sum, ← Finset.mul_sum,
    hsum, hBtr, mul_zero, Complex.exp_zero]

/-- `exp(t i B)` as an element of `SU(N)` for traceless Hermitian `B`. -/
noncomputable def sunExp {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) : SUN N :=
  ⟨TruthMines.Core.LinearAlgebra.unitaryExp B t, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨TruthMines.Core.LinearAlgebra.unitaryExp_mem_unitaryGroup hBH t,
      det_unitaryExp_eq_one_of_trace_eq_zero hBH hBtr t⟩⟩

private def sunPhasePair {N : ℕ} (a b : Fin N) (hab : a ≠ b) : SUN N :=
  ⟨Matrix.diagonal (fun c => if c = a then Complex.I else if c = b then -Complex.I else 1), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext r s
      by_cases hrs : r = s
      · subst hrs
        simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq]
        split_ifs <;> simp
      · simp [hrs]
    · rw [Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      have hb_mem : b ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase _ _ hb_mem]
      have hrest : ∏ c ∈ (Finset.univ.erase a).erase b,
          (if c = a then Complex.I else if c = b then -Complex.I else (1 : ℂ)) = 1 := by
        refine Finset.prod_eq_one fun c hc => ?_
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        simp [hca, hcb]
      simp [hab.symm, hrest]⟩

private def sunSignedSwap {N : ℕ} (a b : Fin N) (hab : a ≠ b) : SUN N :=
  ⟨(Equiv.swap a b).permMatrix ℂ *
      Matrix.diagonal (fun c => if c = b then (-1 : ℂ) else 1), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Submonoid.mul_mem _ ?_ ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
        ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
    · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext r s
      by_cases hrs : r = s
      · subst hrs
        simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Matrix.one_apply_eq]
        split_ifs <;> norm_num
      · simp [hrs]
    · rw [Matrix.det_mul, Matrix.det_permutation, Equiv.Perm.sign_swap hab,
        Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
      have hrest : ∏ c ∈ Finset.univ.erase b,
          (if c = b then (-1 : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun c hc => by simp [(Finset.mem_erase.mp hc).1]
      simp [hrest]⟩

/-- The fundamental representation `CompactGraph.sunUnitaryInclusion N` of `SU(N)` on `ℂ^N` is
irreducible for every `N ≥ 1`. -/
instance instIsIrreducibleSUNFundamental (N : ℕ) [NeZero N] :
    Representation.IsIrreducible
      (CompactGraph.asRepresentation (CompactGraph.sunUnitaryInclusion N)) where
  exists_pair_ne := by
    let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
    let v₀ : Fin N → ℂ := Pi.single i₀ 1
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have hmem : v₀ ∈
        (⊤ : Subrepresentation
          (CompactGraph.asRepresentation (CompactGraph.sunUnitaryInclusion N))).toSubmodule :=
      Submodule.mem_top
    rw [← h] at hmem
    have hmem' : v₀ ∈ (⊥ : Submodule ℂ (Fin N → ℂ)) := hmem
    have h0 : v₀ = 0 := (Submodule.mem_bot ℂ).mp hmem'
    have h10 : (1 : ℂ) = 0 := by simpa [v₀] using congrFun h0 i₀
    exact one_ne_zero h10
  eq_bot_or_eq_top W := by
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · refine Or.inr (Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun w _ => ?_))
      have hne : W.toSubmodule ≠ ⊥ :=
        fun h => hbot (Subrepresentation.toSubmodule_injective h)
      have hv_ex : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
        by_contra! hall0
        exact hne (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℂ).mpr (hall0 x hx))
      obtain ⟨v, hvW, hv0⟩ := hv_ex
      obtain ⟨j₀, hvj₀_raw⟩ := Function.ne_iff.mp hv0
      have hvj₀ : v j₀ ≠ 0 := hvj₀_raw
      have hj₀_mem : Pi.single j₀ (1 : ℂ) ∈ W.toSubmodule := by
        by_cases hall : ∀ b : Fin N, b = j₀
        · have hv_eq : (v j₀)⁻¹ • v = Pi.single j₀ (1 : ℂ) := by
            ext c
            rw [hall c]
            simp [inv_mul_cancel₀ hvj₀]
          rw [← hv_eq]
          exact W.toSubmodule.smul_mem (v j₀)⁻¹ hvW
        · push Not at hall
          obtain ⟨b, hb⟩ := hall
          let P := sunPhasePair j₀ b hb.symm
          have hPv : (CompactGraph.asRepresentation (CompactGraph.sunUnitaryInclusion N)) P v ∈
              W.toSubmodule :=
            W.apply_mem_toSubmodule P hvW
          have hPiv : (CompactGraph.asRepresentation (CompactGraph.sunUnitaryInclusion N)) P⁻¹ v ∈
              W.toSubmodule :=
            W.apply_mem_toSubmodule P⁻¹ hvW
          let u : Fin N → ℂ :=
            ((1 : ℂ) / 2) • v - ((1 + Complex.I) / 4) •
              ((CompactGraph.asRepresentation (CompactGraph.sunUnitaryInclusion N)) P v) -
            ((1 - Complex.I) / 4) •
              ((CompactGraph.asRepresentation (CompactGraph.sunUnitaryInclusion N)) P⁻¹ v)
          have huW : u ∈ W.toSubmodule :=
            W.toSubmodule.sub_mem
              (W.toSubmodule.sub_mem (W.toSubmodule.smul_mem _ hvW)
                (W.toSubmodule.smul_mem _ hPv))
              (W.toSubmodule.smul_mem _ hPiv)
          have hPinv_coe : (P⁻¹ : SUN N).1 = (P.1)ᴴ := by
            change (star P).1 = (P.1)ᴴ
            simp [Matrix.star_eq_conjTranspose]
          have hu_eq : u = v j₀ • Pi.single j₀ (1 : ℂ) := by
            ext c
            change ((1 : ℂ) / 2) * v c -
              ((1 + Complex.I) / 4) * (P.1 *ᵥ v) c -
              ((1 - Complex.I) / 4) * ((P⁻¹).1 *ᵥ v) c =
              v j₀ * (Pi.single j₀ (1 : ℂ) : Fin N → ℂ) c
            rw [hPinv_coe]
            dsimp only [P, sunPhasePair]
            rw [Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
            have hstarI : star Complex.I = -Complex.I := by simp
            by_cases hcj : c = j₀
            · subst hcj
              simp only [↓reduceIte, Pi.star_apply, hstarI, Pi.single_eq_same, mul_one]
              ring_nf; rw [Complex.I_sq]; ring
            · by_cases hcb : c = b
              · subst hcb
                simp only [hcj, ↓reduceIte, Pi.star_apply, star_neg, hstarI, neg_neg,
                  Pi.single_eq_of_ne hcj, mul_zero]
                ring_nf; rw [Complex.I_sq]; ring
              · simp only [hcj, hcb, ↓reduceIte, Pi.star_apply, star_one,
                  Pi.single_eq_of_ne hcj, mul_zero]
                ring
          have hsmul := W.toSubmodule.smul_mem (v j₀)⁻¹ huW
          rwa [hu_eq, smul_smul, inv_mul_cancel₀ hvj₀, one_smul] at hsmul
      have hall_single : ∀ k : Fin N, Pi.single k (1 : ℂ) ∈ W.toSubmodule := by
        intro k
        by_cases hk : k = j₀
        · subst hk; exact hj₀_mem
        · let S := sunSignedSwap k j₀ hk
          have hSj := W.apply_mem_toSubmodule S hj₀_mem
          have hS_eq : (CompactGraph.asRepresentation (CompactGraph.sunUnitaryInclusion N)) S
              (Pi.single j₀ (1 : ℂ)) = (-1 : ℂ) • Pi.single k (1 : ℂ) := by
            change S.1 *ᵥ Pi.single j₀ (1 : ℂ) = (-1 : ℂ) • Pi.single k (1 : ℂ)
            dsimp only [S, sunSignedSwap]
            rw [← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, ite_eq_left rfl, mul_one,
              Matrix.permMatrix_mulVec]
            ext c
            simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hck : c = k
            · subst hck
              simp [Equiv.swap_apply_left]
            · have hne_j : Equiv.swap k j₀ c ≠ j₀ := by
                intro h
                apply hck
                have h2 := congrArg (Equiv.swap k j₀) h
                simpa [Equiv.swap_apply_right] using h2
              simp [Pi.single_eq_of_ne hne_j, Pi.single_eq_of_ne hck]
          have hneg := W.toSubmodule.smul_mem (-1 : ℂ) hSj
          rw [hS_eq, smul_smul] at hneg
          norm_num at hneg
          exact hneg
      have hw_sum : w = ∑ k : Fin N, w k • Pi.single k (1 : ℂ) := by
        ext c
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hw_sum]
      exact Submodule.sum_mem W.toSubmodule fun k _ =>
        W.toSubmodule.smul_mem (w k) (hall_single k)

/-- Bundled `CompactGraph.IrrepModel` for the `N`-dimensional fundamental representation
`CompactGraph.sunUnitaryInclusion N` of `SU(N)` (`N ≥ 1`), packaging `instIsIrreducibleSUNFundamental`
for downstream `WilsonSpinNetworks` / `IrreducibleSpinNetworkBasis` and central character-expansion
applications. -/
def sunFundamentalIrrepModel : (N : ℕ) → [NeZero N] → CompactGraph.IrrepModel (SUN N)
  | 0, h => False.elim (h.out rfl)
  | n + 1, _ =>
    { dimensionMinusOne := n
      matrices := CompactGraph.sunUnitaryInclusion (n + 1)
      continuous_matrices := CompactGraph.continuous_sunUnitaryInclusion (n + 1)
      irreducible_matrices := inferInstance }

/-- Schur's lemma on the traceless adjoint representation of `SU(N)`:
for every traceless `N × N` complex matrix `X` (`X.trace = 0`), averaging `g X g⁻¹` over
`sunHaar N` yields `0` on every matrix entry. -/
theorem integral_sunHaar_conj_entry_eq_zero {N : ℕ}
    {X : Matrix (Fin N) (Fin N) ℂ} (hXtr : X.trace = 0) (a b : Fin N) :
    ∫ g : SUN N, (g.1 * X * (g⁻¹).1) a b ∂(sunHaar N) = 0 := by
  by_cases hN0 : N = 0
  · subst hN0; exact Fin.elim0 a
  have : NeZero N := ⟨hN0⟩
  have havg := CompactGraph.averagedMatrix_apply (sunHaar N)
    (CompactGraph.sunUnitaryInclusion N) (CompactGraph.sunUnitaryInclusion N)
    (CompactGraph.continuous_sunUnitaryInclusion N)
    (CompactGraph.continuous_sunUnitaryInclusion N) X a b
  have hsc := congrFun (congrFun (CompactGraph.averagedMatrix_eq_trace_smul (sunHaar N)
    (CompactGraph.sunUnitaryInclusion N) (CompactGraph.continuous_sunUnitaryInclusion N) X) a) b
  simpa [CompactGraph.orbit, CompactGraph.sunUnitaryInclusion, hXtr] using havg.symm.trans hsc

/-! ## Section 3: Fundamental `SU(N)` Schur–Weingarten Orthogonality and Trace Contractions -/

/-- Exact fundamental-representation `SU(N)` Schur–Weingarten matrix-coefficient orthogonality
(Creutz, *J. Math. Phys.* **19** (1978), Eqs. (22)–(23), p. 2045):
for every `N ≥ 1` and `i, j, k, l : Fin N`,
`∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N) = if i = k ∧ j = l then 1 / N else 0`. -/
theorem integral_sunHaar_entry_mul_conj_eq
    (N : ℕ) [NeZero N] (i j k l : Fin N) :
    (∫ g : SUN N, g.1 i j * star (g.1 k l) ∂(sunHaar N)) =
      if i = k ∧ j = l then (1 : ℂ) / (N : ℂ) else 0 := by
  have h := CompactGraph.schurCoefficients_self (sunHaar N)
    (CompactGraph.sunUnitaryInclusion N) (CompactGraph.continuous_sunUnitaryInclusion N) k l i j
  rw [Fintype.card_fin, ite_div, zero_div] at h
  exact h

/-- First-moment Haar vanishing of the complex linear trace `Tr(g J)` on `SU(N)` for `N ≥ 2`. -/
theorem integral_sunHaar_trace_mul_eq_zero
    {N : ℕ} (hN : 2 ≤ N) (J : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (g.1 * J).trace ∂(sunHaar N)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let I_c : ℂ := ∫ g : SUN N, (g.1 * J).trace ∂(sunHaar N)
  change I_c = 0
  have hshift : ∀ k : ZMod N, (ZMod.stdAddChar k : ℂ) * I_c = I_c := by
    intro k
    have hmul_eq : ∀ g : SUN N,
        (((centerPhase N k * g).1) * J).trace = (ZMod.stdAddChar k : ℂ) * (g.1 * J).trace := by
      intro g
      have hcp : (centerPhase N k).1 =
          (ZMod.stdAddChar k : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
      change ((centerPhase N k).1 * g.1 * J).trace = _
      rw [hcp, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    calc (ZMod.stdAddChar k : ℂ) * I_c
        = ∫ g : SUN N, (ZMod.stdAddChar k : ℂ) * (g.1 * J).trace ∂(sunHaar N) :=
            (integral_const_mul _ _).symm
      _ = ∫ g : SUN N, (((centerPhase N k * g).1) * J).trace ∂(sunHaar N) := by
            simp_rw [hmul_eq]
      _ = I_c :=
            integral_mul_left_eq_self (μ := sunHaar N) (fun g : SUN N => (g.1 * J).trace)
              (centerPhase N k)
  have hsum : (∑ k : ZMod N, (ZMod.stdAddChar k : ℂ)) * I_c = (N : ℂ) * I_c := by
    rw [Finset.sum_mul]
    simp_rw [hshift]
    simp [ZMod.card N]
  have hne : (ZMod.stdAddChar : AddChar (ZMod N) ℂ) ≠ 0 := by
    intro h0
    have h10 : (ZMod.stdAddChar : AddChar (ZMod N) ℂ) 1 =
        (ZMod.stdAddChar : AddChar (ZMod N) ℂ) 0 := by
      rw [h0, AddChar.zero_apply, AddChar.zero_apply]
    let _ : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero (ZMod.injective_stdAddChar h10)
  rw [AddChar.sum_eq_zero_iff_ne_zero.mpr hne, zero_mul] at hsum
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hsum.symm).resolve_left hN_ne

/-- First-moment Haar vanishing of every matrix entry `g_{ij}` on `SU(N)` for `N ≥ 2`. -/
theorem integral_sunHaar_entry_eq_zero
    {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    (∫ g : SUN N, g.1 i j ∂(sunHaar N)) = 0 := by
  have hpt : ∀ g : SUN N, (g.1 * Matrix.single j i (1 : ℂ)).trace = g.1 i j :=
    fun g => by simpa using Matrix.trace_mul_single g.1 j i (1 : ℂ)
  simpa only [hpt] using integral_sunHaar_trace_mul_eq_zero hN (Matrix.single j i (1 : ℂ))

/-- Exact sesquilinear `SU(N)` Weingarten trace pairing:
`∫ g : SUN N, Tr(g A) * conj(Tr(g B)) ∂(sunHaar N) = (1 / N) * Tr(A * Bᴴ)`. -/
theorem integral_sunHaar_trace_mul_conj_trace_eq
    (N : ℕ) [NeZero N] (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (g.1 * A).trace * star ((g.1 * B).trace) ∂(sunHaar N)) =
      ((1 : ℂ) / (N : ℂ)) * (A * Bᴴ).trace := by
  have hF_expand : ∀ g : SUN N,
      (g.1 * A).trace * star ((g.1 * B).trace) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (A j i * star (B l k)) * (g.1 i j * star (g.1 k l)) := by
    intro g
    have htrA : (g.1 * A).trace = ∑ i : Fin N, ∑ j : Fin N, g.1 i j * A j i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have htrB : (g.1 * B).trace = ∑ k : Fin N, ∑ l : Fin N, g.1 k l * B l k := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htrA, htrB, star_sum]
    simp_rw [star_sum, star_mul']
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hint_term : ∀ i j k l : Fin N,
      Integrable (fun g : SUN N => (A j i * star (B l k)) * (g.1 i j * star (g.1 k l)))
        (sunHaar N) := by
    intro i j k l
    have hc : Continuous (fun g : SUN N =>
        (A j i * star (B l k)) * (g.1 i j * star (g.1 k l))) :=
      continuous_const.mul ((continuous_subtype_val.matrix_elem i j).mul
        (continuous_star.comp (continuous_subtype_val.matrix_elem k l)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hF_expand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
  have h1 : ∀ i : Fin N,
      (∫ g : SUN N, (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (A j i * star (B l k)) * (g.1 i j * star (g.1 k l))) ∂(sunHaar N)) =
      ∑ j : Fin N, (A j i * star (B j i)) * ((1 : ℂ) / (N : ℂ)) := by
    intro i
    rw [integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
    have hk_sum : (∑ k : Fin N, ∫ g : SUN N, (∑ l : Fin N,
        (A j i * star (B l k)) * (g.1 i j * star (g.1 k l))) ∂(sunHaar N)) =
        ∑ k : Fin N, if i = k then (A j i * star (B j k)) * ((1 : ℂ) / (N : ℂ)) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hint_term i j k l]
      have hl_sum : (∑ l : Fin N, ∫ g : SUN N,
          (A j i * star (B l k)) * (g.1 i j * star (g.1 k l)) ∂(sunHaar N)) =
          ∑ l : Fin N, if i = k ∧ j = l then
            (A j i * star (B l k)) * ((1 : ℂ) / (N : ℂ)) else 0 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_const_mul, integral_sunHaar_entry_mul_conj_eq N i j k l]
        split_ifs <;> ring
      rw [hl_sum]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    rw [hk_sum]
    simp
  simp_rw [h1]
  rw [Matrix.trace_mul_comm A Bᴴ, show (Bᴴ * A).trace = TruthMines.Core.LinearAlgebra.hsInner B A from rfl,
    TruthMines.Core.LinearAlgebra.hsInner_eq_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Single-link trace-sewing identity on `SU(N)`
(derived by trace contraction from Creutz, *J. Math. Phys.* **19** (1978), Eqs. (22)–(23),
p. 2045):
`∫ g : SUN N, Tr(A g) * Tr(g⁻¹ B) ∂(sunHaar N) = (1 / N) * Tr(A B)`. -/
theorem integral_sunHaar_trace_mul_trace_inv
    (N : ℕ) [NeZero N] (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (A * g.1).trace * ((g⁻¹).1 * B).trace ∂(sunHaar N)) =
      ((1 : ℂ) / (N : ℂ)) * (A * B).trace := by
  have hpt : ∀ g : SUN N,
      (A * g.1).trace * ((g⁻¹).1 * B).trace =
        (g.1 * A).trace * star ((g.1 * Bᴴ).trace) := by
    intro g
    have hinv : (g⁻¹).1 = (g.1)ᴴ := by
      change (star g).1 = (g.1)ᴴ
      simp [Matrix.star_eq_conjTranspose]
    have htr2 : ((g⁻¹).1 * B).trace = star ((g.1 * Bᴴ).trace) := by
      rw [hinv, ← Matrix.trace_conjTranspose (g.1 * Bᴴ), Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      exact Matrix.trace_mul_comm ((g.1)ᴴ) B
    rw [Matrix.trace_mul_comm A g.1, htr2]
  simp_rw [hpt]
  rw [integral_sunHaar_trace_mul_conj_trace_eq N A Bᴴ, Matrix.conjTranspose_conjTranspose]

/-- Single-link trace-splitting identity on `SU(N)`
(derived by trace contraction from Creutz, *J. Math. Phys.* **19** (1978), Eqs. (22)–(23),
p. 2045):
`∫ g : SUN N, Tr(A g B g⁻¹) ∂(sunHaar N) = (1 / N) * Tr(A) * Tr(B)`. -/
theorem integral_sunHaar_trace_conj
    (N : ℕ) [NeZero N] (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, (A * g.1 * B * (g⁻¹).1).trace ∂(sunHaar N)) =
      ((1 : ℂ) / (N : ℂ)) * A.trace * B.trace := by
  have horb_cont := CompactGraph.continuous_orbit
    (CompactGraph.sunUnitaryInclusion N) (CompactGraph.sunUnitaryInclusion N)
    (CompactGraph.continuous_sunUnitaryInclusion N)
    (CompactGraph.continuous_sunUnitaryInclusion N) B
  have hint : ∀ i j : Fin N,
      Integrable (fun g : SUN N => A i j * (g.1 * B * (g⁻¹).1) j i) (sunHaar N) :=
    fun i j =>
      (continuous_const.mul ((continuous_apply i).comp
        ((continuous_apply j).comp horb_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ g : SUN N,
      (A * g.1 * B * (g⁻¹).1).trace =
        ∑ i : Fin N, ∑ j : Fin N, A i j * (g.1 * B * (g⁻¹).1) j i := by
    intro g
    have hassoc : A * g.1 * B * (g⁻¹).1 = A * (g.1 * B * (g⁻¹).1) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]; rfl
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have havg_eq := CompactGraph.averagedMatrix_eq_trace_smul (sunHaar N)
    (CompactGraph.sunUnitaryInclusion N) (CompactGraph.continuous_sunUnitaryInclusion N) B
  have hentry : ∀ j i : Fin N,
      (∫ g : SUN N, (g.1 * B * (g⁻¹).1) j i ∂(sunHaar N)) =
        if j = i then B.trace / (N : ℂ) else 0 := by
    intro j i
    have h1 := CompactGraph.averagedMatrix_apply (sunHaar N)
      (CompactGraph.sunUnitaryInclusion N) (CompactGraph.sunUnitaryInclusion N)
      (CompactGraph.continuous_sunUnitaryInclusion N)
      (CompactGraph.continuous_sunUnitaryInclusion N) B j i
    have h2 := congrFun (congrFun havg_eq j) i
    simpa [CompactGraph.orbit, CompactGraph.sunUnitaryInclusion, Fintype.card_fin, Matrix.one_apply]
      using h1.symm.trans h2
  calc (∑ i : Fin N, ∫ g : SUN N, (∑ j : Fin N, A i j * (g.1 * B * (g⁻¹).1) j i) ∂(sunHaar N))
      = ∑ i : Fin N, ∑ j : Fin N, A i j * (if j = i then B.trace / (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun j _ => hint i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul, hentry j i]
    _ = ∑ i : Fin N, A i i * (B.trace / (N : ℂ)) := by simp
    _ = ((1 : ℂ) / (N : ℂ)) * A.trace * B.trace := by
          rw [← Finset.sum_mul]
          change A.trace * (B.trace / (N : ℂ)) = _
          ring

/-- Exact `SU(N)` Weingarten squared trace second-moment identity:
`∫ g : SUN N, Complex.normSq ((g.1 * J).trace) ∂(sunHaar N) = (1 / N) * ∑ a, ∑ b, Complex.normSq (J a b)`. -/
theorem integral_sunHaar_normSq_trace_mul_eq
    (N : ℕ) [NeZero N] (J : Matrix (Fin N) (Fin N) ℂ) :
    (∫ g : SUN N, Complex.normSq ((g.1 * J).trace) ∂(sunHaar N)) =
      (1 / (N : ℝ)) * ∑ a : Fin N, ∑ b : Fin N, Complex.normSq (J a b) := by
  let F : SUN N → ℂ := fun g => ((g.1 * J).trace) * star ((g.1 * J).trace)
  have hF_re : ∀ g : SUN N, (F g).re = Complex.normSq ((g.1 * J).trace) := by
    intro g
    dsimp only [F]
    rw [Complex.star_def, Complex.mul_conj]
    exact Complex.ofReal_re _
  have htr_c : Continuous (fun g : SUN N => (g.1 * J).trace) := by
    have hpt : (fun g : SUN N => (g.1 * J).trace) =
        fun g => ∑ a : Fin N, ∑ b : Fin N, g.1 a b * J b a := by
      funext g; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hpt]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (continuous_subtype_val.matrix_elem a b).mul continuous_const
  have hint_F : Integrable F (sunHaar N) :=
    (htr_c.mul (continuous_star.comp htr_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_comm : (∫ g : SUN N, Complex.normSq ((g.1 * J).trace) ∂(sunHaar N)) =
      (∫ g : SUN N, F g ∂(sunHaar N)).re := by
    simp_rw [← hF_re]
    exact ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_F
  rw [hre_comm]
  dsimp only [F]
  rw [integral_sunHaar_trace_mul_conj_trace_eq N J J]
  have hsum_real : (J * Jᴴ).trace =
      (((∑ a : Fin N, ∑ b : Fin N, Complex.normSq (J a b)) : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, show (Jᴴ * J).trace = TruthMines.Core.LinearAlgebra.hsInner J J from rfl,
      TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq]
    unfold TruthMines.Core.LinearAlgebra.hsNormSq
    simp_rw [Complex.normSq_eq_norm_sq]
  rw [hsum_real]
  have hdiv_real : ((1 : ℂ) / (N : ℂ)) = (((1 / (N : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hdiv_real, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Frobenius / Hilbert–Schmidt norm specialization of `TruthMines.Core.LinearAlgebra.hsNormSq_unitary` to `SUN N`:
`∑ a : Fin N, ∑ b : Fin N, Complex.normSq (M.1 a b) = N`. -/
theorem sum_normSq_sun_eq (N : ℕ) (M : SUN N) :
    (∑ a : Fin N, ∑ b : Fin N, Complex.normSq (M.1 a b)) = (N : ℝ) := by
  have hhs := TruthMines.Core.LinearAlgebra.hsNormSq_unitary ((Matrix.mem_specialUnitaryGroup_iff.mp M.2).1)
  unfold TruthMines.Core.LinearAlgebra.hsNormSq at hhs
  simp_rw [Complex.normSq_eq_norm_sq]
  simpa [Fintype.card_fin] using hhs

/-- Unit `L²(sunHaar N)` norm of the right translate `g ↦ Tr(g M)` of the fundamental character
for any `M : SUN N` (`N ≥ 1`): `∫ g : SUN N, Complex.normSq ((g * M).1.trace) ∂(sunHaar N) = 1`. -/
theorem integral_sunHaar_normSq_trace_mul_sun_eq_one
    (N : ℕ) [NeZero N] (M : SUN N) :
    (∫ g : SUN N, Complex.normSq ((g * M).1.trace) ∂(sunHaar N)) = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  change (∫ g : SUN N, Complex.normSq ((g.1 * M.1).trace) ∂(sunHaar N)) = 1
  rw [integral_sunHaar_normSq_trace_mul_eq N M.1, sum_normSq_sun_eq N M, one_div,
    inv_mul_cancel₀ hN_ne]

end TruthMines.Core.MeasureTheory.GaugeTheory
