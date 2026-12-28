module

public import TruthMines.Results.UniversalBsdRegulatorAndPeriods.IntegralJOpenAndCartanImage

/-!
# Universal Transcendence and Period Independence of Birch–Swinnerton-Dyer Regulators, Néron–Tate Heights, and Néron Real Periods Over `ℚ`

Eliminates the non-integral `j`-invariant (multiplicative or potentially multiplicative reduction)
hypothesis `1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖` from `TruthMines.Results.MultiplicativeBsdRegulator`
completely and establishes 3-variable joint algebraic independence of the archimedean Néron real
period `realPeriod W`, `Real.pi`, and the positive-rank Néron–Tate regulator Gram determinant
`bsdRegulator W P` over `ℚ` for **every** elliptic curve `W : WeierstrassCurve ℚ`
(`[W.IsElliptic]`), newly covering the entire integral-`j` locus (`∀ p, p.Prime → ‖j(W)‖_p ≤ 1`,
i.e., everywhere good or potentially good reduction, including all CM elliptic curves over `ℚ` and
all integral-`j` non-CM curves). For period-relation Galois stability on 1-dimensional curve
vertices, the proofs invoke the already-merged `TruthMines.Core` curve-period theorem
`LoopD.DQual.assembled` (`TruthMines/Core/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean`),
inheriting the trust `main` places in that ported `Core` theorem:

* `algebraicIndependent_realPeriod_pi_bsdRegulator`: for every `W : WeierstrassCurve ℚ`
  (`[W.IsElliptic]`), every `r ≥ 1`, and every `ℤ`-linearly independent `P : Fin r → W.toAffine.Point`,
  the triple `![realPeriod W, Real.pi, bsdRegulator W P]` is algebraically independent over `ℚ`.
* `transcendental_bsdRegulator`: direct projection corollary establishing transcendence over `ℚ` of
  `bsdRegulator W P` for every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every `r ≥ 1`, and
  every `ℤ`-linearly independent `P : Fin r → W.toAffine.Point` (resolving over `ℚ` the elliptic
  regulator transcendence question posted by `user19475` and answered by J. H. Silverman,
  MathOverflow #291723, 2018).
* `transcendental_neronTateHeight`: rank-one (`r = 1`) corollary of `transcendental_bsdRegulator`
  (via `bsdRegulator W ![P] = 2 • neronTateHeight W P`) establishing transcendence over `ℚ` of
  `neronTateHeight W P` for every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every non-torsion
  point `P : W.toAffine.Point` (`¬ IsOfFinAddOrder P`, resolving over `ℚ` the canonical-height
  transcendence question posted by `SGP` and answered by J. H. Silverman, MathOverflow #56331,
  2011; cf. Silverman, AWS 2024 Notes, Question 5.8).
* `transcendental_realPeriod_mul_bsdRegulator`: direct product corollary establishing transcendence
  over `ℚ` of `realPeriod W * bsdRegulator W P` for every `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`),
  every `r ≥ 1`, and every `ℤ`-linearly independent `P : Fin r → W.toAffine.Point` (matching the
  Strong-BSD / Kontsevich–Zagier / Bloch–Kato archimedean leading factor `Ω_{W/ℚ} · Reg(W/ℚ)` when
  `W` is a global minimal Weierstrass model and `P` is a `ℤ`-basis of `W(ℚ) / W(ℚ)_tors`, under
  the standard BSD / LMFDB pairing normalization of `CanonicalHeightFoundations.lean`).
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine Matrix MvPolynomial
open TruthMines.Results.MultiplicativeBsdRegulator

namespace TruthMines.Results.UniversalBsdRegulatorAndPeriods

section MainUniversalTheorems

private def pointEquivOfEq {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

private theorem bsdRegulator_of_eq {W₁ W₂ : WeierstrassCurve ℚ}
    [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic] (h : W₁ = W₂)
    {r : ℕ} (Q : Fin r → W₁.toAffine.Point) :
    bsdRegulator W₁ Q = bsdRegulator W₂ (fun i ↦ pointEquivOfEq h (Q i)) := by
  subst h
  have hinst : h₁ = h₂ := Subsingleton.elim _ _
  subst hinst
  rfl

private theorem algebraicIndependent_fin3_scale_zero
    {x₀ y x₁ x₂ w₂ : ℝ} {c : ℚ} (hc : c ≠ 0) (hy : y = (c : ℝ) * x₀) (hw₂ : x₂ = w₂)
    (h : AlgebraicIndependent ℚ ![y, x₁, w₂]) :
    AlgebraicIndependent ℚ ![x₀, x₁, x₂] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  let σ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.C c⁻¹ * MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  let τ_inv : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  have hτ_σ : τ_inv (σ p) = p := by
    have hcomp : τ_inv.comp σ = AlgHom.id ℚ (MvPolynomial (Fin 3) ℚ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change τ_inv (σ (MvPolynomial.X 0)) = MvPolynomial.X 0
        simp [τ_inv, σ, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc]
      · change τ_inv (σ (MvPolynomial.X 1)) = MvPolynomial.X 1
        simp [τ_inv, σ]
      · change τ_inv (σ (MvPolynomial.X 2)) = MvPolynomial.X 2
        simp [τ_inv, σ]
    exact DFunLike.congr_fun hcomp p
  have hσp_eval : MvPolynomial.aeval ![y, x₁, w₂] (σ p) = 0 := by
    have hcomp : (MvPolynomial.aeval ![y, x₁, w₂]).comp σ =
        MvPolynomial.aeval ![x₀, x₁, x₂] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · change (MvPolynomial.aeval ![y, x₁, w₂]) (σ (MvPolynomial.X 0)) =
          (MvPolynomial.aeval ![x₀, x₁, x₂]) (MvPolynomial.X 0)
        have hcR : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
        simp [σ, hy, inv_mul_cancel_left₀ hcR]
      · change (MvPolynomial.aeval ![y, x₁, w₂]) (σ (MvPolynomial.X 1)) =
          (MvPolynomial.aeval ![x₀, x₁, x₂]) (MvPolynomial.X 1)
        simp [σ]
      · change (MvPolynomial.aeval ![y, x₁, w₂]) (σ (MvPolynomial.X 2)) =
          (MvPolynomial.aeval ![x₀, x₁, x₂]) (MvPolynomial.X 2)
        simp [σ, hw₂]
    rw [← AlgHom.comp_apply, hcomp]
    exact hp
  have hσ0 : σ p = 0 := h (σ p) hσp_eval
  rw [← hτ_σ, hσ0, map_zero]

/-- **Joint Algebraic Independence of `(realPeriod W, π, bsdRegulator W P)` Over `ℚ`**:
For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every rank `r ≥ 1`, and
every `ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`, the archimedean Néron real
period `realPeriod W`, `Real.pi`, and the Néron–Tate height Gram determinant `bsdRegulator W P` are
algebraically independent over `ℚ` (proved unconditionally via `TruthMines.Core`'s curve-period
Galois stability theorem `LoopD.DQual.assembled` in
`TruthMines/Core/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean`). -/
theorem algebraicIndependent_realPeriod_pi_bsdRegulator_proof
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent ℚ ![realPeriod W, Real.pi, bsdRegulator W P] := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  let _ : E.IsElliptic := shortIntegralModel_isElliptic W
  let P_CW : Fin r → (C • W).toAffine.Point :=
    fun i ↦ (variableChangePointEquiv C W).symm (P i)
  let φ : W.toAffine.Point ≃+ E.toAffine.Point :=
    (variableChangePointEquiv C W).symm.trans (pointEquivOfEq hEq)
  let P_E : Fin r → E.toAffine.Point := fun i ↦ φ (P i)
  have hP_E_indep : LinearIndependent ℤ P_E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    refine Fintype.linearIndependent_iff.mp hP c ?_ i
    apply φ.injective
    rw [map_sum, map_zero]
    simpa only [P_E, map_zsmul] using hc
  have hreg_eq : bsdRegulator W P = bsdRegulator E P_E := by
    have hP_back : (fun i ↦ variableChangePointEquiv C W (P_CW i)) = P := by
      ext i; exact (variableChangePointEquiv C W).apply_symm_apply (P i)
    calc bsdRegulator W P
        = bsdRegulator W (fun i ↦ variableChangePointEquiv C W (P_CW i)) := by rw [hP_back]
      _ = bsdRegulator (C • W) P_CW := bsdRegulator_variableChange C W P_CW
      _ = bsdRegulator E P_E := bsdRegulator_of_eq hEq P_CW
  set u_abs : ℚ := |(C.u : ℚ)|
  have hu_abs_ne0 : u_abs ≠ 0 := abs_ne_zero.mpr C.u.ne_zero
  have hper_eq : realPeriod E = (u_abs : ℝ) * realPeriod W := by
    calc realPeriod E = realPeriod (C • W) := by rw [hEq]
      _ = |((C.u : ℚ) : ℝ)| * realPeriod W := realPeriod_variableChange C W
      _ = (u_abs : ℝ) * realPeriod W := by dsimp [u_abs]; rw [Rat.cast_abs]
  exact algebraicIndependent_fin3_scale_zero hu_abs_ne0 hper_eq hreg_eq
    (algebraicIndependent_realPeriod_pi_bsdRegulator_shortIntegral A B hr hP_E_indep)

private theorem transcendental_of_algebraicIndependent_index {ι : Type*}
    {v : ι → ℝ} (hv : AlgebraicIndependent ℚ v) (i : ι) :
    Transcendental ℚ (v i) := by
  intro halg
  obtain ⟨p, hp_ne0, hp_eval⟩ := halg
  rw [algebraicIndependent_iff] at hv
  let F : MvPolynomial ι ℚ := Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ) p
  have hF_eval : MvPolynomial.aeval v F = 0 := by
    dsimp [F]
    have hc : (MvPolynomial.aeval v).comp (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ)) =
        Polynomial.aeval (v i) := by
      ext; simp
    rw [← AlgHom.comp_apply, hc]
    exact hp_eval
  have hF0 : F = 0 := hv F hF_eval
  have hψ : MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : Polynomial ℚ)) F = p := by
    dsimp [F]
    have hc :
        (MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : Polynomial ℚ))).comp
          (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℚ)) =
        AlgHom.id ℚ (Polynomial ℚ) := by
      ext; simp
    exact DFunLike.congr_fun hc p
  rw [hF0, map_zero] at hψ
  exact hp_ne0 hψ.symm

private theorem transcendental_mul_of_algebraicIndependent_fin3
    {v : Fin 3 → ℝ} (hv : AlgebraicIndependent ℚ v) :
    Transcendental ℚ (v 0 * v 2) := by
  intro halg
  obtain ⟨p, hp_ne0, hp_eval⟩ := halg
  rw [algebraicIndependent_iff] at hv
  let F : MvPolynomial (Fin 3) ℚ :=
    Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) p
  have hF_eval : MvPolynomial.aeval v F = 0 := by
    dsimp [F]
    have hcomp :
        (MvPolynomial.aeval v).comp
          (Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ)) =
        Polynomial.aeval (v 0 * v 2) := by
      ext
      simp
    rw [← AlgHom.comp_apply, hcomp]
    exact hp_eval
  have hF0 : F = 0 := hv F hF_eval
  let ψ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun _ ↦ Polynomial.X)
  have hψF : ψ F = p.comp (Polynomial.X ^ 2) := by
    dsimp [F, ψ]
    have hcomp :
        (MvPolynomial.aeval (fun _ : Fin 3 ↦ (Polynomial.X : Polynomial ℚ))).comp
          (Polynomial.aeval (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ)) =
        Polynomial.aeval (Polynomial.X ^ 2 : Polynomial ℚ) := by
      ext
      simp [sq]
    rw [← AlgHom.comp_apply, hcomp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.comp_eq_sum_left]
    rfl
  have hψ0 : p.comp (Polynomial.X ^ 2) = 0 := by rw [← hψF, hF0, map_zero]
  have hlead : (p.comp (Polynomial.X ^ 2)).coeff (2 * p.natDegree) = p.leadingCoeff := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single p.natDegree]
    · rw [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow_self, mul_one,
        Polynomial.coeff_natDegree]
    · intro d _ hd_ne
      have hne : 2 * p.natDegree ≠ 2 * d := fun h ↦ hd_ne (by omega : d = p.natDegree)
      simp [Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow, hne]
    · intro hnot
      rw [Polynomial.coeff_natDegree]
      exact (hp_ne0 (Polynomial.leadingCoeff_eq_zero.mp
        (Polynomial.notMem_support_iff.mp hnot))).elim
  rw [hψ0, Polynomial.coeff_zero] at hlead
  exact hp_ne0 (Polynomial.leadingCoeff_eq_zero.mp hlead.symm)

/-- **Universal Transcendence of the Arbitrary-Rank Birch–Swinnerton-Dyer Regulator Over `ℚ`**
(resolving universally over `ℚ` the elliptic regulator transcendence question posted by `user19475`
and answered by J. H. Silverman, MathOverflow #291723, 2018):

For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every rank `r ≥ 1`, and
every `ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`, the Néron–Tate height Gram
determinant `bsdRegulator W P = det (⟨Pᵢ, Pⱼ⟩_NT)_{1 ≤ i, j ≤ r}` is transcendental over `ℚ`. -/
theorem transcendental_bsdRegulator_proof
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (bsdRegulator W P) :=
  transcendental_of_algebraicIndependent_index
    (algebraicIndependent_realPeriod_pi_bsdRegulator_proof W hr hP) 2

private theorem linearIndependent_fin_one_of_not_isOfFinAddOrder
    {W : WeierstrassCurve ℚ} {P : W.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    LinearIndependent ℤ (![P] : Fin 1 → W.toAffine.Point) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at hg ⊢
  by_contra hg0
  have hnsmul : (g 0).natAbs • P = 0 := by
    rcases Int.natAbs_eq (g 0) with hpos | hneg
    · have h1 : ((g 0).natAbs : ℤ) • P = 0 := hpos ▸ hg
      simpa [natCast_zsmul] using h1
    · have h1 : -(((g 0).natAbs : ℤ) • P) = 0 := by
        rw [← neg_smul, ← hneg]; exact hg
      simpa [natCast_zsmul] using neg_eq_zero.mp h1
  exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨(g 0).natAbs, Int.natAbs_pos.mpr hg0, hnsmul⟩)

/-- **Universal Transcendence of the Canonical Néron–Tate Height Over `ℚ`**
(resolving universally over `ℚ` the canonical-height transcendence question posted by `SGP` and
answered by J. H. Silverman, MathOverflow #56331, 2011; cf. Silverman, AWS 2024 Notes,
Question 5.8):

For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every non-torsion
rational point `P : W.toAffine.Point` (`¬ IsOfFinAddOrder P`), the canonical Néron–Tate height
`neronTateHeight W P ∈ ℝ` is transcendental over `ℚ`. -/
theorem transcendental_neronTateHeight_proof
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {P : W.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    Transcendental ℚ (neronTateHeight W P) := by
  have hreg_trans : Transcendental ℚ (bsdRegulator W (![P] : Fin 1 → W.toAffine.Point)) :=
    transcendental_bsdRegulator_proof W Nat.one_pos
      (linearIndependent_fin_one_of_not_isOfFinAddOrder hP)
  have hreg_eq : bsdRegulator W (![P] : Fin 1 → W.toAffine.Point) =
      (2 : ℚ) • neronTateHeight W P := by
    simp [bsdRegulator, bsdHeightMatrix, neronTatePairing_self, Rat.smul_def]
  intro halg
  exact hreg_trans (hreg_eq ▸ halg.smul (2 : ℚ))

/-- **Unconditional Transcendence of the Period–Regulator Product `realPeriod W * bsdRegulator W P`
Over `ℚ`**:
For **every** elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every rank `r ≥ 1`, and
every `ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`, the product
`realPeriod W * bsdRegulator W P ∈ ℝ` is transcendental over `ℚ` (ruling out algebraic cancellation
between `realPeriod W` and `bsdRegulator W P`; because `CanonicalHeightFoundations.lean` combines
Silverman's halved height `neronTateHeight W P = ½ · lim_{n→∞} 4⁻ⁿ h_naive([2ⁿ] P)` with the
unhalved polarization `neronTatePairing W P Q = ĥ(P + Q) - ĥ(P) - ĥ(Q)`, the factors of `2` and `½`
cancel identically under the standard BSD / LMFDB regulator convention, so when `W` is a global
minimal Weierstrass model and `P` is a `ℤ`-basis of `W(ℚ) / W(ℚ)_tors`,
`realPeriod W * bsdRegulator W P` equals the Strong-BSD / Kontsevich–Zagier / Bloch–Kato
archimedean leading factor `Ω_{W/ℚ} · Reg(W/ℚ)`). -/
theorem transcendental_realPeriod_mul_bsdRegulator_proof
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (realPeriod W * bsdRegulator W P) :=
  transcendental_mul_of_algebraicIndependent_fin3
    (algebraicIndependent_realPeriod_pi_bsdRegulator_proof W hr hP)

end MainUniversalTheorems

end TruthMines.Results.UniversalBsdRegulatorAndPeriods

end
