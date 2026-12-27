/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import TruthMines.Results.YangMills4DStationaryGap.QuaternionBianchi
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.CartanTorusSec5BC
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Statement

/-!
# All-Amplitude Cartan Stationary Action Gap and `ℝP²` Adjoint-Line `ℓ⁴` Torsion Lower Bound on `ℤ⁴`

Proves `Claim.allAmplitudeCartanStationaryActionGapSU2` (Claim 3) and
`Claim.subThresholdAdjointLineL4TorsionLowerBoundSU2` (Claim 4):

1. **All-Amplitude Abelian-Gauge-Reducible Stationary Action Gap (`S_def > 54 / 5`)**:
   Pairwise commuting links after gauge transformation `g` generate an Abelian subgroup of `SU(2)`,
   so all Manhattan-tree based loop holonomies commute pairwise, invoking
   `commuting_holonomy_stationary_action_gap`.
2. **Scale-Critical `ℝP²` Adjoint-Line `ℓ⁴` Torsion Bound (`(1 / 50) ^ 4 < ∑'_e τ_L(U, e) ^ 4`)**:
   Aligning `L(x)` sitewise to `su2Gen 0` via `alignUnitVecSU2`, each link `V_e` splits under the
   `ℤ₂`-grading `ℍ = ℍ_∥ ⊕ ℍ_⊥` with dominant sign `εField e ∈ {±1}` and minority component
   `≤ sin(τ_e / 2) ≤ τ_e / 2 ≤ 1 / 100`. Any `ℤ₂`-vortex plaquette (`plaquetteHolonomyZ4 εField p = -1`)
   carries defect `≥ 24 / 25`, so `S_def(U) ≤ 12 π² / 11 < 11` forces at most 11 vortices; an
   extremal `x₀`-hyperplane 3-cube Bianchi + link stationarity argument forces zero vortices,
   trivializing `εField` on `ℤ⁴` and reducing to `torus_perturbation_isPureGaugeZ4`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap

open TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DStationaryGap hiding unShiftSiteZ4 quatMatInner quatMatNormSq
open scoped BigOperators Matrix

/-! ## Section 1: Claim 3 — All-Amplitude Cartan / Abelian-Reducible Stationary Action Gap -/

private inductive GenByLinks (V : LinkField (SUN 2)) : SUN 2 → Prop
  | one : GenByLinks V 1
  | link (e : LinkZ4) : GenByLinks V (V e)
  | mul {a b : SUN 2} : GenByLinks V a → GenByLinks V b → GenByLinks V (a * b)
  | inv {a : SUN 2} : GenByLinks V a → GenByLinks V a⁻¹

private theorem genByLinks_comm {V : LinkField (SUN 2)}
    (hcomm : ∀ e₁ e₂ : LinkZ4, V e₁ * V e₂ = V e₂ * V e₁)
    {a b : SUN 2} (ha : GenByLinks V a) (hb : GenByLinks V b) :
    a * b = b * a := by
  induction ha generalizing b with
  | one => simp
  | link e₁ =>
    induction hb with
    | one => simp
    | link e₂ => exact hcomm e₁ e₂
    | @mul b₁ b₂ _ _ ih₁ ih₂ =>
      calc V e₁ * (b₁ * b₂) = (V e₁ * b₁) * b₂ := (mul_assoc _ _ _).symm
        _ = (b₁ * V e₁) * b₂ := by rw [ih₁]
        _ = b₁ * (V e₁ * b₂) := mul_assoc _ _ _
        _ = b₁ * (b₂ * V e₁) := by rw [ih₂]
        _ = (b₁ * b₂) * V e₁ := (mul_assoc _ _ _).symm
    | @inv b₀ _ ih =>
      calc V e₁ * b₀⁻¹ = b₀⁻¹ * (b₀ * V e₁) * b₀⁻¹ := by group
        _ = b₀⁻¹ * (V e₁ * b₀) * b₀⁻¹ := by rw [ih]
        _ = b₀⁻¹ * V e₁ := by group
  | @mul a₁ a₂ _ _ ih₁ ih₂ =>
    calc (a₁ * a₂) * b = a₁ * (a₂ * b) := mul_assoc _ _ _
      _ = a₁ * (b * a₂) := by rw [ih₂ hb]
      _ = (a₁ * b) * a₂ := (mul_assoc _ _ _).symm
      _ = (b * a₁) * a₂ := by rw [ih₁ hb]
      _ = b * (a₁ * a₂) := mul_assoc _ _ _
  | @inv a₀ _ ih =>
    calc a₀⁻¹ * b = a₀⁻¹ * (b * a₀) * a₀⁻¹ := by group
      _ = a₀⁻¹ * (a₀ * b) * a₀⁻¹ := by rw [ih hb]
      _ = b * a₀⁻¹ := by group

private theorem genByLinks_treeStepFwd {V : LinkField (SUN 2)} {f : ℤ → SUN 2}
    (hf : ∀ j : ℤ, GenByLinks V (f j)) :
    ∀ n : ℕ, GenByLinks V (treeStepFwd f n)
  | 0 => .one
  | n + 1 => .mul (genByLinks_treeStepFwd hf n) (hf (n : ℤ))

private theorem genByLinks_treeStepBwd {V : LinkField (SUN 2)} {f : ℤ → SUN 2}
    (hf : ∀ j : ℤ, GenByLinks V (f j)) :
    ∀ n : ℕ, GenByLinks V (treeStepBwd f n)
  | 0 => .one
  | n + 1 => .mul (genByLinks_treeStepBwd hf n) (.inv (hf (-(n + 1 : ℤ))))

private theorem genByLinks_treeIntTransport {V : LinkField (SUN 2)} {f : ℤ → SUN 2}
    (hf : ∀ j : ℤ, GenByLinks V (f j)) :
    ∀ m : ℤ, GenByLinks V (treeIntTransport f m)
  | Int.ofNat n => genByLinks_treeStepFwd hf n
  | Int.negSucc n => genByLinks_treeStepBwd hf (n + 1)

private theorem genByLinks_manhattanTreeZ4 (V : LinkField (SUN 2)) (x : SiteZ4) :
    GenByLinks V (manhattanTreeZ4 V x) := by
  unfold manhattanTreeZ4
  exact .mul (.mul (.mul
    (genByLinks_treeIntTransport (fun j => .link _) (x 0))
    (genByLinks_treeIntTransport (fun j => .link _) (x 1)))
    (genByLinks_treeIntTransport (fun j => .link _) (x 2)))
    (genByLinks_treeIntTransport (fun j => .link _) (x 3))

private theorem genByLinks_basedLinkHolonomyZ4 (V : LinkField (SUN 2)) (e : LinkZ4) :
    GenByLinks V (basedLinkHolonomyZ4 V e) := by
  unfold basedLinkHolonomyZ4 gaugeTransformZ4
  exact .mul (.mul (genByLinks_manhattanTreeZ4 V e.1) (.link e))
    (.inv (genByLinks_manhattanTreeZ4 V (shiftSiteZ4 e.1 e.2)))

/-- Proof of `Claim.allAmplitudeCartanStationaryActionGapSU2` (`S_def(U) > 54 / 5` on all
Abelian-gauge-reducible non-pure-gauge stationary `SU(2)` fields on `ℤ⁴`). -/
public theorem allAmplitudeCartanStationaryActionGapSU2_proof :
    Claim.allAmplitudeCartanStationaryActionGapSU2 := by
  intro U hstat ⟨g, hg⟩ hnp
  let V : LinkField (SUN 2) := gaugeTransformZ4 g U
  have hstatV : IsStationaryWilsonZ4 V :=
    (isStationaryWilsonZ4_gaugeTransformZ4_iff g U).mpr hstat
  have hnpV : ¬ IsPureGaugeZ4 V :=
    fun hp => hnp ((isPureGaugeZ4_gaugeTransformZ4_iff g U).mp hp)
  have hcomm_based : ∀ e₁ e₂ : LinkZ4,
      basedLinkHolonomyZ4 V e₁ * basedLinkHolonomyZ4 V e₂ =
        basedLinkHolonomyZ4 V e₂ * basedLinkHolonomyZ4 V e₁ :=
    fun e₁ e₂ => genByLinks_comm hg
      (genByLinks_basedLinkHolonomyZ4 V e₁)
      (genByLinks_basedLinkHolonomyZ4 V e₂)
  have hgap := (commuting_holonomy_stationary_action_gap hcomm_based hstatV hnpV).1
  rwa [(wilsonDefectActionZ4_gaugeTransformZ4 g U).2] at hgap

/-! ## Section 2: Claim 4 — Scale-Critical `ℝP²` Adjoint-Line `ℓ⁴` Torsion Lower Bound -/

private noncomputable def unitVecOfIm (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![(X 0 0).im, (X 0 1).re, (X 0 1).im]

private theorem unitImaginaryQuatMat_decomp {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsUnitImaginaryQuatMat X) :
    (∑ c : Fin 3, unitVecOfIm X c ^ 2 = 1) ∧
      X = ∑ c : Fin 3, ((unitVecOfIm X c : ℝ) : ℂ) • su2Gen c := by
  rcases hX with ⟨hskew, htr, hnorm⟩
  have h00_re : (X 0 0).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hskew 0) 0)
    simp at h; linarith
  have h11 : X 1 1 = -X 0 0 := by
    rw [Matrix.trace_fin_two] at htr
    exact eq_neg_of_add_eq_zero_right htr
  have h10 : X 1 0 = -star (X 0 1) := by
    have h := congrArg star (congrFun (congrFun hskew 0) 1)
    simpa [Matrix.conjTranspose_apply] using h
  have hmat : X = ∑ c : Fin 3, ((unitVecOfIm X c : ℝ) : ℂ) • su2Gen c := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.sum_univ_three, unitVecOfIm, su2Gen]
      apply Complex.ext
      · simp [h00_re]
      · simp
    · simp only [Fin.sum_univ_three, unitVecOfIm, su2Gen]
      apply Complex.ext <;> simp
    · simp only [Fin.sum_univ_three, unitVecOfIm, su2Gen]
      change X 1 0 = _
      rw [h10]
      apply Complex.ext <;> simp
    · simp only [Fin.sum_univ_three, unitVecOfIm, su2Gen]
      change X 1 1 = _
      rw [h11]
      apply Complex.ext
      · simp [h00_re]
      · simp
  refine ⟨?_, hmat⟩
  have hn : quatMatNormSq X =
      (X 0 0).re ^ 2 + (X 0 0).im ^ 2 + (X 0 1).re ^ 2 + (X 0 1).im ^ 2 := by
    unfold quatMatNormSq quatMatInner
    rw [Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h11, h10,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hnorm] at hn
  simp [Fin.sum_univ_three, unitVecOfIm, h00_re] at hn ⊢
  linarith

private theorem conj_sum_su2Gen_eq_su2Adjoint (M : SUN 2) (v : Fin 3 → ℝ) :
    M.1 * (∑ k : Fin 3, ((v k : ℝ) : ℂ) • su2Gen k) * (M⁻¹).1 =
      ∑ c : Fin 3, ((su2Adjoint M v c : ℝ) : ℂ) • su2Gen c := by
  exact su2Adjoint_mat_eq M v

private theorem align_unitImaginaryQuatMat {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsUnitImaginaryQuatMat X) :
    let g := alignUnitVecSU2 (unitVecOfIm X) (unitImaginaryQuatMat_decomp hX).1
    g.1 * X * (g⁻¹).1 = su2Gen 0 := by
  intro g
  have hd := unitImaginaryQuatMat_decomp hX
  conv_lhs => rw [hd.2]
  rw [conj_sum_su2Gen_eq_su2Adjoint g (unitVecOfIm X),
    su2Adjoint_alignUnitVecSU2 (unitVecOfIm X) hd.1]
  simp [Fin.sum_univ_three]

private theorem quatMatInner_conj_sun2 (M : SUN 2) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatInner (M.1 * A * (M⁻¹).1) (M.1 * B * (M⁻¹).1) = quatMatInner A B := by
  change TruthMines.Results.YangMills4DStationaryGap.quatMatInner
      (M.1 * A * (M⁻¹).1) (M.1 * B * (M⁻¹).1) =
    TruthMines.Results.YangMills4DStationaryGap.quatMatInner A B
  rw [quatMatInner_mul_right_unitary, quatMatInner_mul_left_unitary]

private noncomputable def c0Torsion (M : SUN 2) : ℝ :=
  quatMatInner (su2Gen 0) (M.1 * su2Gen 0 * (M⁻¹).1)

private theorem c0Torsion_eq_par_sub_perp (M : SUN 2) :
    c0Torsion M = quatMatNormSq (parMat M.1) - quatMatNormSq (perpMat M.1) ∧
      quatMatNormSq (parMat M.1) + quatMatNormSq (perpMat M.1) = 1 ∧
      quatMatNormSq (parMat M.1) = (M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2 ∧
      quatMatNormSq (perpMat M.1) = (M.1 0 1).re ^ 2 + (M.1 0 1).im ^ 2 := by
  have h11 := su2_entry_one_one M
  have h10 := su2_entry_one_zero M
  have hnorm := su2_normSq_entries M
  have hinv : (M⁻¹).1 = (M.1)ᴴ := rfl
  have hpar : quatMatNormSq (parMat M.1) = (M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2 := by
    unfold quatMatNormSq quatMatInner parMat
    rw [Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
    ring
  have hperp : quatMatNormSq (perpMat M.1) = (M.1 0 1).re ^ 2 + (M.1 0 1).im ^ 2 := by
    unfold quatMatNormSq quatMatInner perpMat
    rw [Matrix.trace_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have hc0 : c0Torsion M =
      ((M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2) - ((M.1 0 1).re ^ 2 + (M.1 0 1).im ^ 2) := by
    unfold c0Torsion quatMatInner
    rw [hinv, Matrix.trace_fin_two]
    simp only [su2Gen, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h11, h10]
    simp only [Complex.star_def, star_neg,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.conj_re, Complex.conj_im]
    ring
  exact ⟨by rw [hc0, hpar, hperp], by linarith, hpar, hperp⟩

/-- `ℤ₂`-graded error projection (`perpMat` when `b = true`, `parMat` when `b = false`). -/
private def errPart (b : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b then perpMat A else parMat A

/-- `ℤ₂`-graded dominant projection (`parMat` when `b = true`, `perpMat` when `b = false`). -/
private def domPart (b : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b then parMat A else perpMat A

private theorem domPart_add_errPart (b : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    domPart b A + errPart b A = A := by
  cases b
  · change perpMat A + parMat A = A
    rw [add_comm]; exact parMat_add_perpMat A
  · exact parMat_add_perpMat A

private theorem errPart_add (b : Bool) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    errPart b (A + B) = errPart b A + errPart b B := by
  cases b
  · exact parMat_add A B
  · exact perpMat_add A B

private theorem qNorm_errPart_le (b : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qNorm (errPart b A) ≤ qNorm A := by
  cases b
  · exact qNorm_parMat_le A
  · exact qNorm_perpMat_le A

private theorem errPart_domPart_mul (b₁ b₂ : Bool) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    errPart (b₁ == b₂) (domPart b₁ A * domPart b₂ B) = 0 := by
  cases b₁ <;> cases b₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [errPart, domPart, parMat, perpMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem errPart_isQuatMat (b : Bool) (M : SUN 2) :
    IsQuatMat (errPart b M.1) := by
  cases b
  · exact isQuatMat_parMat (isQuatMat_sun2 M)
  · exact isQuatMat_perpMat (isQuatMat_sun2 M)

private theorem qNorm_mul_domPart_sun2_le (b : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsQuatMat A) (M : SUN 2) :
    qNorm (A * domPart b M.1) ≤ qNorm A := by
  have hdom : IsQuatMat (domPart b M.1) := by
    cases b
    · exact isQuatMat_perpMat (isQuatMat_sun2 M)
    · exact isQuatMat_parMat (isQuatMat_sun2 M)
  have hle : qNorm (domPart b M.1) ≤ 1 := by
    rw [← qNorm_sun2 M]
    cases b
    · exact qNorm_perpMat_le M.1
    · exact qNorm_parMat_le M.1
  rw [qNorm_mul_of_isQuatMat hA hdom]
  exact mul_le_of_le_one_right (qNorm_nonneg _) hle

private theorem qNorm_errPart_mul_le (b₁ b₂ : Bool) (M₁ M₂ : SUN 2) :
    qNorm (errPart (b₁ == b₂) (M₁ * M₂).1) ≤
      qNorm (errPart b₁ M₁.1) + qNorm (errPart b₂ M₂.1) := by
  have hdecomp : (M₁ * M₂).1 =
      domPart b₁ M₁.1 * domPart b₂ M₂.1 +
        (errPart b₁ M₁.1 * domPart b₂ M₂.1 + M₁.1 * errPart b₂ M₂.1) := by
    change M₁.1 * M₂.1 = _
    calc M₁.1 * M₂.1 = M₁.1 * (domPart b₂ M₂.1 + errPart b₂ M₂.1) := by
           rw [domPart_add_errPart]
      _ = (domPart b₁ M₁.1 + errPart b₁ M₁.1) * domPart b₂ M₂.1 +
            M₁.1 * errPart b₂ M₂.1 := by rw [Matrix.mul_add, domPart_add_errPart]
      _ = _ := by rw [Matrix.add_mul, add_assoc]
  rw [hdecomp, errPart_add, errPart_domPart_mul, zero_add, errPart_add]
  have htri := TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.qNorm_add_le
    (errPart (b₁ == b₂) (errPart b₁ M₁.1 * domPart b₂ M₂.1))
    (errPart (b₁ == b₂) (M₁.1 * errPart b₂ M₂.1))
  have h1 : qNorm (errPart (b₁ == b₂) (errPart b₁ M₁.1 * domPart b₂ M₂.1)) ≤
      qNorm (errPart b₁ M₁.1) :=
    le_trans (qNorm_errPart_le _ _) (qNorm_mul_domPart_sun2_le b₂ _ (errPart_isQuatMat b₁ M₁) M₂)
  have h2 : qNorm (errPart (b₁ == b₂) (M₁.1 * errPart b₂ M₂.1)) ≤
      qNorm (errPart b₂ M₂.1) := by
    refine le_trans (qNorm_errPart_le _ _) ?_
    rw [TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.qNorm_mul_left_unitary]
  linarith

private theorem qNorm_errPart_inv (b : Bool) (M : SUN 2) :
    qNorm (errPart b (M⁻¹).1) = qNorm (errPart b M.1) := by
  have hc1 := c0Torsion_eq_par_sub_perp M
  have hc2 := c0Torsion_eq_par_sub_perp (M⁻¹)
  have hinv : (M⁻¹).1 = (M.1)ᴴ := rfl
  unfold qNorm
  congr 1
  cases b <;> dsimp [errPart]
  · change quatMatNormSq (parMat (M⁻¹).1) = quatMatNormSq (parMat M.1)
    rw [hc2.2.2.1, hc1.2.2.1, hinv]
    simp [Matrix.conjTranspose_apply]
  · change quatMatNormSq (perpMat (M⁻¹).1) = quatMatNormSq (perpMat M.1)
    rw [hc2.2.2.2, hc1.2.2.2, hinv]
    simp [Matrix.conjTranspose_apply, su2_entry_one_zero M]

private theorem c0Torsion_abs_le_one (M : SUN 2) : |c0Torsion M| ≤ 1 := by
  obtain ⟨hc, hs, hp, hq⟩ := c0Torsion_eq_par_sub_perp M
  rw [hc]
  apply abs_le.mpr
  rw [hp, hq] at hs ⊢
  constructor <;> nlinarith [sq_nonneg (M.1 0 0).re, sq_nonneg (M.1 0 0).im,
    sq_nonneg (M.1 0 1).re, sq_nonneg (M.1 0 1).im]

private theorem aligned_torsion_eq {U : LinkField (SUN 2)}
    {L : SiteZ4 → Matrix (Fin 2) (Fin 2) ℂ} (g : SiteZ4 → SUN 2)
    (hg : ∀ x, (g x).1 * L x * ((g x)⁻¹).1 = su2Gen 0) (e : LinkZ4) :
    adjointLineAngleZ4 U L e =
      Real.arccos |c0Torsion (gaugeTransformZ4 g U e)| := by
  unfold adjointLineAngleZ4 c0Torsion
  let x := e.1
  let y := shiftSiteZ4 e.1 e.2
  have hmul (a : SUN 2) : (a⁻¹).1 * a.1 = 1 := by
    change (a⁻¹ * a).1 = 1
    simp
  have h := quatMatInner_conj_sun2 (g x) (L x)
    ((U e).1 * L y * ((U e)⁻¹).1)
  have hconj : (gaugeTransformZ4 g U e).1 * su2Gen 0 *
      ((gaugeTransformZ4 g U e)⁻¹).1 =
      (g x).1 * ((U e).1 * L y * ((U e)⁻¹).1) * ((g x)⁻¹).1 := by
    rw [← hg y]
    simp only [gaugeTransformZ4, mul_inv_rev, inv_inv]
    change ((g x).1 * (U e).1 * ((g y)⁻¹).1) *
        ((g y).1 * L y * ((g y)⁻¹).1) *
        ((g y).1 * (((U e)⁻¹).1 * ((g x)⁻¹).1)) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((g y)⁻¹).1 (g y).1, hmul, Matrix.one_mul,
      ← Matrix.mul_assoc ((g y)⁻¹).1 (g y).1, hmul, Matrix.one_mul]
  rw [hconj, ← hg x, h]

private noncomputable def dominantBit (M : SUN 2) : Bool :=
  decide (0 ≤ c0Torsion M)

private theorem qNorm_dominant_err_le (M : SUN 2) :
    qNorm (errPart (dominantBit M) M.1) ≤ Real.arccos |c0Torsion M| / 2 := by
  let τ := Real.arccos |c0Torsion M|
  have hτ : 0 ≤ τ := Real.arccos_nonneg _
  have hc : Real.cos τ = |c0Torsion M| :=
    Real.cos_arccos (by linarith [abs_nonneg (c0Torsion M)]) (c0Torsion_abs_le_one M)
  obtain ⟨h, hs, _, _⟩ := c0Torsion_eq_par_sub_perp M
  have herr : qNorm (errPart (dominantBit M) M.1) ^ 2 = (1 - |c0Torsion M|) / 2 := by
    rw [qNorm_sq]
    change quatMatNormSq (errPart (dominantBit M) M.1) = _
    by_cases hz : 0 ≤ c0Torsion M
    · simp only [dominantBit, hz, decide_true, errPart, ite_true, abs_of_nonneg hz]
      linarith
    · simp only [dominantBit, hz, decide_false, errPart, Bool.false_eq_true, ite_false,
        abs_of_neg (lt_of_not_ge hz)]
      linarith
  have hcos : Real.cos τ = 1 - 2 * Real.sin (τ / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub, show 2 * (τ / 2) = τ by ring]
  change qNorm (errPart (dominantBit M) M.1) ≤ τ / 2
  have hsine : Real.sin (τ / 2) ^ 2 ≤ (τ / 2) ^ 2 := Real.sin_sq_le_sq
  have hsquare : qNorm (errPart (dominantBit M) M.1) ^ 2 ≤ (τ / 2) ^ 2 := by
    linarith
  exact le_of_sq_le_sq hsquare (by linarith)

private def signBit (b : Bool) : ZMod 2 := if b then 0 else 1

private theorem signBit_eq_zero (b : Bool) : signBit b = 0 ↔ b = true := by
  cases b <;> decide

private theorem signBit_mul (b c : Bool) : signBit (b == c) = signBit b + signBit c := by
  cases b <;> cases c <;> decide

private theorem zmodTwo_sub (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

private theorem qNorm_four_factor_err (a b c d : Bool) (A B C D : SUN 2) :
    qNorm (errPart (((a == b) == c) == d) (A * B * C * D).1) ≤
      qNorm (errPart a A.1) + qNorm (errPart b B.1) +
        qNorm (errPart c C.1) + qNorm (errPart d D.1) := by
  have h₁ := qNorm_errPart_mul_le a b A B
  have h₂ := qNorm_errPart_mul_le (a == b) c (A * B) C
  have h₃ := qNorm_errPart_mul_le ((a == b) == c) d (A * B * C) D
  linarith

private theorem extPlaqZ4_eq_unordered (ω : PlaquetteZ4 → ZMod 2)
    (x : SiteZ4) {μ ν : Fin 4} (h : μ ≠ ν) :
    extPlaqZ4 ω x μ ν = ω (unorderedPlaquetteZ4 x μ ν h) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [extPlaqZ4, unorderedPlaquetteZ4, hlt]
  · simp [extPlaqZ4, unorderedPlaquetteZ4, not_lt.mpr (le_of_lt hgt), hgt]

private theorem fwd_err_bound (V : LinkField (SUN 2)) (b : LinkZ4 → Bool)
    (h : ∀ e, qNorm (errPart (b e) (V e).1) ≤ 1 / 100)
    (x : SiteZ4) {μ ν : Fin 4} (hne : μ ≠ ν) :
    qNorm (errPart (decide (d1Z4 (signBit ∘ b) (unorderedPlaquetteZ4 x μ ν hne) = 0))
      (orientedPlaquetteZ4 V x μ ν).1) ≤ 1 / 25 := by
  let a := b (x, μ)
  let c := b (shiftSiteZ4 x μ, ν)
  let d := b (shiftSiteZ4 x ν, μ)
  let f := b (x, ν)
  have hbit : signBit (((a == c) == d) == f) =
      d1Z4 (signBit ∘ b) (unorderedPlaquetteZ4 x μ ν hne) := by
    rw [← extPlaqZ4_eq_unordered (d1Z4 (signBit ∘ b)) x hne, extPlaqZ4_d1Z4]
    simp only [signBit_mul, Function.comp_apply, zmodTwo_sub, a, c, d, f]
  have hb : (((a == c) == d) == f) =
      decide (d1Z4 (signBit ∘ b) (unorderedPlaquetteZ4 x μ ν hne) = 0) := by
    cases hh : (((a == c) == d) == f) <;> simp [hh, ← hbit, signBit]
  rw [← hb, orientedPlaquetteZ4]
  have hfour := qNorm_four_factor_err a c d f (V (x, μ)) (V (shiftSiteZ4 x μ, ν))
    (V (shiftSiteZ4 x ν, μ))⁻¹ (V (x, ν))⁻¹
  rw [qNorm_errPart_inv, qNorm_errPart_inv] at hfour
  dsimp [a, c, d, f] at hfour ⊢
  linarith [h (x, μ), h (shiftSiteZ4 x μ, ν), h (shiftSiteZ4 x ν, μ), h (x, ν)]

private theorem bwd_err_bound (V : LinkField (SUN 2)) (b : LinkZ4 → Bool)
    (h : ∀ e, qNorm (errPart (b e) (V e).1) ≤ 1 / 100)
    (x : SiteZ4) {μ ν : Fin 4} (hne : μ ≠ ν) :
    qNorm (errPart (decide (d1Z4 (signBit ∘ b)
      (unorderedPlaquetteZ4 (unShiftSiteZ4 x ν) μ ν hne) = 0))
      (backwardPlaquetteZ4 V x μ ν).1) ≤ 1 / 25 := by
  let y := unShiftSiteZ4 x ν
  let a := b (x, μ)
  let c := b (shiftSiteZ4 y μ, ν)
  let d := b (y, μ)
  let f := b (y, ν)
  have hshift : shiftSiteZ4 y ν = x := by
    exact TruthMines.Results.YangMills4DStationaryGap.shiftSiteZ4_unShiftSiteZ4 x ν
  have hbit : signBit (((a == c) == d) == f) =
      d1Z4 (signBit ∘ b) (unorderedPlaquetteZ4 y μ ν hne) := by
    rw [← extPlaqZ4_eq_unordered (d1Z4 (signBit ∘ b)) y hne, extPlaqZ4_d1Z4]
    simp only [signBit_mul, Function.comp_apply, zmodTwo_sub, a, c, d, f, hshift]
    abel
  have hb : (((a == c) == d) == f) =
      decide (d1Z4 (signBit ∘ b) (unorderedPlaquetteZ4 y μ ν hne) = 0) := by
    cases hh : (((a == c) == d) == f) <;> simp [hh, ← hbit, signBit]
  rw [← hb, backwardPlaquetteZ4]
  have hfour := qNorm_four_factor_err a c d f (V (x, μ)) (V (shiftSiteZ4 y μ, ν))⁻¹
    (V (y, μ))⁻¹ (V (y, ν))
  rw [qNorm_errPart_inv, qNorm_errPart_inv] at hfour
  change qNorm (errPart (((a == c) == d) == f)
    (V (x, μ) * (V (shiftSiteZ4 y μ, ν))⁻¹ * (V (y, μ))⁻¹ * V (y, ν)).1) ≤ 1 / 25
  refine hfour.trans ?_
  dsimp [a, c, d, f]
  linarith only [h (x, μ), h (shiftSiteZ4 y μ, ν), h (y, μ), h (y, ν)]

private theorem dominant_odd_perp_lower (M : SUN 2)
    (h : qNorm (parMat M.1) ≤ 1 / 25) : 24 / 25 ≤ qNorm (perpMat M.1) := by
  have ht := qNorm_add_le (parMat M.1) (perpMat M.1)
  rw [parMat_add_perpMat, qNorm_sun2] at ht
  linarith

private theorem dominant_odd_defect_lower (M : SUN 2)
    (h : qNorm (parMat M.1) ≤ 1 / 25) : 24 / 25 ≤ 1 - su2Re M := by
  have hs := qNorm_sq (parMat M.1)
  change qNorm (parMat M.1) ^ 2 = quatMatNormSq (parMat M.1) at hs
  rw [(c0Torsion_eq_par_sub_perp M).2.2.1] at hs
  have hRe : (M.1 0 0).re ≤ qNorm (parMat M.1) := by
    apply le_of_sq_le_sq _ (qNorm_nonneg _)
    nlinarith [sq_nonneg (M.1 0 0).im]
  rw [su2Re_eq_entry]
  linarith

/-- Height of the highest vertex of a positively oriented elementary square. -/
private def upperPlaqHeight (p : PlaquetteZ4) : ℤ :=
  p.1.1 0 + if p.1.2.1 = 0 then 1 else 0

private theorem upperPlaqHeight_unordered (x : SiteZ4) {μ ν : Fin 4} (h : μ ≠ ν) :
    upperPlaqHeight (unorderedPlaquetteZ4 x μ ν h) =
      x 0 + if μ = 0 ∨ ν = 0 then 1 else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp_all [upperPlaqHeight, unorderedPlaquetteZ4]

private theorem finite_vortex_support (V : LinkField (SUN 2)) (b : LinkZ4 → Bool)
    (hfin : HasFiniteWilsonActionZ4 V)
    (hb : ∀ e, qNorm (errPart (b e) (V e).1) ≤ 1 / 100) :
    {p : PlaquetteZ4 | d1Z4 (signBit ∘ b) p ≠ 0}.Finite := by
  classical
  have hlarge : ∀ p : PlaquetteZ4, d1Z4 (signBit ∘ b) p ≠ 0 →
      24 / 25 ≤ plaquetteDefectZ4 V p := by
    intro p hp
    rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
    have hh := fwd_err_bound V b hb x (ne_of_lt hlt)
    have heq : unorderedPlaquetteZ4 x μ ν (ne_of_lt hlt) = ⟨(x, μ, ν), hlt⟩ := by
      simp [unorderedPlaquetteZ4, hlt]
    rw [heq] at hh
    simp only [hp, decide_false, errPart, Bool.false_eq_true, ite_false] at hh
    simpa [plaquetteDefectZ4, su2Re, orientedPlaquetteZ4, plaquetteHolonomyZ4] using
      dominant_odd_defect_lower _ hh
  by_contra hinf
  change Set.Infinite _ at hinf
  have hsum : Summable (plaquetteDefectZ4 V) := hfin
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑' p : PlaquetteZ4, plaquetteDefectZ4 V p) / (24 / 25))
  have hN' : (∑' p : PlaquetteZ4, plaquetteDefectZ4 V p) < (N : ℝ) * (24 / 25) :=
    (div_lt_iff₀ (by norm_num)).mp hN
  obtain ⟨F, hF, hcard⟩ := hinf.exists_subset_card_eq N
  have hupper := hsum.sum_le_tsum F (fun p _ => plaquetteDefectZ4_nonneg (by decide) V p)
  have hlower : (N : ℝ) * (24 / 25) ≤ ∑ p ∈ F, plaquetteDefectZ4 V p := by
    calc (N : ℝ) * (24 / 25) = ∑ p ∈ F, (24 / 25 : ℝ) := by
            simp [hcard, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun p hp => hlarge p (hF hp))
  linarith

private theorem horizontal_vortex_zero (a : LinkZ4 → ZMod 2) (H : ℤ)
    (hmax : ∀ p : PlaquetteZ4, H < upperPlaqHeight p → d1Z4 a p = 0)
    (x : SiteZ4) {μ ν : Fin 4} (hμ : 0 < μ) (hμν : μ < ν)
    (hx : H ≤ x 0) :
    d1Z4 a ⟨(x, μ, ν), hμν⟩ = 0 := by
  let c := mkCube3 x 0 μ ν hμ hμν
  have hν : 0 < ν := lt_trans hμ hμν
  have hs₁ : H < upperPlaqHeight (cubeFace_bc_hi c) := by
    simp [c, mkCube3, cubeFace_bc_hi, mkPlaq, upperPlaqHeight,
      shiftSiteZ4, ne_of_gt hμ]; omega
  have hs₂ : H < upperPlaqHeight (cubeFace_ac_hi c) := by
    simp [c, mkCube3, cubeFace_ac_hi, mkPlaq, upperPlaqHeight,
      shiftSiteZ4, ne_of_lt hμ]; omega
  have hs₃ : H < upperPlaqHeight (cubeFace_ac_lo c) := by
    simp [c, mkCube3, cubeFace_ac_lo, mkPlaq, upperPlaqHeight]; omega
  have hs₄ : H < upperPlaqHeight (cubeFace_ab_hi c) := by
    simp [c, mkCube3, cubeFace_ab_hi, mkPlaq, upperPlaqHeight,
      shiftSiteZ4, ne_of_lt hν]; omega
  have hs₅ : H < upperPlaqHeight (cubeFace_ab_lo c) := by
    simp [c, mkCube3, cubeFace_ab_lo, mkPlaq, upperPlaqHeight]; omega
  have hclosed := d2Z4_d1Z4 a c
  rw [d2Z4_eq_faces, hmax _ hs₁, hmax _ hs₂, hmax _ hs₃, hmax _ hs₄,
    hmax _ hs₅] at hclosed
  simpa [c, mkCube3, cubeFace_bc_lo, mkPlaq] using hclosed

private theorem vortex_zero_at_largest_spatial_layer (a : LinkZ4 → ZMod 2) (H : ℤ)
    (hmax : ∀ p : PlaquetteZ4, H < upperPlaqHeight p → d1Z4 a p = 0)
    (x : SiteZ4) {μ ν : Fin 4} (h : μ ≠ ν) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hx : H ≤ x 0) :
    d1Z4 a (unorderedPlaquetteZ4 x μ ν h) = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simpa [unorderedPlaquetteZ4, hlt] using
      horizontal_vortex_zero a H hmax x (Fin.pos_iff_ne_zero.mpr hμ) hlt hx
  · simpa [unorderedPlaquetteZ4, not_lt.mpr (le_of_lt hgt)] using
      horizontal_vortex_zero a H hmax x (Fin.pos_iff_ne_zero.mpr hν) hgt hx

private theorem perpMat_sum {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    perpMat (∑ i ∈ s, F i) = ∑ i ∈ s, perpMat (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, perpMat_add, ih, Finset.sum_insert hi]

private theorem qNorm_finset_sum_le {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    qNorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, qNorm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (qNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem stationary_sum_perp_zero {V : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 V) (x : SiteZ4) (μ : Fin 4) :
    ∑ ν ∈ Finset.univ.erase μ,
        (perpMat (orientedPlaquetteZ4 V x μ ν).1 +
          perpMat (backwardPlaquetteZ4 V x μ ν).1) = 0 := by
  have he := congrArg perpMat (sum_star_one_sub_plaquette_eq_scalar hstat x μ)
  simp only [perpMat_sum, perpMat_add, perpMat_sub, perpMat_one, zero_sub,
    perpMat_smul, smul_zero, ← neg_add, Finset.sum_neg_distrib, neg_eq_zero] at he
  exact he

private theorem no_vertical_vortex_at_maximal_height {V : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 V) (b : LinkZ4 → Bool)
    (hb : ∀ e, qNorm (errPart (b e) (V e).1) ≤ 1 / 100)
    (H : ℤ) (hmax : ∀ p : PlaquetteZ4, H < upperPlaqHeight p →
      d1Z4 (signBit ∘ b) p = 0)
    (x : SiteZ4) {j : Fin 4} (hj : 0 < j) (hx : x 0 + 1 = H) :
    d1Z4 (signBit ∘ b) ⟨(x, 0, j), hj⟩ = 0 := by
  classical
  by_contra hbad
  let z := shiftSiteZ4 x 0
  let a : LinkZ4 → ZMod 2 := signBit ∘ b
  let S : Finset (Fin 4) := Finset.univ.erase j
  let R := S.erase 0
  let F (ν : Fin 4) := perpMat (orientedPlaquetteZ4 V z j ν).1
  let B (ν : Fin 4) := perpMat (backwardPlaquetteZ4 V z j ν).1
  have hz : z 0 = H := by simpa [z, shiftSiteZ4] using hx
  have hj0 : j ≠ 0 := ne_of_gt hj
  have h0 : (0 : Fin 4) ∈ S := Finset.mem_erase.mpr ⟨Ne.symm hj0, Finset.mem_univ _⟩
  have hF : ∀ ν ∈ S, qNorm (F ν) ≤ 1 / 25 := by
    intro ν hν
    have hjν : j ≠ ν := Ne.symm (Finset.mem_erase.mp hν).1
    have hzero : d1Z4 a (unorderedPlaquetteZ4 z j ν hjν) = 0 := by
      by_cases hv : ν = 0
      · subst ν
        apply hmax
        rw [upperPlaqHeight_unordered]
        simp [hz]
      · exact vortex_zero_at_largest_spatial_layer a H hmax z hjν hj0 hv hz.ge
    have hh := fwd_err_bound V b hb z hjν
    simpa [F, a, hzero, errPart] using hh
  have hB : ∀ ν ∈ R, qNorm (B ν) ≤ 1 / 25 := by
    intro ν hν
    have hv : ν ≠ 0 := (Finset.mem_erase.mp hν).1
    have hjν : j ≠ ν := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hν).2).1
    have hz' : unShiftSiteZ4 z ν 0 = H := by
      simp [unShiftSiteZ4, Ne.symm hv, hz]
    have hzero := vortex_zero_at_largest_spatial_layer a H hmax
      (unShiftSiteZ4 z ν) hjν hj0 hv hz'.ge
    have hh := bwd_err_bound V b hb z hjν
    simpa [B, a, hzero, errPart] using hh
  have hbottom : unorderedPlaquetteZ4 (unShiftSiteZ4 z 0) j 0 hj0 =
      ⟨(x, 0, j), hj⟩ := by
    have hz' : unShiftSiteZ4 z 0 = x :=
      TruthMines.Results.YangMills4DStationaryGap.unShiftSiteZ4_shiftSiteZ4 x 0
    rw [hz']
    simp [unorderedPlaquetteZ4, not_lt.mpr hj.le]
  have hbot := bwd_err_bound V b hb z hj0
  rw [hbottom] at hbot
  simp only [hbad, decide_false, errPart, Bool.false_eq_true, ite_false] at hbot
  have hlarge : 24 / 25 ≤ qNorm (B 0) := dominant_odd_perp_lower _ hbot
  have hstation : ∑ ν ∈ S, (F ν + B ν) = 0 :=
    stationary_sum_perp_zero hstat z j
  have hseparate : (∑ ν ∈ R, (F ν + B ν)) + (F 0 + B 0) = 0 := by
    rw [show (∑ ν ∈ R, (F ν + B ν)) + (F 0 + B 0) =
      ∑ ν ∈ S, (F ν + B ν) from Finset.sum_erase_add S (fun ν => F ν + B ν) h0]
    exact hstation
  have heq : B 0 = -((∑ ν ∈ R, (F ν + B ν)) + F 0) := by
    calc B 0 = ((∑ ν ∈ R, (F ν + B ν)) + (F 0 + B 0)) -
        ((∑ ν ∈ R, (F ν + B ν)) + F 0) := by abel
      _ = _ := by rw [hseparate, zero_sub]
  have hsum := qNorm_finset_sum_le R (fun ν => F ν + B ν)
  have hterm : ∀ ν ∈ R, qNorm (F ν + B ν) ≤ 2 / 25 := by
    intro ν hν
    have ht := qNorm_add_le (F ν) (B ν)
    linarith [hF ν (Finset.mem_erase.mp hν).2, hB ν hν]
  have hcard : R.card = 2 := by
    rw [Finset.card_erase_of_mem h0]
    dsimp [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hsum' : ∑ ν ∈ R, qNorm (F ν + B ν) ≤ (4 / 25 : ℝ) := by
    calc _ ≤ ∑ ν ∈ R, (2 / 25 : ℝ) := Finset.sum_le_sum hterm
      _ = _ := by simp [hcard, nsmul_eq_mul]; norm_num
  have ht := qNorm_add_le (∑ ν ∈ R, (F ν + B ν)) (F 0)
  rw [heq, qNorm_neg] at hlarge
  linarith [hF 0 h0]

private theorem all_vortices_zero {V : LinkField (SUN 2)}
    (hstat : IsStationaryWilsonZ4 V) (b : LinkZ4 → Bool)
    (hb : ∀ e, qNorm (errPart (b e) (V e).1) ≤ 1 / 100) :
    ∀ p : PlaquetteZ4, d1Z4 (signBit ∘ b) p = 0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨p, hp⟩ := h
  let S := (finite_vortex_support V b hstat.1 hb).toFinset
  have hS : ∀ p : PlaquetteZ4, p ∈ S ↔ d1Z4 (signBit ∘ b) p ≠ 0 := by
    intro p
    simp [S]
  obtain ⟨q, hq, hmaxq⟩ := S.exists_max_image upperPlaqHeight ⟨p, (hS p).2 hp⟩
  let H := upperPlaqHeight q
  have hmax : ∀ p : PlaquetteZ4, H < upperPlaqHeight p →
      d1Z4 (signBit ∘ b) p = 0 := by
    intro r hr
    by_contra hh
    exact (not_lt_of_ge (hmaxq r ((hS r).2 hh))) hr
  have hnz := (hS q).1 hq
  rcases q with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases hμ : μ = 0
  · subst μ
    exact hnz (no_vertical_vortex_at_maximal_height hstat b hb H hmax x hlt (by
      simp [H, upperPlaqHeight]))
  · exact hnz (horizontal_vortex_zero _ H hmax x (Fin.pos_iff_ne_zero.mpr hμ) hlt (by
      simp [H, upperPlaqHeight, hμ]))

private theorem flat_sign_gauge (b : LinkZ4 → Bool)
    (h : ∀ p : PlaquetteZ4, d1Z4 (signBit ∘ b) p = 0) :
    ∃ s : SiteZ4 → ZMod 2,
      ∀ e : LinkZ4, signBit (b e) = s e.1 - s (shiftSiteZ4 e.1 e.2) := by
  let σ : LinkField (Multiplicative (ZMod 2)) := fun e => Multiplicative.ofAdd (signBit (b e))
  have hflat : ∀ p : PlaquetteZ4, plaquetteHolonomyZ4 σ p = 1 := by
    intro p
    change Multiplicative.ofAdd
      (signBit (b (p.1.1, p.1.2.1)) +
       signBit (b (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2)) +
       -signBit (b (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1)) +
       -signBit (b (p.1.1, p.1.2.2))) = Multiplicative.ofAdd 0
    congr 1
    simpa only [d1Z4, Function.comp_apply, sub_eq_add_neg] using h p
  obtain ⟨s, hs⟩ := isPureGaugeZ4_of_plaquetteHolonomyZ4_eq_one hflat
  refine ⟨fun x => Multiplicative.toAdd (s x), fun e => ?_⟩
  have he := congrFun hs e
  have hd := congrArg Multiplicative.toAdd
    (show σ e = s e.1 * (s (shiftSiteZ4 e.1 e.2))⁻¹ by simpa [gaugeTransformZ4] using he)
  change signBit (b e) = Multiplicative.toAdd (s e.1) +
      -(Multiplicative.toAdd (s (shiftSiteZ4 e.1 e.2))) at hd
  simpa only [sub_eq_add_neg] using hd

private noncomputable def signLift (s : ZMod 2) : SUN 2 :=
  if s = 0 then 1 else mkQuatSU2 0 0 1 0 (by norm_num)

private theorem c0Torsion_coord (M : SUN 2) :
    c0Torsion M =
      (M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2 -
        ((M.1 0 1).re ^ 2 + (M.1 0 1).im ^ 2) := by
  obtain ⟨h, _, hp, hq⟩ := c0Torsion_eq_par_sub_perp M
  rw [h, hp, hq]

private theorem c0Torsion_signLift (s t : ZMod 2) (M : SUN 2) :
    c0Torsion (signLift s * M * (signLift t)⁻¹) =
      if s = t then c0Torsion M else -c0Torsion M := by
  have casesSign (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  let J := mkQuatSU2 0 0 1 0 (by norm_num)
  have hJ : J.1 = su2Gen 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, mkQuatSU2, su2Gen]
  have hJi : (J⁻¹).1 = -su2Gen 1 := by
    change J.1ᴴ = _
    rw [hJ, su2Gen_conjTranspose]
  have h0 : signLift 0 = 1 := by simp [signLift]
  have h1 : signLift 1 = J := by norm_num [signLift, J]
  have rightFlip (A : SUN 2) : c0Torsion (A * J⁻¹) = -c0Torsion A := by
    rw [c0Torsion_coord, c0Torsion_coord]
    change ((A.1 * (J⁻¹).1) 0 0).re ^ 2 + ((A.1 * (J⁻¹).1) 0 0).im ^ 2 -
      (((A.1 * (J⁻¹).1) 0 1).re ^ 2 + ((A.1 * (J⁻¹).1) 0 1).im ^ 2) = _
    rw [hJi]
    simp [su2Gen, Matrix.mul_apply, Fin.sum_univ_two]
  have leftFlip (A : SUN 2) : c0Torsion (J * A) = -c0Torsion A := by
    rw [c0Torsion_coord, c0Torsion_coord]
    change ((J.1 * A.1) 0 0).re ^ 2 + ((J.1 * A.1) 0 0).im ^ 2 -
      (((J.1 * A.1) 0 1).re ^ 2 + ((J.1 * A.1) 0 1).im ^ 2) = _
    rw [hJ]
    simp [su2Gen, Matrix.mul_apply, Fin.sum_univ_two, su2_entry_one_one A, su2_entry_one_zero A,
      Complex.conj_re, Complex.conj_im]
  rcases casesSign s with rfl | rfl <;> rcases casesSign t with rfl | rfl
  · simp [h0]
  · rw [h0, h1, one_mul, ite_eq_right (by decide : (0 : ZMod 2) ≠ 1)]
    exact rightFlip M
  · rw [h1, h0, inv_one, mul_one, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
    exact leftFlip M
  · rw [h1, ite_eq_left rfl, rightFlip, leftFlip, neg_neg]

private theorem orient_c0Torsion (V : LinkField (SUN 2)) (s : SiteZ4 → ZMod 2)
    (hs : ∀ e : LinkZ4,
      signBit (dominantBit (V e)) = s e.1 - s (shiftSiteZ4 e.1 e.2))
    (e : LinkZ4) :
    c0Torsion (gaugeTransformZ4 (fun x => signLift (s x)) V e) = |c0Torsion (V e)| := by
  change c0Torsion (signLift (s e.1) * V e * (signLift (s (shiftSiteZ4 e.1 e.2)))⁻¹) = _
  rw [c0Torsion_signLift]
  have he : (s e.1 = s (shiftSiteZ4 e.1 e.2)) ↔ 0 ≤ c0Torsion (V e) := by
    rw [← sub_eq_zero, ← hs, signBit_eq_zero, dominantBit, decide_eq_true_eq]
  by_cases hz : 0 ≤ c0Torsion (V e)
  · simp [he.mpr hz, abs_of_nonneg hz]
  · simp [mt he.mp hz, abs_of_neg (lt_of_not_ge hz)]

private theorem exists_close_cartan (M : SUN 2) (τ : ℝ)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1 / 50)
    (hc : c0Torsion M = Real.cos τ) :
    ∃ T : SUN 2, IsCartanDiagSU2 T ∧ su2Im 0 (T⁻¹ * M) = 0 ∧
      qNorm (M.1 - T.1) ≤ τ / 2 := by
  let r := Real.cos (τ / 2)
  have hr : 0 < r := Real.cos_pos_of_mem_Ioo (by
    have hpi := Real.pi_gt_three
    constructor <;> linarith)
  have hcos : Real.cos τ = 2 * r ^ 2 - 1 := by
    dsimp [r]
    rw [← Real.cos_two_mul, show 2 * (τ / 2) = τ by ring]
  obtain ⟨hd, hs, hp, hq⟩ := c0Torsion_eq_par_sub_perp M
  have hpar : (M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2 = r ^ 2 := by
    linarith
  let u := (M.1 0 0).re / r
  let v := (M.1 0 0).im / r
  have huv : u ^ 2 + v ^ 2 + (0 : ℝ) ^ 2 + 0 ^ 2 = 1 := by
    dsimp [u, v]
    rw [div_pow, div_pow, ← add_div, hpar, div_self (pow_ne_zero _ hr.ne')]
    norm_num
  let T := mkQuatSU2 u v 0 0 huv
  have hT : IsCartanDiagSU2 T :=
    ⟨(mkQuatSU2_coords u v 0 0 huv).2.2.1, (mkQuatSU2_coords u v 0 0 huv).2.2.2⟩
  have hT00r : (T.1 0 0).re = u := by
    rw [← su2Re_eq_entry]; exact (mkQuatSU2_coords u v 0 0 huv).1
  have hT00i : (T.1 0 0).im = v := by
    rw [← su2Im_zero_eq_entry]; exact (mkQuatSU2_coords u v 0 0 huv).2.1
  have hT01 : T.1 0 1 = 0 := ((isCartanDiagSU2_iff_offDiag_zero T).mp hT).1
  have hT10 : T.1 1 0 = 0 := ((isCartanDiagSU2_iff_offDiag_zero T).mp hT).2
  have hIm : su2Im 0 (T⁻¹ * M) = 0 := by
    rw [su2Im_zero_eq_entry]
    change ((T.1ᴴ * M.1) 0 0).im = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hT10, Complex.mul_im, hT00r, hT00i]
    dsimp [u, v]
    ring
  have hRe : su2Re (M * T⁻¹) = r := by
    rw [su2Re_eq_entry]
    change ((M.1 * T.1ᴴ) 0 0).re = r
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hT01, Complex.mul_re, hT00r, hT00i]
    dsimp [u, v]
    field_simp [hr.ne']
    nlinarith
  have hsq : qNorm (M.1 - T.1) ^ 2 = 2 * (1 - r) := by
    rw [qNorm_sq, quatMatNormSq_sub_unitary, hRe]
  have hcos' : r = 1 - 2 * Real.sin (τ / 4) ^ 2 := by
    dsimp [r]
    rw [← Real.cos_two_mul_eq_one_sub, show 2 * (τ / 4) = τ / 2 by ring]
  have hsq' : qNorm (M.1 - T.1) ^ 2 ≤ (τ / 2) ^ 2 := by
    rw [hsq, hcos']
    nlinarith [Real.sin_sq_le_sq (x := τ / 4)]
  exact ⟨T, hT, hIm, le_of_sq_le_sq hsq' (by linarith)⟩

/-- The projective adjoint-line torsion bound on every stationary non-flat field below
the specified action threshold, with no pointwise curvature cap. -/
public theorem subThresholdAdjointLineL4TorsionLowerBoundSU2_proof :
    Claim.subThresholdAdjointLineL4TorsionLowerBoundSU2 := by
  classical
  intro U L hstat hnp hS hL hsum
  by_contra hsmall
  push Not at hsmall
  let g (x : SiteZ4) := alignUnitVecSU2 (unitVecOfIm (L x)) (unitImaginaryQuatMat_decomp (hL x)).1
  let V := gaugeTransformZ4 g U
  let τ (e : LinkZ4) := adjointLineAngleZ4 U L e
  have hg : ∀ x, (g x).1 * L x * ((g x)⁻¹).1 = su2Gen 0 :=
    fun x => align_unitImaginaryQuatMat (hL x)
  have hτ : ∀ e, τ e = Real.arccos |c0Torsion (V e)| := aligned_torsion_eq g hg
  have hτ₀ (e : LinkZ4) : 0 ≤ τ e := by rw [hτ]; exact Real.arccos_nonneg _
  have hτ₁ (e : LinkZ4) : τ e ≤ 1 / 50 := by
    have he := hsum.le_tsum e (fun i _ => pow_nonneg (hτ₀ i) _)
    have he' : τ e ^ 4 ≤ (1 / 50 : ℝ) ^ 4 := he.trans hsmall
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) he'
  let b (e : LinkZ4) := dominantBit (V e)
  have hb (e : LinkZ4) : qNorm (errPart (b e) (V e).1) ≤ 1 / 100 := by
    have he := qNorm_dominant_err_le (V e)
    rw [← hτ] at he
    linarith [hτ₁ e]
  have hstatV : IsStationaryWilsonZ4 V := (isStationaryWilsonZ4_gaugeTransformZ4_iff g U).mpr hstat
  obtain ⟨s, hs⟩ := flat_sign_gauge b (all_vortices_zero hstatV b hb)
  let f (x : SiteZ4) := signLift (s x)
  let W := gaugeTransformZ4 f V
  have hstatW : IsStationaryWilsonZ4 W :=
    (isStationaryWilsonZ4_gaugeTransformZ4_iff f V).mpr hstatV
  have hSW : wilsonDefectActionZ4 W ≤ 12 * Real.pi ^ 2 / 11 := by
    rw [show wilsonDefectActionZ4 W = wilsonDefectActionZ4 V from
      (wilsonDefectActionZ4_gaugeTransformZ4 f V).2,
      show wilsonDefectActionZ4 V = wilsonDefectActionZ4 U from
        (wilsonDefectActionZ4_gaugeTransformZ4 g U).2]
    exact hS
  have hc (e : LinkZ4) : c0Torsion (W e) = Real.cos (τ e) := by
    rw [show c0Torsion (W e) = |c0Torsion (V e)| from orient_c0Torsion V s hs e, hτ,
      Real.cos_arccos (by linarith [abs_nonneg (c0Torsion (V e))])
        (c0Torsion_abs_le_one (V e))]
  choose T hT hIm hd using fun e =>
    exists_close_cartan (W e) (τ e) (hτ₀ e) (hτ₁ e) (hc e)
  have hd' (e : LinkZ4) : torusLinkDist W T e ^ 4 ≤ (1 / 16 : ℝ) * τ e ^ 4 := by
    have ht := pow_le_pow_left₀ (torusLinkDist_nonneg W T e) (hd e) 4
    calc _ ≤ (τ e / 2) ^ 4 := ht
      _ = _ := by ring
  have hsτ : Summable (fun e : LinkZ4 => (1 / 16 : ℝ) * τ e ^ 4) := hsum.mul_left _
  have hdsum : Summable (fun e : LinkZ4 => torusLinkDist W T e ^ 4) :=
    hsτ.of_nonneg_of_le (fun _ => by positivity) hd'
  have hdtotal : (∑' e : LinkZ4, torusLinkDist W T e ^ 4) ≤ (1 / 100 : ℝ) ^ 4 := by
    calc _ ≤ ∑' e : LinkZ4, (1 / 16 : ℝ) * τ e ^ 4 := hdsum.tsum_le_tsum hd' hsτ
      _ = (1 / 16 : ℝ) * ∑' e : LinkZ4, τ e ^ 4 := tsum_mul_left
      _ ≤ (1 / 16 : ℝ) * (1 / 50 : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = _ := by norm_num
  have hW := torus_perturbation_isPureGaugeZ4 hstatW hSW hT hIm hdsum hdtotal
  exact hnp ((isPureGaugeZ4_gaugeTransformZ4_iff g U).mp
    ((isPureGaugeZ4_gaugeTransformZ4_iff f V).mp hW))

end TruthMines.Results.YangMills4DStationaryInstantonAndGap
