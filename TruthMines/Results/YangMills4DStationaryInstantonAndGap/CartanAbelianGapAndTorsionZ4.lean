/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Set.Finite.Basic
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
    have h := congrFun (congrFun hskew 0) 1
    have h' := congrArg star h
    simpa using h''.symm
    where h'' := h'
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
      rw [h10]
      apply Complex.ext <;> simp
    · simp only [Fin.sum_univ_three, unitVecOfIm, su2Gen]
      rw [h11]
      apply Complex.ext
      · simp [h00_re]
      · simp
  refine ⟨?_, hmat⟩
  rw [← hnorm, hmat]
  unfold quatMatNormSq quatMatInner
  rw [Matrix.trace_fin_two]
  simp only [Fin.sum_univ_three, unitVecOfIm, su2Gen, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im]
  ring

private theorem conj_sum_su2Gen_eq_su2Adjoint (M : SUN 2) (v : Fin 3 → ℝ) :
    M.1 * (∑ k : Fin 3, ((v k : ℝ) : ℂ) • su2Gen k) * (M⁻¹).1 =
      ∑ c : Fin 3, ((su2Adjoint M v c : ℝ) : ℂ) • su2Gen c := by
  let Y : Matrix (Fin 2) (Fin 2) ℂ :=
    M.1 * (∑ k : Fin 3, ((v k : ℝ) : ℂ) • su2Gen k) * (M⁻¹).1
  have hM_inv : (M⁻¹).1 = (M.1)ᴴ := rfl
  have hskewY : Yᴴ = -Y := by
    dsimp [Y]
    rw [hM_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hS : (∑ k : Fin 3, ((v k : ℝ) : ℂ) • su2Gen k)ᴴ =
        -(∑ k : Fin 3, ((v k : ℝ) : ℂ) • su2Gen k) := by
      simp only [Fin.sum_univ_three, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        su2Gen_conjTranspose, Complex.star_def, Complex.conj_ofReal]
      ext i j; simp; ring
    rw [hS]
    ext i j; simp [Matrix.mul_assoc]
  have htrY : Y.trace = 0 := by
    dsimp [Y]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hinv : (M⁻¹).1 * M.1 = 1 := by change (M⁻¹ * M).1 = 1; simp
    rw [hinv, Matrix.one_mul]
    simp [Fin.sum_univ_three, su2Gen, Matrix.trace_fin_two]
  have h00_re : (Y 0 0).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hskewY 0) 0)
    simp at h; linarith
  have h11 : Y 1 1 = -Y 0 0 := by
    rw [Matrix.trace_fin_two] at htrY
    exact eq_neg_of_add_eq_zero_right htrY
  have h10 : Y 1 0 = -star (Y 0 1) := by
    have h := congrArg star (congrFun (congrFun hskewY 0) 1)
    simpa using h.symm
  have hc0 : su2Adjoint M v 0 = (Y 0 0).im := by
    change -((su2Gen 0 * Y).trace.re) / 2 = (Y 0 0).im
    rw [Matrix.trace_fin_two]
    simp [su2Gen, Matrix.mul_apply, Fin.sum_univ_two, h11]
    ring
  have hc1 : su2Adjoint M v 1 = (Y 0 1).re := by
    change -((su2Gen 1 * Y).trace.re) / 2 = (Y 0 1).re
    rw [Matrix.trace_fin_two]
    simp [su2Gen, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  have hc2 : su2Adjoint M v 2 = (Y 0 1).im := by
    change -((su2Gen 2 * Y).trace.re) / 2 = (Y 0 1).im
    rw [Matrix.trace_fin_two]
    simp [su2Gen, Matrix.mul_apply, Fin.sum_univ_two, h10]
    ring
  change Y = _
  rw [Fin.sum_univ_three, hc0, hc1, hc2]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [su2Gen]; apply Complex.ext; · simp [h00_re]; · simp
  · simp only [su2Gen]; apply Complex.ext <;> simp
  · simp only [su2Gen]; rw [h10]; apply Complex.ext <;> simp
  · simp only [su2Gen]; rw [h11]; apply Complex.ext; · simp [h00_re]; · simp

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
  have hinv : (M⁻¹).1 = (M.1)ᴴ := rfl
  have h1 : (M.1)ᴴ * M.1 = 1 := by change (M⁻¹ * M).1 = 1; simp
  have h2 : M.1 * (M.1)ᴴ = 1 := by change (M * M⁻¹).1 = 1; simp
  unfold quatMatInner
  rw [hinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hmul : (M.1 * A * (M.1)ᴴ) * (M.1 * Bᴴ * (M.1)ᴴ) = M.1 * (A * Bᴴ) * (M.1)ᴴ := by
    calc (M.1 * A * (M.1)ᴴ) * (M.1 * Bᴴ * (M.1)ᴴ)
        = M.1 * A * ((M.1)ᴴ * M.1) * Bᴴ * (M.1)ᴴ := by simp only [Matrix.mul_assoc]
      _ = M.1 * (A * Bᴴ) * (M.1)ᴴ := by rw [h1, Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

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
    simp only [Complex.star_def, Complex.conj_I, star_neg, star_star,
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

private theorem qNorm_mul_domPart_sun2_le (b : Bool) (A : Matrix (Fin 2) (Fin 2) ℂ) (M : SUN 2) :
    qNorm (A * domPart b M.1) ≤ qNorm A := by
  have h11 := su2_entry_one_one M
  have h10 := su2_entry_one_zero M
  have hc := c0Torsion_eq_par_sub_perp M
  have hnn_par : 0 ≤ quatMatNormSq (parMat M.1) := by rw [hc.2.2.1]; positivity
  have hnn_perp : 0 ≤ quatMatNormSq (perpMat M.1) := by rw [hc.2.2.2]; positivity
  have hle1 : quatMatNormSq (domPart b M.1) ≤ 1 := by
    cases b <;> dsimp [domPart] <;> linarith [hc.2.1]
  have hmul_sq : quatMatNormSq (A * domPart b M.1) =
      quatMatNormSq A * quatMatNormSq (domPart b M.1) := by
    have hdom_adj : (domPart b M.1) * (domPart b M.1)ᴴ =
        ((quatMatNormSq (domPart b M.1) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      cases b
      · dsimp [domPart]; rw [hc.2.2.2]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [perpMat, Matrix.mul_apply, Fin.sum_univ_two, h10]; try ring)
        · apply Complex.ext <;> simp <;> ring
        · apply Complex.ext <;> simp <;> ring
      · dsimp [domPart]; rw [hc.2.2.1]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [parMat, Matrix.mul_apply, Fin.sum_univ_two, h11]; try ring)
        · apply Complex.ext <;> simp <;> ring
        · apply Complex.ext <;> simp <;> ring
    change (((A * domPart b M.1) * (A * domPart b M.1)ᴴ).trace.re) / 2 = _
    rw [Matrix.conjTranspose_mul]
    have hassoc : (A * domPart b M.1) * ((domPart b M.1)ᴴ * Aᴴ) =
        A * ((domPart b M.1) * (domPart b M.1)ᴴ) * Aᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hdom_adj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul]
    change (((quatMatNormSq (domPart b M.1) : ℂ) * (A * Aᴴ).trace).re) / 2 =
        (((A * Aᴴ).trace.re) / 2) * quatMatNormSq (domPart b M.1)
    simp [Complex.mul_re]; ring
  unfold qNorm
  apply Real.sqrt_le_sqrt
  change quatMatNormSq (A * domPart b M.1) ≤ quatMatNormSq A
  rw [hmul_sq]
  have hA_nn : 0 ≤ quatMatNormSq A := by
    change 0 ≤ qNorm A ^ 2 ∨ True at *; exact TruthMines.Results.YangMills4DStationaryGap.quatMatNormSq_nonneg A
  nlinarith

private theorem qNorm_errPart_mul_le (b₁ b₂ : Bool) (M₁ M₂ : SUN 2) :
    qNorm (errPart (b₁ == b₂) (M₁ * M₂).1) ≤
      qNorm (errPart b₁ M₁.1) + qNorm (errPart b₂ M₂.1) := by
  have hdecomp : (M₁ * M₂).1 =
      domPart b₁ M₁.1 * domPart b₂ M₂.1 +
        (errPart b₁ M₁.1 * domPart b₂ M₂.1 + M₁.1 * errPart b₂ M₂.1) := by
    change M₁.1 * M₂.1 = _
    conv_lhs => rw [← domPart_add_errPart b₁ M₁.1]
    rw [Matrix.add_mul]
    conv in (M₁.1 * errPart b₂ M₂.1) => rw [← domPart_add_errPart b₁ M₁.1]
    have h2 : domPart b₁ M₁.1 * M₂.1 + errPart b₁ M₁.1 * M₂.1 =
        domPart b₁ M₁.1 * (domPart b₂ M₂.1 + errPart b₂ M₂.1) +
          errPart b₁ M₁.1 * (domPart b₂ M₂.1 + errPart b₂ M₂.1) := by
      rw [domPart_add_errPart b₂ M₂.1]
    change M₁.1 * M₂.1 = _ at *
    rw [← domPart_add_errPart b₁ M₁.1, Matrix.add_mul, ← domPart_add_errPart b₂ M₂.1]
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hdecomp, errPart_add, errPart_domPart_mul, zero_add, errPart_add]
  have htri := TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.qNorm_add_le
    (errPart (b₁ == b₂) (errPart b₁ M₁.1 * domPart b₂ M₂.1))
    (errPart (b₁ == b₂) (M₁.1 * errPart b₂ M₂.1))
  have h1 : qNorm (errPart (b₁ == b₂) (errPart b₁ M₁.1 * domPart b₂ M₂.1)) ≤
      qNorm (errPart b₁ M₁.1) :=
    le_trans (qNorm_errPart_le _ _) (qNorm_mul_domPart_sun2_le b₂ _ M₂)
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
    simp [Matrix.conjTranspose_apply]; ring
  · change quatMatNormSq (perpMat (M⁻¹).1) = quatMatNormSq (perpMat M.1)
    rw [hc2.2.2.2, hc1.2.2.2, hinv, su2_entry_one_zero M]
    simp [Matrix.conjTranspose_apply]; ring
