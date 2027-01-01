module

public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TransverseVariational3D
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TriangleCertificateEngine3D

/-!
# Three-Dimensional QR-Flag Moments, Frame Alignment, and Full 63-Moment Relaxation Validity

For any weak first-four Dirichlet spectral quadruple `DirichletFirst4Spectrum3D Ω` on a bounded open
domain `Ω ⊂ ℝ³`:
1. Given mode-combination weight pairs `alZ, alY, alX : ℚ × ℚ` with `al*.1 > 0` and `al*.2 ≥ 0`,
   negating `u2` and/or `u3` if necessary ensures `(m, c2, c3) ∈ [0, 1]³`, while the 3-step QR-flag
   frame constructor `exists_qr_flag_orthonormal_triple3` together with independent affine coordinate
   shifts `(x0, y0, z0)` along `(eX, eY, eZ)` annihilates all six first-moment overlaps:
   $$\langle Z f_{\alpha_Z}, u_1 \rangle = \langle Z f_{\alpha_Z}, u_2 \rangle = \langle Z f_{\alpha_Z}, u_3 \rangle = 0, \quad
     \langle Y f_{\alpha_Y}, u_1 \rangle = \langle Y f_{\alpha_Y}, u_2 \rangle = 0, \quad
     \langle X f_{\alpha_X}, u_1 \rangle = 0.$$
2. Whenever `S.lam3 / S.lam1 < w ≤ S.lam4 / S.lam1`, the true 63-moment vector `S'.fullMoments beta F`
   satisfies `SatisfiesFull3DSystem beta alZ alY alX (S.lam2 / S.lam1) (S.lam3 / S.lam1) w C` on
   every box cell `C : CubeCell3D` containing `(m, c2, c3)`.
3. Consequently, any `TriangleCertified3D T cts (S.lam2 / S.lam1) (S.lam3 / S.lam1) w` immediately
   yields `S.lam4 / S.lam1 < w`, together with the vertex-envelope bounds on `S.lam4 / S.lam1` and
   `(S.lam2 + S.lam3 + S.lam4) / S.lam1`.
-/


@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set
open TruthMines.DirichletEigenvalueRatioBounds

open TruthMines.Core.Verification

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

noncomputable section

private lemma modeIdx_cases4 {P : ModeIdx → Prop} (h0 : P 0) (h1 : P 1) (i : ModeIdx) : P i := by
  fin_cases i
  · exact h0
  · exact h1

/-! ### Full 3D orthonormal affine frames `(eX, eY, eZ, x0, y0, z0)` on `Space3` -/

/-- An orthonormal 3D affine coordinate frame `(eX, eY, eZ, x0, y0, z0)` on `ℝ³`. -/
structure FullFrame3D where
  eX : Space3
  eY : Space3
  eZ : Space3
  horth : IsOrthonormalTriple eX eY eZ
  x0 : ℝ
  y0 : ℝ
  z0 : ℝ

def FullFrame3D.vec (F : FullFrame3D) : Axis3D → Space3
  | .xAxis => F.eX
  | .yAxis => F.eY
  | .zAxis => F.eZ

def FullFrame3D.shift (F : FullFrame3D) : Axis3D → ℝ
  | .xAxis => F.x0
  | .yAxis => F.y0
  | .zAxis => F.z0

lemma FullFrame3D.vec_dot (F : FullFrame3D) (a b : Axis3D) :
    euclidDot3 (F.vec a) (F.vec b) = if a = b then 1 else 0 := by
  rcases F.horth with ⟨hXX, hYY, hZZ, hXY, hXZ, hYZ⟩
  cases a <;> cases b <;>
    simp [FullFrame3D.vec, hXX, hYY, hZZ, hXY, hXZ, hYZ, euclidDot3_comm]

def Axis3D.orthoNext : Axis3D → Axis3D
  | .xAxis => .yAxis
  | .yAxis => .zAxis
  | .zAxis => .xAxis

lemma Axis3D.ne_orthoNext (a : Axis3D) : a ≠ a.orthoNext := by
  cases a <;> decide

/-- Embed any pair of distinct axes `(a, b)` of `F : FullFrame3D` as a `SinglePairFrame3D` so all
single-pair 3D Sobolev / IBP / energy identities transfer directly. -/
def FullFrame3D.twoAxisPair (F : FullFrame3D) (a b : Axis3D) (hab : a ≠ b) : SinglePairFrame3D where
  eX := F.vec a
  eY := F.vec b
  hXX := by simpa using F.vec_dot a a
  hYY := by simpa using F.vec_dot b b
  hXY := by simpa [hab] using F.vec_dot a b
  x0 := F.shift a
  y0 := F.shift b

/-- Embed a single axis `a` of `F : FullFrame3D` as the `.xAxis` of a `SinglePairFrame3D`. -/
def FullFrame3D.axisPair (F : FullFrame3D) (a : Axis3D) : SinglePairFrame3D :=
  F.twoAxisPair a a.orthoNext a.ne_orthoNext

/-! ### Full 63-moment realization on `DirichletFirst4Spectrum3D` -/

namespace DirichletFirst4Spectrum3D

variable {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)

def scaledFullVec (F : FullFrame3D) (a : Axis3D) : Space3 :=
  smul3 (Real.sqrt S.lam1) (F.vec a)

def fullCoord (F : FullFrame3D) (a : Axis3D) (p : Space3) : ℝ :=
  euclidDot3 (S.scaledFullVec F a) p - F.shift a

def fullDirDeriv (F : FullFrame3D) (a : Axis3D) (dg : Space3 → Space3) (p : Space3) : ℝ :=
  (1 / Real.sqrt S.lam1) * euclidDot3 (F.vec a) (dg p)

lemma fullCoord_eq_axisPair (F : FullFrame3D) (a : Axis3D) :
    S.fullCoord F a = S.toDirichletFirst3Spectrum3D.frameCoord (F.axisPair a) .xAxis := rfl

lemma fullDirDeriv_eq_axisPair (F : FullFrame3D) (a : Axis3D) :
    S.fullDirDeriv F a = S.toDirichletFirst3Spectrum3D.frameDirDeriv (F.axisPair a) .xAxis := rfl

lemma continuous_fullCoord (F : FullFrame3D) (a : Axis3D) :
    Continuous (S.fullCoord F a) :=
  S.toDirichletFirst3Spectrum3D.continuous_frameCoord (F.axisPair a) .xAxis

lemma memH1_fullCoord_mul (F : FullFrame3D) (a : Axis3D)
    {u : Space3 → ℝ} {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du) :
    MemH1Zero3 Ω (fun p => S.fullCoord F a p * u p)
      (fun p => add3 (smul3 (u p) (S.scaledFullVec F a)) (smul3 (S.fullCoord F a p) (du p))) :=
  S.toDirichletFirst3Spectrum3D.memH1_frameCoord_mul (F.axisPair a) .xAxis hu

lemma aestronglyMeasurable_fullDirDeriv (F : FullFrame3D) (a : Axis3D)
    {u : Space3 → ℝ} {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du) :
    AEStronglyMeasurable (S.fullDirDeriv F a du) volume :=
  S.toDirichletFirst3Spectrum3D.aestronglyMeasurable_frameDirDeriv (F.axisPair a) .xAxis hu

lemma integrable_fullDirDeriv_sq (F : FullFrame3D) (a : Axis3D)
    {u : Space3 → ℝ} {du : Space3 → Space3} (hu : MemH1Zero3 Ω u du) :
    Integrable (fun p => (S.fullDirDeriv F a du p) ^ 2) :=
  S.toDirichletFirst3Spectrum3D.integrable_frameDirDeriv_sq (F.axisPair a) .xAxis hu

lemma integrable_fullDirDeriv_mul (F : FullFrame3D) (a b : Axis3D)
    {u1 u2 : Space3 → ℝ} {du1 du2 : Space3 → Space3}
    (hu1 : MemH1Zero3 Ω u1 du1) (hu2 : MemH1Zero3 Ω u2 du2) :
    Integrable (fun p => S.fullDirDeriv F a du1 p * S.fullDirDeriv F b du2 p) :=
  integrable3_mul_of_integrable_sq
    (S.aestronglyMeasurable_fullDirDeriv F a hu1)
    (S.aestronglyMeasurable_fullDirDeriv F b hu2)
    (S.integrable_fullDirDeriv_sq F a hu1)
    (S.integrable_fullDirDeriv_sq F b hu2)

lemma full_ibp_zero (F : FullFrame3D) {G : Space3 → ℝ} {dG : Space3 → Space3}
    (hG : MemW11Zero3 Ω G dG) (a : Axis3D) :
    ∫ p : Space3, S.fullDirDeriv F a dG p = 0 :=
  S.toDirichletFirst3Spectrum3D.frame_ibp_zero (F.axisPair a) hG .xAxis

/-- Full 63-moment realization `fullMoments beta F : Fin 63 → ℝ` matching `Full3DSystem`. -/
def fullMoments (beta : ℚ) (F : FullFrame3D) : Fin 63 → ℝ := fun k =>
  let f0 := S.modeFun beta 0
  let f1 := S.modeFun beta 1
  let df0 := S.modeGrad beta 0
  let df1 := S.modeGrad beta 1
  let X := S.fullCoord F .xAxis
  let Y := S.fullCoord F .yAxis
  let Z := S.fullCoord F .zAxis
  let dX := S.fullDirDeriv F .xAxis
  let dY := S.fullDirDeriv F .yAxis
  let dZ := S.fullDirDeriv F .zAxis
  match k.val with
  | 0 => ∫ p, f0 p * f1 p
  | 1 => ∫ p, X p * (f0 p * f0 p)
  | 2 => ∫ p, Y p * (f0 p * f0 p)
  | 3 => ∫ p, Z p * (f0 p * f0 p)
  | 4 => ∫ p, X p * (f0 p * f1 p)
  | 5 => ∫ p, Y p * (f0 p * f1 p)
  | 6 => ∫ p, Z p * (f0 p * f1 p)
  | 7 => ∫ p, X p * (f1 p * f1 p)
  | 8 => ∫ p, Y p * (f1 p * f1 p)
  | 9 => ∫ p, Z p * (f1 p * f1 p)
  | 10 => ∫ p, (X p * f0 p) * (X p * f0 p)
  | 11 => ∫ p, (X p * f0 p) * (Y p * f0 p)
  | 12 => ∫ p, (X p * f0 p) * (Z p * f0 p)
  | 13 => ∫ p, (Y p * f0 p) * (Y p * f0 p)
  | 14 => ∫ p, (Y p * f0 p) * (Z p * f0 p)
  | 15 => ∫ p, (Z p * f0 p) * (Z p * f0 p)
  | 16 => ∫ p, (X p * f0 p) * (X p * f1 p)
  | 17 => ∫ p, (X p * f0 p) * (Y p * f1 p)
  | 18 => ∫ p, (X p * f0 p) * (Z p * f1 p)
  | 19 => ∫ p, (Y p * f0 p) * (Y p * f1 p)
  | 20 => ∫ p, (Y p * f0 p) * (Z p * f1 p)
  | 21 => ∫ p, (Z p * f0 p) * (Z p * f1 p)
  | 22 => ∫ p, (X p * f1 p) * (X p * f1 p)
  | 23 => ∫ p, (X p * f1 p) * (Y p * f1 p)
  | 24 => ∫ p, (X p * f1 p) * (Z p * f1 p)
  | 25 => ∫ p, (Y p * f1 p) * (Y p * f1 p)
  | 26 => ∫ p, (Y p * f1 p) * (Z p * f1 p)
  | 27 => ∫ p, (Z p * f1 p) * (Z p * f1 p)
  | 28 => ∫ p, dX df0 p * dX df0 p
  | 29 => ∫ p, dX df0 p * dY df0 p
  | 30 => ∫ p, dX df0 p * dZ df0 p
  | 31 => ∫ p, dY df0 p * dY df0 p
  | 32 => ∫ p, dY df0 p * dZ df0 p
  | 33 => ∫ p, dX df0 p * dX df1 p
  | 34 => ∫ p, dX df0 p * dY df1 p
  | 35 => ∫ p, dX df0 p * dZ df1 p
  | 36 => ∫ p, dY df0 p * dY df1 p
  | 37 => ∫ p, dY df0 p * dZ df1 p
  | 38 => ∫ p, dX df1 p * dX df1 p
  | 39 => ∫ p, dX df1 p * dY df1 p
  | 40 => ∫ p, dX df1 p * dZ df1 p
  | 41 => ∫ p, dY df1 p * dY df1 p
  | 42 => ∫ p, dY df1 p * dZ df1 p
  | 43 => ∫ p, f1 p * S.u2 p
  | 44 => ∫ p, (X p * f0 p) * S.u2 p
  | 45 => ∫ p, (Y p * f0 p) * S.u2 p
  | 46 => ∫ p, (Z p * f0 p) * S.u2 p
  | 47 => ∫ p, (X p * f1 p) * S.u2 p
  | 48 => ∫ p, (Y p * f1 p) * S.u2 p
  | 49 => ∫ p, (Z p * f1 p) * S.u2 p
  | 50 => ∫ p, f1 p * dX S.du2 p
  | 51 => ∫ p, f1 p * dY S.du2 p
  | 52 => ∫ p, f1 p * dZ S.du2 p
  | 53 => ∫ p, f1 p * S.u3 p
  | 54 => ∫ p, (X p * f0 p) * S.u3 p
  | 55 => ∫ p, (Y p * f0 p) * S.u3 p
  | 56 => ∫ p, (Z p * f0 p) * S.u3 p
  | 57 => ∫ p, (X p * f1 p) * S.u3 p
  | 58 => ∫ p, (Y p * f1 p) * S.u3 p
  | 59 => ∫ p, (Z p * f1 p) * S.u3 p
  | 60 => ∫ p, f1 p * dX S.du3 p
  | 61 => ∫ p, f1 p * dY S.du3 p
  | _ => ∫ p, f1 p * dZ S.du3 p

lemma fullMoments_idxM63 (beta : ℚ) (F : FullFrame3D) :
    S.fullMoments beta F idxM63 = ∫ p, S.modeFun beta 0 p * S.modeFun beta 1 p := rfl

lemma fullMoments_idxC2_63 (beta : ℚ) (F : FullFrame3D) :
    S.fullMoments beta F idxC2_63 = ∫ p, S.modeFun beta 1 p * S.u2 p := rfl

lemma fullMoments_idxC3_63 (beta : ℚ) (F : FullFrame3D) :
    S.fullMoments beta F idxC3_63 = ∫ p, S.modeFun beta 1 p * S.u3 p := rfl

lemma fullMoments_idxR2_63 (beta : ℚ) (F : FullFrame3D) (i : ModeIdx) (a : Axis3D) :
    S.fullMoments beta F (idxR2_63 i a) =
      ∫ p, (S.fullCoord F a p * S.modeFun beta i p) * S.u2 p := by
  induction i using modeIdx_cases4 <;> cases a <;> rfl

lemma fullMoments_idxR3_63 (beta : ℚ) (F : FullFrame3D) (i : ModeIdx) (a : Axis3D) :
    S.fullMoments beta F (idxR3_63 i a) =
      ∫ p, (S.fullCoord F a p * S.modeFun beta i p) * S.u3 p := by
  induction i using modeIdx_cases4 <;> cases a <;> rfl

lemma fullMoments_idxH2_63 (beta : ℚ) (F : FullFrame3D) (a : Axis3D) :
    S.fullMoments beta F (idxH2_63 a) =
      ∫ p, S.modeFun beta 1 p * S.fullDirDeriv F a S.du2 p := by
  cases a <;> rfl

lemma fullMoments_idxH3_63 (beta : ℚ) (F : FullFrame3D) (a : Axis3D) :
    S.fullMoments beta F (idxH3_63 a) =
      ∫ p, S.modeFun beta 1 p * S.fullDirDeriv F a S.du3 p := by
  cases a <;> rfl

lemma fullMoments_idxX1_63 (beta : ℚ) (F : FullFrame3D) (i j : ModeIdx) (a : Axis3D) :
    S.fullMoments beta F (idxX1_63 i j a) =
      ∫ p, S.fullCoord F a p * (S.modeFun beta i p * S.modeFun beta j p) := by
  induction i using modeIdx_cases4 <;> induction j using modeIdx_cases4 <;> cases a <;>
    dsimp [fullMoments, idxX1_63, modePairIdx3D, Axis3D.toIdx] <;>
    refine congrArg (integral volume) (funext fun p => by ring)

lemma fullMoments_idxX2_63 (beta : ℚ) (F : FullFrame3D) (i j : ModeIdx) (a b : Axis3D) :
    S.fullMoments beta F (idxX2_63 i j a b) =
      ∫ p, (S.fullCoord F a p * S.modeFun beta i p) *
        (S.fullCoord F b p * S.modeFun beta j p) := by
  induction i using modeIdx_cases4 <;> induction j using modeIdx_cases4 <;>
    cases a <;> cases b <;>
    dsimp [fullMoments, idxX2_63, modePairIdx3D, symAxisPairIdx3D] <;>
    refine congrArg (integral volume) (funext fun p => by ring)

lemma fullMoments_idxG_63 (beta : ℚ) (F : FullFrame3D) (i j : ModeIdx) (a b : Axis3D)
    {s : Fin 5} (hs : symAxisPair5_3D a b = some s) :
    S.fullMoments beta F (idxG_63 i j s) =
      ∫ p, S.fullDirDeriv F a (S.modeGrad beta i) p *
        S.fullDirDeriv F b (S.modeGrad beta j) p := by
  have hbody (a' b' : Axis3D) (s' : Fin 5) (hs' : symAxisPair5_3D a' b' = some s') :
      S.fullMoments beta F (idxG_63 i j s') =
        ∫ p, S.fullDirDeriv F a' (S.modeGrad beta i) p *
          S.fullDirDeriv F b' (S.modeGrad beta j) p := by
    cases a' <;> cases b' <;> dsimp [symAxisPair5_3D] at hs' <;> cases hs' <;>
      (induction i using modeIdx_cases4 <;> induction j using modeIdx_cases4 <;>
        dsimp [fullMoments, idxG_63, modePairIdx3D, DirichletFirst3Spectrum3D.modeGrad,
          fullDirDeriv, euclidDot3, smul3] <;>
        refine congrArg (integral volume) (funext fun p => by ring))
  exact hbody a b s hs

lemma massForm63_eval_fullMoments {beta : ℚ} (hbeta : 1 < beta) (F : FullFrame3D)
    (i j : ModeIdx) :
    (massForm63 (F := ℝ) i j).eval (S.fullMoments beta F) =
      ∫ p, S.modeFun beta i p * S.modeFun beta j p := by
  unfold massForm63
  induction i using modeIdx_cases4 <;> induction j using modeIdx_cases4
  · simp only [↓reduceIte, SparseAffineForm.eval_ofConst]
    rw [← S.modeFun_norm_sq hbeta 0]; congr 1; ext p; ring
  · have h01 : (0 : ModeIdx) ≠ 1 := by decide
    simp only [h01, ↓reduceIte, SparseAffineForm.eval_ofVar, fullMoments_idxM63]
  · have h10 : (1 : ModeIdx) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, SparseAffineForm.eval_ofVar, fullMoments_idxM63]
    congr 1; ext p; ring
  · simp only [↓reduceIte, SparseAffineForm.eval_ofConst]
    rw [← S.modeFun_norm_sq hbeta 1]; congr 1; ext p; ring

/-- Mode-product integration-by-parts identities across all 3 axes of `F : FullFrame3D`. -/
lemma full_mode_product_ibp {beta : ℚ} (hbeta : 1 < beta) (F : FullFrame3D)
    (i j : ModeIdx) (a b : Axis3D) :
    (∫ p : Space3, S.modeFun beta i p * S.fullDirDeriv F b (S.modeGrad beta j) p = 0) ∧
    (∫ p : Space3, (S.fullCoord F a p * S.modeFun beta i p) *
        S.fullDirDeriv F b (S.modeGrad beta j) p =
      -((modeExp beta j : ℝ) / ((modeExp beta i : ℝ) + (modeExp beta j : ℝ))) *
        (if a = b then (1 : ℝ) else 0) *
        (∫ p : Space3, S.modeFun beta i p * S.modeFun beta j p)) := by
  refine ⟨(S.toDirichletFirst3Spectrum3D.mode_product_ibp hbeta (F.axisPair b) i j .xAxis .xAxis).1, ?_⟩
  by_cases hab : a = b
  · subst hab
    have h2 := (S.toDirichletFirst3Spectrum3D.mode_product_ibp hbeta (F.axisPair a) i j .xAxis .xAxis).2
    simpa [fullCoord_eq_axisPair, fullDirDeriv_eq_axisPair] using h2
  · have hxy : (FrameAxis.xAxis : FrameAxis) ≠ FrameAxis.yAxis := by decide
    have h2 := (S.toDirichletFirst3Spectrum3D.mode_product_ibp hbeta (F.twoAxisPair a b hab) i j .xAxis .yAxis).2
    have hca : S.fullCoord F a = S.toDirichletFirst3Spectrum3D.frameCoord (F.twoAxisPair a b hab) .xAxis := rfl
    have hdb : S.fullDirDeriv F b = S.toDirichletFirst3Spectrum3D.frameDirDeriv (F.twoAxisPair a b hab) .yAxis := rfl
    rw [hca, hdb]
    simpa [hab, hxy] using h2

/-- 3D Parseval elimination of `zz` in `derivForm63` at `S.fullMoments beta F`. -/
lemma derivForm63_eval_fullMoments {beta : ℚ} (hbeta : 1 < beta) (F : FullFrame3D)
    (i j : ModeIdx) (a b : Axis3D) :
    (derivForm63 (F := ℝ) beta i j a b).eval (S.fullMoments beta F) =
      ∫ p : Space3, S.fullDirDeriv F a (S.modeGrad beta i) p *
        S.fullDirDeriv F b (S.modeGrad beta j) p := by
  unfold derivForm63
  cases hs : symAxisPair5_3D a b with
  | some s =>
    rw [SparseAffineForm.eval_ofVar]
    exact S.fullMoments_idxG_63 beta F i j a b hs
  | none =>
    have hab : a = .zAxis ∧ b = .zAxis := by
      cases a <;> cases b <;> (try (dsimp [symAxisPair5_3D] at hs; cases hs))
      exact ⟨rfl, rfl⟩
    rcases hab with ⟨rfl, rfl⟩
    simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar,
      S.massForm63_eval_fullMoments hbeta F i j,
      S.fullMoments_idxG_63 beta F i j .xAxis .xAxis (s := ⟨0, by decide⟩) rfl,
      S.fullMoments_idxG_63 beta F i j .yAxis .yAxis (s := ⟨3, by decide⟩) rfl]
    have htot := (S.toDirichletFirst3Spectrum3D.mode_grad_integrals hbeta (F.axisPair .xAxis) i j .xAxis .xAxis).1
    rw [← htot]
    have hfi := S.memH1_mode hbeta i
    have hfj := S.memH1_mode hbeta j
    have hiX := S.integrable_fullDirDeriv_mul F .xAxis .xAxis hfi hfj
    have hiY := S.integrable_fullDirDeriv_mul F .yAxis .yAxis hfi hfj
    have hiZ := S.integrable_fullDirDeriv_mul F .zAxis .zAxis hfi hfj
    have hσ2 : (Real.sqrt S.lam1) ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
    have hpar :
        (1 / S.lam1) * ∫ p, euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p) =
          ((∫ p, S.fullDirDeriv F .xAxis (S.modeGrad beta i) p *
              S.fullDirDeriv F .xAxis (S.modeGrad beta j) p) +
            (∫ p, S.fullDirDeriv F .yAxis (S.modeGrad beta i) p *
              S.fullDirDeriv F .yAxis (S.modeGrad beta j) p)) +
            (∫ p, S.fullDirDeriv F .zAxis (S.modeGrad beta i) p *
              S.fullDirDeriv F .zAxis (S.modeGrad beta j) p) := by
      rw [← integral_const_mul, ← integral3_add_fn hiX hiY,
        ← integral3_add_fn (integrable3_add_fn hiX hiY) hiZ]
      congr 1; ext p
      have hp := F.horth.parseval (S.modeGrad beta i p) (S.modeGrad beta j p)
      unfold fullDirDeriv FullFrame3D.vec
      calc
        1 / S.lam1 * euclidDot3 (S.modeGrad beta i p) (S.modeGrad beta j p)
            = (1 / (Real.sqrt S.lam1) ^ 2) *
                (euclidDot3 F.eX (S.modeGrad beta i p) * euclidDot3 F.eX (S.modeGrad beta j p) +
                 euclidDot3 F.eY (S.modeGrad beta i p) * euclidDot3 F.eY (S.modeGrad beta j p) +
                 euclidDot3 F.eZ (S.modeGrad beta i p) * euclidDot3 F.eZ (S.modeGrad beta j p)) := by
              rw [hσ2, hp]
        _ = _ := by ring
    linarith

/-! ### 16-slot $L^2(\Omega)$ Gram matrix, $4\times 4$ mixed block, and $3\times 3$ gradient block -/

def gramVecFull (beta : ℚ) (F : FullFrame3D) : GramSlot3D → Space3 → ℝ
  | .F i => S.modeFun beta i
  | .P i a => fun p => S.fullCoord F a p * S.modeFun beta i p
  | .Q i a => S.fullDirDeriv F a (S.modeGrad beta i)
  | .U2 => S.u2
  | .U3 => S.u3

lemma aestronglyMeasurable_gramVecFull {beta : ℚ} (hbeta : 1 < beta) (F : FullFrame3D)
    (slot : GramSlot3D) :
    AEStronglyMeasurable (S.gramVecFull beta F slot) volume := by
  cases slot with
  | F i => exact (S.memH1_mode hbeta i).aestronglyMeasurable_val
  | P i a => exact (S.memH1_fullCoord_mul F a (S.memH1_mode hbeta i)).aestronglyMeasurable_val
  | Q i a => exact S.aestronglyMeasurable_fullDirDeriv F a (S.memH1_mode hbeta i)
  | U2 => exact S.memH1_u2.aestronglyMeasurable_val
  | U3 => exact S.memH1_u3.aestronglyMeasurable_val

lemma integrable_gramVecFull_sq {beta : ℚ} (hbeta : 1 < beta) (F : FullFrame3D)
    (slot : GramSlot3D) :
    Integrable (fun p => (S.gramVecFull beta F slot p) ^ 2) := by
  cases slot with
  | F i => exact (S.memH1_mode hbeta i).integrable_sq
  | P i a => exact (S.memH1_fullCoord_mul F a (S.memH1_mode hbeta i)).integrable_sq
  | Q i a => exact S.integrable_fullDirDeriv_sq F a (S.memH1_mode hbeta i)
  | U2 => exact S.memH1_u2.integrable_sq
  | U3 => exact S.memH1_u3.integrable_sq

private lemma gram_Q0_eigen_eq (beta : ℚ) (F : FullFrame3D) (a : Axis3D)
    {w : Space3 → ℝ} {dw : Space3 → Space3} {lam : ℝ}
    (hw : MemH1Zero3 Ω w dw)
    (horth : ∫ p : Space3, S.u1 p * w p = 0)
    (heig : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
      MemH1Zero3 Ω φ dφ → ∫ p : Space3, euclidDot3 (dw p) (dφ p) = lam * ∫ p : Space3, w p * φ p) :
    ((1 - lam / S.lam1) / 2) * (∫ p, (S.fullCoord F a p * S.modeFun beta 0 p) * w p) =
      ∫ p, S.fullDirDeriv F a (S.modeGrad beta 0) p * w p := by
  simp only [DirichletFirst3Spectrum3D.modeFun_zero, DirichletFirst3Spectrum3D.modeGrad_zero]
  set σ : ℝ := Real.sqrt S.lam1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr S.lam1_pos
  have hσ2 : σ ^ 2 = S.lam1 := Real.sq_sqrt S.lam1_pos.le
  have hi_raw : Integrable (fun p => euclidDot3 (F.vec a) p * (S.u1 p * w p)) := by
    have h1 := (S.memH1_u1.affine_mul S.isBounded_domain (F.vec a) 0).integrable_mul hw
    refine h1.congr (ae_of_all _ (fun p => ?_))
    dsimp only; ring
  have hi_1w : Integrable (fun p => S.u1 p * w p) := S.memH1_u1.integrable_mul hw
  have hr0_eq :
      ∫ p, (S.fullCoord F a p * S.u1 p) * w p =
        σ * ∫ p, euclidDot3 (F.vec a) p * (S.u1 p * w p) := by
    have heq :
        (fun p : Space3 => (S.fullCoord F a p * S.u1 p) * w p) =
          fun p => σ * (euclidDot3 (F.vec a) p * (S.u1 p * w p)) -
            F.shift a * (S.u1 p * w p) := by
      ext p; unfold fullCoord scaledFullVec euclidDot3 smul3; dsimp only [σ]; ring
    rw [heq, integral3_sub_fn (hi_raw.const_mul σ) (hi_1w.const_mul (F.shift a)),
      integral_const_mul, integral_const_mul, horth, mul_zero, sub_zero]
  have hdu1_w :
      ∫ p, S.fullDirDeriv F a S.du1 p * w p =
        (1 / σ) * ∫ p, w p * euclidDot3 (F.vec a) (S.du1 p) := by
    have heq :
        (fun p : Space3 => S.fullDirDeriv F a S.du1 p * w p) =
          fun p => (1 / σ) * (w p * euclidDot3 (F.vec a) (S.du1 p)) := by
      ext p; unfold fullDirDeriv; dsimp only [σ]; ring
    rw [heq, integral_const_mul]
  have hmix := (DirichletFirst3Spectrum3D.mixed_eigenpair_dirDeriv_eq3 S.isBounded_domain
    S.memH1_u1 hw S.weak_eigen_u1 heig (F.vec a)).2
  rw [hr0_eq, hdu1_w, hmix, ← hσ2]
  field_simp [hσ_pos.ne']
  ring

private lemma gram_Q1_eigen_eq {beta : ℚ} (hbeta : 1 < beta) (F : FullFrame3D) (a : Axis3D)
    {w : Space3 → ℝ} {dw : Space3 → Space3} (hw : MemH1Zero3 Ω w dw) :
    (-1 : ℝ) * (∫ p, S.modeFun beta 1 p * S.fullDirDeriv F a dw p) =
      ∫ p, S.fullDirDeriv F a (S.modeGrad beta 1) p * w p := by
  have hf1 := S.memH1_mode hbeta 1
  have hprod := hf1.mul_memW11Zero hw
  have h0 := S.full_ibp_zero F hprod a
  have hi1 : Integrable (fun p => S.modeFun beta 1 p * S.fullDirDeriv F a dw p) := by
    have h := (hf1.integrable_mul_dirDeriv hw (F.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold fullDirDeriv; ring
  have hi2 : Integrable (fun p => S.fullDirDeriv F a (S.modeGrad beta 1) p * w p) := by
    have h := (hw.integrable_mul_dirDeriv hf1 (F.vec a)).const_mul (1 / Real.sqrt S.lam1)
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only; unfold fullDirDeriv; ring
  have heq :
      (fun p : Space3 =>
        S.fullDirDeriv F a
          (fun q => add3 (smul3 (S.modeFun beta 1 q) (dw q))
            (smul3 (w q) (S.modeGrad beta 1 q))) p) =
        fun p => S.modeFun beta 1 p * S.fullDirDeriv F a dw p +
          S.fullDirDeriv F a (S.modeGrad beta 1) p * w p := by
    ext p; unfold fullDirDeriv euclidDot3 add3 smul3; ring
  rw [heq, integral3_add_fn hi1 hi2] at h0
  linarith

/-- Every entry of `gramSlotForm63` evaluates at `S.fullMoments beta F`, `x = S.lam2 / S.lam1`,
`y = S.lam3 / S.lam1` to the $L^2(\Omega)$ inner product of `gramVecFull`. -/
theorem gramSlotForm63_eval_fullMoments {beta : ℚ} (hbeta : 1 < beta) (F : FullFrame3D)
    (s1 s2 : GramSlot3D) :
    (gramSlotForm63 (F := ℝ) beta (S.lam2 / S.lam1) (S.lam3 / S.lam1) s1 s2).eval
        (S.fullMoments beta F) =
      ∫ p : Space3, S.gramVecFull beta F s1 p * S.gramVecFull beta F s2 p := by
  cases s1 with
  | F i =>
    cases s2 with
    | F j => simpa [gramSlotForm63, gramVecFull] using S.massForm63_eval_fullMoments hbeta F i j
    | P j a =>
      simp only [gramSlotForm63, SparseAffineForm.eval_ofVar, S.fullMoments_idxX1_63 beta F i j a, gramVecFull]
      congr 1; ext p; ring
    | Q j a =>
      simp only [gramSlotForm63, SparseAffineForm.eval_zero, gramVecFull]
      exact (S.full_mode_product_ibp hbeta F i j a a).1.symm
    | U2 =>
      induction i using modeIdx_cases4
      · simp [gramSlotForm63, gramVecFull, S.orth_u1_u2]
      · simp [gramSlotForm63, gramVecFull, S.fullMoments_idxC2_63]
    | U3 =>
      induction i using modeIdx_cases4
      · simp [gramSlotForm63, gramVecFull, S.orth_u1_u3]
      · simp [gramSlotForm63, gramVecFull, S.fullMoments_idxC3_63]
  | P i a =>
    cases s2 with
    | F j =>
      simp only [gramSlotForm63, SparseAffineForm.eval_ofVar, S.fullMoments_idxX1_63 beta F j i a, gramVecFull]
      congr 1; ext p; ring
    | P j b => simpa [gramSlotForm63, gramVecFull] using S.fullMoments_idxX2_63 beta F i j a b
    | Q j b =>
      simp only [gramSlotForm63, gramVecFull]
      rw [(S.full_mode_product_ibp hbeta F i j a b).2]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, SparseAffineForm.eval_smul, S.massForm63_eval_fullMoments hbeta F i j]
        push_cast; ring
      · simp [hab]
    | U2 => simpa [gramSlotForm63, gramVecFull] using S.fullMoments_idxR2_63 beta F i a
    | U3 => simpa [gramSlotForm63, gramVecFull] using S.fullMoments_idxR3_63 beta F i a
  | Q i a =>
    cases s2 with
    | F j =>
      simp only [gramSlotForm63, SparseAffineForm.eval_zero, gramVecFull]
      have h0 := (S.full_mode_product_ibp hbeta F j i a a).1
      rw [← h0]; congr 1; ext p; ring
    | P j b =>
      simp only [gramSlotForm63, gramVecFull]
      have hibp := (S.full_mode_product_ibp hbeta F j i b a).2
      have hcomm :
          (∫ p : Space3, S.fullDirDeriv F a (S.modeGrad beta i) p *
            (S.fullCoord F b p * S.modeFun beta j p)) =
          ∫ p : Space3, (S.fullCoord F b p * S.modeFun beta j p) *
            S.fullDirDeriv F a (S.modeGrad beta i) p := by
        congr 1; ext p; ring
      rw [hcomm, hibp]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, SparseAffineForm.eval_smul, S.massForm63_eval_fullMoments hbeta F j i]
        push_cast; ring
      · simp [hba]
    | Q j b =>
      simpa [gramSlotForm63, gramVecFull] using S.derivForm63_eval_fullMoments hbeta F i j a b
    | U2 =>
      induction i using modeIdx_cases4
      · simp only [gramSlotForm63, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVecFull]
        rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl, S.fullMoments_idxR2_63]
        exact S.gram_Q0_eigen_eq beta F a S.memH1_u2 S.orth_u1_u2 S.weak_eigen_u2
      · simp only [gramSlotForm63, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVecFull, S.fullMoments_idxH2_63]
        exact S.gram_Q1_eigen_eq hbeta F a S.memH1_u2
    | U3 =>
      induction i using modeIdx_cases4
      · simp only [gramSlotForm63, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVecFull]
        rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl, S.fullMoments_idxR3_63]
        exact S.gram_Q0_eigen_eq beta F a S.memH1_u3 S.orth_u1_u3 S.weak_eigen_u3'
      · simp only [gramSlotForm63, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVecFull, S.fullMoments_idxH3_63]
        exact S.gram_Q1_eigen_eq hbeta F a S.memH1_u3
  | U2 =>
    cases s2 with
    | F j =>
      induction j using modeIdx_cases4
      · simp only [gramSlotForm63, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_zero, gramVecFull,
          DirichletFirst3Spectrum3D.modeFun_zero]
        have heq : (fun p : Space3 => S.u2 p * S.u1 p) = fun p => S.u1 p * S.u2 p := by ext p; ring
        rw [heq, S.orth_u1_u2]
      · simp only [gramSlotForm63, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_ofVar,
          S.fullMoments_idxC2_63, gramVecFull]
        congr 1; ext p; ring
    | P j a =>
      simp only [gramSlotForm63, SparseAffineForm.eval_ofVar, S.fullMoments_idxR2_63 beta F j a, gramVecFull]
      congr 1; ext p; ring
    | Q j a =>
      induction j using modeIdx_cases4
      · simp only [gramSlotForm63, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVecFull]
        rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl, S.fullMoments_idxR2_63,
          S.gram_Q0_eigen_eq beta F a S.memH1_u2 S.orth_u1_u2 S.weak_eigen_u2]
        congr 1; ext p; ring
      · simp only [gramSlotForm63, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVecFull, S.fullMoments_idxH2_63,
          S.gram_Q1_eigen_eq hbeta F a S.memH1_u2]
        congr 1; ext p; ring
    | U2 =>
      simp only [gramSlotForm63, SparseAffineForm.eval_ofConst, gramVecFull]
      rw [← S.norm_sq_u2]; congr 1; ext p; ring
    | U3 =>
      simp [gramSlotForm63, gramVecFull, S.orth_u2_u3]
  | U3 =>
    cases s2 with
    | F j =>
      induction j using modeIdx_cases4
      · simp only [gramSlotForm63, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_zero, gramVecFull,
          DirichletFirst3Spectrum3D.modeFun_zero]
        have heq : (fun p : Space3 => S.u3 p * S.u1 p) = fun p => S.u1 p * S.u3 p := by ext p; ring
        rw [heq, S.orth_u1_u3]
      · simp only [gramSlotForm63, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_ofVar,
          S.fullMoments_idxC3_63, gramVecFull]
        congr 1; ext p; ring
    | P j a =>
      simp only [gramSlotForm63, SparseAffineForm.eval_ofVar, S.fullMoments_idxR3_63 beta F j a, gramVecFull]
      congr 1; ext p; ring
    | Q j a =>
      induction j using modeIdx_cases4
      · simp only [gramSlotForm63, Fin.val_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVecFull]
        rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl, S.fullMoments_idxR3_63,
          S.gram_Q0_eigen_eq beta F a S.memH1_u3 S.orth_u1_u3 S.weak_eigen_u3']
        congr 1; ext p; ring
      · simp only [gramSlotForm63, Fin.val_one, one_ne_zero, ↓reduceIte, SparseAffineForm.eval_smul,
          SparseAffineForm.eval_ofVar, gramVecFull, S.fullMoments_idxH3_63,
          S.gram_Q1_eigen_eq hbeta F a S.memH1_u3]
        congr 1; ext p; ring
    | U2 =>
      simp only [gramSlotForm63, SparseAffineForm.eval_zero, gramVecFull]
      have heq : (fun p : Space3 => S.u3 p * S.u2 p) = fun p => S.u2 p * S.u3 p := by ext p; ring
      rw [heq, S.orth_u2_u3]
    | U3 =>
      simp only [gramSlotForm63, SparseAffineForm.eval_ofConst, gramVecFull]
      rw [← S.norm_sq_u3]; congr 1; ext p; ring

/-- Positive semidefiniteness of the `16×16` Gram block, `4×4` mixed block, and `3×3` gradient
block at `S.fullMoments beta F`. -/
theorem fullMoments_psd_blocks {beta : ℚ} (hbeta : 1 < beta) (F : FullFrame3D) :
    let v := S.fullMoments beta F
    IsPSDMatrix 16 (fun r s => (gram16Entry3D (F := ℝ) beta (S.lam2 / S.lam1) (S.lam3 / S.lam1) r s).eval v) ∧
    IsPSDMatrix 4 (fun r s => (mixed4Entry3D (F := ℝ) r s).eval v) ∧
    IsPSDMatrix 3 (fun r s => (grad3Entry3D (F := ℝ) beta r s).eval v) := by
  set v := S.fullMoments beta F
  have hf0 := S.memH1_mode hbeta 0
  have hf1 := S.memH1_mode hbeta 1
  refine ⟨?_, ?_, ?_⟩
  · refine isPSDMatrix_of_gram3
      (fun r => S.gramVecFull beta F (decodeGramSlot3D r))
      (fun r => S.aestronglyMeasurable_gramVecFull hbeta F (decodeGramSlot3D r))
      (fun r => S.integrable_gramVecFull_sq hbeta F (decodeGramSlot3D r))
      (fun r s => ?_)
    unfold gram16Entry3D
    exact S.gramSlotForm63_eval_fullMoments hbeta F (decodeGramSlot3D r) (decodeGramSlot3D s)
  · let g : Space3 → ℝ := fun p => Real.sqrt (S.modeFun beta 0 p * S.modeFun beta 1 p)
    have hg_sq (p : Space3) : (g p) ^ 2 = S.modeFun beta 0 p * S.modeFun beta 1 p :=
      Real.sq_sqrt (mul_nonneg (S.modeFun_nonneg hbeta 0 p) (S.modeFun_nonneg hbeta 1 p))
    have hg_mul (p : Space3) : g p * g p = S.modeFun beta 0 p * S.modeFun beta 1 p := by
      rw [← sq, hg_sq p]
    have hg_asm : AEStronglyMeasurable g volume :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (hf0.aestronglyMeasurable_val.mul hf1.aestronglyMeasurable_val)
    let cFac : Fin 4 → Space3 → ℝ := fun r p =>
      match decodeMixed4Slot3D r with
      | none => 1
      | some a => S.fullCoord F a p
    let W : Fin 4 → Space3 → ℝ := fun r p => cFac r p * g p
    have hWm (r : Fin 4) : AEStronglyMeasurable (W r) volume := by
      fin_cases r
      · simpa [W, cFac, decodeMixed4Slot3D] using hg_asm
      · exact (S.continuous_fullCoord F .xAxis).aestronglyMeasurable.mul hg_asm
      · exact (S.continuous_fullCoord F .yAxis).aestronglyMeasurable.mul hg_asm
      · exact (S.continuous_fullCoord F .zAxis).aestronglyMeasurable.mul hg_asm
    have hWi (r : Fin 4) : Integrable (fun p => (W r p) ^ 2) := by
      have hcoord (a : Axis3D) : Integrable (fun p => (S.fullCoord F a p * g p) ^ 2) := by
        have h := (S.memH1_fullCoord_mul F a hf0).integrable_mul (S.memH1_fullCoord_mul F a hf1)
        refine h.congr (ae_of_all _ (fun p => ?_))
        dsimp only
        calc
          (S.fullCoord F a p * S.modeFun beta 0 p) * (S.fullCoord F a p * S.modeFun beta 1 p)
              = (S.fullCoord F a p) ^ 2 * (g p) ^ 2 := by rw [hg_sq p]; ring
          _ = (S.fullCoord F a p * g p) ^ 2 := by ring
      fin_cases r
      · refine (hf0.integrable_mul hf1).congr (ae_of_all _ (fun p => ?_))
        change S.modeFun beta 0 p * S.modeFun beta 1 p = (1 * g p) ^ 2
        rw [one_mul, hg_sq p]
      · exact hcoord .xAxis
      · exact hcoord .yAxis
      · exact hcoord .zAxis
    refine isPSDMatrix_of_gram3 W hWm hWi (fun r s => ?_)
    have hW_mul :
        (∫ p : Space3, W r p * W s p) =
          ∫ p : Space3, (cFac r p * cFac s p) * (S.modeFun beta 0 p * S.modeFun beta 1 p) := by
      refine congrArg (integral volume) (funext fun p => ?_)
      dsimp only [W]
      calc
        (cFac r p * g p) * (cFac s p * g p) = (cFac r p * cFac s p) * (g p * g p) := by ring
        _ = (cFac r p * cFac s p) * (S.modeFun beta 0 p * S.modeFun beta 1 p) := by rw [hg_mul p]
    rw [hW_mul]
    fin_cases r <;> fin_cases s <;>
      dsimp only [mixed4Entry3D, decodeMixed4Slot3D, cFac, v] <;>
      rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
          show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl] <;>
      simp only [SparseAffineForm.eval_ofVar, S.fullMoments_idxM63, S.fullMoments_idxX1_63,
        S.fullMoments_idxX2_63] <;>
      refine congrArg (integral volume) (funext fun p => by ring)
  · refine ⟨fun r s => ?_, fun ξ => ?_⟩
    · fin_cases r <;> fin_cases s <;> rfl
    · simp only [Fin.sum_univ_three, grad3Entry3D]
      rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
          show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
      have ha0 : Axis3D.ofIdx 0 = .xAxis := rfl
      have ha1 : Axis3D.ofIdx 1 = .yAxis := rfl
      have ha2 : Axis3D.ofIdx 2 = .zAxis := rfl
      rw [ha0, ha1, ha2]
      simp only [v, S.derivForm63_eval_fullMoments hbeta F]
      have hi (a b : Axis3D) (c : ℝ) :=
        (S.integrable_fullDirDeriv_mul F a b hf0 hf1).const_mul c
      let i0 := integrable3_add_fn (integrable3_add_fn (hi .xAxis .xAxis (ξ 0 * ξ 0))
        (hi .xAxis .yAxis (ξ 0 * ξ 1))) (hi .xAxis .zAxis (ξ 0 * ξ 2))
      let i1 := integrable3_add_fn (integrable3_add_fn (hi .yAxis .xAxis (ξ 1 * ξ 0))
        (hi .yAxis .yAxis (ξ 1 * ξ 1))) (hi .yAxis .zAxis (ξ 1 * ξ 2))
      let i2 := integrable3_add_fn (integrable3_add_fn (hi .zAxis .xAxis (ξ 2 * ξ 0))
        (hi .zAxis .yAxis (ξ 2 * ξ 1))) (hi .zAxis .zAxis (ξ 2 * ξ 2))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral3_add_fn (hi .xAxis .xAxis _) (hi .xAxis .yAxis _),
          ← integral3_add_fn (integrable3_add_fn (hi .xAxis .xAxis _) (hi .xAxis .yAxis _)) (hi .xAxis .zAxis _),
          ← integral3_add_fn (hi .yAxis .xAxis _) (hi .yAxis .yAxis _),
          ← integral3_add_fn (integrable3_add_fn (hi .yAxis .xAxis _) (hi .yAxis .yAxis _)) (hi .yAxis .zAxis _),
          ← integral3_add_fn (hi .zAxis .xAxis _) (hi .zAxis .yAxis _),
          ← integral3_add_fn (integrable3_add_fn (hi .zAxis .xAxis _) (hi .zAxis .yAxis _)) (hi .zAxis .zAxis _),
          ← integral3_add_fn i0 i1,
          ← integral3_add_fn (integrable3_add_fn i0 i1) i2]
      refine integral_nonneg (fun p => ?_)
      dsimp only
      have hβ : (0 : ℝ) ≤ (beta : ℝ) := by
        have : (1 : ℝ) < (beta : ℝ) := by exact_mod_cast hbeta
        linarith
      have hw_nn : 0 ≤ S.c1Scale beta * (beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1) :=
        mul_nonneg (mul_nonneg (S.c1Scale_pos hbeta).le hβ) (Real.rpow_nonneg (S.u1_nonneg p) _)
      have hfac :
          ((ξ 0 * ξ 0 * (S.fullDirDeriv F .xAxis (S.modeGrad beta 0) p * S.fullDirDeriv F .xAxis (S.modeGrad beta 1) p) +
            ξ 0 * ξ 1 * (S.fullDirDeriv F .xAxis (S.modeGrad beta 0) p * S.fullDirDeriv F .yAxis (S.modeGrad beta 1) p) +
            ξ 0 * ξ 2 * (S.fullDirDeriv F .xAxis (S.modeGrad beta 0) p * S.fullDirDeriv F .zAxis (S.modeGrad beta 1) p)) +
           (ξ 1 * ξ 0 * (S.fullDirDeriv F .yAxis (S.modeGrad beta 0) p * S.fullDirDeriv F .xAxis (S.modeGrad beta 1) p) +
            ξ 1 * ξ 1 * (S.fullDirDeriv F .yAxis (S.modeGrad beta 0) p * S.fullDirDeriv F .yAxis (S.modeGrad beta 1) p) +
            ξ 1 * ξ 2 * (S.fullDirDeriv F .yAxis (S.modeGrad beta 0) p * S.fullDirDeriv F .zAxis (S.modeGrad beta 1) p)) +
           (ξ 2 * ξ 0 * (S.fullDirDeriv F .zAxis (S.modeGrad beta 0) p * S.fullDirDeriv F .xAxis (S.modeGrad beta 1) p) +
            ξ 2 * ξ 1 * (S.fullDirDeriv F .zAxis (S.modeGrad beta 0) p * S.fullDirDeriv F .yAxis (S.modeGrad beta 1) p) +
            ξ 2 * ξ 2 * (S.fullDirDeriv F .zAxis (S.modeGrad beta 0) p * S.fullDirDeriv F .zAxis (S.modeGrad beta 1) p))) =
          (S.c1Scale beta * (beta : ℝ) * (S.u1 p) ^ ((beta : ℝ) - 1)) *
            (ξ 0 * S.fullDirDeriv F .xAxis S.du1 p +
             ξ 1 * S.fullDirDeriv F .yAxis S.du1 p +
             ξ 2 * S.fullDirDeriv F .zAxis S.du1 p) ^ 2 := by
        simp only [DirichletFirst3Spectrum3D.modeGrad_zero, DirichletFirst3Spectrum3D.modeGrad_one,
          fullDirDeriv, euclidDot3, smul3]
        ring
      rw [hfac]
      exact mul_nonneg hw_nn (sq_nonneg _)

/-! ### Shifted coordinate-trial energy evaluation on `FullFrame3D` -/

theorem shiftedEnergyForm63_eval_fullMoments {beta : ℚ} (hbeta : 1 < beta) (F : FullFrame3D)
    (al : ℚ × ℚ) (a : Axis3D) (τ : ℝ) :
    let φ0 := fun p : Space3 => S.fullCoord F a p * S.modeFun beta 0 p
    let φ1 := fun p : Space3 => S.fullCoord F a p * S.modeFun beta 1 p
    let dφ0 := fun p : Space3 =>
      add3 (smul3 (S.modeFun beta 0 p) (S.scaledFullVec F a))
        (smul3 (S.fullCoord F a p) (S.modeGrad beta 0 p))
    let dφ1 := fun p : Space3 =>
      add3 (smul3 (S.modeFun beta 1 p) (S.scaledFullVec F a))
        (smul3 (S.fullCoord F a p) (S.modeGrad beta 1 p))
    let Φ := fun p : Space3 => (al.1 : ℝ) * φ0 p + (al.2 : ℝ) * φ1 p
    let dΦ := fun p : Space3 => add3 (smul3 (al.1 : ℝ) (dφ0 p)) (smul3 (al.2 : ℝ) (dφ1 p))
    (1 / S.lam1) * (∫ p : Space3, euclidDot3 (dΦ p) (dΦ p)) - τ * (∫ p : Space3, (Φ p) ^ 2) =
      (shiftedEnergyForm63 (F := ℝ) beta al a τ).eval (S.fullMoments beta F) := by
  intro φ0 φ1 dφ0 dφ1 Φ dΦ
  have he := S.toDirichletFirst3Spectrum3D.shiftedEnergyForm_eval_pairMoments hbeta (F.axisPair a) al .xAxis τ
  dsimp only at he
  change (1 / S.lam1) * (∫ p : Space3, euclidDot3 (dΦ p) (dΦ p)) - τ * (∫ p : Space3, (Φ p) ^ 2) = _ at he
  rw [he]
  unfold shiftedEnergyForm shiftedEnergyForm63
  rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
      show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
    SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar,
    SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar,
    S.toDirichletFirst3Spectrum3D.pairMoments_idxX2 beta (F.axisPair a) _ _ .xAxis .xAxis,
    S.toDirichletFirst3Spectrum3D.massForm_eval_pairMoments hbeta (F.axisPair a),
    S.fullMoments_idxX2_63 beta F _ _ a a,
    S.massForm63_eval_fullMoments hbeta F]
  rfl

/-! ### 3-step QR-flag frame & sign selection and validity of `SatisfiesFull3DSystem` -/

private def rawCoordMomentVec4 (S : DirichletFirst4Spectrum3D Ω) (g u : Space3 → ℝ) : Space3 :=
  (∫ p : Space3, (Real.sqrt S.lam1 * p.1) * (g p * u p),
   ∫ p : Space3, (Real.sqrt S.lam1 * p.2.1) * (g p * u p),
   ∫ p : Space3, (Real.sqrt S.lam1 * p.2.2) * (g p * u p))

private lemma integral_fullCoord_combo4 (F : FullFrame3D) (a : Axis3D)
    {g u : Space3 → ℝ} {dg du : Space3 → Space3}
    (hg : MemH1Zero3 Ω g dg) (hu : MemH1Zero3 Ω u du) :
    ∫ p : Space3, (S.fullCoord F a p * g p) * u p =
      euclidDot3 (F.vec a) (S.rawCoordMomentVec4 g u) -
        F.shift a * (∫ p : Space3, g p * u p) := by
  let σ : ℝ := Real.sqrt S.lam1
  have hi1 : Integrable (fun p : Space3 => (σ * p.1) * (g p * u p)) := by
    have h := (hg.affine_mul S.isBounded_domain (σ, 0, 0) 0).integrable_mul hu
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only [euclidDot3]; ring
  have hi2 : Integrable (fun p : Space3 => (σ * p.2.1) * (g p * u p)) := by
    have h := (hg.affine_mul S.isBounded_domain (0, σ, 0) 0).integrable_mul hu
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only [euclidDot3]; ring
  have hi3 : Integrable (fun p : Space3 => (σ * p.2.2) * (g p * u p)) := by
    have h := (hg.affine_mul S.isBounded_domain (0, 0, σ) 0).integrable_mul hu
    refine h.congr (ae_of_all _ (fun p => ?_))
    dsimp only [euclidDot3]; ring
  have hi0 : Integrable (fun p : Space3 => g p * u p) := hg.integrable_mul hu
  have heq :
      (fun p : Space3 => (S.fullCoord F a p * g p) * u p) =
        fun p =>
          (((F.vec a).1 * ((σ * p.1) * (g p * u p)) +
            (F.vec a).2.1 * ((σ * p.2.1) * (g p * u p))) +
            (F.vec a).2.2 * ((σ * p.2.2) * (g p * u p))) -
          F.shift a * (g p * u p) := by
    ext p; unfold fullCoord scaledFullVec euclidDot3 smul3; dsimp only [σ]; ring
  rw [heq,
    integral3_sub_fn
      (integrable3_add_fn (integrable3_add_fn (hi1.const_mul _) (hi2.const_mul _)) (hi3.const_mul _))
      (hi0.const_mul _),
    integral3_add_fn (integrable3_add_fn (hi1.const_mul _) (hi2.const_mul _)) (hi3.const_mul _),
    integral3_add_fn (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- Adapted 3D QR-flag frame & sign selection: after possibly negating `u2` and/or `u3`, there
exists an orthonormal affine frame `F : FullFrame3D` such that `(m, c2, c3) ∈ [0, 1]³` and all six
QR-flag overlap equations vanish identically. -/
theorem exists_adapted_qr_flag_frame_and_signs
    {beta : ℚ} (hbeta : 1 < beta)
    {alZ alY alX : ℚ × ℚ}
    (hz0 : 0 < alZ.1) (hz1 : 0 ≤ alZ.2)
    (hy0 : 0 < alY.1) (hy1 : 0 ≤ alY.2)
    (hx0 : 0 < alX.1) (hx1 : 0 ≤ alX.2) :
    ∃ (S' : DirichletFirst4Spectrum3D Ω) (F : FullFrame3D),
      S'.lam1 = S.lam1 ∧ S'.lam2 = S.lam2 ∧ S'.lam3 = S.lam3 ∧ S'.lam4 = S.lam4 ∧
      (let v := S'.fullMoments beta F
       0 ≤ v idxM63 ∧ v idxM63 ≤ 1 ∧
       0 ≤ v idxC2_63 ∧ v idxC2_63 ≤ 1 ∧
       0 ≤ v idxC3_63 ∧ v idxC3_63 ≤ 1 ∧
       (alZ.1 : ℝ) * v (idxX1_63 0 0 .zAxis) + (alZ.2 : ℝ) * v (idxX1_63 0 1 .zAxis) = 0 ∧
       (alZ.1 : ℝ) * v (idxR2_63 0 .zAxis) + (alZ.2 : ℝ) * v (idxR2_63 1 .zAxis) = 0 ∧
       (alZ.1 : ℝ) * v (idxR3_63 0 .zAxis) + (alZ.2 : ℝ) * v (idxR3_63 1 .zAxis) = 0 ∧
       (alY.1 : ℝ) * v (idxX1_63 0 0 .yAxis) + (alY.2 : ℝ) * v (idxX1_63 0 1 .yAxis) = 0 ∧
       (alY.1 : ℝ) * v (idxR2_63 0 .yAxis) + (alY.2 : ℝ) * v (idxR2_63 1 .yAxis) = 0 ∧
       (alX.1 : ℝ) * v (idxX1_63 0 0 .xAxis) + (alX.2 : ℝ) * v (idxX1_63 0 1 .xAxis) = 0) := by
  let S₂ : DirichletFirst4Spectrum3D Ω :=
    if 0 ≤ ∫ p, S.modeFun beta 1 p * S.u2 p then S else S.negSecond4
  have hlam₂ : S₂.lam1 = S.lam1 ∧ S₂.lam2 = S.lam2 ∧ S₂.lam3 = S.lam3 ∧ S₂.lam4 = S.lam4 := by
    dsimp only [S₂]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hc2_nn_S₂ : 0 ≤ ∫ p, S₂.modeFun beta 1 p * S₂.u2 p := by
    dsimp only [S₂]
    split_ifs with h
    · exact h
    · push Not at h
      have hf1_eq : S.negSecond4.modeFun beta 1 = S.modeFun beta 1 := rfl
      have hu2_eq : S.negSecond4.u2 = fun p => -S.u2 p := rfl
      rw [hf1_eq, hu2_eq]
      have heq : (fun p : Space3 => S.modeFun beta 1 p * (-S.u2 p)) =
          fun p => -(S.modeFun beta 1 p * S.u2 p) := by ext p; ring
      rw [heq, integral_neg]; linarith
  let S' : DirichletFirst4Spectrum3D Ω :=
    if 0 ≤ ∫ p, S₂.modeFun beta 1 p * S₂.u3 p then S₂ else S₂.negThird4
  have hlam : S'.lam1 = S.lam1 ∧ S'.lam2 = S.lam2 ∧ S'.lam3 = S.lam3 ∧ S'.lam4 = S.lam4 := by
    dsimp only [S']
    split_ifs <;> exact hlam₂
  have hc2_nn : 0 ≤ ∫ p, S'.modeFun beta 1 p * S'.u2 p := by
    dsimp only [S']; split_ifs <;> exact hc2_nn_S₂
  have hc3_nn : 0 ≤ ∫ p, S'.modeFun beta 1 p * S'.u3 p := by
    dsimp only [S']
    split_ifs with h
    · exact h
    · push Not at h
      have hf1_eq : S₂.negThird4.modeFun beta 1 = S₂.modeFun beta 1 := rfl
      have hu3_eq : S₂.negThird4.u3 = fun p => -S₂.u3 p := rfl
      rw [hf1_eq, hu3_eq]
      have heq : (fun p : Space3 => S₂.modeFun beta 1 p * (-S₂.u3 p)) =
          fun p => -(S₂.modeFun beta 1 p * S₂.u3 p) := by ext p; ring
      rw [heq, integral_neg]; linarith
  have hf0 := S'.memH1_mode hbeta 0
  have hf1 := S'.memH1_mode hbeta 1
  let m_val : ℝ := ∫ p, S'.modeFun beta 0 p * S'.modeFun beta 1 p
  have hm_nn : 0 ≤ m_val :=
    integral_nonneg (fun p => mul_nonneg (S'.modeFun_nonneg hbeta 0 p) (S'.modeFun_nonneg hbeta 1 p))
  have hm_le : m_val ≤ 1 := by
    have hcs := sq_integral3_mul_le hf0.aestronglyMeasurable_val hf1.aestronglyMeasurable_val
      hf0.integrable_sq hf1.integrable_sq
    rw [S'.modeFun_norm_sq hbeta 0, S'.modeFun_norm_sq hbeta 1, mul_one] at hcs
    nlinarith [hm_nn, hcs]
  have hc2_le : (∫ p, S'.modeFun beta 1 p * S'.u2 p) ≤ 1 := by
    have hcs := sq_integral3_mul_le hf1.aestronglyMeasurable_val S'.memH1_u2.aestronglyMeasurable_val
      hf1.integrable_sq S'.memH1_u2.integrable_sq
    rw [S'.modeFun_norm_sq hbeta 1, S'.norm_sq_u2, mul_one] at hcs
    nlinarith [hc2_nn, hcs]
  have hc3_le : (∫ p, S'.modeFun beta 1 p * S'.u3 p) ≤ 1 := by
    have hcs := sq_integral3_mul_le hf1.aestronglyMeasurable_val S'.memH1_u3.aestronglyMeasurable_val
      hf1.integrable_sq S'.memH1_u3.integrable_sq
    rw [S'.modeFun_norm_sq hbeta 1, S'.norm_sq_u3, mul_one] at hcs
    nlinarith [hc3_nn, hcs]
  let combo (al : ℚ × ℚ) (p : Space3) : ℝ :=
    (al.1 : ℝ) * S'.modeFun beta 0 p + (al.2 : ℝ) * S'.modeFun beta 1 p
  let dcombo (al : ℚ × ℚ) (p : Space3) : Space3 :=
    add3 (smul3 (al.1 : ℝ) (S'.modeGrad beta 0 p)) (smul3 (al.2 : ℝ) (S'.modeGrad beta 1 p))
  have hcombo_H1 (al : ℚ × ℚ) : MemH1Zero3 Ω (combo al) (dcombo al) :=
    (hf0.smul (al.1 : ℝ)).add (hf1.smul (al.2 : ℝ))
  have hcombo_u1_pos {al : ℚ × ℚ} (h0 : 0 < al.1) (h1 : 0 ≤ al.2) :
      0 < ∫ p, combo al p * S'.u1 p := by
    have h0' : (0 : ℝ) < (al.1 : ℝ) := by exact_mod_cast h0
    have h1' : (0 : ℝ) ≤ (al.2 : ℝ) := by exact_mod_cast h1
    have heq : (fun p : Space3 => combo al p * S'.u1 p) =
        fun p => (al.1 : ℝ) * (S'.u1 p) ^ 2 +
          (al.2 : ℝ) * (S'.modeFun beta 0 p * S'.modeFun beta 1 p) := by
      ext p; dsimp only [combo]; simp only [DirichletFirst3Spectrum3D.modeFun_zero]; ring
    rw [heq, integral3_add_fn (S'.memH1_u1.integrable_sq.const_mul _)
      ((hf0.integrable_mul hf1).const_mul _),
      integral_const_mul, integral_const_mul, S'.norm_sq_u1, mul_one]
    nlinarith [h0', h1', hm_nn]
  have hIZ1_pos := hcombo_u1_pos hz0 hz1
  have hIY1_pos := hcombo_u1_pos hy0 hy1
  have hIX1_pos := hcombo_u1_pos hx0 hx1
  let IZ1 : ℝ := ∫ p, combo alZ p * S'.u1 p
  let IZ2 : ℝ := ∫ p, combo alZ p * S'.u2 p
  let IZ3 : ℝ := ∫ p, combo alZ p * S'.u3 p
  let IY1 : ℝ := ∫ p, combo alY p * S'.u1 p
  let IY2 : ℝ := ∫ p, combo alY p * S'.u2 p
  let IX1 : ℝ := ∫ p, combo alX p * S'.u1 p
  let MZ1 : Space3 := S'.rawCoordMomentVec4 (combo alZ) S'.u1
  let MZ2 : Space3 := S'.rawCoordMomentVec4 (combo alZ) S'.u2
  let MZ3 : Space3 := S'.rawCoordMomentVec4 (combo alZ) S'.u3
  let MY1 : Space3 := S'.rawCoordMomentVec4 (combo alY) S'.u1
  let MY2 : Space3 := S'.rawCoordMomentVec4 (combo alY) S'.u2
  let MX1 : Space3 := S'.rawCoordMomentVec4 (combo alX) S'.u1
  let vZ2 : Space3 := sub3 MZ2 (smul3 (IZ2 / IZ1) MZ1)
  let vZ3 : Space3 := sub3 MZ3 (smul3 (IZ3 / IZ1) MZ1)
  let vY2 : Space3 := sub3 MY2 (smul3 (IY2 / IY1) MY1)
  obtain ⟨eX, eY, eZ, horth, hZ2_perp, hZ3_perp, hY2_perp⟩ :=
    exists_qr_flag_orthonormal_triple3 vZ2 vZ3 vY2
  let x0_sh : ℝ := euclidDot3 eX MX1 / IX1
  let y0_sh : ℝ := euclidDot3 eY MY1 / IY1
  let z0_sh : ℝ := euclidDot3 eZ MZ1 / IZ1
  let F : FullFrame3D := ⟨eX, eY, eZ, horth, x0_sh, y0_sh, z0_sh⟩
  refine ⟨S', F, hlam.1, hlam.2.1, hlam.2.2.1, hlam.2.2.2, ?_⟩
  have h_u1_eq (al : ℚ × ℚ) (a : Axis3D)
      (hpos : 0 < ∫ p, combo al p * S'.u1 p)
      (hsh : F.shift a = euclidDot3 (F.vec a) (S'.rawCoordMomentVec4 (combo al) S'.u1) /
        (∫ p, combo al p * S'.u1 p)) :
      (al.1 : ℝ) * S'.fullMoments beta F (idxX1_63 0 0 a) +
        (al.2 : ℝ) * S'.fullMoments beta F (idxX1_63 0 1 a) = 0 := by
    rw [S'.fullMoments_idxX1_63 beta F 0 0 a, S'.fullMoments_idxX1_63 beta F 0 1 a]
    have hi00 := (S'.memH1_fullCoord_mul F a hf0).integrable_mul hf0
    have hi01 := (S'.memH1_fullCoord_mul F a hf1).integrable_mul hf0
    rw [← integral_const_mul, ← integral_const_mul]
    have h1 : (fun p : Space3 => (al.1 : ℝ) *
        (S'.fullCoord F a p * (S'.modeFun beta 0 p * S'.modeFun beta 0 p))) =
        fun p => (al.1 : ℝ) * ((S'.fullCoord F a p * S'.modeFun beta 0 p) * S'.modeFun beta 0 p) := by
      ext p; ring
    have h2 : (fun p : Space3 => (al.2 : ℝ) *
        (S'.fullCoord F a p * (S'.modeFun beta 0 p * S'.modeFun beta 1 p))) =
        fun p => (al.2 : ℝ) * ((S'.fullCoord F a p * S'.modeFun beta 1 p) * S'.modeFun beta 0 p) := by
      ext p; ring
    rw [h1, h2, ← integral3_add_fn (hi00.const_mul _) (hi01.const_mul _)]
    have hcomb :
        (∫ p : Space3,
          ((al.1 : ℝ) * ((S'.fullCoord F a p * S'.modeFun beta 0 p) * S'.modeFun beta 0 p) +
           (al.2 : ℝ) * ((S'.fullCoord F a p * S'.modeFun beta 1 p) * S'.modeFun beta 0 p))) =
        ∫ p : Space3, (S'.fullCoord F a p * combo al p) * S'.u1 p := by
      congr 1; ext p; dsimp only [combo]; simp only [DirichletFirst3Spectrum3D.modeFun_zero]; ring
    rw [hcomb, S'.integral_fullCoord_combo4 F a (hcombo_H1 al) S'.memH1_u1, hsh]
    field_simp [hpos.ne']; ring
  have h_uk_eq (al : ℚ × ℚ) (a : Axis3D) {uk : Space3 → ℝ} {duk : Space3 → Space3}
      (huk : MemH1Zero3 Ω uk duk)
      (hpos : 0 < ∫ p, combo al p * S'.u1 p)
      (hsh : F.shift a = euclidDot3 (F.vec a) (S'.rawCoordMomentVec4 (combo al) S'.u1) /
        (∫ p, combo al p * S'.u1 p))
      (hperp : euclidDot3 (F.vec a)
        (sub3 (S'.rawCoordMomentVec4 (combo al) uk)
          (smul3 ((∫ p, combo al p * uk p) / (∫ p, combo al p * S'.u1 p))
            (S'.rawCoordMomentVec4 (combo al) S'.u1))) = 0) :
      (al.1 : ℝ) * (∫ p, (S'.fullCoord F a p * S'.modeFun beta 0 p) * uk p) +
        (al.2 : ℝ) * (∫ p, (S'.fullCoord F a p * S'.modeFun beta 1 p) * uk p) = 0 := by
    have hi0 := (S'.memH1_fullCoord_mul F a hf0).integrable_mul huk
    have hi1 := (S'.memH1_fullCoord_mul F a hf1).integrable_mul huk
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral3_add_fn (hi0.const_mul _) (hi1.const_mul _)]
    have hcomb :
        (∫ p : Space3,
          ((al.1 : ℝ) * ((S'.fullCoord F a p * S'.modeFun beta 0 p) * uk p) +
           (al.2 : ℝ) * ((S'.fullCoord F a p * S'.modeFun beta 1 p) * uk p))) =
        ∫ p : Space3, (S'.fullCoord F a p * combo al p) * uk p := by
      congr 1; ext p; dsimp only [combo]; ring
    rw [hcomb, S'.integral_fullCoord_combo4 F a (hcombo_H1 al) huk, hsh]
    have hdot :
        euclidDot3 (F.vec a)
          (sub3 (S'.rawCoordMomentVec4 (combo al) uk)
            (smul3 ((∫ p, combo al p * uk p) / (∫ p, combo al p * S'.u1 p))
              (S'.rawCoordMomentVec4 (combo al) S'.u1))) =
        euclidDot3 (F.vec a) (S'.rawCoordMomentVec4 (combo al) uk) -
          ((∫ p, combo al p * uk p) / (∫ p, combo al p * S'.u1 p)) *
            euclidDot3 (F.vec a) (S'.rawCoordMomentVec4 (combo al) S'.u1) := by
      unfold euclidDot3 sub3 smul3; ring
    rw [hdot] at hperp
    field_simp [hpos.ne'] at hperp ⊢
    linarith
  dsimp only
  rw [S'.fullMoments_idxM63, S'.fullMoments_idxC2_63, S'.fullMoments_idxC3_63]
  refine ⟨hm_nn, hm_le, hc2_nn, hc2_le, hc3_nn, hc3_le,
    h_u1_eq alZ .zAxis hIZ1_pos rfl,
    ?_, ?_,
    h_u1_eq alY .yAxis hIY1_pos rfl,
    ?_,
    h_u1_eq alX .xAxis hIX1_pos rfl⟩
  · rw [S'.fullMoments_idxR2_63, S'.fullMoments_idxR2_63]
    exact h_uk_eq alZ .zAxis S'.memH1_u2 hIZ1_pos rfl hZ2_perp
  · rw [S'.fullMoments_idxR3_63, S'.fullMoments_idxR3_63]
    exact h_uk_eq alZ .zAxis S'.memH1_u3 hIZ1_pos rfl hZ3_perp
  · rw [S'.fullMoments_idxR2_63, S'.fullMoments_idxR2_63]
    exact h_uk_eq alY .yAxis S'.memH1_u2 hIY1_pos rfl hY2_perp

private lemma rayleigh_lam4_normalized {φ : Space3 → ℝ} {dφ : Space3 → Space3}
    (hφ : MemH1Zero3 Ω φ dφ) {w : ℝ} (hw : w ≤ S.lam4 / S.lam1) :
    0 ≤ (1 / S.lam1) * (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) -
      w * (∫ p : Space3, (φ p) ^ 2) +
      (w - 1) * (∫ p : Space3, φ p * S.u1 p) ^ 2 +
      (w - S.lam2 / S.lam1) * (∫ p : Space3, φ p * S.u2 p) ^ 2 +
      (w - S.lam3 / S.lam1) * (∫ p : Space3, φ p * S.u3 p) ^ 2 := by
  have hτ : w * S.lam1 ≤ S.lam4 := (le_div_iff₀ S.lam1_pos).mp hw
  have hrr := S.rayleigh_lam4_general hφ hτ
  have hdiv := mul_nonneg (one_div_pos.mpr S.lam1_pos).le hrr
  have hpos := S.lam1_pos
  have heq :
      (1 / S.lam1) * ((∫ p : Space3, euclidDot3 (dφ p) (dφ p)) -
        (w * S.lam1) * (∫ p : Space3, (φ p) ^ 2) +
        (w * S.lam1 - S.lam1) * (∫ p : Space3, φ p * S.u1 p) ^ 2 +
        (w * S.lam1 - S.lam2) * (∫ p : Space3, φ p * S.u2 p) ^ 2 +
        (w * S.lam1 - S.lam3) * (∫ p : Space3, φ p * S.u3 p) ^ 2) =
      (1 / S.lam1) * (∫ p : Space3, euclidDot3 (dφ p) (dφ p)) -
        w * (∫ p : Space3, (φ p) ^ 2) +
        (w - 1) * (∫ p : Space3, φ p * S.u1 p) ^ 2 +
        (w - S.lam2 / S.lam1) * (∫ p : Space3, φ p * S.u2 p) ^ 2 +
        (w - S.lam3 / S.lam1) * (∫ p : Space3, φ p * S.u3 p) ^ 2 := by
    field_simp [hpos.ne']
  linarith

/-- **Full 63-Moment 3D Relaxation Validity**: whenever `S.lam3 / S.lam1 < w ≤ S.lam4 / S.lam1`,
there exist a true 63-moment vector `v : Fin 63 → ℝ` and `(m, c2, c3) ∈ [0, 1]³` satisfying
`SatisfiesFull3DSystem beta alZ alY alX (S.lam2 / S.lam1) (S.lam3 / S.lam1) w C v` on every box
cell `C : CubeCell3D` containing `(m, c2, c3)`. -/
theorem exists_true_moments_satisfying_full3D_system
    {beta : ℚ} (hbeta : 1 < beta)
    {alZ alY alX : ℚ × ℚ}
    (hz0 : 0 < alZ.1) (hz1 : 0 ≤ alZ.2)
    (hy0 : 0 < alY.1) (hy1 : 0 ≤ alY.2)
    (hx0 : 0 < alX.1) (hx1 : 0 ≤ alX.2)
    {w : ℝ} (hyw : S.lam3 / S.lam1 < w) (hw4 : w ≤ S.lam4 / S.lam1) :
    ∃ (v : Fin 63 → ℝ) (m c2 c3 : ℝ),
      0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ c2 ∧ c2 ≤ 1 ∧ 0 ≤ c3 ∧ c3 ≤ 1 ∧
      ∀ C : CubeCell3D, C.Contains m c2 c3 →
        SatisfiesFull3DSystem beta alZ alY alX (S.lam2 / S.lam1) (S.lam3 / S.lam1) w C v := by
  obtain ⟨S', F, hlam1, hlam2, hlam3, hlam4, hframe⟩ :=
    S.exists_adapted_qr_flag_frame_and_signs hbeta hz0 hz1 hy0 hy1 hx0 hx1
  dsimp only at hframe
  rcases hframe with ⟨hm_nn, hm_le, hc2_nn, hc2_le, hc3_nn, hc3_le,
    heqZ1, heqZ2, heqZ3, heqY1, heqY2, heqX1⟩
  set v := S'.fullMoments beta F
  set m := v idxM63
  set c2 := v idxC2_63
  set c3 := v idxC3_63
  set x : ℝ := S'.lam2 / S'.lam1
  set y : ℝ := S'.lam3 / S'.lam1
  have hx_eq : x = S.lam2 / S.lam1 := by dsimp only [x]; rw [hlam1, hlam2]
  have hy_eq : y = S.lam3 / S.lam1 := by dsimp only [y]; rw [hlam1, hlam3]
  have hw_eq : S'.lam4 / S'.lam1 = S.lam4 / S.lam1 := by rw [hlam1, hlam4]
  have hx_ge1 : 1 ≤ x := (one_le_div S'.lam1_pos).mpr S'.lam1_le_lam2
  have hxy : x ≤ y := div_le_div_of_nonneg_right S'.lam2_le_lam3 S'.lam1_pos.le
  have hyw' : y < w := by rwa [hy_eq]
  have hw4' : w ≤ S'.lam4 / S'.lam1 := by rwa [hw_eq]
  have hw1_pos : 0 < w - 1 := by linarith
  have hwx_pos : 0 < w - x := by linarith
  have hwy_pos : 0 < w - y := by linarith
  refine ⟨v, m, c2, c3, hm_nn, hm_le, hc2_nn, hc2_le, hc3_nn, hc3_le, fun C hC => ?_⟩
  rw [← hx_eq, ← hy_eq]
  rcases hC with ⟨hmLo, hmHi, hc2Lo, hc2Hi, hc3Lo, hc3Hi⟩
  have hpsd := S'.fullMoments_psd_blocks hbeta F
  have hf0 := S'.memH1_mode hbeta 0
  have hf1 := S'.memH1_mode hbeta 1
  let trialFun (al : ℚ × ℚ) (a : Axis3D) (q : Space3) : ℝ :=
    (al.1 : ℝ) * (S'.fullCoord F a q * S'.modeFun beta 0 q) +
      (al.2 : ℝ) * (S'.fullCoord F a q * S'.modeFun beta 1 q)
  let trialGrad (al : ℚ × ℚ) (a : Axis3D) (q : Space3) : Space3 :=
    add3
      (smul3 (al.1 : ℝ)
        (add3 (smul3 (S'.modeFun beta 0 q) (S'.scaledFullVec F a))
          (smul3 (S'.fullCoord F a q) (S'.modeGrad beta 0 q))))
      (smul3 (al.2 : ℝ)
        (add3 (smul3 (S'.modeFun beta 1 q) (S'.scaledFullVec F a))
          (smul3 (S'.fullCoord F a q) (S'.modeGrad beta 1 q))))
  have htrial_H1 (al : ℚ × ℚ) (a : Axis3D) :
      MemH1Zero3 Ω (trialFun al a) (trialGrad al a) :=
    ((S'.memH1_fullCoord_mul F a hf0).smul (al.1 : ℝ)).add
      ((S'.memH1_fullCoord_mul F a hf1).smul (al.2 : ℝ))
  have htrial_u1 (al : ℚ × ℚ) (a : Axis3D) :
      ∫ q, trialFun al a q * S'.u1 q =
        (al.1 : ℝ) * v (idxX1_63 0 0 a) + (al.2 : ℝ) * v (idxX1_63 0 1 a) := by
    have hi0 := (S'.memH1_fullCoord_mul F a hf0).integrable_mul hf0
    have hi1 := (S'.memH1_fullCoord_mul F a hf1).integrable_mul hf0
    have hi0' : Integrable (fun q => S'.fullCoord F a q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) :=
      hi0.congr (ae_of_all _ (fun q => by dsimp only; ring))
    have hi1' : Integrable (fun q => S'.fullCoord F a q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) :=
      hi1.congr (ae_of_all _ (fun q => by dsimp only; ring))
    have heq : (fun q : Space3 => trialFun al a q * S'.u1 q) =
        fun q => (al.1 : ℝ) * (S'.fullCoord F a q * (S'.modeFun beta 0 q * S'.modeFun beta 0 q)) +
          (al.2 : ℝ) * (S'.fullCoord F a q * (S'.modeFun beta 0 q * S'.modeFun beta 1 q)) := by
      ext q; dsimp only [trialFun]; simp only [DirichletFirst3Spectrum3D.modeFun_zero]; ring
    rw [heq, integral3_add_fn (hi0'.const_mul _) (hi1'.const_mul _),
      integral_const_mul, integral_const_mul,
      ← S'.fullMoments_idxX1_63 beta F 0 0 a, ← S'.fullMoments_idxX1_63 beta F 0 1 a]
  have htrial_u2 (al : ℚ × ℚ) (a : Axis3D) :
      ∫ q, trialFun al a q * S'.u2 q =
        (al.1 : ℝ) * v (idxR2_63 0 a) + (al.2 : ℝ) * v (idxR2_63 1 a) := by
    have hi0 := (S'.memH1_fullCoord_mul F a hf0).integrable_mul S'.memH1_u2
    have hi1 := (S'.memH1_fullCoord_mul F a hf1).integrable_mul S'.memH1_u2
    have heq : (fun q : Space3 => trialFun al a q * S'.u2 q) =
        fun q => (al.1 : ℝ) * ((S'.fullCoord F a q * S'.modeFun beta 0 q) * S'.u2 q) +
          (al.2 : ℝ) * ((S'.fullCoord F a q * S'.modeFun beta 1 q) * S'.u2 q) := by
      ext q; dsimp only [trialFun]; ring
    rw [heq, integral3_add_fn (hi0.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul,
      ← S'.fullMoments_idxR2_63 beta F 0 a, ← S'.fullMoments_idxR2_63 beta F 1 a]
  have htrial_u3 (al : ℚ × ℚ) (a : Axis3D) :
      ∫ q, trialFun al a q * S'.u3 q =
        (al.1 : ℝ) * v (idxR3_63 0 a) + (al.2 : ℝ) * v (idxR3_63 1 a) := by
    have hi0 := (S'.memH1_fullCoord_mul F a hf0).integrable_mul S'.memH1_u3
    have hi1 := (S'.memH1_fullCoord_mul F a hf1).integrable_mul S'.memH1_u3
    have heq : (fun q : Space3 => trialFun al a q * S'.u3 q) =
        fun q => (al.1 : ℝ) * ((S'.fullCoord F a q * S'.modeFun beta 0 q) * S'.u3 q) +
          (al.2 : ℝ) * ((S'.fullCoord F a q * S'.modeFun beta 1 q) * S'.u3 q) := by
      ext q; dsimp only [trialFun]; ring
    rw [heq, integral3_add_fn (hi0.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul,
      ← S'.fullMoments_idxR3_63 beta F 0 a, ← S'.fullMoments_idxR3_63 beta F 1 a]
  -- (1) `ineqZ`: `Z f_{alZ} ⊥ span(u1, u2, u3)` in `rayleigh_lam4`
  have hineqZ : 0 ≤ (shiftedEnergyForm63 (F := ℝ) beta alZ .zAxis w).eval v := by
    have hrr := S'.rayleigh_lam4_normalized (htrial_H1 alZ .zAxis) hw4'
    rw [htrial_u1, htrial_u2, htrial_u3, heqZ1, heqZ2, heqZ3] at hrr
    have he := S'.shiftedEnergyForm63_eval_fullMoments hbeta F alZ .zAxis w
    dsimp only [trialFun, trialGrad, v] at hrr he ⊢
    linarith
  -- (2) `ineqY`: `Y f_{alY} ⊥ span(u1, u2)` in `rayleigh_lam3`
  have hineqY : 0 ≤ (shiftedEnergyForm63 (F := ℝ) beta alY .yAxis y).eval v := by
    have hu10 : ∫ q, trialFun alY .yAxis q * S'.u1 q = 0 := by rw [htrial_u1]; exact heqY1
    have hu20 : ∫ q, trialFun alY .yAxis q * S'.u2 q = 0 := by rw [htrial_u2]; exact heqY2
    have hrr := S'.rayleigh_lam3 (trialFun alY .yAxis) (trialGrad alY .yAxis)
      (htrial_H1 alY .yAxis) hu10 hu20
    have hdiv := mul_le_mul_of_nonneg_left hrr (one_div_pos.mpr S'.lam1_pos).le
    have hlhs :
        (1 / S'.lam1) * (S'.lam3 * ∫ q, (trialFun alY .yAxis q) ^ 2) =
          y * ∫ q, (trialFun alY .yAxis q) ^ 2 := by
      dsimp only [y]; field_simp [S'.lam1_pos.ne']
    rw [hlhs] at hdiv
    have he := S'.shiftedEnergyForm63_eval_fullMoments hbeta F alY .yAxis y
    dsimp only [trialFun, trialGrad, v] at hdiv he ⊢
    linarith
  -- (3) `ineqX`: `X f_{alX} ⊥ u1` in `rayleigh_lam2`
  have hineqX : 0 ≤ (shiftedEnergyForm63 (F := ℝ) beta alX .xAxis x).eval v := by
    have hu10 : ∫ q, trialFun alX .xAxis q * S'.u1 q = 0 := by rw [htrial_u1]; exact heqX1
    have hrr := S'.rayleigh_lam2 (trialFun alX .xAxis) (trialGrad alX .xAxis)
      (htrial_H1 alX .xAxis) hu10
    have hdiv := mul_le_mul_of_nonneg_left hrr (one_div_pos.mpr S'.lam1_pos).le
    have hlhs :
        (1 / S'.lam1) * (S'.lam2 * ∫ q, (trialFun alX .xAxis q) ^ 2) =
          x * ∫ q, (trialFun alX .xAxis q) ^ 2 := by
      dsimp only [x]; field_simp [S'.lam1_pos.ne']
    rw [hlhs] at hdiv
    have he := S'.shiftedEnergyForm63_eval_fullMoments hbeta F alX .xAxis x
    dsimp only [trialFun, trialGrad, v] at hdiv he ⊢
    linarith
  -- (4) `ineqW`: `f_1` in 3-mode shifted `rayleigh_lam4_normalized`
  have hineqW :
      0 ≤ (SparseAffineForm.add
        (SparseAffineForm.add
          (SparseAffineForm.add
            (SparseAffineForm.smul (w - 1) (chordForm63 C.mLo C.mHi (SparseAffineForm.ofVar idxM63)))
            (SparseAffineForm.smul (w - x) (chordForm63 C.c2Lo C.c2Hi (SparseAffineForm.ofVar idxC2_63))))
          (SparseAffineForm.smul (w - y) (chordForm63 C.c3Lo C.c3Hi (SparseAffineForm.ofVar idxC3_63))))
        (SparseAffineForm.ofConst (((traceFactor beta ⟨1, by decide⟩ ⟨1, by decide⟩ : ℚ) : ℝ) - w))).eval v := by
    have hrrW := S'.rayleigh_lam4_normalized hf1 hw4'
    have he11 := (S'.toDirichletFirst3Spectrum3D.mode_grad_integrals hbeta (F.axisPair .xAxis) 1 1 .xAxis .xAxis).1
    have hnorm1 : ∫ q, S'.modeFun beta 1 q * S'.modeFun beta 1 q = 1 := by
      rw [← S'.modeFun_norm_sq hbeta 1]; congr 1; ext q; ring
    rw [hnorm1, mul_one] at he11
    have hf1_u1 : ∫ q, S'.modeFun beta 1 q * S'.u1 q = m := by
      dsimp only [m, v]; rw [S'.fullMoments_idxM63]; simp only [DirichletFirst3Spectrum3D.modeFun_zero]
      congr 1; ext q; ring
    have hf1_u2 : ∫ q, S'.modeFun beta 1 q * S'.u2 q = c2 := by
      dsimp only [c2, v]; rw [S'.fullMoments_idxC2_63]
    have hf1_u3 : ∫ q, S'.modeFun beta 1 q * S'.u3 q = c3 := by
      dsimp only [c3, v]; rw [S'.fullMoments_idxC3_63]
    rw [he11, S'.modeFun_norm_sq hbeta 1, hf1_u1, hf1_u2, hf1_u3] at hrrW
    have hm_ch := mul_le_mul_of_nonneg_left (chord_ge_sq3 hmLo hmHi) hw1_pos.le
    have hc2_ch := mul_le_mul_of_nonneg_left (chord_ge_sq3 hc2Lo hc2Hi) hwx_pos.le
    have hc3_ch := mul_le_mul_of_nonneg_left (chord_ge_sq3 hc3Lo hc3Hi) hwy_pos.le
    rw [show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl]
    simp only [chordForm63, SparseAffineForm.eval_add, SparseAffineForm.eval_sub, SparseAffineForm.eval_smul,
      SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
    dsimp only [m, c2, c3, x, y] at hrrW hm_ch hc2_ch hc3_ch ⊢
    linarith
  -- (5) Assemble `SatisfiesFull3DSystem`
  refine ⟨hpsd.1, hpsd.2.1, hpsd.2.2, ?_, ?_⟩
  · intro l
    fin_cases l <;>
      dsimp only [buildFull3DSystem] <;>
      rw [show (⟨0, by decide⟩ : ModeIdx) = 0 from rfl,
          show (⟨1, by decide⟩ : ModeIdx) = 1 from rfl] <;>
      simp only [SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar]
    · exact heqZ1
    · exact heqZ2
    · exact heqZ3
    · exact heqY1
    · exact heqY2
    · exact heqX1
  · intro form hmem
    dsimp only [buildFull3DSystem] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hineqZ
    · exact hineqY
    · exact hineqX
    · exact hineqW
    · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
      linarith [hmLo]
    · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
      linarith [hmHi]
    · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
      linarith [hc2Lo]
    · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
      linarith [hc2Hi]
    · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
      linarith [hc3Lo]
    · simp only [SparseAffineForm.eval_sub, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_ofConst]
      linarith [hc3Hi]

/-- Master bridge theorem from `TriangleCertified3D` to strict 3D fourth-to-first ratio and
three-term PPW sum bounds. -/
theorem lam4_ratio_lt_of_triangle_certified
    {T : TriangleSpec3D} {cts : List CellTripleCert3D} {w : ℝ}
    (hcert : TriangleCertified3D T cts (S.lam2 / S.lam1) (S.lam3 / S.lam1) w) :
    S.lam4 / S.lam1 < w ∧
    S.lam4 / S.lam1 < max (T.v0.2.2 : ℝ) (max (T.v1.2.2 : ℝ) (T.v2.2.2 : ℝ)) ∧
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 <
      max ((T.v0.1 : ℝ) + (T.v0.2.1 : ℝ) + (T.v0.2.2 : ℝ))
        (max ((T.v1.1 : ℝ) + (T.v1.2.1 : ℝ) + (T.v1.2.2 : ℝ))
             ((T.v2.1 : ℝ) + (T.v2.2.1 : ℝ) + (T.v2.2.2 : ℝ))) := by
  rcases hcert with ⟨⟨hbeta, hz0, hz1, hy0, hy1, hx0, hx1⟩, _, _, hyw, hw_max, hsum_max, hexcl⟩
  have hlt : S.lam4 / S.lam1 < w := by
    by_contra hge
    push Not at hge
    obtain ⟨v, m, c2, c3, hm0, hm1, hc20, hc21, hc30, hc31, hsat⟩ :=
      S.exists_true_moments_satisfying_full3D_system hbeta hz0 hz1 hy0 hy1 hx0 hx1 hyw hge
    obtain ⟨C, _, hC_mem, hnot⟩ := hexcl v hm0 hm1 hc20 hc21 hc30 hc31
    exact hnot (hsat C hC_mem)
  refine ⟨hlt, lt_of_lt_of_le hlt hw_max, ?_⟩
  have hdiv : (S.lam2 + S.lam3 + S.lam4) / S.lam1 =
      S.lam2 / S.lam1 + S.lam3 / S.lam1 + S.lam4 / S.lam1 := by ring
  linarith

end DirichletFirst4Spectrum3D

end

end TruthMines.ThreeDimDirichletEigenvalueRatios
