module

public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.TransverseSystem3D
public import TruthMines.Results.DirichletEigenvalueRatioBounds.CertificateBatching

/-!
# Exact Kernel Certificate Engine and Batched Verification for $\mathcal{S}_{3\mathrm{D}}^{\mathrm{tr}}(x, t; C)$

This module lifts the exact integer shifted-Cholesky + `Acc30` dual certificate and `StrictVal`
WHNF-forced batch verifier of `TruthMines.DirichletEigenvalueRatioBounds` to the three-dimensional
transverse-averaged relaxation `buildTransverseSystem3D`, proving:

* `checkTransverseCellPairCert_unsat_on_segment`: endpoint certificates with shared multipliers on
  varying constraints refute `SatisfiesTransverseSystem3D` along the entire affine segment
  `((1 - s) xLo + s xHi, (1 - s) tLo + s tHi)` for `s ∈ [0, 1]`, and
* `certified_transverse_interval_of_batch`: proof-term-free `rfl` batch verification + BSP tree
  domain coverage over `[0, ∞) × [0, 1]²`.
-/


@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open TruthMines.DirichletEigenvalueRatioBounds

open TruthMines.Core.Verification

open TruthMines.Core.Verification.MomentCertificateKernel

open TruthMines.Core.Verification.SparseAffineFormScaling

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

/-! ### Kernel-reducible `ℚ` builder `buildTransverseSystem3DQ` -/

def derivForm3DQ (beta : ℚ) (i j : ModeIdx) (a b : FrameAxis) : SparseAffineForm 29 ℚ :=
  let xx := formVarQ (idxGxx i j)
  if a ≠ b then
    formVarQ (idxGxy i j)
  else
    match a with
    | .xAxis => xx
    | .yAxis =>
      formSmulQ (mkRat 1 2)
        (formSubQ (formSmulQ (traceFactorQ beta i j) (massFormQ i j)) xx)

@[simp]
lemma mkRat_one_two_eq : mkRat 1 2 = (1 / 2 : ℚ) := by
  rw [Rat.mkRat_eq_div]; norm_num

@[simp]
lemma derivForm3DQ_eq (beta : ℚ) (i j : ModeIdx) (a b : FrameAxis) :
    derivForm3DQ beta i j a b = derivForm3D (F := ℚ) beta i j a b := by
  unfold derivForm3DQ derivForm3D
  dsimp only
  split_ifs
  · rfl
  · cases a <;> simp

def gramSlotForm3DQ (beta : ℚ) (x : ℚ) : GramSlot → GramSlot → SparseAffineForm 29 ℚ
  | .F i, .F j => massFormQ i j
  | .F i, .P j a | .P j a, .F i => formVarQ (idxX1 i j a)
  | .F _, .Q _ _ | .Q _ _, .F _ => formZeroQ
  | .F i, .U | .U, .F i => if i.val = 0 then formZeroQ else formVarQ idxC
  | .P i a, .P j b => formVarQ (idxX2 i j a b)
  | .P i a, .Q j b | .Q j b, .P i a =>
      if a = b then
        let coeff : ℚ := ratDiv (ratNeg (modeExpQ beta j)) (ratAdd (modeExpQ beta i) (modeExpQ beta j))
        formSmulQ coeff (massFormQ i j)
      else
        formZeroQ
  | .P i a, .U | .U, .P i a => formVarQ (idxR i a)
  | .Q i a, .Q j b => derivForm3DQ beta i j a b
  | .Q i a, .U | .U, .Q i a =>
      if i.val = 0 then
        formSmulQ (ratDiv (ratSub (Rat.ofInt 1) x) (Rat.ofInt 2)) (formVarQ (idxR ⟨0, by decide⟩ a))
      else
        formSmulQ (Rat.ofInt (-1)) (formVarQ (idxH a))
  | .U, .U => formConstQ (Rat.ofInt 1)

@[simp]
lemma gramSlotForm3DQ_eq (beta x : ℚ) (s1 s2 : GramSlot) :
    gramSlotForm3DQ beta x s1 s2 = gramSlotForm3D (F := ℚ) beta x s1 s2 := by
  cases s1 <;> cases s2 <;> simp [gramSlotForm3DQ, gramSlotForm3D, neg_div]

def buildTransverseSystem3DQ
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) :
    RelaxedSystemForms ℚ :=
  let m0 : ModeIdx := ⟨0, by decide⟩
  let m1 : ModeIdx := ⟨1, by decide⟩
  let baseQ := buildRelaxedSystemQ beta alpha gamma x t C
  { gram11 := fun r s => gramSlotForm3DQ beta x (decodeGramSlot r) (decodeGramSlot s)
    mixed3 := baseQ.mixed3
    grad2 := fun r s =>
      let axR := if r.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
      let axS := if s.val = 0 then FrameAxis.xAxis else FrameAxis.yAxis
      derivForm3DQ beta m0 m1 axR axS
    equations := baseQ.equations
    inequalities := baseQ.inequalities }

theorem buildTransverseSystem3DQ_eq
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) :
    buildTransverseSystem3DQ beta alpha gamma x t C =
      buildTransverseSystem3D (F := ℚ) beta alpha gamma x t C := by
  unfold buildTransverseSystem3DQ buildTransverseSystem3D
  dsimp only
  rw [buildRelaxedSystemQ_eq]
  congr 1
  · funext r s; unfold gram11Entry3D; exact gramSlotForm3DQ_eq beta x _ _
  · funext r s; unfold grad2Entry3D; dsimp only; exact derivForm3DQ_eq beta _ _ _ _

/-! ### `ℚ → ℝ` cast evaluation & `(x, t)`-affine convexity of `buildTransverseSystem3D` -/

@[simp]
private lemma map_ratCast_zero3 (v : Fin 29 → ℝ) :
    ((SparseAffineForm.zero : SparseAffineForm 29 ℚ).map (Rat.cast : ℚ → ℝ)).eval v = 0 := by
  simp [SparseAffineForm.zero, SparseAffineForm.map, SparseAffineForm.eval]

@[simp]
private lemma map_ratCast_ofConst3 (c : ℚ) (v : Fin 29 → ℝ) :
    ((SparseAffineForm.ofConst c).map (Rat.cast : ℚ → ℝ)).eval v = (c : ℝ) := by
  simp [SparseAffineForm.ofConst, SparseAffineForm.map, SparseAffineForm.eval]

@[simp]
private lemma map_ratCast_ofVar3 (k : Fin 29) (v : Fin 29 → ℝ) :
    ((SparseAffineForm.ofVar k : SparseAffineForm 29 ℚ).map (Rat.cast : ℚ → ℝ)).eval v = v k := by
  simp [SparseAffineForm.ofVar, SparseAffineForm.map, SparseAffineForm.eval]

@[simp]
private lemma map_ratCast_add3 (a b : SparseAffineForm 29 ℚ) (v : Fin 29 → ℝ) :
    ((a.add b).map (Rat.cast : ℚ → ℝ)).eval v =
      (a.map (Rat.cast : ℚ → ℝ)).eval v + (b.map (Rat.cast : ℚ → ℝ)).eval v := by
  rw [SparseAffineForm.eval_map_ratCast, SparseAffineForm.eval_map_ratCast, SparseAffineForm.eval_map_ratCast]
  unfold SparseAffineForm.add; dsimp only
  induction a.terms with
  | nil => simp; ring
  | cons hd tl ih => simp at ih ⊢; linarith

@[simp]
private lemma map_ratCast_smul3 (s : ℚ) (a : SparseAffineForm 29 ℚ) (v : Fin 29 → ℝ) :
    ((a.smul s).map (Rat.cast : ℚ → ℝ)).eval v =
      (s : ℝ) * (a.map (Rat.cast : ℚ → ℝ)).eval v := by
  rw [SparseAffineForm.eval_map_ratCast, SparseAffineForm.eval_map_ratCast]
  unfold SparseAffineForm.smul; dsimp only
  induction a.terms with
  | nil => simp
  | cons hd tl ih => simp [List.map_cons] at ih ⊢; linarith

@[simp]
private lemma map_ratCast_sub3 (a b : SparseAffineForm 29 ℚ) (v : Fin 29 → ℝ) :
    ((a.sub b).map (Rat.cast : ℚ → ℝ)).eval v =
      (a.map (Rat.cast : ℚ → ℝ)).eval v - (b.map (Rat.cast : ℚ → ℝ)).eval v := by
  unfold SparseAffineForm.sub
  rw [map_ratCast_add3, map_ratCast_smul3]; simp; ring

private lemma massForm_ratCast_eval3 (i j : ModeIdx) (v : Fin 29 → ℝ) :
    ((massForm (F := ℚ) i j).map (Rat.cast : ℚ → ℝ)).eval v =
      (massForm (F := ℝ) i j).eval v := by
  unfold massForm; split_ifs <;> simp

private lemma derivForm3D_ratCast_eval (beta : ℚ) (i j : ModeIdx) (a b : FrameAxis)
    (v : Fin 29 → ℝ) :
    ((derivForm3D (F := ℚ) beta i j a b).map (Rat.cast : ℚ → ℝ)).eval v =
      (derivForm3D (F := ℝ) beta i j a b).eval v := by
  unfold derivForm3D; dsimp only
  split_ifs
  · simp
  · cases a <;> simp [massForm_ratCast_eval3]

private lemma gram11Entry3D_ratCast_eval (beta : ℚ) (x : ℚ) (r c : Fin 11) (v : Fin 29 → ℝ) :
    ((gram11Entry3D (F := ℚ) beta x r c).map (Rat.cast : ℚ → ℝ)).eval v =
      (gram11Entry3D (F := ℝ) beta (x : ℝ) r c).eval v := by
  unfold gram11Entry3D
  generalize decodeGramSlot r = s1, decodeGramSlot c = s2
  cases s1 with
  | F i =>
    cases s2 <;> simp only [gramSlotForm3D] <;>
      (try exact massForm_ratCast_eval3 _ _ v) <;>
      (try split_ifs) <;> simp
  | P i a =>
    cases s2 <;> simp only [gramSlotForm3D] <;>
      (try split_ifs) <;> simp [massForm_ratCast_eval3]
  | Q i a =>
    cases s2 <;> simp only [gramSlotForm3D] <;>
      (try exact derivForm3D_ratCast_eval beta _ _ _ _ v) <;>
      (try split_ifs) <;> simp [massForm_ratCast_eval3]
  | U =>
    cases s2 <;> simp only [gramSlotForm3D] <;>
      (try split_ifs) <;> simp

private lemma mixed3Entry_ratCast_eval3 (r c : Fin 3) (v : Fin 29 → ℝ) :
    ((mixed3Entry (F := ℚ) r c).map (Rat.cast : ℚ → ℝ)).eval v =
      (mixed3Entry (F := ℝ) r c).eval v := by
  fin_cases r <;> fin_cases c <;> simp only [mixed3Entry, map_ratCast_ofVar3, SparseAffineForm.eval_ofVar]

private lemma grad2Entry3D_ratCast_eval (beta : ℚ) (r c : Fin 2) (v : Fin 29 → ℝ) :
    ((grad2Entry3D (F := ℚ) beta r c).map (Rat.cast : ℚ → ℝ)).eval v =
      (grad2Entry3D (F := ℝ) beta r c).eval v := by
  unfold grad2Entry3D
  exact derivForm3D_ratCast_eval beta _ _ _ _ v

private lemma shiftedEnergyForm_ratCast_eval3 (beta : ℚ) (w : ℚ × ℚ) (ax : FrameAxis)
    (shift : ℚ) (v : Fin 29 → ℝ) :
    ((shiftedEnergyForm (F := ℚ) beta w ax shift).map (Rat.cast : ℚ → ℝ)).eval v =
      (shiftedEnergyForm (F := ℝ) beta w ax (shift : ℝ)).eval v := by
  unfold shiftedEnergyForm; dsimp only; simp [massForm_ratCast_eval3]

private lemma buildTransverseSystem3D_eq_ratCast_eval
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) (l : Fin 3)
    (v : Fin 29 → ℝ) :
    (((buildTransverseSystem3D (F := ℚ) beta alpha gamma x t C).equations l).map
      (Rat.cast : ℚ → ℝ)).eval v =
      ((buildTransverseSystem3D (F := ℝ) beta alpha gamma (x : ℝ) (t : ℝ) C).equations l).eval v := by
  fin_cases l <;> (dsimp [buildTransverseSystem3D, buildRelaxedSystem]; simp)

private lemma buildTransverseSystem3D_ineq_length_eq
    (beta : ℚ) (alpha gamma : ℚ × ℚ) {F₁ F₂ : Type} [Field F₁] [Field F₂]
    (x₁ t₁ : F₁) (x₂ t₂ : F₂) (C : RelaxedCell) :
    (buildTransverseSystem3D (F := F₁) beta alpha gamma x₁ t₁ C).inequalities.length =
      (buildTransverseSystem3D (F := F₂) beta alpha gamma x₂ t₂ C).inequalities.length := by
  dsimp [buildTransverseSystem3D, buildRelaxedSystem]
  cases C.pHi <;> rfl

private lemma buildTransverseSystem3D_ineq_ratCast_eval
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) (idx : Nat)
    (v : Fin 29 → ℝ)
    (hidx : idx < (buildTransverseSystem3D (F := ℚ) beta alpha gamma x t C).inequalities.length) :
    ((((buildTransverseSystem3D (F := ℚ) beta alpha gamma x t C).inequalities.getD idx
        SparseAffineForm.zero).map (Rat.cast : ℚ → ℝ)).eval v) =
      (((buildTransverseSystem3D (F := ℝ) beta alpha gamma (x : ℝ) (t : ℝ) C).inequalities.getD idx
        SparseAffineForm.zero).eval v) := by
  rcases C with ⟨pLo, _ | ph, mLo, mHi, cLo, cHi⟩
  · dsimp only [buildTransverseSystem3D, buildRelaxedSystem] at hidx ⊢
    simp only [List.length_cons, List.length_nil] at hidx
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    · exact shiftedEnergyForm_ratCast_eval3 beta alpha .yAxis t v
    · exact shiftedEnergyForm_ratCast_eval3 beta gamma .xAxis x v
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp [chordForm]
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
  · dsimp only [buildTransverseSystem3D, buildRelaxedSystem] at hidx ⊢
    simp only [List.length_cons, List.length_nil] at hidx
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 := by omega
    · exact shiftedEnergyForm_ratCast_eval3 beta alpha .yAxis t v
    · dsimp only [getD_cons_succ, getD_cons_zero]
      simp [shiftedEnergyForm_ratCast_eval3, chordForm]
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp [chordForm]
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp
    · dsimp only [getD_cons_succ, getD_cons_zero]; simp

private lemma shiftedEnergyForm_convex_eval3
    (beta : ℚ) (w : ℚ × ℚ) (ax : FrameAxis) (τ0 τ1 s : ℝ) (v : Fin 29 → ℝ) :
    (shiftedEnergyForm (F := ℝ) beta w ax ((1 - s) * τ0 + s * τ1)).eval v =
      (1 - s) * (shiftedEnergyForm (F := ℝ) beta w ax τ0).eval v +
        s * (shiftedEnergyForm (F := ℝ) beta w ax τ1).eval v := by
  unfold shiftedEnergyForm; dsimp only
  simp only [SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar]
  ring

private lemma gram11Entry3D_convex_eval
    (beta : ℚ) (x0 x1 s : ℝ) (r c : Fin 11) (v : Fin 29 → ℝ) :
    (gram11Entry3D (F := ℝ) beta ((1 - s) * x0 + s * x1) r c).eval v =
      (1 - s) * (gram11Entry3D (F := ℝ) beta x0 r c).eval v +
        s * (gram11Entry3D (F := ℝ) beta x1 r c).eval v := by
  unfold gram11Entry3D
  generalize decodeGramSlot r = s1, decodeGramSlot c = s2
  have hmass (i j : ModeIdx) :
      (massForm (F := ℝ) i j).eval v =
        (1 - s) * (massForm (F := ℝ) i j).eval v + s * (massForm (F := ℝ) i j).eval v := by ring
  have hderiv (i j : ModeIdx) (a b : FrameAxis) :
      (derivForm3D (F := ℝ) beta i j a b).eval v =
        (1 - s) * (derivForm3D (F := ℝ) beta i j a b).eval v +
          s * (derivForm3D (F := ℝ) beta i j a b).eval v := by ring
  cases s1 with
  | F i =>
    cases s2 with
    | F j => exact hmass i j
    | P j b => simp only [gramSlotForm3D, SparseAffineForm.eval_ofVar]; ring
    | Q j b => simp only [gramSlotForm3D, SparseAffineForm.eval_zero]; ring
    | U =>
      simp only [gramSlotForm3D]; split_ifs <;>
        simp only [SparseAffineForm.eval_ofVar, SparseAffineForm.eval_zero] <;> ring
  | P i a =>
    cases s2 <;> simp only [gramSlotForm3D] <;> (try split_ifs) <;>
      simp only [SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_zero] <;> ring
  | Q i a =>
    cases s2 with
    | F j => simp only [gramSlotForm3D, SparseAffineForm.eval_zero]; ring
    | P j b =>
      simp only [gramSlotForm3D]
      split_ifs
      · simp only [SparseAffineForm.eval_smul, massForm]
        split_ifs <;> simp only [SparseAffineForm.eval_ofConst, SparseAffineForm.eval_ofVar] <;> ring
      · simp only [SparseAffineForm.eval_zero]; ring
    | Q j b => exact hderiv i j a b
    | U =>
      simp only [gramSlotForm3D]; split_ifs <;>
        simp only [SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar] <;> ring
  | U =>
    cases s2 <;> simp only [gramSlotForm3D] <;> (try split_ifs) <;>
      simp only [SparseAffineForm.eval_smul, SparseAffineForm.eval_ofVar, SparseAffineForm.eval_zero,
        SparseAffineForm.eval_ofConst] <;> ring

private lemma buildTransverseSystem3D_ineq_convex_eval
    (beta : ℚ) (alpha gamma : ℚ × ℚ) (x0 t0 x1 t1 s : ℝ) (C : RelaxedCell)
    (idx : Nat) (v : Fin 29 → ℝ)
    (hidx : idx < (buildTransverseSystem3D (F := ℝ) beta alpha gamma x0 t0 C).inequalities.length) :
    let xs := (1 - s) * x0 + s * x1
    let ts := (1 - s) * t0 + s * t1
    (((buildTransverseSystem3D (F := ℝ) beta alpha gamma xs ts C).inequalities.getD idx
        SparseAffineForm.zero).eval v) =
      (1 - s) * (((buildTransverseSystem3D (F := ℝ) beta alpha gamma x0 t0 C).inequalities.getD idx
        SparseAffineForm.zero).eval v) +
      s * (((buildTransverseSystem3D (F := ℝ) beta alpha gamma x1 t1 C).inequalities.getD idx
        SparseAffineForm.zero).eval v) := by
  intro xs ts
  rcases C with ⟨pLo, _ | ph, mLo, mHi, cLo, cHi⟩
  · dsimp only [buildTransverseSystem3D, buildRelaxedSystem] at hidx ⊢
    simp only [List.length_cons, List.length_nil] at hidx
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    · exact shiftedEnergyForm_convex_eval3 beta alpha .yAxis t0 t1 s v
    · exact shiftedEnergyForm_convex_eval3 beta gamma .xAxis x0 x1 s v
    · dsimp only [getD_cons_succ, getD_cons_zero, xs, ts]
      simp only [SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofConst]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
  · dsimp only [buildTransverseSystem3D, buildRelaxedSystem] at hidx ⊢
    simp only [List.length_cons, List.length_nil] at hidx
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨ idx = 8 := by omega
    · exact shiftedEnergyForm_convex_eval3 beta alpha .yAxis t0 t1 s v
    · dsimp only [getD_cons_succ, getD_cons_zero]
      simp only [SparseAffineForm.eval_add, SparseAffineForm.eval_smul]
      rw [shiftedEnergyForm_convex_eval3 beta gamma .xAxis t0 t1 s v]
      dsimp only [xs, ts]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero, xs, ts]
      simp only [SparseAffineForm.eval_add, SparseAffineForm.eval_smul, SparseAffineForm.eval_ofConst]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring
    · dsimp only [getD_cons_succ, getD_cons_zero]; ring


/-! ### 3D Transverse Endpoint Certificates, Sharing Soundness, and Batched `rfl` Engine -/

def checkTransverseCellPairCert (beta : ℚ) (alpha gamma : ℚ × ℚ) (xLo tLo xHi tHi : ℚ)
    (cp : CellPairCert) : Bool :=
  decide (0 < cp.sysScale) &&
  (cp.cell.mLo ≤ cp.cell.mHi) &&
  (cp.cell.cLo ≤ cp.cell.cHi) &&
  (match cp.cell.pHi with | none => true | some ph => decide (cp.cell.pLo ≤ ph)) &&
  let sysLoQ := buildTransverseSystem3D (F := ℚ) beta alpha gamma xLo tLo cp.cell
  let sysHiQ := buildTransverseSystem3D (F := ℚ) beta alpha gamma xHi tHi cp.cell
  match scaleSystemExact cp.sysScale sysLoQ, scaleSystemExact cp.sysScale sysHiQ with
  | some sysLoI, some sysHiI =>
    checkEndpointScaled cp.lo sysLoI &&
    checkEndpointScaled cp.hi sysHiI &&
    checkMatrixSharing 11 cp.lo.certScale cp.lo.z1.mRows sysLoI.gram11
      cp.hi.certScale cp.hi.z1.mRows sysHiI.gram11 &&
    checkMatrixSharing 3 cp.lo.certScale cp.lo.z2.mRows sysLoI.mixed3
      cp.hi.certScale cp.hi.z2.mRows sysHiI.mixed3 &&
    checkMatrixSharing 2 cp.lo.certScale cp.lo.z3.mRows sysLoI.grad2
      cp.hi.certScale cp.hi.z3.mRows sysHiI.grad2 &&
    checkListSharing 3 cp.lo.certScale cp.lo.mu sysLoI.equations
      cp.hi.certScale cp.hi.mu sysHiI.equations &&
    checkListSharing sysLoI.inequalities.length cp.lo.certScale cp.lo.nu sysLoI.inequalities
      cp.hi.certScale cp.hi.nu sysHiI.inequalities
  | _, _ => false

private lemma foldl_finRange_evalReal3 {n : Nat} (f : Fin n → Int × SparseAffineForm 29 Int)
    (v : Fin 29 → ℝ) (init : Acc30) :
    ((List.finRange n).foldl (fun a i => a.addScaledForm (f i).1 (f i).2) init).evalReal v =
      init.evalReal v +
        ∑ i : Fin n, ((f i).1 : ℝ) * ((f i).2.map (Int.cast : Int → ℝ)).eval v := by
  have hgen :
      ∀ (xs : List (Fin n)) (acc : Acc30),
        (xs.foldl (fun a i => a.addScaledForm (f i).1 (f i).2) acc).evalReal v =
          acc.evalReal v +
            (xs.map (fun i => ((f i).1 : ℝ) * ((f i).2.map (Int.cast : Int → ℝ)).eval v)).sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, Acc30.evalReal_addScaledForm]
      ring
  rw [hgen (List.finRange n) init, Fin.sum_univ_def]

private lemma accumMatrixInt_evalReal3 (n : Nat) (acc : Acc30) (mRows : List (List Int))
    (fRows : List (List (SparseAffineForm 29 Int))) (v : Fin 29 → ℝ) :
    (accumMatrixInt n acc mRows fRows).evalReal v =
      acc.evalReal v +
        ∑ r : Fin n, ∑ c : Fin n,
          (matEntry mRows r.val c.val : ℝ) *
            (((fRows.getD r.val []).getD c.val SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v := by
  unfold accumMatrixInt
  have hgen :
      ∀ (rs : List (Fin n)) (a0 : Acc30),
        (rs.foldl (fun a r =>
          (List.finRange n).foldl (fun b c =>
            b.addScaledForm (matEntry mRows r.val c.val)
              ((fRows.getD r.val []).getD c.val SparseAffineForm.zero)) a) a0).evalReal v =
        a0.evalReal v +
          (rs.map (fun r => ∑ c : Fin n,
            (matEntry mRows r.val c.val : ℝ) *
              (((fRows.getD r.val []).getD c.val SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v)).sum := by
    intro rs
    induction rs with
    | nil => intro a0; simp
    | cons r rs ih =>
      intro a0
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      have hrow := foldl_finRange_evalReal3
        (fun c : Fin n => (matEntry mRows r.val c.val, (fRows.getD r.val []).getD c.val SparseAffineForm.zero))
        v a0
      dsimp only at hrow
      rw [hrow]
      ring
  rw [hgen (List.finRange n) acc, Fin.sum_univ_def]

private lemma accumListInt_evalReal3 (n : Nat) (acc : Acc30) (weights : List Int)
    (forms : List (SparseAffineForm 29 Int)) (v : Fin 29 → ℝ) :
    (accumListInt n acc weights forms).evalReal v =
      acc.evalReal v +
        ∑ i : Fin n,
          (weights.getD i.val 0 : ℝ) *
            ((forms.getD i.val SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v := by
  unfold accumListInt
  exact foldl_finRange_evalReal3
    (fun i : Fin n => (weights.getD i.val 0, forms.getD i.val SparseAffineForm.zero)) v acc

private lemma checkTransverseEndpointScaled_dual_neg
    {beta : ℚ} {alpha gamma : ℚ × ℚ} {x t : ℚ} {C : RelaxedCell}
    {S : Int} (hS : 0 < S)
    {cert : EndpointCert} {sysI : ScaledSystemInt}
    (hscale : scaleSystemExact S (buildTransverseSystem3D (F := ℚ) beta alpha gamma x t C) = some sysI)
    (hcert : checkEndpointScaled cert sysI = true) :
    0 < cert.certScale ∧
    checkPDWitness 11 cert.z1 = true ∧
    checkPDWitness 3 cert.z2 = true ∧
    checkPDWitness 2 cert.z3 = true ∧
    (∀ i : Nat, i < sysI.inequalities.length → 0 ≤ cert.nu.getD i 0) ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : Fin 29 → ℝ,
      realDualEval cert (buildTransverseSystem3D (F := ℝ) beta alpha gamma (x : ℝ) (t : ℝ) C) v = -κ := by
  let sysQ := buildTransverseSystem3D (F := ℚ) beta alpha gamma x t C
  let sysR := buildTransverseSystem3D (F := ℝ) beta alpha gamma (x : ℝ) (t : ℝ) C
  unfold scaleSystemExact at hscale
  cases hg11 : scaleMatrixFormsExact 11 S sysQ.gram11 with
  | none => rw [hg11] at hscale; cases hscale
  | some g11 =>
    rw [hg11] at hscale
    cases hm3 : scaleMatrixFormsExact 3 S sysQ.mixed3 with
    | none => rw [hm3] at hscale; cases hscale
    | some m3 =>
      rw [hm3] at hscale
      cases hd2 : scaleMatrixFormsExact 2 S sysQ.grad2 with
      | none => rw [hd2] at hscale; cases hscale
      | some d2 =>
        rw [hd2] at hscale
        cases heqs : scaleFormListExact S ((List.finRange 3).map sysQ.equations) with
        | none => rw [heqs] at hscale; cases hscale
        | some eqs =>
          rw [heqs] at hscale
          cases hineqs : scaleFormListExact S sysQ.inequalities with
          | none => rw [hineqs] at hscale; cases hscale
          | some ineqs =>
            rw [hineqs] at hscale
            simp only [Option.some.injEq] at hscale
            subst hscale
            unfold checkEndpointScaled at hcert
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hcert
            rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hcs, hz1⟩, hz2⟩, hz3⟩, hmu_len⟩, hnu_len⟩, hnu_nn⟩, hvars0, hc_neg⟩
            have hnu_get (i : Nat) (hi : i < ineqs.length) : 0 ≤ cert.nu.getD i 0 := by
              have hi' : i < cert.nu.length := hnu_len.symm ▸ hi
              exact hnu_nn _ (getD_mem_of_lt cert.nu i 0 hi')
            refine ⟨hcs, hz1, hz2, hz3, hnu_get, ?_⟩
            let total := accumDualInt cert ⟨g11, m3, d2, eqs, ineqs⟩
            have hSr : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
            have hcr : (0 : ℝ) < (cert.certScale : ℝ) := by exact_mod_cast hcs
            have htot_neg : (total.c : ℝ) < 0 := by exact_mod_cast hc_neg
            refine ⟨-(total.c : ℝ) / ((cert.certScale : ℝ) * (S : ℝ)),
              div_pos (by linarith) (mul_pos hcr hSr), fun v => ?_⟩
            have htot_eval : total.evalReal v = (total.c : ℝ) :=
              Acc30.evalReal_of_allVarsZero hvars0 v
            have hineq_len_QR : sysQ.inequalities.length = sysR.inequalities.length :=
              buildTransverseSystem3D_ineq_length_eq beta alpha gamma x t (x : ℝ) (t : ℝ) C
            have hineq_len_I : ineqs.length = sysR.inequalities.length :=
              (scaleFormListExact_length sysQ.inequalities ineqs hineqs).trans hineq_len_QR
            have hexp :
                total.evalReal v =
                  (S : ℝ) * (cert.certScale : ℝ) * realDualEval cert sysR v := by
              dsimp only [total, accumDualInt]
              rw [accumListInt_evalReal3, accumListInt_evalReal3, accumMatrixInt_evalReal3,
                accumMatrixInt_evalReal3, accumMatrixInt_evalReal3, Acc30.evalReal_zero, zero_add]
              have hb1 :
                  (∑ r : Fin 11, ∑ c : Fin 11, (matEntry cert.z1.mRows r.val c.val : ℝ) *
                    (((g11.getD r.val []).getD c.val SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ r : Fin 11, ∑ c : Fin 11, (matEntry cert.z1.mRows r.val c.val : ℝ) *
                    (sysR.gram11 r c).eval v) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [scaleMatrixFormsExact_sound hg11 r c v]
                dsimp only [sysQ, sysR, buildTransverseSystem3D]
                rw [gram11Entry3D_ratCast_eval]
                ring
              have hb2 :
                  (∑ r : Fin 3, ∑ c : Fin 3, (matEntry cert.z2.mRows r.val c.val : ℝ) *
                    (((m3.getD r.val []).getD c.val SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ r : Fin 3, ∑ c : Fin 3, (matEntry cert.z2.mRows r.val c.val : ℝ) *
                    (sysR.mixed3 r c).eval v) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [scaleMatrixFormsExact_sound hm3 r c v]
                dsimp only [sysQ, sysR, buildTransverseSystem3D, buildRelaxedSystem]
                rw [mixed3Entry_ratCast_eval3]
                ring
              have hb3 :
                  (∑ r : Fin 2, ∑ c : Fin 2, (matEntry cert.z3.mRows r.val c.val : ℝ) *
                    (((d2.getD r.val []).getD c.val SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ r : Fin 2, ∑ c : Fin 2, (matEntry cert.z3.mRows r.val c.val : ℝ) *
                    (sysR.grad2 r c).eval v) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [scaleMatrixFormsExact_sound hd2 r c v]
                dsimp only [sysQ, sysR, buildTransverseSystem3D]
                rw [grad2Entry3D_ratCast_eval]
                ring
              have hbeq :
                  (∑ l : Fin 3, (cert.mu.getD l.val 0 : ℝ) *
                    ((eqs.getD l.val SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ l : Fin 3, (cert.mu.getD l.val 0 : ℝ) * (sysR.equations l).eval v) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun l _ => ?_)
                have hl_len : l.val < ((List.finRange 3).map sysQ.equations).length := by
                  simp [l.isLt]
                rw [scaleFormListExact_getD_sound _ eqs l.val v heqs hl_len]
                have hget :
                    ((List.finRange 3).map sysQ.equations).getD l.val SparseAffineForm.zero =
                      sysQ.equations l := by
                  rw [getD_map_eq sysQ.equations (List.finRange 3) l.val l SparseAffineForm.zero
                    (by simp [l.isLt]),
                    getD_finRange 3 l.val l l.isLt]
                rw [hget, buildTransverseSystem3D_eq_ratCast_eval]
                ring
              have hbineq :
                  (∑ i : Fin ineqs.length, (cert.nu.getD i.val 0 : ℝ) *
                    ((ineqs.getD i.val SparseAffineForm.zero).map (Int.cast : Int → ℝ)).eval v) =
                  (S : ℝ) * (∑ i : Fin sysR.inequalities.length,
                    (cert.nu.getD i.val 0 : ℝ) *
                      (sysR.inequalities.getD i.val SparseAffineForm.zero).eval v) := by
                rw [← Fin.sum_congr' _ hineq_len_I.symm, Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                have hiQ : i.val < sysQ.inequalities.length := lt_of_lt_of_eq i.isLt hineq_len_QR.symm
                dsimp only [Fin.val_cast]
                rw [scaleFormListExact_getD_sound sysQ.inequalities ineqs i.val v hineqs hiQ,
                  buildTransverseSystem3D_ineq_ratCast_eval beta alpha gamma x t C i.val v hiQ]
                ring
              rw [hb1, hb2, hb3, hbeq, hbineq]
              unfold realDualEval
              field_simp [hcr.ne']
            rw [htot_eval] at hexp
            field_simp [hcr.ne', hSr.ne'] at hexp ⊢
            linarith

private lemma sharing_term_identity3
    (v : Fin 29 → ℝ)
    {sLo sHi : Int} (hsLo : (0 : ℝ) < (sLo : ℝ)) (hsHi : (0 : ℝ) < (sHi : ℝ))
    {S : Int} (hS : (0 : ℝ) < (S : ℝ))
    {mLo mHi : Int} {qLoI qHiI : SparseAffineForm 29 Int}
    {q0 q1 qs : ℝ} {s : ℝ}
    (hq0 : ((qLoI.map (Int.cast : Int → ℝ)).eval v) = (S : ℝ) * q0)
    (hq1 : ((qHiI.map (Int.cast : Int → ℝ)).eval v) = (S : ℝ) * q1)
    (hqs : qs = (1 - s) * q0 + s * q1)
    (hshare : (Acc30.ofForm qLoI == Acc30.ofForm qHiI || mLo * sHi == mHi * sLo) = true) :
    ((1 - s) * ((mLo : ℝ) / (sLo : ℝ)) + s * ((mHi : ℝ) / (sHi : ℝ))) * qs =
      (1 - s) * (((mLo : ℝ) / (sLo : ℝ)) * q0) + s * (((mHi : ℝ) / (sHi : ℝ)) * q1) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hshare
  rcases hshare with hform | hmul
  · have hev : (Acc30.ofForm qLoI).evalReal v = (Acc30.ofForm qHiI).evalReal v := by rw [hform]
    rw [Acc30.evalReal_ofForm, Acc30.evalReal_ofForm, hq0, hq1] at hev
    have hq_eq : q0 = q1 := mul_left_cancel₀ hS.ne' hev
    rw [hqs, ← hq_eq]
    ring
  · have hmr : (mLo : ℝ) * (sHi : ℝ) = (mHi : ℝ) * (sLo : ℝ) := by exact_mod_cast hmul
    have hw_eq : (mLo : ℝ) / (sLo : ℝ) = (mHi : ℝ) / (sHi : ℝ) :=
      (div_eq_div_iff hsLo.ne' hsHi.ne').mpr hmr
    rw [hw_eq, hqs]
    ring

/-- If `checkTransverseCellPairCert beta alpha gamma xLo tLo xHi tHi cp = true`, then for every
`s ∈ [0, 1]` and every `v : Fin 29 → ℝ`, `SatisfiesTransverseSystem3D` is refuted at
`((1 - s) * xLo + s * xHi, (1 - s) * tLo + s * tHi)`. -/
theorem checkTransverseCellPairCert_unsat_on_segment
    {beta : ℚ} {alpha gamma : ℚ × ℚ} {xLo tLo xHi tHi : ℚ} {cp : CellPairCert}
    (hcp : checkTransverseCellPairCert beta alpha gamma xLo tLo xHi tHi cp = true)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (v : Fin 29 → ℝ) :
    ¬ SatisfiesTransverseSystem3D beta alpha gamma
        ((1 - s) * (xLo : ℝ) + s * (xHi : ℝ))
        ((1 - s) * (tLo : ℝ) + s * (tHi : ℝ)) cp.cell v := by
  unfold checkTransverseCellPairCert at hcp
  dsimp only at hcp
  cases hscLo : scaleSystemExact cp.sysScale
      (buildTransverseSystem3D (F := ℚ) beta alpha gamma xLo tLo cp.cell) with
  | none => rw [hscLo] at hcp; simp at hcp
  | some sysLoI =>
    rw [hscLo] at hcp
    cases hscHi : scaleSystemExact cp.sysScale
        (buildTransverseSystem3D (F := ℚ) beta alpha gamma xHi tHi cp.cell) with
    | none => rw [hscHi] at hcp; simp at hcp
    | some sysHiI =>
      rw [hscHi] at hcp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcp
      rcases hcp with ⟨⟨hpre, _⟩, ⟨⟨⟨⟨⟨⟨hepLo, hepHi⟩, hshG11⟩, hshM3⟩, hshD2⟩, hshEq⟩, hshIneq⟩⟩
      rcases hpre with ⟨⟨hS_pos, _⟩, _⟩
      obtain ⟨hcsLo, hz1Lo, hz2Lo, hz3Lo, hnuLo, κLo, hκLo_pos, hdualLo⟩ :=
        checkTransverseEndpointScaled_dual_neg hS_pos hscLo hepLo
      obtain ⟨hcsHi, hz1Hi, hz2Hi, hz3Hi, hnuHi, κHi, hκHi_pos, hdualHi⟩ :=
        checkTransverseEndpointScaled_dual_neg hS_pos hscHi hepHi
      intro hsat
      rcases hsat with ⟨hpsd11, hpsd3, hpsd2, heqs_sat, hineqs_sat⟩
      let xs := (1 - s) * (xLo : ℝ) + s * (xHi : ℝ)
      let ts := (1 - s) * (tLo : ℝ) + s * (tHi : ℝ)
      let sys0 := buildTransverseSystem3D (F := ℝ) beta alpha gamma (xLo : ℝ) (tLo : ℝ) cp.cell
      let sys1 := buildTransverseSystem3D (F := ℝ) beta alpha gamma (xHi : ℝ) (tHi : ℝ) cp.cell
      let syss := buildTransverseSystem3D (F := ℝ) beta alpha gamma xs ts cp.cell
      have hsLo_r : (0 : ℝ) < (cp.lo.certScale : ℝ) := by exact_mod_cast hcsLo
      have hsHi_r : (0 : ℝ) < (cp.hi.certScale : ℝ) := by exact_mod_cast hcsHi
      have hSr : (0 : ℝ) < (cp.sysScale : ℝ) := by exact_mod_cast hS_pos
      have h1ms : 0 ≤ 1 - s := by linarith
      have hineq_len0s : sys0.inequalities.length = syss.inequalities.length := by
        dsimp [sys0, syss, buildTransverseSystem3D, buildRelaxedSystem]; cases cp.cell.pHi <;> rfl
      have hineq_len1s : sys1.inequalities.length = syss.inequalities.length := by
        dsimp [sys1, syss, buildTransverseSystem3D, buildRelaxedSystem]; cases cp.cell.pHi <;> rfl
      have hLo_syss_nn : 0 ≤ realDualEval cp.lo syss v := by
        unfold realDualEval
        refine mul_nonneg (one_div_pos.mpr hsLo_r).le ?_
        have h1 := pdWitness_trace_nonneg hz1Lo hpsd11
        have h2 := pdWitness_trace_nonneg hz2Lo hpsd3
        have h3 := pdWitness_trace_nonneg hz3Lo hpsd2
        have h4 : (∑ l : Fin 3, (cp.lo.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) = 0 := by
          refine Finset.sum_eq_zero (fun l _ => ?_); rw [heqs_sat l, mul_zero]
        have h5 : 0 ≤ ∑ i : Fin syss.inequalities.length,
            (cp.lo.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseAffineForm.zero).eval v := by
          refine Finset.sum_nonneg (fun i _ => ?_)
          have hi_lo : i.val < sysLoI.inequalities.length := by
            rw [scaleSystemExact_ineq_length hscLo,
              buildTransverseSystem3D_ineq_length_eq beta alpha gamma xLo tLo xs ts cp.cell]
            exact i.isLt
          have hw_nn : (0 : ℝ) ≤ (cp.lo.nu.getD i.val 0 : ℝ) := by exact_mod_cast hnuLo i.val hi_lo
          have hf_mem : syss.inequalities.getD i.val SparseAffineForm.zero ∈ syss.inequalities :=
            getD_mem_of_lt syss.inequalities i.val SparseAffineForm.zero i.isLt
          exact mul_nonneg hw_nn (hineqs_sat _ hf_mem)
        linarith
      have hHi_syss_nn : 0 ≤ realDualEval cp.hi syss v := by
        unfold realDualEval
        refine mul_nonneg (one_div_pos.mpr hsHi_r).le ?_
        have h1 := pdWitness_trace_nonneg hz1Hi hpsd11
        have h2 := pdWitness_trace_nonneg hz2Hi hpsd3
        have h3 := pdWitness_trace_nonneg hz3Hi hpsd2
        have h4 : (∑ l : Fin 3, (cp.hi.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) = 0 := by
          refine Finset.sum_eq_zero (fun l _ => ?_); rw [heqs_sat l, mul_zero]
        have h5 : 0 ≤ ∑ i : Fin syss.inequalities.length,
            (cp.hi.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseAffineForm.zero).eval v := by
          refine Finset.sum_nonneg (fun i _ => ?_)
          have hi_hi : i.val < sysHiI.inequalities.length := by
            rw [scaleSystemExact_ineq_length hscHi,
              buildTransverseSystem3D_ineq_length_eq beta alpha gamma xHi tHi xs ts cp.cell]
            exact i.isLt
          have hw_nn : (0 : ℝ) ≤ (cp.hi.nu.getD i.val 0 : ℝ) := by exact_mod_cast hnuHi i.val hi_hi
          have hf_mem : syss.inequalities.getD i.val SparseAffineForm.zero ∈ syss.inequalities :=
            getD_mem_of_lt syss.inequalities i.val SparseAffineForm.zero i.isLt
          exact mul_nonneg hw_nn (hineqs_sat _ hf_mem)
        linarith
      have hcomb_nn : 0 ≤ (1 - s) * realDualEval cp.lo syss v + s * realDualEval cp.hi syss v :=
        add_nonneg (mul_nonneg h1ms hLo_syss_nn) (mul_nonneg hs0 hHi_syss_nn)
      unfold scaleSystemExact at hscLo hscHi
      cases hg11Lo : scaleMatrixFormsExact 11 cp.sysScale _ with
      | none => rw [hg11Lo] at hscLo; cases hscLo
      | some g11Lo =>
      rw [hg11Lo] at hscLo
      cases hm3Lo : scaleMatrixFormsExact 3 cp.sysScale _ with
      | none => rw [hm3Lo] at hscLo; cases hscLo
      | some m3Lo =>
      rw [hm3Lo] at hscLo
      cases hd2Lo : scaleMatrixFormsExact 2 cp.sysScale _ with
      | none => rw [hd2Lo] at hscLo; cases hscLo
      | some d2Lo =>
      rw [hd2Lo] at hscLo
      cases heqLo : scaleFormListExact cp.sysScale _ with
      | none => rw [heqLo] at hscLo; cases hscLo
      | some eqLo =>
      rw [heqLo] at hscLo
      cases hinLo : scaleFormListExact cp.sysScale _ with
      | none => rw [hinLo] at hscLo; cases hscLo
      | some inLo =>
      rw [hinLo] at hscLo; simp only [Option.some.injEq] at hscLo; subst hscLo
      cases hg11Hi : scaleMatrixFormsExact 11 cp.sysScale _ with
      | none => rw [hg11Hi] at hscHi; cases hscHi
      | some g11Hi =>
      rw [hg11Hi] at hscHi
      cases hm3Hi : scaleMatrixFormsExact 3 cp.sysScale _ with
      | none => rw [hm3Hi] at hscHi; cases hscHi
      | some m3Hi =>
      rw [hm3Hi] at hscHi
      cases hd2Hi : scaleMatrixFormsExact 2 cp.sysScale _ with
      | none => rw [hd2Hi] at hscHi; cases hscHi
      | some d2Hi =>
      rw [hd2Hi] at hscHi
      cases heqHi : scaleFormListExact cp.sysScale _ with
      | none => rw [heqHi] at hscHi; cases hscHi
      | some eqHi =>
      rw [heqHi] at hscHi
      cases hinHi : scaleFormListExact cp.sysScale _ with
      | none => rw [hinHi] at hscHi; cases hscHi
      | some inHi =>
      rw [hinHi] at hscHi; simp only [Option.some.injEq] at hscHi; subst hscHi
      unfold checkMatrixSharing at hshG11 hshM3 hshD2
      unfold checkListSharing at hshEq hshIneq
      simp only [List.all_eq_true] at hshG11 hshM3 hshD2 hshEq hshIneq
      have hG11_eq :
          (∑ r : Fin 11, ∑ c : Fin 11,
            ((1 - s) * ((matEntry cp.lo.z1.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((matEntry cp.hi.z1.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.gram11 r c).eval v) =
          (1 - s) * (∑ r : Fin 11, ∑ c : Fin 11,
            ((matEntry cp.lo.z1.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.gram11 r c).eval v) +
          s * (∑ r : Fin 11, ∑ c : Fin 11,
            ((matEntry cp.hi.z1.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.gram11 r c).eval v) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
        refine sharing_term_identity3 v hsLo_r hsHi_r hSr ?_ ?_
          (gram11Entry3D_convex_eval beta (xLo : ℝ) (xHi : ℝ) s r c v)
          (hshG11 r (List.mem_finRange r) c (List.mem_finRange c))
        · rw [scaleMatrixFormsExact_sound hg11Lo r c v]; dsimp only [sys0, buildTransverseSystem3D]; rw [gram11Entry3D_ratCast_eval]
        · rw [scaleMatrixFormsExact_sound hg11Hi r c v]; dsimp only [sys1, buildTransverseSystem3D]; rw [gram11Entry3D_ratCast_eval]
      have hM3_eq :
          (∑ r : Fin 3, ∑ c : Fin 3,
            ((1 - s) * ((matEntry cp.lo.z2.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((matEntry cp.hi.z2.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.mixed3 r c).eval v) =
          (1 - s) * (∑ r : Fin 3, ∑ c : Fin 3,
            ((matEntry cp.lo.z2.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.mixed3 r c).eval v) +
          s * (∑ r : Fin 3, ∑ c : Fin 3,
            ((matEntry cp.hi.z2.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.mixed3 r c).eval v) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
        dsimp only [syss, sys0, sys1, buildTransverseSystem3D, buildRelaxedSystem]; ring
      have hD2_eq :
          (∑ r : Fin 2, ∑ c : Fin 2,
            ((1 - s) * ((matEntry cp.lo.z3.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((matEntry cp.hi.z3.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.grad2 r c).eval v) =
          (1 - s) * (∑ r : Fin 2, ∑ c : Fin 2,
            ((matEntry cp.lo.z3.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.grad2 r c).eval v) +
          s * (∑ r : Fin 2, ∑ c : Fin 2,
            ((matEntry cp.hi.z3.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.grad2 r c).eval v) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => ?_))
        dsimp only [syss, sys0, sys1, buildTransverseSystem3D]; ring
      have hEq_eq :
          (∑ l : Fin 3,
            ((1 - s) * ((cp.lo.mu.getD l.val 0 : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((cp.hi.mu.getD l.val 0 : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.equations l).eval v) =
          (1 - s) * (∑ l : Fin 3,
            ((cp.lo.mu.getD l.val 0 : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.equations l).eval v) +
          s * (∑ l : Fin 3,
            ((cp.hi.mu.getD l.val 0 : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.equations l).eval v) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        fin_cases l <;> (dsimp [syss, sys0, sys1, buildTransverseSystem3D, buildRelaxedSystem]; ring)
      have hinLo_len : inLo.length = syss.inequalities.length := by
        rw [scaleFormListExact_length _ _ hinLo]
        exact buildTransverseSystem3D_ineq_length_eq beta alpha gamma xLo tLo xs ts cp.cell
      have hIneq_eq :
          (∑ i : Fin syss.inequalities.length,
            ((1 - s) * ((cp.lo.nu.getD i.val 0 : ℝ) / (cp.lo.certScale : ℝ)) +
              s * ((cp.hi.nu.getD i.val 0 : ℝ) / (cp.hi.certScale : ℝ))) *
            (syss.inequalities.getD i.val SparseAffineForm.zero).eval v) =
          (1 - s) * (∑ i : Fin sys0.inequalities.length,
            ((cp.lo.nu.getD i.val 0 : ℝ) / (cp.lo.certScale : ℝ)) *
              (sys0.inequalities.getD i.val SparseAffineForm.zero).eval v) +
          s * (∑ i : Fin sys1.inequalities.length,
            ((cp.hi.nu.getD i.val 0 : ℝ) / (cp.hi.certScale : ℝ)) *
              (sys1.inequalities.getD i.val SparseAffineForm.zero).eval v) := by
        rw [← Fin.sum_congr' _ hineq_len0s.symm, ← Fin.sum_congr' _ hineq_len1s.symm]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        let iLo : Fin inLo.length := ⟨i.val, lt_of_lt_of_eq i.isLt hinLo_len.symm⟩
        have hi0 : i.val < sys0.inequalities.length := lt_of_lt_of_eq i.isLt hineq_len0s.symm
        have hiQ0 : i.val < (buildTransverseSystem3D (F := ℚ) beta alpha gamma xLo tLo cp.cell).inequalities.length := by
          rw [buildTransverseSystem3D_ineq_length_eq beta alpha gamma xLo tLo (xLo : ℝ) (tLo : ℝ) cp.cell]
          exact hi0
        have hiQ1 : i.val < (buildTransverseSystem3D (F := ℚ) beta alpha gamma xHi tHi cp.cell).inequalities.length := by
          rw [buildTransverseSystem3D_ineq_length_eq beta alpha gamma xHi tHi xs ts cp.cell]
          exact i.isLt
        refine sharing_term_identity3 v hsLo_r hsHi_r hSr ?_ ?_
          (buildTransverseSystem3D_ineq_convex_eval beta alpha gamma (xLo : ℝ) (tLo : ℝ) (xHi : ℝ) (tHi : ℝ)
            s cp.cell i.val v hi0)
          (hshIneq iLo (List.mem_finRange iLo))
        · rw [scaleFormListExact_getD_sound _ inLo i.val v hinLo hiQ0,
            buildTransverseSystem3D_ineq_ratCast_eval beta alpha gamma xLo tLo cp.cell i.val v hiQ0]
          rfl
        · rw [scaleFormListExact_getD_sound _ inHi i.val v hinHi hiQ1,
            buildTransverseSystem3D_ineq_ratCast_eval beta alpha gamma xHi tHi cp.cell i.val v hiQ1]
          rfl
      have hdual_interp :
          (1 - s) * realDualEval cp.lo syss v + s * realDualEval cp.hi syss v =
            (1 - s) * realDualEval cp.lo sys0 v + s * realDualEval cp.hi sys1 v := by
        have hlin11 :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 11, ∑ c : Fin 11,
                (matEntry cp.lo.z1.mRows r.val c.val : ℝ) * (syss.gram11 r c).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 11, ∑ c : Fin 11,
                (matEntry cp.hi.z1.mRows r.val c.val : ℝ) * (syss.gram11 r c).eval v) =
            ∑ r : Fin 11, ∑ c : Fin 11,
              ((1 - s) * ((matEntry cp.lo.z1.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((matEntry cp.hi.z1.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.gram11 r c).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hlin3 :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 3, ∑ c : Fin 3,
                (matEntry cp.lo.z2.mRows r.val c.val : ℝ) * (syss.mixed3 r c).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 3, ∑ c : Fin 3,
                (matEntry cp.hi.z2.mRows r.val c.val : ℝ) * (syss.mixed3 r c).eval v) =
            ∑ r : Fin 3, ∑ c : Fin 3,
              ((1 - s) * ((matEntry cp.lo.z2.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((matEntry cp.hi.z2.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.mixed3 r c).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hlin2 :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 2, ∑ c : Fin 2,
                (matEntry cp.lo.z3.mRows r.val c.val : ℝ) * (syss.grad2 r c).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 2, ∑ c : Fin 2,
                (matEntry cp.hi.z3.mRows r.val c.val : ℝ) * (syss.grad2 r c).eval v) =
            ∑ r : Fin 2, ∑ c : Fin 2,
              ((1 - s) * ((matEntry cp.lo.z3.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((matEntry cp.hi.z3.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.grad2 r c).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hlinEq :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ l : Fin 3,
                (cp.lo.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ l : Fin 3,
                (cp.hi.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) =
            ∑ l : Fin 3,
              ((1 - s) * ((cp.lo.mu.getD l.val 0 : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((cp.hi.mu.getD l.val 0 : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.equations l).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => by ring)
        have hlinIn :
            (1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ i : Fin syss.inequalities.length,
                (cp.lo.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseAffineForm.zero).eval v) +
              s * ((1 / (cp.hi.certScale : ℝ)) * ∑ i : Fin syss.inequalities.length,
                (cp.hi.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseAffineForm.zero).eval v) =
            ∑ i : Fin syss.inequalities.length,
              ((1 - s) * ((cp.lo.nu.getD i.val 0 : ℝ) / (cp.lo.certScale : ℝ)) +
                s * ((cp.hi.nu.getD i.val 0 : ℝ) / (cp.hi.certScale : ℝ))) *
              (syss.inequalities.getD i.val SparseAffineForm.zero).eval v := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        have hr0_11 :
            (1 / (cp.lo.certScale : ℝ)) * (∑ r : Fin 11, ∑ c : Fin 11,
              (matEntry cp.lo.z1.mRows r.val c.val : ℝ) * (sys0.gram11 r c).eval v) =
            ∑ r : Fin 11, ∑ c : Fin 11,
              ((matEntry cp.lo.z1.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.gram11 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr1_11 :
            (1 / (cp.hi.certScale : ℝ)) * (∑ r : Fin 11, ∑ c : Fin 11,
              (matEntry cp.hi.z1.mRows r.val c.val : ℝ) * (sys1.gram11 r c).eval v) =
            ∑ r : Fin 11, ∑ c : Fin 11,
              ((matEntry cp.hi.z1.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.gram11 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr0_3 :
            (1 / (cp.lo.certScale : ℝ)) * (∑ r : Fin 3, ∑ c : Fin 3,
              (matEntry cp.lo.z2.mRows r.val c.val : ℝ) * (sys0.mixed3 r c).eval v) =
            ∑ r : Fin 3, ∑ c : Fin 3,
              ((matEntry cp.lo.z2.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.mixed3 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr1_3 :
            (1 / (cp.hi.certScale : ℝ)) * (∑ r : Fin 3, ∑ c : Fin 3,
              (matEntry cp.hi.z2.mRows r.val c.val : ℝ) * (sys1.mixed3 r c).eval v) =
            ∑ r : Fin 3, ∑ c : Fin 3,
              ((matEntry cp.hi.z2.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.mixed3 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr0_2 :
            (1 / (cp.lo.certScale : ℝ)) * (∑ r : Fin 2, ∑ c : Fin 2,
              (matEntry cp.lo.z3.mRows r.val c.val : ℝ) * (sys0.grad2 r c).eval v) =
            ∑ r : Fin 2, ∑ c : Fin 2,
              ((matEntry cp.lo.z3.mRows r.val c.val : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.grad2 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr1_2 :
            (1 / (cp.hi.certScale : ℝ)) * (∑ r : Fin 2, ∑ c : Fin 2,
              (matEntry cp.hi.z3.mRows r.val c.val : ℝ) * (sys1.grad2 r c).eval v) =
            ∑ r : Fin 2, ∑ c : Fin 2,
              ((matEntry cp.hi.z3.mRows r.val c.val : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.grad2 r c).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun c _ => by ring))
        have hr0_eq :
            (1 / (cp.lo.certScale : ℝ)) * (∑ l : Fin 3,
              (cp.lo.mu.getD l.val 0 : ℝ) * (sys0.equations l).eval v) =
            ∑ l : Fin 3, ((cp.lo.mu.getD l.val 0 : ℝ) / (cp.lo.certScale : ℝ)) * (sys0.equations l).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l _ => by ring)
        have hr1_eq :
            (1 / (cp.hi.certScale : ℝ)) * (∑ l : Fin 3,
              (cp.hi.mu.getD l.val 0 : ℝ) * (sys1.equations l).eval v) =
            ∑ l : Fin 3, ((cp.hi.mu.getD l.val 0 : ℝ) / (cp.hi.certScale : ℝ)) * (sys1.equations l).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l _ => by ring)
        have hr0_in :
            (1 / (cp.lo.certScale : ℝ)) * (∑ i : Fin sys0.inequalities.length,
              (cp.lo.nu.getD i.val 0 : ℝ) * (sys0.inequalities.getD i.val SparseAffineForm.zero).eval v) =
            ∑ i : Fin sys0.inequalities.length,
              ((cp.lo.nu.getD i.val 0 : ℝ) / (cp.lo.certScale : ℝ)) *
                (sys0.inequalities.getD i.val SparseAffineForm.zero).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        have hr1_in :
            (1 / (cp.hi.certScale : ℝ)) * (∑ i : Fin sys1.inequalities.length,
              (cp.hi.nu.getD i.val 0 : ℝ) * (sys1.inequalities.getD i.val SparseAffineForm.zero).eval v) =
            ∑ i : Fin sys1.inequalities.length,
              ((cp.hi.nu.getD i.val 0 : ℝ) / (cp.hi.certScale : ℝ)) *
                (sys1.inequalities.getD i.val SparseAffineForm.zero).eval v := by
          simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
        calc (1 - s) * realDualEval cp.lo syss v + s * realDualEval cp.hi syss v
            = ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 11, ∑ c : Fin 11,
                  (matEntry cp.lo.z1.mRows r.val c.val : ℝ) * (syss.gram11 r c).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 11, ∑ c : Fin 11,
                  (matEntry cp.hi.z1.mRows r.val c.val : ℝ) * (syss.gram11 r c).eval v)) +
              ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 3, ∑ c : Fin 3,
                  (matEntry cp.lo.z2.mRows r.val c.val : ℝ) * (syss.mixed3 r c).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 3, ∑ c : Fin 3,
                  (matEntry cp.hi.z2.mRows r.val c.val : ℝ) * (syss.mixed3 r c).eval v)) +
              ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ r : Fin 2, ∑ c : Fin 2,
                  (matEntry cp.lo.z3.mRows r.val c.val : ℝ) * (syss.grad2 r c).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ r : Fin 2, ∑ c : Fin 2,
                  (matEntry cp.hi.z3.mRows r.val c.val : ℝ) * (syss.grad2 r c).eval v)) +
              ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ l : Fin 3,
                  (cp.lo.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ l : Fin 3,
                  (cp.hi.mu.getD l.val 0 : ℝ) * (syss.equations l).eval v)) +
              ((1 - s) * ((1 / (cp.lo.certScale : ℝ)) * ∑ i : Fin syss.inequalities.length,
                  (cp.lo.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseAffineForm.zero).eval v) +
                s * ((1 / (cp.hi.certScale : ℝ)) * ∑ i : Fin syss.inequalities.length,
                  (cp.hi.nu.getD i.val 0 : ℝ) * (syss.inequalities.getD i.val SparseAffineForm.zero).eval v)) := by
              unfold realDualEval; ring
          _ = (1 - s) * realDualEval cp.lo sys0 v + s * realDualEval cp.hi sys1 v := by
              rw [hlin11, hlin3, hlin2, hlinEq, hlinIn, hG11_eq, hM3_eq, hD2_eq, hEq_eq, hIneq_eq,
                ← hr0_11, ← hr1_11, ← hr0_3, ← hr1_3, ← hr0_2, ← hr1_2, ← hr0_eq, ← hr1_eq,
                ← hr0_in, ← hr1_in]
              unfold realDualEval; ring
      rw [hdualLo v, hdualHi v] at hdual_interp
      have hneg : (1 - s) * (-κLo) + s * (-κHi) < 0 := by
        by_cases hs_zero : s = 0
        · subst hs_zero; simp [hκLo_pos]
        · have hs_gt : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
          have h1 : (1 - s) * (-κLo) ≤ 0 := by nlinarith
          have h2 : s * (-κHi) < 0 := by nlinarith
          linarith
      linarith [hcomb_nn, hdual_interp, hneg]

/-- Certified conclusion of `certified_transverse_interval_of_batch` at `x ∈ [I.xLo, I.xHi]`. -/
def TransverseIntervalCertified (I : IntervalSpec) (cps : List CellPairCert) (x : ℝ) : Prop :=
  (1 < I.beta ∧ 0 < I.alpha.1 ∧ 0 ≤ I.alpha.2 ∧ 0 < I.gamma.1 ∧ 0 ≤ I.gamma.2) ∧
  x < I.evalCurve x ∧
  I.evalCurve x ≤ max (I.tLo : ℝ) (I.tHi : ℝ) ∧
  x + I.evalCurve x ≤ max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) ∧
  ∀ (v : Fin 29 → ℝ) {p m c : ℝ},
    0 ≤ p → 0 ≤ m → m ≤ 1 → 0 ≤ c → c ≤ 1 →
    ∃ C ∈ cps.map CellPairCert.cell, C.Contains p m c ∧
      ¬ SatisfiesTransverseSystem3D I.beta I.alpha I.gamma x (I.evalCurve x) C v

theorem certified_transverse_interval_excludes_all_cells
    {I : IntervalSpec} (hI : checkIntervalSpec I = true)
    {cells : List RelaxedCell} {tree : CoverTree}
    (hcov : checkCoverTree cells fullParameterDomainBox tree = true)
    (hcells : ∀ C ∈ cells, ∃ cp : CellPairCert,
      cp.cell = C ∧
        checkTransverseCellPairCert I.beta I.alpha I.gamma I.xLo I.tLo I.xHi I.tHi cp = true)
    {x : ℝ} (hxLo : (I.xLo : ℝ) ≤ x) (hxHi : x ≤ (I.xHi : ℝ)) :
    (1 < I.beta ∧ 0 < I.alpha.1 ∧ 0 ≤ I.alpha.2 ∧ 0 < I.gamma.1 ∧ 0 ≤ I.gamma.2) ∧
    x < I.evalCurve x ∧
    I.evalCurve x ≤ max (I.tLo : ℝ) (I.tHi : ℝ) ∧
    x + I.evalCurve x ≤ max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) ∧
    ∀ (v : Fin 29 → ℝ) {p m c : ℝ},
      0 ≤ p → 0 ≤ m → m ≤ 1 → 0 ≤ c → c ≤ 1 →
      ∃ C ∈ cells, C.Contains p m c ∧
        ¬ SatisfiesTransverseSystem3D I.beta I.alpha I.gamma x (I.evalCurve x) C v := by
  unfold checkIntervalSpec at hI
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hI
  rcases hI with ⟨⟨⟨⟨⟨⟨⟨⟨_, hxx⟩, hxt0⟩, hxt1⟩, hbeta⟩, ha0⟩, ha1⟩, hb0⟩, hb1⟩
  have hxx_r : (I.xLo : ℝ) < (I.xHi : ℝ) := by exact_mod_cast hxx
  have hxt0_r : (I.xLo : ℝ) < (I.tLo : ℝ) := by exact_mod_cast hxt0
  have hxt1_r : (I.xHi : ℝ) < (I.tHi : ℝ) := by exact_mod_cast hxt1
  let s : ℝ := (x - (I.xLo : ℝ)) / ((I.xHi : ℝ) - (I.xLo : ℝ))
  have hden_pos : 0 < (I.xHi : ℝ) - (I.xLo : ℝ) := by linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hden_pos.le
  have hs1 : s ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hx_eq : x = (1 - s) * (I.xLo : ℝ) + s * (I.xHi : ℝ) := by
    dsimp only [s]; field_simp [hden_pos.ne']; ring
  have ht_eq : I.evalCurve x = (1 - s) * (I.tLo : ℝ) + s * (I.tHi : ℝ) := by
    unfold IntervalSpec.evalCurve; dsimp only [s]; field_simp [hden_pos.ne']; ring
  have hxt_cur : x < I.evalCurve x := by
    rw [ht_eq, hx_eq]
    by_cases hs_z : s = 0
    · rw [hs_z]; linarith
    · have hs_p : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_z)
      nlinarith
  have ht_max : I.evalCurve x ≤ max (I.tLo : ℝ) (I.tHi : ℝ) := by
    rw [ht_eq]
    have h0 : (I.tLo : ℝ) ≤ max (I.tLo : ℝ) (I.tHi : ℝ) := le_max_left _ _
    have h1 : (I.tHi : ℝ) ≤ max (I.tLo : ℝ) (I.tHi : ℝ) := le_max_right _ _
    nlinarith
  have hsum_max :
      x + I.evalCurve x ≤ max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) := by
    have hsum_eq :
        x + I.evalCurve x =
          (1 - s) * ((I.xLo : ℝ) + (I.tLo : ℝ)) + s * ((I.xHi : ℝ) + (I.tHi : ℝ)) := by
      rw [ht_eq, hx_eq]; ring
    rw [hsum_eq]
    have h0 : (I.xLo : ℝ) + (I.tLo : ℝ) ≤
        max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) := le_max_left _ _
    have h1 : (I.xHi : ℝ) + (I.tHi : ℝ) ≤
        max ((I.xLo : ℝ) + (I.tLo : ℝ)) ((I.xHi : ℝ) + (I.tHi : ℝ)) := le_max_right _ _
    nlinarith
  refine ⟨⟨hbeta, ha0, ha1, hb0, hb1⟩, hxt_cur, ht_max, hsum_max,
    fun v {p m c} hp hm0 hm1 hc0 hc1 => ?_⟩
  obtain ⟨C, hC_mem, hC_cont⟩ := checkCoverTree_covers_domain hcov hp hm0 hm1 hc0 hc1
  obtain ⟨cp, hcp_cell, hcp_ok⟩ := hcells C hC_mem
  refine ⟨C, hC_mem, hC_cont, ?_⟩
  rw [ht_eq, hx_eq, ← hcp_cell]
  exact checkTransverseCellPairCert_unsat_on_segment hcp_ok hs0 hs1 v

/-! ### WHNF-forced `PreBaseBlocks` batch verification for `buildTransverseSystem3DQ` -/

def buildTransverseCellIneqsQ (beta : ℚ) (alpha gamma : ℚ × ℚ) (x t : ℚ) (C : RelaxedCell) :
    List (SparseAffineForm 29 ℚ) :=
  (buildTransverseSystem3DQ beta alpha gamma x t C).inequalities

def checkTransverseCellWithBaseB (I : IntervalSpec) (base : PreBaseBlocks)
    (cp : CellPairCert) : Bool :=
  intLtB 0 cp.sysScale &&
  ratLeB cp.cell.mLo cp.cell.mHi &&
  ratLeB cp.cell.cLo cp.cell.cHi &&
  (match cp.cell.pHi with | none => true | some ph => ratLeB cp.cell.pLo ph) &&
  let ineqLo := buildTransverseCellIneqsQ I.beta I.alpha I.gamma I.xLo I.tLo cp.cell
  let ineqHi := buildTransverseCellIneqsQ I.beta I.alpha I.gamma I.xHi I.tHi cp.cell
  match scaleSystemWithBaseB cp.sysScale base.g11Lo base.m3 base.d2 base.eqs ineqLo,
        scaleSystemWithBaseB cp.sysScale base.g11Hi base.m3 base.d2 base.eqs ineqHi with
  | some sysLoI, some sysHiI =>
    match forceEndpointCertStrict cp.lo, forceEndpointCertStrict cp.hi with
    | ⟨lo⟩, ⟨hi⟩ =>
      checkEndpointScaledStrict lo sysLoI &&
      checkEndpointScaledStrict hi sysHiI &&
      checkMatrixSharingPeel 11 lo.certScale hi.certScale 11 lo.z1.mRows sysLoI.gram11
        hi.z1.mRows sysHiI.gram11 &&
      checkMatrixSharingPeel 3 lo.certScale hi.certScale 3 lo.z2.mRows sysLoI.mixed3
        hi.z2.mRows sysHiI.mixed3 &&
      checkMatrixSharingPeel 2 lo.certScale hi.certScale 2 lo.z3.mRows sysLoI.grad2
        hi.z3.mRows sysHiI.grad2 &&
      checkListSharingPeel lo.certScale hi.certScale 3 lo.mu sysLoI.equations
        hi.mu sysHiI.equations &&
      checkListSharingPeel lo.certScale hi.certScale sysLoI.inequalities.length
        lo.nu sysLoI.inequalities hi.nu sysHiI.inequalities
  | _, _ => false

def buildPreBaseBlocks3D (I : IntervalSpec) : StrictVal PreBaseBlocks :=
  let dummy : RelaxedCell := fullParameterDomainBox
  let sysLo := buildTransverseSystem3DQ I.beta I.alpha I.gamma I.xLo I.tLo dummy
  let sysHi := buildTransverseSystem3DQ I.beta I.alpha I.gamma I.xHi I.tHi dummy
  let rawG11Lo := (List.finRange 11).map (fun r => (List.finRange 11).map (fun c => sysLo.gram11 r c))
  let rawG11Hi := (List.finRange 11).map (fun r => (List.finRange 11).map (fun c => sysHi.gram11 r c))
  let rawM3 := (List.finRange 3).map (fun r => (List.finRange 3).map (fun c => sysLo.mixed3 r c))
  let rawD2 := (List.finRange 2).map (fun r => (List.finRange 2).map (fun c => sysLo.grad2 r c))
  let rawEqs := (List.finRange 3).map sysLo.equations
  match forcePreFormMat rawG11Lo, forcePreFormMat rawG11Hi,
        forcePreFormMat rawM3, forcePreFormMat rawD2, forcePreFormList rawEqs with
  | ⟨g11Lo⟩, ⟨g11Hi⟩, ⟨m3⟩, ⟨d2⟩, ⟨eqs⟩ =>
    ⟨⟨g11Lo, g11Hi, m3, d2, eqs⟩⟩

private lemma scaleTransverseSystemWithBaseB_eq (I : IntervalSpec) (cp : CellPairCert) :
    ∀ (b : PreBaseBlocks),
      ⟨b⟩ = buildPreBaseBlocks3D I →
      scaleSystemWithBaseB cp.sysScale b.g11Lo b.m3 b.d2 b.eqs
          (buildTransverseCellIneqsQ I.beta I.alpha I.gamma I.xLo I.tLo cp.cell) =
        scaleSystemExact cp.sysScale
          (buildTransverseSystem3D (F := ℚ) I.beta I.alpha I.gamma I.xLo I.tLo cp.cell) ∧
      scaleSystemWithBaseB cp.sysScale b.g11Hi b.m3 b.d2 b.eqs
          (buildTransverseCellIneqsQ I.beta I.alpha I.gamma I.xHi I.tHi cp.cell) =
        scaleSystemExact cp.sysScale
          (buildTransverseSystem3D (F := ℚ) I.beta I.alpha I.gamma I.xHi I.tHi cp.cell) := by
  intro b hb
  unfold buildPreBaseBlocks3D at hb
  simp only [forcePreFormMat_eq, forcePreFormList_eq, StrictVal.mk.injEq] at hb
  subst hb
  have hLo_indep :
      let d := fullParameterDomainBox
      let s0 := buildTransverseSystem3DQ I.beta I.alpha I.gamma I.xLo I.tLo d
      let sC := buildTransverseSystem3DQ I.beta I.alpha I.gamma I.xLo I.tLo cp.cell
      s0.gram11 = sC.gram11 ∧ s0.mixed3 = sC.mixed3 ∧ s0.grad2 = sC.grad2 ∧
        s0.equations = sC.equations := ⟨rfl, rfl, rfl, rfl⟩
  have hHi_indep :
      let d := fullParameterDomainBox
      let s0 := buildTransverseSystem3DQ I.beta I.alpha I.gamma I.xLo I.tLo d
      let s1 := buildTransverseSystem3DQ I.beta I.alpha I.gamma I.xHi I.tHi d
      let sC := buildTransverseSystem3DQ I.beta I.alpha I.gamma I.xHi I.tHi cp.cell
      s1.gram11 = sC.gram11 ∧ s0.mixed3 = sC.mixed3 ∧ s0.grad2 = sC.grad2 ∧
        s0.equations = sC.equations := ⟨rfl, rfl, rfl, rfl⟩
  constructor
  · rw [← buildTransverseSystem3DQ_eq]
    unfold scaleSystemWithBaseB scaleSystemExact buildTransverseCellIneqsQ
    dsimp only
    rw [hLo_indep.1, hLo_indep.2.1, hLo_indep.2.2.1, hLo_indep.2.2.2]
    rw [scalePreFormMatB_eq, scalePreFormMatB_eq, scalePreFormMatB_eq,
      scalePreFormListB_map, scaleFormListExactB_eq]
    cases scaleMatrixFormsExact 11 cp.sysScale _ <;>
      cases scaleMatrixFormsExact 3 cp.sysScale _ <;>
      cases scaleMatrixFormsExact 2 cp.sysScale _ <;>
      cases scaleFormListExact cp.sysScale _ <;>
      cases scaleFormListExact cp.sysScale _ <;>
      simp
  · rw [← buildTransverseSystem3DQ_eq]
    unfold scaleSystemWithBaseB scaleSystemExact buildTransverseCellIneqsQ
    dsimp only
    rw [hHi_indep.1, hHi_indep.2.1, hHi_indep.2.2.1, hHi_indep.2.2.2]
    rw [scalePreFormMatB_eq, scalePreFormMatB_eq, scalePreFormMatB_eq,
      scalePreFormListB_map, scaleFormListExactB_eq]
    cases scaleMatrixFormsExact 11 cp.sysScale _ <;>
      cases scaleMatrixFormsExact 3 cp.sysScale _ <;>
      cases scaleMatrixFormsExact 2 cp.sysScale _ <;>
      cases scaleFormListExact cp.sysScale _ <;>
      cases scaleFormListExact cp.sysScale _ <;>
      simp

lemma checkTransverseCellWithBaseB_eq (I : IntervalSpec) (b : PreBaseBlocks)
    (hb : ⟨b⟩ = buildPreBaseBlocks3D I) (cp : CellPairCert) :
    checkTransverseCellWithBaseB I b cp =
      checkTransverseCellPairCert I.beta I.alpha I.gamma I.xLo I.tLo I.xHi I.tHi cp := by
  obtain ⟨hLo, hHi⟩ := scaleTransverseSystemWithBaseB_eq I cp b hb
  unfold checkTransverseCellWithBaseB checkTransverseCellPairCert
  dsimp only
  rw [hLo, hHi]
  simp only [intLtB_eq, ratLeB_eq]
  cases cp.cell.pHi <;>
    cases scaleSystemExact cp.sysScale
      (buildTransverseSystem3D (F := ℚ) I.beta I.alpha I.gamma I.xLo I.tLo cp.cell) <;>
    cases scaleSystemExact cp.sysScale
      (buildTransverseSystem3D (F := ℚ) I.beta I.alpha I.gamma I.xHi I.tHi cp.cell) <;>
    simp [forceEndpointCertStrict_eq]

def checkTransverseCellBatch (I : IntervalSpec) (cps : List CellPairCert) : Bool :=
  match buildPreBaseBlocks3D I with
  | ⟨base⟩ => cps.all (checkTransverseCellWithBaseB I base)

lemma checkTransverseCellBatch_eq_all (I : IntervalSpec) (cps : List CellPairCert) :
    checkTransverseCellBatch I cps =
      cps.all (checkTransverseCellPairCert I.beta I.alpha I.gamma I.xLo I.tLo I.xHi I.tHi) := by
  unfold checkTransverseCellBatch
  cases hb : buildPreBaseBlocks3D I with
  | mk base =>
    dsimp only
    congr 1
    funext cp
    exact checkTransverseCellWithBaseB_eq I base hb.symm cp

lemma checkTransverseCellBatch_append {I : IntervalSpec} {a b : List CellPairCert}
    (ha : checkTransverseCellBatch I a = true) (hb : checkTransverseCellBatch I b = true) :
    checkTransverseCellBatch I (a ++ b) = true := by
  rw [checkTransverseCellBatch_eq_all] at ha hb ⊢
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨ha, hb⟩

lemma hcells_of_checkTransverseCellBatch {I : IntervalSpec} {cps : List CellPairCert}
    (h : checkTransverseCellBatch I cps = true) :
    ∀ C ∈ cps.map CellPairCert.cell, ∃ cp : CellPairCert,
      cp.cell = C ∧
        checkTransverseCellPairCert I.beta I.alpha I.gamma I.xLo I.tLo I.xHi I.tHi cp = true := by
  rw [checkTransverseCellBatch_eq_all, List.all_eq_true] at h
  intro C hC
  rw [List.mem_map] at hC
  rcases hC with ⟨cp, hcp_mem, rfl⟩
  exact ⟨cp, rfl, h cp hcp_mem⟩

/-- Proof-free `Bool` batch wrapper around `certified_transverse_interval_excludes_all_cells`. -/
theorem certified_transverse_interval_of_batch
    {I : IntervalSpec} (hI : checkIntervalSpecB I = true)
    {cps : List CellPairCert} {tree : CoverTree}
    (hcov : checkCoverTreeB (cps.map CellPairCert.cell) fullParameterDomainBox tree = true)
    (hbatch : checkTransverseCellBatch I cps = true)
    {x : ℝ} (hxLo : (I.xLo : ℝ) ≤ x) (hxHi : x ≤ (I.xHi : ℝ)) :
    TransverseIntervalCertified I cps x := by
  rw [checkIntervalSpecB_eq] at hI
  rw [checkCoverTreeB_eq] at hcov
  exact certified_transverse_interval_excludes_all_cells hI hcov
    (hcells_of_checkTransverseCellBatch hbatch) hxLo hxHi

end TruthMines.ThreeDimDirichletEigenvalueRatios
