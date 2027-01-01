module

public import TruthMines.Results.YangMills4DMassGap.EvenRingDiameter
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContractionBound
public import TruthMines.Core.LinearAlgebra.Unitary
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic

/-! # Hilbert--Schmidt reflection of finite even rings

The intermediate score is the absolute value of a complex trace, not an
ordered complex number or an asserted positive mixed trace. At a balanced
diameter the two reflected rings have real nonnegative scores and the
squared original score is bounded by their product.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.EvenRing

open Matrix
open TruthMines.Core.LinearAlgebra
open scoped Matrix MatrixOrder ComplexOrder BigOperators

variable {I X Y : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℂ

/-- Ordered alternating matrix product. -/
def wordVal (F : X → Mat I) (G : Y → Mat I) (l : List (X×Y)) : Mat I :=
  (l.map fun p=>F p.1*G p.2).prod

@[simp] theorem wordVal_nil (F : X→Mat I) (G : Y→Mat I) :
    wordVal F G []=1 := rfl

@[simp] theorem wordVal_cons (F : X→Mat I) (G : Y→Mat I) (p:X×Y) (l:List (X×Y)) :
    wordVal F G (p::l)=F p.1*G p.2*wordVal F G l := rfl

@[simp] theorem wordVal_append (F : X→Mat I) (G : Y→Mat I) (l k:List (X×Y)) :
    wordVal F G (l++k)=wordVal F G l*wordVal F G k := by
  simp [wordVal,List.prod_append]

theorem wordTrace_rotate (F : X→Mat I) (G : Y→Mat I) (l : List (X×Y)) (j : ℕ) :
    (wordVal F G (l.rotate j)).trace=(wordVal F G l).trace := by
  rw [List.rotate_eq_drop_append_take_mod,wordVal_append,Matrix.trace_mul_comm,
    ← wordVal_append,List.take_append_drop]

/-- The product between two adjacent diameter endpoints, including its
first and last link but not the endpoints themselves. -/
def arcVal (F : X→Mat I) (G : Y→Mat I) (y:Y) (l:List (X×Y)) : Mat I :=
  G y * wordVal F G l

/-- Reflect a link-first arc, reversing its order and taking adjoints
of its individual sites and links. -/
def adjArc (sx:X→X) (sy:Y→Y) (y:Y) : List (X×Y) → Y×List (X×Y)
  | [] => (sy y,[])
  | (x,z)::l =>
    let a := adjArc sx sy z l
    (a.1,a.2++[(sx x,sy y)])

@[simp] theorem adjArc_length (sx:X→X) (sy:Y→Y) (y:Y) (l:List (X×Y)) :
    (adjArc sx sy y l).2.length=l.length := by
  induction l generalizing y with
  | nil => rfl
  | cons p l ih => rcases p with ⟨x,z⟩; simp [adjArc,ih]

variable [DecidableEq X]

def mark (x0:X) (p:X×Y) : Bool := decide (p.1≠x0)

theorem adjArc_count (sx:X→X) (sy:Y→Y) (x0:X)
    (hx:∀x,sx x=x0 ↔ x=x0) (y:Y) (l:List (X×Y)) :
    (adjArc sx sy y l).2.countP (mark x0)=l.countP (mark x0) := by
  induction l generalizing y with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x,z⟩
    by_cases h:x=x0 <;> simp [adjArc,ih,mark,h,hx,Nat.add_comm]

omit [DecidableEq X] in
theorem arcVal_adj (F : X→Mat I) (G : Y→Mat I) (sx:X→X) (sy:Y→Y)
    (hx:∀x,F (sx x)=(F x)ᴴ) (hy:∀y,G (sy y)=(G y)ᴴ) (y:Y) (l:List (X×Y)) :
    arcVal F G (adjArc sx sy y l).1 (adjArc sx sy y l).2=(arcVal F G y l)ᴴ := by
  induction l generalizing y with
  | nil => simp [adjArc,arcVal,hy]
  | cons p l ih =>
    rcases p with ⟨x,z⟩
    simp only [adjArc,arcVal,wordVal_append,wordVal_cons,wordVal_nil,mul_one]
    have he := ih z
    unfold arcVal at he
    rw [← mul_assoc,he]
    simp [hx,hy,Matrix.conjTranspose_mul,mul_assoc]

/-- The marked diameter endpoints become neutral in a reflected ring. -/
def reflectedWord (sx:X→X) (sy:Y→Y) (x0:X) (y:Y) (a:List (X×Y)) : List (X×Y) :=
  let b:=adjArc sx sy y a
  ((x0,y)::a)++((x0,b.1)::b.2)

omit [DecidableEq X] in
theorem reflectedWord_length (sx:X→X) (sy:Y→Y) (x0:X) (y:Y) (a:List (X×Y)) :
    (reflectedWord sx sy x0 y a).length=2*(a.length+1) := by
  simp [reflectedWord]; omega

theorem reflectedWord_count (sx:X→X) (sy:Y→Y) (x0:X)
    (hx:∀x,sx x=x0↔x=x0) (y:Y) (a:List (X×Y)) :
    (reflectedWord sx sy x0 y a).countP (mark x0)=2*a.countP (mark x0) := by
  simp [reflectedWord,mark,adjArc_count sx sy x0 hx]
  omega

omit [DecidableEq X] in
private theorem reflectedWord_trace (F:X→Mat I) (G:Y→Mat I) (sx:X→X) (sy:Y→Y)
    (hx:∀x,F (sx x)=(F x)ᴴ) (hy:∀y,G (sy y)=(G y)ᴴ) (x0:X) (y:Y) (a:List (X×Y)) :
    (wordVal F G (reflectedWord sx sy x0 y a)).trace=
      (F x0 * arcVal F G y a * F x0 * (arcVal F G y a)ᴴ).trace := by
  simp only [reflectedWord,wordVal_append,wordVal_cons]
  rw [show (F x0*G y*wordVal F G a)=F x0*arcVal F G y a by simp [arcVal,mul_assoc],
      show F x0*G (adjArc sx sy y a).1*wordVal F G (adjArc sx sy y a).2 =
        F x0*arcVal F G (adjArc sx sy y a).1 (adjArc sx sy y a).2 by simp [arcVal,mul_assoc],
      arcVal_adj F G sx sy hx hy]
  simp [mul_assoc]

section HilbertSchmidt

open scoped Matrix.Norms.Frobenius

private theorem frobenius_sq_hs (C:Mat I) : ‖C‖^2=hsNormSq C := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt]
  · simp [hsNormSq]
  · positivity

private theorem trace_mul_abs_sq_le (P Q:Mat I) :
    ‖(P*Q).trace‖^2≤hsNormSq P*hsNormSq Q := by
  have h:=TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction.norm_trace_mul_frobenius P Q
  have h' : ‖(P*Q).trace‖^2≤(‖P‖*‖Q‖)^2 := by gcongr
  rw [mul_pow,frobenius_sq_hs,frobenius_sq_hs] at h'
  exact h'

end HilbertSchmidt

omit [DecidableEq I] in
private theorem trace_hs (C:Mat I) : (C*Cᴴ).trace=(hsNormSq C:ℂ) := by
  rw [Matrix.trace_mul_comm,← hsInner,hsInner_self_eq_hsNormSq]

omit [DecidableEq I] in
private theorem reflected_half_trace (B H:Mat I) (hB:Bᴴ=B) :
    ((B*B)*H*(B*B)*Hᴴ).trace=(hsNormSq (B*H*B):ℂ) := by
  rw [← trace_hs]
  simp only [Matrix.conjTranspose_mul,hB]
  calc
    _ = ((B*B*H*B*B*Hᴴ)).trace := by simp [mul_assoc]
    _ = (B*(B*H*B*B*Hᴴ)).trace := by simp [mul_assoc]
    _ = ((B*H*B*B*Hᴴ)*B).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp [mul_assoc]

omit [DecidableEq X] in
/-- One exact reflection cut. Unitaries commute with the local positive
factor but not necessarily with the link factors or with each other.
The two reflected traces dominate the square of the absolute original trace. -/
omit [DecidableEq X] in
theorem reflection_cut_sq (A:Mat I) (hA:A.PosSemidef)
    (U:X→Matrix.unitaryGroup I ℂ) (G:Y→Mat I)
    (x0:X) (hx0: (U x0:Mat I)=1) (sx:X→X) (sy:Y→Y)
    (hx:∀x,(U (sx x):Mat I)=(U x:Mat I)ᴴ)
    (hy:∀y,G (sy y)=(G y)ᴴ)
    (hcomm:∀x,Commute A (U x:Mat I))
    (x z:X) (y w:Y) (a b:List (X×Y)) :
    let F:=fun x=>A*(U x:Mat I)
    ‖(wordVal F G (((x,y)::a)++((z,w)::b))).trace‖^2 ≤
      ‖(wordVal F G (reflectedWord sx sy x0 y a)).trace‖ *
      ‖(wordVal F G (reflectedWord sx sy x0 w b)).trace‖ := by
  dsimp only
  let F:=fun x:X=>A*(U x:Mat I)
  have hF0:F x0=A := by simp [F,hx0]
  have hAh:Aᴴ=A:=hA.isHermitian
  have hF:∀x,F (sx x)=(F x)ᴴ := by
    intro x
    simp only [F,hx,Matrix.conjTranspose_mul,hAh]
    simpa only [Matrix.conjTranspose_mul,hAh] using
      congrArg Matrix.conjTranspose (hcomm x).eq.symm
  let B:=CFC.sqrt A
  have hBA:B*B=A:=CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hBh:Bᴴ=B := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hBc (x:X) : Commute B (U x:Mat I) := by
    change Commute (CFC.sqrt A) (U x:Mat I)
    rw [CFC.sqrt_eq_cfc]
    exact (hcomm x).cfc_nnreal _
  have hBU (x:X) : B*(U x:Mat I)*B=A*(U x:Mat I) := by
    calc
      _ = B*(B*(U x:Mat I)) := by rw [mul_assoc,← (hBc x).eq]
      _ = _ := by rw [← mul_assoc,hBA]
  let H:=arcVal F G y a
  let K:=arcVal F G w b
  let P:Mat I:=(U x:Mat I)*(B*H*B)*(U z:Mat I)
  let Q:Mat I:=B*K*B
  have htrace : (P*Q).trace=(wordVal F G (((x,y)::a)++((z,w)::b))).trace := by
    calc
      _ = (((U x:Mat I)*B*H*B*(U z:Mat I)*B*K)*B).trace := by simp [P,Q,mul_assoc]
      _ = (B*((U x:Mat I)*B*H*B*(U z:Mat I)*B*K)).trace := Matrix.trace_mul_comm _ _
      _ = ((B*(U x:Mat I)*B)*H*(B*(U z:Mat I)*B)*K).trace := by simp [mul_assoc]
      _ = _ := by rw [hBU,hBU]; simp [F,H,K,arcVal,mul_assoc]
  have hP : hsNormSq P=hsNormSq (B*H*B) := by
    dsimp only [P]
    rw [hsNormSq_mul_right_unitary _ (U z).prop,hsNormSq_mul_left_unitary (U x).prop]
  have hR₁ : ‖(wordVal F G (reflectedWord sx sy x0 y a)).trace‖=hsNormSq (B*H*B) := by
    rw [reflectedWord_trace F G sx sy hF hy,hF0]
    change ‖(A*H*A*Hᴴ).trace‖=_
    rw [← hBA,reflected_half_trace B H hBh,
      Complex.norm_real,Real.norm_of_nonneg (hsNormSq_nonneg _)]
  have hR₂ : ‖(wordVal F G (reflectedWord sx sy x0 w b)).trace‖=hsNormSq (B*K*B) := by
    rw [reflectedWord_trace F G sx sy hF hy,hF0]
    change ‖(A*K*A*Kᴴ).trace‖=_
    rw [← hBA,reflected_half_trace B K hBh,
      Complex.norm_real,Real.norm_of_nonneg (hsNormSq_nonneg _)]
  change ‖(wordVal F G (((x,y)::a)++((z,w)::b))).trace‖^2≤_
  rw [← htrace,hR₁,hR₂]
  simpa only [hP,Q] using trace_mul_abs_sq_le P Q

end TruthMines.Results.YangMills4DMassGap.EvenRing
