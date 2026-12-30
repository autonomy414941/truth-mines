/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWave5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKTransportDerivatives5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive

/-- The authentic background and deformation tensors in the six IK
transport equations, with ordered lower derivative slots. -/
inductive IKTransportTag5 : ℕ → Type where
  | L : IKTransportTag5 0
  | dL : IKTransportTag5 1
  | ddL : IKTransportTag5 2
  | R : IKTransportTag5 3
  | dR : IKTransportTag5 4
  | B : IKTransportTag5 1
  | Bd : IKTransportTag5 1
  | P : IKTransportTag5 2
  | dB : IKTransportTag5 2
  | dBd : IKTransportTag5 2
  | dP : IKTransportTag5 3
  | W : IKTransportTag5 3
  | dW : IKTransportTag5 4

/-- A family of actual pointwise mixed tensor fields, indexed by rank. -/
abbrev IKTransportData5 := ∀ {n : ℕ}, IKTransportTag5 n → IKTensor5 n

def nativeIKTransportData5 (g : Sym2Field5) (Z L : VecField5)
    (A : Sym2Field5) (x : Vec5) : IKTransportData5
  | _, .L => fun k _ => L x k
  | _, .dL => fun k i => covDerivVec10_5 g L x (i 0) k
  | _, .ddL => fun k i => covDeriv2Vec10_5 g L x (i 0) (i 1) k
  | _, .R => nativeRiemannTensor5 g x
  | _, .dR => nativeRiemannDerivTensor5 g x
  | _, .B => fun k i => ikDeformB5 g Z A x k (i 0)
  | _, .Bd => fun k i => ikDeformBdot5 g Z L A x k (i 0)
  | _, .P => fun k i => ikCurlP5 g Z A x k (i 0) (i 1)
  | _, .dB => fun k i => covDeriv11_5 g (ikDeformB5 g Z A) x (i 0) k (i 1)
  | _, .dBd => fun k i => covDeriv11_5 g (ikDeformBdot5 g Z L A) x (i 0) k (i 1)
  | _, .dP => fun k i => covDeriv12_5 g (ikCurlP5 g Z A) x (i 0) k (i 1) (i 2)
  | _, .W => fun k i => ikModifiedCurvature5 g Z A x k (i 0) (i 1) (i 2)
  | _, .dW => fun k i => covDeriv13_5 g (ikModifiedCurvature5 g Z A) x (i 0) k (i 1) (i 2) (i 3)

/-- All upper/lower slots are changed by the same invertible basis matrix. -/
def transformIKTransportData5 (F : Matrix (Fin 5) (Fin 5) ℝ)
    (d : IKTransportData5) : IKTransportData5 :=
  fun {_} t => frameTensor F (d t)

/-- Exactly the radial weights of D=rL, r∇L, r∇²L, rBdot and r∇Bdot. -/
def ikTransportFieldWeight5 {n : ℕ} : IKTransportTag5 n → ℕ
  | .L | .dL | .ddL | .Bd | .dBd => 1
  | _ => 0

def scaleIKTransportData5 (r : ℝ) (d : IKTransportData5) : IKTransportData5 :=
  fun {_} t k i => r^(ikTransportFieldWeight5 t) * d t k i

/-- Internal finite tensor-expression syntax. Each contraction carries
proofs that the labels of the contracted and free slots are actual
permutations. Its pointwise evaluation uses the same concrete mixed
components as the geometric equations, not a substitute norm model. -/
inductive IKTransportExpr5 : ℕ → Type where
  | fld {n : ℕ} (t : IKTransportTag5 n) : IKTransportExpr5 n
  | add {n : ℕ} (a b : IKTransportExpr5 n) : IKTransportExpr5 n
  | sub {n : ℕ} (a b : IKTransportExpr5 n) : IKTransportExpr5 n
  | smul {n : ℕ} (s : ℝ) (a : IKTransportExpr5 n) : IKTransportExpr5 n
  | ctr {m n : ℕ} (p : Fin (m+1) → Fin (m+1)) (q : Fin (m+n) → Fin (m+n))
      (hp : Function.Bijective p) (hq : Function.Bijective q)
      (a : IKTransportExpr5 (m+1)) (b : IKTransportExpr5 n) : IKTransportExpr5 (m+n)

namespace IKTransportExpr5

def eval (d : IKTransportData5) {n : ℕ} : IKTransportExpr5 n → IKTensor5 n
  | .fld t => d t
  | .add a b => fun k i => eval d a k i + eval d b k i
  | .sub a b => fun k i => eval d a k i - eval d b k i
  | .smul c a => fun k i => c * eval d a k i
  | .ctr p q _ _ a b => frameLay5 p q (eval d a) (eval d b)

theorem eval_transform (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (d : IKTransportData5) {n : ℕ} (e : IKTransportExpr5 n) :
    frameTensor F (eval d e) = eval (transformIKTransportData5 F d) e := by
  induction e with
  | fld t => rfl
  | add a b ha hb =>
    funext k i
    simp only [eval,frameTensor_add5]
    rw [ha,hb]
  | sub a b ha hb =>
    funext k i
    simp only [eval,frameTensor_sub5]
    rw [ha,hb]
  | smul c a ha =>
    funext k i
    simp only [eval,frameTensor_const_mul5]
    rw [ha]
  | ctr p q hp hq a b ha hb =>
    funext k i
    simp only [eval,frameTensor_lay5 F hF p q hp hq]
    rw [ha,hb]

/-- A homogeneous radial degree is calculated from the actual contraction
tree. Addition/subtraction are homogeneous only when the two degrees agree. -/
def grade {n : ℕ} : IKTransportExpr5 n → Option ℕ
  | .fld t => some (ikTransportFieldWeight5 t)
  | .add a b | .sub a b =>
    if grade a = grade b then grade a else none
  | .smul _ a => grade a
  | .ctr _ _ _ _ a b =>
    match grade a, grade b with
    | some p, some q => some (p+q)
    | _, _ => none

private lemma frameLay_scale5 {m n : ℕ}
    (p : Fin (m+1) → Fin (m+1)) (q : Fin (m+n) → Fin (m+n))
    (T : IKTensor5 (m+1)) (U : IKTensor5 n) (a b : ℝ) (k : Fin 5)
    (i : Fin (m+n) → Fin 5) :
    frameLay5 p q (fun r j => a*T r j) (fun r j => b*U r j) k i =
      (a*b)*frameLay5 p q T U k i := by
  unfold frameLay5 frameContractLayout5
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- Homogeneity proves the radial factor algebra at once, uniformly for
all concrete transport RHS expressions. -/
theorem eval_scale_of_grade (r : ℝ) (d : IKTransportData5)
    {n : ℕ} (e : IKTransportExpr5 n) (p : ℕ) (hp : grade e = some p) :
    eval (scaleIKTransportData5 r d) e = fun k i => r^p*eval d e k i := by
  induction e generalizing p with
  | fld t =>
    simp only [grade, Option.some.injEq] at hp
    subst p
    rfl
  | add a b ha hb =>
    simp only [grade] at hp
    split at hp
    · rename_i he
      have h' : grade b = some p := he.symm.trans hp
      simp only [eval,ha p hp,hb p h']
      funext k i
      ring
    · contradiction
  | sub a b ha hb =>
    simp only [grade] at hp
    split at hp
    · rename_i he
      have h' : grade b = some p := he.symm.trans hp
      simp only [eval,ha p hp,hb p h']
      funext k i
      ring
    · contradiction
  | smul c a ha =>
    simp only [grade] at hp
    simp only [eval,ha p hp]
    funext k i
    ring
  | ctr u v hu hv a b ha hb =>
    cases h₁ : grade a <;> cases h₂ : grade b <;> simp [grade,h₁,h₂] at hp
    rename_i p₁ p₂
    subst p
    funext k i
    simp only [eval,ha p₁ h₁,hb p₂ h₂,frameLay_scale5, pow_add]

/-- Background coefficient bound C and deformation/source bound E. -/
def fieldBound (C E : ℝ) {n : ℕ} : IKTransportTag5 n → ℝ
  | .L | .dL | .ddL | .R | .dR => C
  | _ => E

def bound (C E : ℝ) {n : ℕ} : IKTransportExpr5 n → ℝ
  | .fld t => fieldBound C E t
  | .add a b | .sub a b => bound C E a + bound C E b
  | .smul c a => |c| * bound C E a
  | .ctr _ _ _ _ a b => 5 * bound C E a * bound C E b

theorem bound_nonneg {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    {n : ℕ} (e : IKTransportExpr5 n) : 0 ≤ bound C E e := by
  induction e with
  | fld t => cases t <;> assumption
  | add a b ha hb => exact add_nonneg ha hb
  | sub a b ha hb => exact add_nonneg ha hb
  | smul c a ha => exact mul_nonneg (abs_nonneg _) ha
  | ctr p q hp hq a b ha hb => exact mul_nonneg (mul_nonneg (by norm_num) ha) hb

/-- The finite component estimate is obtained solely from the actual
contractions and the ordinary triangle inequality. -/
theorem eval_abs_le (d : IKTransportData5) {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hd : ∀ {n : ℕ} (t : IKTransportTag5 n) k i, |d t k i| ≤ fieldBound C E t)
    {n : ℕ} (e : IKTransportExpr5 n) :
    ∀ k i, |eval d e k i| ≤ bound C E e := by
  induction e with
  | fld t => exact hd t
  | add a b ha hb =>
    intro k i
    exact (abs_add_le _ _).trans (add_le_add (ha k i) (hb k i))
  | sub a b ha hb =>
    intro k i
    exact (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (eval d a k i) (-eval d b k i) :
      |eval d a k i-eval d b k i| ≤ |eval d a k i|+|eval d b k i|).trans
        (add_le_add (ha k i) (hb k i))
  | smul c a ha =>
    intro k i
    change |c*eval d a k i| ≤ |c| *bound C E a
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha k i) (abs_nonneg _)
  | ctr p q hp hq a b ha hb =>
    intro k i
    exact frameLay_abs_le5 p q (eval d a) (eval d b) k i
      (bound_nonneg hC hE a) ha hb

end IKTransportExpr5

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
