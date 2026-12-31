module

public import TruthMines.Results.FanSubfieldObstruction.NrcSecantChart
public import TruthMines.Results.FanSubfieldObstruction.GlynnMonomialActions

/-!
# All conjugate secants of the normal rational quartic over the 9-element field

Every monic irreducible quadratic is $(x-v)^2-u^2\delta$ for some base-field
$v$ and nonzero $u$. The affine substitution $x=uz+v$ relabels the finite
points of the quartic and fixes infinity. Its symmetric fourth power changes
the five projected coordinates. The height $(x+t)/(x^2+lx+c)$ then becomes
$u^{-1}(z+(t+v)/u)/(z^2-\delta)$. This transports the full Chowdhury kernel.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity
open TruthMines.Core.Combinatorics.VanDerWaerden (allBelow allBelow_spec)

variable {K : Type*} [Field K]

/-- The constant and linear parts of the height from a quadratic denominator. -/
def quadraticDirection (l c : F9) (b : Bool) (i : Fin 10) : F9 :=
  if h : i.val < 9 then
    let x := node ⟨i.val,h⟩
    (if b then 1 else x) / (x^2 + l*x + c)
  else 0

def quadraticHeight (φ : F9 →+* K) (l c : F9) (t : K) (i : Fin 10) : K :=
  φ (quadraticDirection l c false i) + t * φ (quadraticDirection l c true i)

/-- Lift with finite height $(x+t)/(x^2+lx+c)$ and height zero at infinity. -/
def quadraticLift (φ : F9 →+* K) (l c : F9) (t : K) : Fin 11 → Fin 6 → K :=
  Fin.cons (Pi.single 0 1) (fun i =>
    Fin.cons (quadraticHeight φ l c t i) (fun j => φ (base i j)))

private def sample (l c : F9) (b : Bool) : Fin 11 → Fin 6 → F9 :=
  Fin.cons (if b then 0 else Pi.single 0 1) (fun i =>
    Fin.cons (quadraticDirection l c b i) (fun j => if b then 0 else base i j))

private theorem expansion (φ : F9 →+* K) (l c : F9) (t : K) (i : Fin 11) (j : Fin 6) :
    quadraticLift φ l c t i j = φ (sample l c false i j) + t * φ (sample l c true i j) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [quadraticLift,quadraticHeight,sample]

private theorem model (φ : F9 →+* K) (t : K) : quadraticLift φ 0 (-delta) t = lift φ t := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [quadraticLift,quadraticHeight,lift,height,quadraticDirection,direction,sub_eq_add_neg]

private def labelDigit (x : F9) := x.re.val + 3 * x.im.val

private theorem labelDigit_eq_f9ToNat (x : F9) : labelDigit x = f9ToNat x := rfl

private theorem labelDigit_lt (x : F9) : labelDigit x < 9 := f9ToNat_lt x

private theorem labelDigit_f9OfNat (c : Nat) : labelDigit (f9OfNat c) = c % 9 := by
  rw [labelDigit_eq_f9ToNat]
  have h : f9OfNat (f9ToNat (f9OfNat c)) = f9OfNat c := f9OfNat_toNat (f9OfNat c)
  rw [f9OfNat_eq_iff, Nat.mod_eq_of_lt (f9ToNat_lt _)] at h
  exact h

private theorem digit_right : ∀ x, fin9ToF9 (Fin.ofNat 9 (labelDigit x)) = x := by
  intro x
  rw [fin9ToF9_eq_f9OfNat]
  change f9OfNat (f9ToNat x % 9) = x
  rw [f9OfNat_mod, f9OfNat_toNat]

private def labelAt (v u : F9) (i : Fin 11) : Fin 11 :=
  if i = 0 ∨ i = 10 then i else
    let x := node (Fin.ofNat 9 (i.val-1))
    Fin.ofNat 11 (1 + labelDigit ((x-v)/u))

private def scaleAt (u : F9) (i : Fin 11) : F9 :=
  if i = 0 then u else if i = 10 then (u^4)⁻¹ else 1

private def affineChange (v u : F9) : Matrix (Fin 6) (Fin 6) F9 :=
  Matrix.of (Fin.cons (Pi.single 0 u⁻¹) (fun j => Fin.cons 0 (fun k =>
    (j.val.choose k.val : F9) * u^k.val * v^(j.val-k.val))))

private theorem labelAt_apply (v u : F9) (i : Fin 11) (h0 : i ≠ 0) (h10 : i ≠ 10) :
    (labelAt v u i).val = 1 + labelDigit ((node (Fin.ofNat 9 (i.val - 1)) - v) / u) := by
  have hnot : ¬ (i = 0 ∨ i = 10) := fun h => h.elim h0 h10
  simp only [labelAt, hnot, ↓reduceIte]
  have hlt := labelDigit_lt ((node (Fin.ofNat 9 (i.val - 1)) - v) / u)
  change (1 + labelDigit _) % 11 = _
  exact Nat.mod_eq_of_lt (by omega)

private theorem label_left (v u : F9) (hu : u ≠ 0) (i : Fin 11) :
    labelAt (-v/u) u⁻¹ (labelAt v u i) = i := by
  by_cases h : i = 0 ∨ i = 10
  · simp [labelAt, h]
  · push Not at h
    let j := labelAt v u i
    have hjval : j.val = 1 + labelDigit ((node (Fin.ofNat 9 (i.val - 1)) - v) / u) :=
      labelAt_apply v u i h.1 h.2
    have hlt := labelDigit_lt ((node (Fin.ofNat 9 (i.val - 1)) - v) / u)
    have hj0 : j ≠ 0 := fun e => by have := congrArg Fin.val e; omega
    have hj10 : j ≠ 10 := fun e => by have := congrArg Fin.val e; omega
    apply Fin.ext
    rw [labelAt_apply (-v / u) u⁻¹ j hj0 hj10]
    have hsub : j.val - 1 = labelDigit ((node (Fin.ofNat 9 (i.val - 1)) - v) / u) := by omega
    have hnode : node (Fin.ofNat 9 (j.val - 1)) = (node (Fin.ofNat 9 (i.val - 1)) - v) / u := by
      rw [hsub]; exact digit_right _
    rw [hnode]
    have halg : ((node (Fin.ofNat 9 (i.val - 1)) - v) / u - -v / u) / u⁻¹ =
        node (Fin.ofNat 9 (i.val - 1)) := by
      field_simp [hu]
      ring
    rw [halg]
    have hi1 : i.val - 1 < 9 := by
      have h1 : i.val ≠ 0 := fun e => h.1 (Fin.ext e)
      have h2 : i.val ≠ 10 := fun e => h.2 (Fin.ext e)
      omega
    have hdig : labelDigit (node (Fin.ofNat 9 (i.val - 1))) = i.val - 1 := by
      rw [node, fin9ToF9_eq_f9OfNat, labelDigit_f9OfNat]
      change (i.val - 1) % 9 % 9 = i.val - 1
      rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi1]
    rw [hdig]
    have h1 : i.val ≠ 0 := fun e => h.1 (Fin.ext e)
    omega

private theorem label_undo : ∀ v u : F9, u ≠ 0 → ∀ i,
    labelAt (-v/u) u⁻¹ (labelAt v u i) = i ∧ labelAt v u (labelAt (-v/u) u⁻¹ i) = i := by
  intro v u hu i
  refine ⟨label_left v u hu i, ?_⟩
  have h := label_left (-v / u) u⁻¹ (inv_ne_zero hu) i
  have hv : -(-v / u) / u⁻¹ = v := by field_simp [hu]
  have hu' : (u⁻¹)⁻¹ = u := inv_inv u
  rwa [hv, hu'] at h

private def perm (v u : F9) (hu : u ≠ 0) : Equiv.Perm (Fin 11) where
  toFun := labelAt v u
  invFun := labelAt (-v/u) u⁻¹
  left_inv i := (label_undo v u hu i).1
  right_inv i := (label_undo v u hu i).2

private def f9PowCS (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => f9Mul (f9PowCS a n) a

private theorem f9OfNat_powCS (a n : Nat) : f9OfNat a ^ n = f9OfNat (f9PowCS a n) := by
  induction n with
  | zero => exact f9OfNat_one.symm
  | succ n ih => rw [pow_succ, ih, f9OfNat_mul]; rfl

private theorem natCast_eq_f9OfNat (n : Nat) : (n : F9) = f9OfNat (n % 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih, ← f9OfNat_one, f9OfNat_add, f9OfNat_eq_iff]
    simp only [f9Add]
    omega

private def affineChangeCode (v u j k : Nat) : Nat :=
  if j == 0 then
    if k == 0 then f9Inv u else 0
  else if k == 0 then
    0
  else
    let j' := j - 1
    let k' := k - 1
    f9Mul (f9Mul (j'.choose k' % 3) (f9PowCS u k')) (f9PowCS v (j' - k'))

private theorem affineChange_eq_f9OfNat (v u : F9) (j k : Fin 6) :
    affineChange v u j k = f9OfNat (affineChangeCode (f9ToNat v) (f9ToNat u) j.val k.val) := by
  have hv : v = f9OfNat (f9ToNat v) := (f9OfNat_toNat v).symm
  have hu : u = f9OfNat (f9ToNat u) := (f9OfNat_toNat u).symm
  cases j using Fin.cases with
  | zero =>
    cases k using Fin.cases with
    | zero =>
      simp only [affineChange, affineChangeCode, Matrix.of_apply, Fin.cons_zero, Pi.single_eq_same,
        Fin.val_zero, beq_self_eq_true, ↓reduceIte]
      conv_lhs => rw [hu, f9OfNat_inv]
    | succ k =>
      simp only [affineChange, affineChangeCode, Matrix.of_apply, Fin.cons_zero, Fin.val_zero,
        Fin.val_succ, beq_self_eq_true, ↓reduceIte, Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
      have hne : (k.val + 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, f9OfNat_zero]
  | succ j =>
    have hj : (j.val + 1 == 0) = false := beq_false_of_ne (by omega)
    cases k using Fin.cases with
    | zero =>
      simp only [affineChange, affineChangeCode, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero,
        Fin.val_succ, Fin.val_zero, hj, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, f9OfNat_zero]
    | succ k =>
      have hk : (k.val + 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [affineChange, affineChangeCode, Matrix.of_apply, Fin.cons_succ, Fin.val_succ,
        hj, hk, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      conv_lhs => rw [hv, hu, natCast_eq_f9OfNat, f9OfNat_powCS, f9OfNat_powCS, f9OfNat_mul, f9OfNat_mul]

private def checkChangeUndo : Bool :=
  allRange 0 9 fun v => allRange 1 8 fun u =>
    let v' := f9Mul (f9Neg v) (f9Inv u)
    let u' := f9Inv u
    allBelow (fun j => allBelow (fun k =>
      f9SumAux (fun m => f9Mul (affineChangeCode v' u' j m) (affineChangeCode v u m k)) 6 ==
        (if j == k then 1 else 0)) 6) 6

private theorem checkChangeUndo_ok : checkChangeUndo = true := rfl

private theorem f9ToNat_f9OfNat (c : Nat) : f9ToNat (f9OfNat c) = c % 9 :=
  labelDigit_f9OfNat c

private theorem f9Mul_lt9 (a b : Nat) : f9Mul a b < 9 := by
  simp only [f9Mul]; omega

private theorem f9Inv_lt9 (a : Nat) : f9Inv a < 9 := by
  simp only [f9Inv]; omega

private theorem change_undo : ∀ v u : F9, u ≠ 0 →
    affineChange (-v/u) u⁻¹ * affineChange v u = 1 := by
  intro v u hu
  have hu0 : f9ToNat u ≠ 0 := by
    intro h
    apply hu
    rw [← f9OfNat_toNat u, h, f9OfNat_zero]
  have hult : f9ToNat u < 9 := f9ToNat_lt u
  have hv' : f9ToNat (-v / u) = f9Mul (f9Neg (f9ToNat v)) (f9Inv (f9ToNat u)) := by
    conv_lhs => rw [div_eq_mul_inv, ← f9OfNat_toNat v, ← f9OfNat_toNat u, f9OfNat_neg,
      f9OfNat_inv, f9OfNat_mul, f9ToNat_f9OfNat, Nat.mod_eq_of_lt (f9Mul_lt9 _ _)]
  have hu' : f9ToNat u⁻¹ = f9Inv (f9ToNat u) := by
    conv_lhs => rw [← f9OfNat_toNat u, f9OfNat_inv, f9ToNat_f9OfNat, Nat.mod_eq_of_lt (f9Inv_lt9 _)]
  have h1 := allRange_sound checkChangeUndo_ok (f9ToNat v) (f9ToNat_lt v)
  rw [Nat.zero_add] at h1
  have h2 := allRange_sound h1 (f9ToNat u - 1) (by omega)
  have hadd : 1 + (f9ToNat u - 1) = f9ToNat u := by omega
  rw [hadd] at h2
  apply Matrix.ext
  intro j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ m : Fin 6, affineChange (-v / u) u⁻¹ j m * affineChange v u m k) =
      f9OfNat (f9SumAux (fun m => f9Mul
        (affineChangeCode (f9Mul (f9Neg (f9ToNat v)) (f9Inv (f9ToNat u))) (f9Inv (f9ToNat u)) j.val m)
        (affineChangeCode (f9ToNat v) (f9ToNat u) m k.val)) 6) := by
    refine f9OfNat_sum_fin _ _ fun m => ?_
    rw [affineChange_eq_f9OfNat, affineChange_eq_f9OfNat, hv', hu', f9OfNat_mul]
  have hAffineChangeJ := allBelow_spec h2 j.isLt
  have hcB := allBelow_spec hAffineChangeJ k.isLt
  have hc := beq_iff_eq.mp hcB
  rw [hsum, hc]
  by_cases hjk : j = k
  · subst hjk
    simp [f9OfNat_one]
  · have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    simp [hjk, hne, f9OfNat_zero]

private theorem scales : ∀ u : F9, u ≠ 0 → ∀ i, scaleAt u i ≠ 0 := by
  intro u hu i
  unfold scaleAt
  split_ifs
  · exact hu
  · exact inv_ne_zero (pow_ne_zero 4 hu)
  · exact one_ne_zero

private def pushSample (v u : F9) (b : Bool) (i : Fin 11) (j : Fin 6) : F9 :=
  scaleAt u i * (affineChange v u).mulVec (sample 0 (-delta) b (labelAt v u i)) j

private def baseCodeCS (u j : Nat) : Nat :=
  if u < 9 then f9PowCS u j else if j == 4 then 1 else 0

private def qdirCodeCS (l c : Nat) (b : Bool) (i : Nat) : Nat :=
  if i < 9 then
    f9Mul (if b then 1 else i) (f9Inv (f9Add (f9Add (f9Mul i i) (f9Mul l i)) c))
  else 0

private def sampleCodeCS (l c : Nat) (b : Bool) (i j : Nat) : Nat :=
  if i == 0 then
    if b then 0 else if j == 0 then 1 else 0
  else if j == 0 then
    qdirCodeCS l c b (i - 1)
  else if b then 0 else baseCodeCS (i - 1) (j - 1)

private def labelAtCode (v u i : Nat) : Nat :=
  if i == 0 || i == 10 then i
  else 1 + f9Mul (f9Sub (i - 1) v) (f9Inv u)

private def scaleAtCode (u i : Nat) : Nat :=
  if i == 0 then u else if i == 10 then f9Inv (f9PowCS u 4) else 1

private def pushSampleCode (v u : Nat) (b : Bool) (i j : Nat) : Nat :=
  let li := labelAtCode v u i
  f9Mul (scaleAtCode u i)
    (f9SumAux (fun k => f9Mul (affineChangeCode v u j k) (sampleCodeCS 0 (f9Neg 4) b li k)) 6)

private def checkSamplesV (v : Nat) : Bool :=
  allRange 1 8 fun u =>
    let l := f9Mul (f9Neg 2) v
    let c := f9Sub (f9Mul v v) (f9Mul (f9Mul u u) 4)
    let vu := f9Mul v (f9Inv u)
    let iu := f9Inv u
    allBelow (fun i => allBelow (fun j =>
      let pf := pushSampleCode v u false i j
      let pt := pushSampleCode v u true i j
      (sampleCodeCS l c false i j == f9Add pf (f9Mul vu pt)) &&
      (sampleCodeCS l c true i j == f9Mul pt iu)) 6) 11

private theorem checkSamplesV_0 : checkSamplesV 0 = true := rfl
private theorem checkSamplesV_1 : checkSamplesV 1 = true := rfl
private theorem checkSamplesV_2 : checkSamplesV 2 = true := rfl
private theorem checkSamplesV_3 : checkSamplesV 3 = true := rfl
private theorem checkSamplesV_4 : checkSamplesV 4 = true := rfl
private theorem checkSamplesV_5 : checkSamplesV 5 = true := rfl
private theorem checkSamplesV_6 : checkSamplesV 6 = true := rfl
private theorem checkSamplesV_7 : checkSamplesV 7 = true := rfl
private theorem checkSamplesV_8 : checkSamplesV 8 = true := rfl

private theorem base_eq_baseCodeCS (u : Fin 10) (j : Fin 5) :
    base u j = f9OfNat (baseCodeCS u.val j.val) := by
  by_cases hu : u.val < 9
  · have h1 : base u j = node ⟨u.val, hu⟩ ^ j.val := by
      simp only [base, hu, ↓reduceDIte]
      fin_cases j <;> simp [pow_zero, pow_one, sq]
    rw [h1]
    simp only [baseCodeCS, hu, ↓reduceIte, node, fin9ToF9_eq_f9OfNat, f9OfNat_powCS]
  · simp only [base, baseCodeCS, hu, ↓reduceDIte, ↓reduceIte]
    fin_cases j <;> rfl

private theorem sample_eq_f9OfNat (l c : F9) (b : Bool) (i : Fin 11) (j : Fin 6) :
    sample l c b i j = f9OfNat (sampleCodeCS (f9ToNat l) (f9ToNat c) b i.val j.val) := by
  have hl : l = f9OfNat (f9ToNat l) := (f9OfNat_toNat l).symm
  have hc : c = f9OfNat (f9ToNat c) := (f9OfNat_toNat c).symm
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      cases b <;> simp [sample, sampleCodeCS, f9OfNat_zero, f9OfNat_one]
    | succ j =>
      have hj : (j.val + 1 == 0) = false := beq_false_of_ne (by omega)
      cases b
      · simp [sample, sampleCodeCS, hj, f9OfNat_zero]
      · simp [sample, sampleCodeCS, f9OfNat_zero]
  | succ i =>
    have hi : (i.val + 1 == 0) = false := beq_false_of_ne (by omega)
    cases j using Fin.cases with
    | zero =>
      simp only [sample, sampleCodeCS, Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero,
        hi, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Nat.add_sub_cancel]
      by_cases hi9 : i.val < 9
      · simp only [quadraticDirection, qdirCodeCS, hi9, ↓reduceDIte, ↓reduceIte, div_eq_mul_inv, sq]
        conv_lhs => rw [hl, hc]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, node, fin9ToF9_eq_f9OfNat,
            f9OfNat_mul, f9OfNat_add, f9OfNat_inv]
        · simp only [↓reduceIte, node, fin9ToF9_eq_f9OfNat, f9OfNat_mul, f9OfNat_add, f9OfNat_inv]
          rw [← f9OfNat_one, f9OfNat_mul]
      · simp only [quadraticDirection, qdirCodeCS, hi9, ↓reduceDIte, ↓reduceIte, f9OfNat_zero]
    | succ j =>
      have hj : (j.val + 1 == 0) = false := beq_false_of_ne (by omega)
      simp only [sample, sampleCodeCS, Fin.cons_succ, Fin.val_succ, hi, hj, Bool.false_eq_true,
        ↓reduceIte, Nat.add_sub_cancel]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, base_eq_baseCodeCS]
      · simp only [↓reduceIte, f9OfNat_zero]

private theorem labelAt_val_eq (v u : F9) (i : Fin 11) :
    (labelAt v u i).val = labelAtCode (f9ToNat v) (f9ToNat u) i.val := by
  by_cases h : i = 0 ∨ i = 10
  · have hb : (i.val == 0 || i.val == 10) = true := by
      rcases h with rfl | rfl <;> rfl
    simp only [labelAt, labelAtCode, h, hb, ↓reduceIte]
  · push Not at h
    have hi0 : i.val ≠ 0 := fun e => h.1 (Fin.ext e)
    have hi10 : i.val ≠ 10 := fun e => h.2 (Fin.ext e)
    have hb : (i.val == 0 || i.val == 10) = false := by
      simp [beq_false_of_ne hi0, beq_false_of_ne hi10]
    rw [labelAt_apply v u i h.1 h.2]
    simp only [labelAtCode, hb, Bool.false_eq_true, ↓reduceIte]
    have hlt : i.val - 1 < 9 := by omega
    have hnode : node (Fin.ofNat 9 (i.val - 1)) = f9OfNat (i.val - 1) := by
      rw [node, fin9ToF9_eq_f9OfNat]
      change f9OfNat ((i.val - 1) % 9) = _
      rw [Nat.mod_eq_of_lt hlt]
    conv_lhs => rw [hnode, ← f9OfNat_toNat v, ← f9OfNat_toNat u, div_eq_mul_inv, f9OfNat_sub,
      f9OfNat_inv, f9OfNat_mul, labelDigit_f9OfNat, Nat.mod_eq_of_lt (f9Mul_lt9 _ _)]

private theorem scaleAt_eq_f9OfNat (u : F9) (i : Fin 11) :
    scaleAt u i = f9OfNat (scaleAtCode (f9ToNat u) i.val) := by
  have hu : u = f9OfNat (f9ToNat u) := (f9OfNat_toNat u).symm
  by_cases h0 : i = 0
  · subst h0
    simp only [scaleAt, scaleAtCode, ↓reduceIte, Fin.val_zero, beq_self_eq_true]
    exact hu
  · have h0b : (i.val == 0) = false := beq_false_of_ne (fun e => h0 (Fin.ext e))
    by_cases h10 : i = 10
    · subst h10
      simp only [scaleAt, scaleAtCode, h0, h0b, Bool.false_eq_true, ↓reduceIte]
      change (u ^ 4)⁻¹ = f9OfNat (f9Inv (f9PowCS (f9ToNat u) 4))
      conv_lhs => rw [hu, f9OfNat_powCS, f9OfNat_inv]
    · have h10b : (i.val == 10) = false := beq_false_of_ne (fun e => h10 (Fin.ext e))
      simp only [scaleAt, scaleAtCode, h0, h10, h0b, h10b, Bool.false_eq_true, ↓reduceIte, f9OfNat_one]

private theorem pushSample_eq_f9OfNat (v u : F9) (b : Bool) (i : Fin 11) (j : Fin 6) :
    pushSample v u b i j = f9OfNat (pushSampleCode (f9ToNat v) (f9ToNat u) b i.val j.val) := by
  unfold pushSample pushSampleCode
  rw [scaleAt_eq_f9OfNat]
  have h0 : f9ToNat (0 : F9) = 0 := rfl
  have hd : f9ToNat (-delta) = f9Neg 4 := rfl
  have hmv : (affineChange v u).mulVec (sample 0 (-delta) b (labelAt v u i)) j =
      f9OfNat (f9SumAux (fun k => f9Mul (affineChangeCode (f9ToNat v) (f9ToNat u) j.val k)
        (sampleCodeCS 0 (f9Neg 4) b (labelAtCode (f9ToNat v) (f9ToNat u) i.val) k)) 6) := by
    change (∑ k : Fin 6, affineChange v u j k * sample 0 (-delta) b (labelAt v u i) k) = _
    refine f9OfNat_sum_fin _ _ fun k => ?_
    rw [affineChange_eq_f9OfNat, sample_eq_f9OfNat, h0, hd, labelAt_val_eq, f9OfNat_mul]
  rw [hmv, f9OfNat_mul]

private theorem samples : ∀ v u : F9, u ≠ 0 → ∀ i j,
    sample (-2*v) (v^2-u^2*delta) false i j =
      pushSample v u false i j + v/u * pushSample v u true i j ∧
    sample (-2*v) (v^2-u^2*delta) true i j = (pushSample v u true i j)/u := by
  intro v u hu i j
  have hu0 : f9ToNat u ≠ 0 := by
    intro h; apply hu; rw [← f9OfNat_toNat u, h, f9OfNat_zero]
  have hvlt : f9ToNat v < 9 := f9ToNat_lt v
  have hult : f9ToNat u < 9 := f9ToNat_lt u
  have hcheckV : checkSamplesV (f9ToNat v) = true := by
    have hfin : (⟨f9ToNat v, hvlt⟩ : Fin 9).val = f9ToNat v := rfl
    rw [← hfin]
    generalize (⟨f9ToNat v, hvlt⟩ : Fin 9) = k
    fin_cases k
    · exact checkSamplesV_0
    · exact checkSamplesV_1
    · exact checkSamplesV_2
    · exact checkSamplesV_3
    · exact checkSamplesV_4
    · exact checkSamplesV_5
    · exact checkSamplesV_6
    · exact checkSamplesV_7
    · exact checkSamplesV_8
  have hu1 := allRange_sound hcheckV (f9ToNat u - 1) (by omega)
  have hadd : 1 + (f9ToNat u - 1) = f9ToNat u := by omega
  rw [hadd] at hu1
  have hSamplesI := allBelow_spec hu1 i.isLt
  have hij := allBelow_spec hSamplesI j.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at hij
  have hl : f9ToNat (-2 * v) = f9Mul (f9Neg 2) (f9ToNat v) := by
    have h2 : (2 : F9) = f9OfNat 2 := rfl
    conv_lhs => rw [← f9OfNat_toNat v, h2, f9OfNat_neg, f9OfNat_mul, f9ToNat_f9OfNat,
      Nat.mod_eq_of_lt (f9Mul_lt9 _ _)]
  have hc : f9ToNat (v ^ 2 - u ^ 2 * delta) =
      f9Sub (f9Mul (f9ToNat v) (f9ToNat v)) (f9Mul (f9Mul (f9ToNat u) (f9ToNat u)) 4) := by
    have hdel : delta = f9OfNat 4 := rfl
    have hlt9 : f9Sub (f9Mul (f9ToNat v) (f9ToNat v))
        (f9Mul (f9Mul (f9ToNat u) (f9ToNat u)) 4) < 9 := by
      simp only [f9Sub, f9Add]; omega
    conv_lhs => rw [← f9OfNat_toNat v, ← f9OfNat_toNat u, hdel, sq, sq, f9OfNat_mul, f9OfNat_mul,
      f9OfNat_mul, f9OfNat_sub, f9ToNat_f9OfNat, Nat.mod_eq_of_lt hlt9]
  refine ⟨?_, ?_⟩
  · rw [sample_eq_f9OfNat, pushSample_eq_f9OfNat, pushSample_eq_f9OfNat, hl, hc]
    have hvu : v / u = f9OfNat (f9Mul (f9ToNat v) (f9Inv (f9ToNat u))) := by
      conv_lhs => rw [div_eq_mul_inv, ← f9OfNat_toNat v, ← f9OfNat_toNat u, f9OfNat_inv, f9OfNat_mul]
    rw [hvu, f9OfNat_mul, f9OfNat_add, hij.1]
  · rw [sample_eq_f9OfNat, pushSample_eq_f9OfNat, hl, hc]
    have hiu : u⁻¹ = f9OfNat (f9Inv (f9ToNat u)) := by
      conv_lhs => rw [← f9OfNat_toNat u, f9OfNat_inv]
    rw [div_eq_mul_inv, hiu, f9OfNat_mul, hij.2]

private theorem nonsquare_eq_sq_mul_delta :
    ∀ d : F9, (∀ y : F9, y ^ 2 ≠ d) → ∃ u : F9, u ≠ 0 ∧ d = u ^ 2 * delta := by
  decide

/-- Every monic quadratic over the base field without a rational root lies in the
affine orbit of the chosen nonsplit quadratic. -/
theorem quadratic_normal_form : ∀ l c : F9, (∀ x : F9, x^2 + l*x + c ≠ 0) →
    ∃ v u : F9, u ≠ 0 ∧ l = -2*v ∧ c = v^2-u^2*delta := by
  intro l c hq
  have h3 : (3 : F9) = 0 := by decide
  have hns : ∀ y : F9, y ^ 2 ≠ l ^ 2 - c := by
    intro y hy
    apply hq (y + l)
    linear_combination hy + y * l * h3 + l ^ 2 * h3
  obtain ⟨u, hu, hd⟩ := nonsquare_eq_sq_mul_delta (l ^ 2 - c) hns
  refine ⟨l, u, hu, ?_, ?_⟩
  · linear_combination l * h3
  · linear_combination -hd

/-- The rational change of parameter transports the full parent kernel over every
extension field, simultaneously for every conjugate pair of poles. -/
theorem quadratic_transport (φ : F9 →+* K) (v u : F9) (hu : u ≠ 0) (t : K) :
    (IsArc (quadraticLift φ (-2*v) (v^2-u^2*delta) t) ↔ IsArc (lift φ ((t+φ v)/φ u))) ∧
    (LiesOnNRC (quadraticLift φ (-2*v) (v^2-u^2*delta) t) ↔ LiesOnNRC (lift φ ((t+φ v)/φ u))) ∧
    (DegreeTwoDeficientArc (quadraticLift φ (-2*v) (v^2-u^2*delta) t) ↔
      DegreeTwoDeficientArc (lift φ ((t+φ v)/φ u))) := by
  let P := (affineChange v u).map φ
  let S := fun i => φ (scaleAt u i)
  have hP : P.det ≠ 0 := (RingHom.map_det φ (affineChange v u)) ▸
    (map_ne_zero φ).mpr (Matrix.det_ne_zero_of_left_inverse (change_undo v u hu))
  have hs (i) : S i ≠ 0 := (map_ne_zero φ).mpr (scales u hu i)
  let z := (t+φ v)/φ u
  have config : quadraticLift φ (-2*v) (v^2-u^2*delta) t =
      fun i => S i • P.mulVec (lift φ z (perm v u hu i)) := by
    funext i j
    rw [expansion, (samples v u hu i j).1, (samples v u hu i j).2, ← model]
    simp only [map_add, map_mul, map_div₀]
    change _ = φ (scaleAt u i) * ∑ k, φ (affineChange v u j k) *
      quadraticLift φ 0 (-delta) z (labelAt v u i) k
    simp only [expansion, mul_add, sum_add_distrib]
    have sep (b : Bool) : φ (pushSample v u b i j) =
        φ (scaleAt u i) * ∑ k, φ (affineChange v u j k) *
          φ (sample 0 (-delta) b (labelAt v u i) k) := by
      simp [pushSample,Matrix.mulVec,dotProduct]
    rw [sep,sep]
    simp only [mul_left_comm (φ (affineChange v u j _)) z, ← mul_sum]
    dsimp [z]
    ring
  rw [config]
  refine ⟨?_, ?_, degreeTwoDeficientArc_monomial_iff _ (perm v u hu) P S hP hs⟩
  · rw [isArc_transform_iff hP hs]
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using isArc_comp_equiv h (perm v u hu).symm
    · exact fun h => isArc_comp_equiv h (perm v u hu)
  · rw [liesOnNRC_transform_iff hP hs]
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using liesOnNRC_comp_equiv h (perm v u hu).symm
    · exact fun h => liesOnNRC_comp_equiv h (perm v u hu)

end TruthMines.FanSubfieldObstruction.NrcSecant
