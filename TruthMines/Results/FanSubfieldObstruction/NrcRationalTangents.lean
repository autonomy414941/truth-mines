module

public import TruthMines.Results.FanSubfieldObstruction.NrcTangentRigidity
public import TruthMines.Results.FanSubfieldObstruction.GlynnMonomialActions

/-!
# Rigidity of all ten rational-tangent lines over every extension of `GF(9)`

For each of the ten points `p` of the projective line over `GF(9)`, the
rational-tangent pencil `rationalTangentHeight φ p t` fixes nine points on a
10-point normal rational quintic through the projection center and varies the
height `t` at `p`. Inversion-translation monomial symmetries in `PGL(2, 9)`
transport each of the nine affine double-pole lines onto the infinity model
line `tangentLift φ t`, establishing parent Chowdhury rigidity across the
entire rational-tangent stratum over every extension field.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

/-- Base-field constant and parameter height directions for each of the ten
double-pole points on `ℙ¹(GF(9))`. -/
def rationalTangentDirection (p : Fin 10) (which : Bool) (u : Fin 10) : F9 :=
  if hp : p.val < 9 then
    let a := node ⟨p.val, hp⟩
    if which then
      if u = p then 1 else 0
    else
      if hu : u.val < 9 then
        let x := node ⟨u.val, hu⟩
        if x = a then 0 else (x - a)⁻¹
      else 0
  else
    tangentDirection which u

/-- Base-field apolar vector annihilating the Hankel matrix of `rationalTangentDirection p`. -/
def rationalTangentApolar (p : Fin 10) : Fin 3 → F9 :=
  if hp : p.val < 9 then
    let a := node ⟨p.val, hp⟩
    ![a ^ 2, -2 * a, 1]
  else
    ![1, 0, 0]

variable {K : Type*} [Field K]

/-- Rational-tangent height function centered at `p : Fin 10` with parameter `t : K`. -/
def rationalTangentHeight (φ : F9 →+* K) (p : Fin 10) (t : K) (u : Fin 10) : K :=
  φ (rationalTangentDirection p false u) + t * φ (rationalTangentDirection p true u)

/-- Full 11-point lift along the rational-tangent line at `p : Fin 10`. -/
def rationalTangentLift (φ : F9 →+* K) (p : Fin 10) (t : K) : Fin 11 → Fin 6 → K :=
  normalLift φ (rationalTangentHeight φ p t)

private def tangentSample (p : Fin 10) (b : Bool) : Fin 11 → Fin 6 → F9 :=
  Fin.cons (if b then 0 else Pi.single 0 1) (fun u =>
    Fin.cons (rationalTangentDirection p b u) (fun j => if b then 0 else base u j))

private theorem tangent_expansion (φ : F9 →+* K) (p : Fin 10) (t : K) (i : Fin 11) (j : Fin 6) :
    rationalTangentLift φ p t i j =
      φ (tangentSample p false i j) + t * φ (tangentSample p true i j) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [rationalTangentLift, normalLift, rationalTangentHeight, tangentSample]

private theorem infinity_model (φ : F9 →+* K) (t : K) :
    rationalTangentLift φ 9 t = tangentLift φ t := by
  rfl

private def labelDigit (x : F9) : Nat := x.re.val + 3 * x.im.val

private def permLabel (a : F9) (i : Fin 11) : Fin 11 :=
  if i = 0 then 0
  else if i = 10 then 1
  else
    let x := node (Fin.ofNat 9 (i.val - 1))
    if x = a then 10 else Fin.ofNat 11 (1 + labelDigit (x - a)⁻¹)

private def permInv (a : F9) (i : Fin 11) : Fin 11 :=
  if i = 0 then 0
  else if i = 10 then Fin.ofNat 11 (1 + labelDigit a)
  else if i = 1 then 10
  else
    let z := node (Fin.ofNat 9 (i.val - 1))
    Fin.ofNat 11 (1 + labelDigit (a + z⁻¹))

private def pointScale (a : F9) (i : Fin 11) : F9 :=
  if i = 0 ∨ i = 10 then 1
  else
    let x := node (Fin.ofNat 9 (i.val - 1))
    if x = a then 1 else (x - a) ^ 4

private def coordChange (a : F9) : Matrix (Fin 6) (Fin 6) F9 :=
  Matrix.of (Fin.cons (Pi.single 0 1) (fun j => Fin.cons 0 (fun m =>
    let k := 4 - m.val
    if k ≤ j.val then (j.val.choose k : F9) * a ^ (j.val - k) else 0)))

private def coordChangeInv (a : F9) : Matrix (Fin 6) (Fin 6) F9 :=
  Matrix.of (Fin.cons (Pi.single 0 1) (fun m => Fin.cons 0 (fun r =>
    let k := 4 - m.val
    if r.val ≤ k then (k.choose r.val : F9) * (-a) ^ (k - r.val) else 0)))

private theorem labelDigit_lt (x : F9) : labelDigit x < 9 := by
  revert x; decide

private theorem node_labelDigit (x : F9) : node ⟨labelDigit x, labelDigit_lt x⟩ = x := by
  revert x; decide

private theorem node_eq_iff (u v : Fin 9) : node u = node v ↔ u = v := by
  revert u v; decide

private theorem perm_undo : ∀ (p : Fin 9) (i : Fin 11),
    let a := node p
    permInv a (permLabel a i) = i ∧ permLabel a (permInv a i) = i := by
  intro p
  fin_cases p <;> decide

private def tangentPerm (p : Fin 9) : Equiv.Perm (Fin 11) where
  toFun := permLabel (node p)
  invFun := permInv (node p)
  left_inv i := (perm_undo p i).1
  right_inv i := (perm_undo p i).2

private theorem coordChangeInv_mulVec (a : F9) (v : Fin 6 → F9) :
    (coordChangeInv a).mulVec v 0 = v 0 ∧
    (coordChangeInv a).mulVec v 1 =
      (-a) ^ 4 * v 1 + 4 * (-a) ^ 3 * v 2 + 6 * (-a) ^ 2 * v 3 + 4 * (-a) * v 4 + v 5 ∧
    (coordChangeInv a).mulVec v 2 =
      (-a) ^ 3 * v 1 + 3 * (-a) ^ 2 * v 2 + 3 * (-a) * v 3 + v 4 ∧
    (coordChangeInv a).mulVec v 3 = (-a) ^ 2 * v 1 + 2 * (-a) * v 2 + v 3 ∧
    (coordChangeInv a).mulVec v 4 = (-a) * v 1 + v 2 ∧
    (coordChangeInv a).mulVec v 5 = v 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (1 : F9) * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4 + 0 * v 5 = _
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + ((1 : F9) * (-a) ^ 4) * v 1 + ((4 : F9) * (-a) ^ 3) * v 2 +
      ((6 : F9) * (-a) ^ 2) * v 3 + ((4 : F9) * (-a) ^ 1) * v 4 + ((1 : F9) * (-a) ^ 0) * v 5 = _
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + ((1 : F9) * (-a) ^ 3) * v 1 + ((3 : F9) * (-a) ^ 2) * v 2 +
      ((3 : F9) * (-a) ^ 1) * v 3 + ((1 : F9) * (-a) ^ 0) * v 4 + 0 * v 5 = _
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + ((1 : F9) * (-a) ^ 2) * v 1 + ((2 : F9) * (-a) ^ 1) * v 2 +
      ((1 : F9) * (-a) ^ 0) * v 3 + 0 * v 4 + 0 * v 5 = _
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + ((1 : F9) * (-a) ^ 1) * v 1 + ((1 : F9) * (-a) ^ 0) * v 2 +
      0 * v 3 + 0 * v 4 + 0 * v 5 = _
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + ((1 : F9) * (-a) ^ 0) * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4 + 0 * v 5 = _
    ring

private theorem coordChange_mulVec (a : F9) (v : Fin 6 → F9) :
    (coordChange a).mulVec v 0 = v 0 ∧
    (coordChange a).mulVec v 1 = v 5 ∧
    (coordChange a).mulVec v 2 = a * v 5 + v 4 ∧
    (coordChange a).mulVec v 3 = a ^ 2 * v 5 + 2 * a * v 4 + v 3 ∧
    (coordChange a).mulVec v 4 = a ^ 3 * v 5 + 3 * a ^ 2 * v 4 + 3 * a * v 3 + v 2 ∧
    (coordChange a).mulVec v 5 = a ^ 4 * v 5 + 4 * a ^ 3 * v 4 + 6 * a ^ 2 * v 3 + 4 * a * v 2 + v 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (1 : F9) * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4 + 0 * v 5 = v 0
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + 0 * v 4 + ((1 : F9) * a ^ 0) * v 5 = v 5
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 + ((1 : F9) * a ^ 0) * v 4 + ((1 : F9) * a ^ 1) * v 5 = _
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + 0 * v 1 + 0 * v 2 + ((1 : F9) * a ^ 0) * v 3 + ((2 : F9) * a ^ 1) * v 4 + ((1 : F9) * a ^ 2) * v 5 = _
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + 0 * v 1 + ((1 : F9) * a ^ 0) * v 2 + ((3 : F9) * a ^ 1) * v 3 + ((3 : F9) * a ^ 2) * v 4 + ((1 : F9) * a ^ 3) * v 5 = _
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change (0 : F9) * v 0 + ((1 : F9) * a ^ 0) * v 1 + ((4 : F9) * a ^ 1) * v 2 + ((6 : F9) * a ^ 2) * v 3 + ((4 : F9) * a ^ 3) * v 4 + ((1 : F9) * a ^ 4) * v 5 = _
    ring

private theorem fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ j : Fin 6, P j := by
  rintro ⟨j, hj⟩
  match j, hj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | _ + 6, h => omega

private theorem coordChange_undo : ∀ p : Fin 9,
    coordChangeInv (node p) * coordChange (node p) = 1 := by
  intro p
  set a := node p
  apply Matrix.ext
  intro i j
  have hmul : (coordChangeInv a * coordChange a) i j =
      (coordChangeInv a).mulVec ((coordChange a).mulVec (Pi.single j (1 : F9))) i := by
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec_single]
  rw [hmul]
  clear hmul
  have h1 := coordChangeInv_mulVec a ((coordChange a).mulVec (Pi.single j (1 : F9)))
  have h2 := coordChange_mulVec a (Pi.single j (1 : F9))
  revert i
  refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_
  · rw [h1.1, h2.1]; fin_cases j <;> simp [Matrix.one_apply]
  · rw [h1.2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2]
    fin_cases j <;> simp [Matrix.one_apply] <;> ring
  · rw [h1.2.2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1]
    fin_cases j <;> simp [Matrix.one_apply] <;> ring
  · rw [h1.2.2.2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1]
    fin_cases j <;> simp [Matrix.one_apply]; ring
  · rw [h1.2.2.2.2.1, h2.2.1, h2.2.2.1]
    fin_cases j <;> simp [Matrix.one_apply]
  · rw [h1.2.2.2.2.2, h2.2.1]
    fin_cases j <;> simp [Matrix.one_apply]

private theorem pointScale_ne : ∀ (p : Fin 9) (i : Fin 11),
    pointScale (node p) i ≠ 0 := by
  intro p i
  dsimp only [pointScale]
  split_ifs with h1 h2
  · exact one_ne_zero
  · exact one_ne_zero
  · exact pow_ne_zero 4 (sub_ne_zero.mpr h2)

private def pushTangentSample (p : Fin 9) (b : Bool) (i : Fin 11) (j : Fin 6) : F9 :=
  pointScale (node p) i *
    (coordChange (node p)).mulVec (tangentSample 9 b (permLabel (node p) i)) j

private theorem tangent_samples : ∀ (p : Fin 9) (b : Bool) (i : Fin 11) (j : Fin 6),
    tangentSample p.castSucc b i j = pushTangentSample p b i j := by
  intro p b i j
  dsimp only [pushTangentSample]
  set a := node p
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := coordChange_mulVec a (tangentSample 9 b (permLabel a i))
  cases i using Fin.cases with
  | zero =>
    have hpl : permLabel a 0 = 0 := rfl
    have hps : pointScale a 0 = 1 := by simp [pointScale]
    rw [hps, one_mul]
    revert j
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_
    · rw [h0, hpl]; cases b <;> rfl
    · rw [h1, hpl]; cases b <;> rfl
    · rw [h2, hpl]; cases b <;> (change (0 : F9) = a * 0 + 0; ring)
    · rw [h3, hpl]; cases b <;> (change (0 : F9) = a ^ 2 * 0 + 2 * a * 0 + 0; ring)
    · rw [h4, hpl]; cases b <;> (change (0 : F9) = a ^ 3 * 0 + 3 * a ^ 2 * 0 + 3 * a * 0 + 0; ring)
    · rw [h5, hpl]; cases b <;> (change (0 : F9) = a ^ 4 * 0 + 4 * a ^ 3 * 0 + 6 * a ^ 2 * 0 + 4 * a * 0 + 0; ring)
  | succ u =>
    cases u using Fin.lastCases with
    | last =>
      have h10 : (Fin.last 9).succ = (10 : Fin 11) := rfl
      rw [h10] at h0 h1 h2 h3 h4 h5 ⊢
      have hpl : permLabel a 10 = 1 := rfl
      have hps : pointScale a 10 = 1 := by simp [pointScale]
      have hv0 : ∀ c : Bool, tangentSample 9 c 1 0 = 0 := by intro c; cases c <;> decide
      have hv1 : ∀ c : Bool, tangentSample 9 c 1 1 = if c then 0 else 1 := by intro c; cases c <;> decide
      have hv2 : ∀ c : Bool, tangentSample 9 c 1 2 = 0 := by intro c; cases c <;> decide
      have hv3 : ∀ c : Bool, tangentSample 9 c 1 3 = 0 := by intro c; cases c <;> decide
      have hv4 : ∀ c : Bool, tangentSample 9 c 1 4 = 0 := by intro c; cases c <;> decide
      have hv5 : ∀ c : Bool, tangentSample 9 c 1 5 = 0 := by intro c; cases c <;> decide
      have hl0 : tangentSample p.castSucc b 10 0 = 0 := by
        rw [← h10]
        change rationalTangentDirection p.castSucc b (Fin.last 9) = 0
        cases b
        · simp [rationalTangentDirection, p.isLt]
        · have hne : (9 : Fin 10) ≠ p.castSucc := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp [rationalTangentDirection, Fin.last, p.isLt, hne]
      rw [hps, one_mul]
      revert j
      refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_
      · rw [h0, hpl, hv0, hl0]
      · rw [h1, hpl, hv5]; cases b <;> rfl
      · rw [h2, hpl, hv5, hv4]; cases b <;> (change (0 : F9) = a * 0 + 0; ring)
      · rw [h3, hpl, hv5, hv4, hv3]; cases b <;> (change (0 : F9) = a ^ 2 * 0 + 2 * a * 0 + 0; ring)
      · rw [h4, hpl, hv5, hv4, hv3, hv2]; cases b <;> (change (0 : F9) = a ^ 3 * 0 + 3 * a ^ 2 * 0 + 3 * a * 0 + 0; ring)
      · rw [h5, hpl, hv5, hv4, hv3, hv2, hv1]
        cases b
        · change (1 : F9) = a ^ 4 * 0 + 4 * a ^ 3 * 0 + 6 * a ^ 2 * 0 + 4 * a * 0 + 1; ring
        · change (0 : F9) = a ^ 4 * 0 + 4 * a ^ 3 * 0 + 6 * a ^ 2 * 0 + 4 * a * 0 + 0; ring
    | cast u =>
      have hu_ne0 : u.castSucc.succ ≠ (0 : Fin 11) := Fin.succ_ne_zero _
      have hu_ne10 : u.castSucc.succ ≠ (10 : Fin 11) := by
        intro h
        have hv : u.val + 1 = 10 := congrArg Fin.val h
        omega
      have hof : (Fin.ofNat 9 (u.castSucc.succ.val - 1)) = u := by
        apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt u.isLt]
      by_cases hup : u = p
      · subst hup
        have hpl : permLabel a u.castSucc.succ = 10 := by
          simp [permLabel, hu_ne0, hu_ne10, a]
        have hps : pointScale a u.castSucc.succ = 1 := by
          simp [pointScale, hu_ne0, hu_ne10, a]
        have hv0 : tangentSample 9 b 10 0 = if b then 1 else 0 := by cases b <;> decide
        have hv1 : tangentSample 9 b 10 1 = 0 := by cases b <;> decide
        have hv2 : tangentSample 9 b 10 2 = 0 := by cases b <;> decide
        have hv3 : tangentSample 9 b 10 3 = 0 := by cases b <;> decide
        have hv4 : tangentSample 9 b 10 4 = 0 := by cases b <;> decide
        have hv5 : tangentSample 9 b 10 5 = if b then 0 else 1 := by cases b <;> decide
        have hl0 : tangentSample u.castSucc b u.castSucc.succ 0 = if b then 1 else 0 := by
          cases b <;> simp [tangentSample, rationalTangentDirection, u.isLt]
        have hbase (k : Fin 5) : base u.castSucc k = a ^ k.val := by
          fin_cases k <;> simp [base, u.isLt, a]
        have hlk (k : Fin 5) : tangentSample u.castSucc b u.castSucc.succ k.succ =
            if b then 0 else a ^ k.val := by
          change (if b then 0 else base u.castSucc k) = _
          rw [hbase k]
        rw [hps, one_mul]
        revert j
        refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_
        · rw [h0, hpl, hv0, hl0]
        · rw [h1, hpl, hv5, show (1 : Fin 6) = (0 : Fin 5).succ from rfl, hlk 0]; simp
        · rw [h2, hpl, hv5, hv4]; rw [show (2 : Fin 6) = (1 : Fin 5).succ from rfl, hlk 1]
          cases b <;> simp
        · rw [h3, hpl, hv5, hv4, hv3]; rw [show (3 : Fin 6) = (2 : Fin 5).succ from rfl, hlk 2]
          cases b <;> simp
        · rw [h4, hpl, hv5, hv4, hv3, hv2]; rw [show (4 : Fin 6) = (3 : Fin 5).succ from rfl, hlk 3]
          cases b <;> simp
        · rw [h5, hpl, hv5, hv4, hv3, hv2, hv1]; rw [show (5 : Fin 6) = (4 : Fin 5).succ from rfl, hlk 4]
          cases b <;> simp
      · have hxa : node u ≠ a := fun h => hup ((node_eq_iff u p).mp h)
        have hsub : node u - a ≠ 0 := sub_ne_zero.mpr hxa
        set z : F9 := (node u - a)⁻¹
        have hld : labelDigit z < 9 := labelDigit_lt z
        have hpl : permLabel a u.castSucc.succ =
            (⟨labelDigit z, by omega⟩ : Fin 10).succ := by
          apply Fin.ext
          simp only [permLabel, hu_ne0, hu_ne10, ↓reduceIte, hof, hxa]
          change (1 + labelDigit z) % 11 = labelDigit z + 1
          rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
        have hps : pointScale a u.castSucc.succ = (node u - a) ^ 4 := by
          simp [pointScale, hu_ne0, hu_ne10, hxa]
        have hnz : node ⟨labelDigit z, hld⟩ = z := node_labelDigit z
        have huc : u.castSucc ≠ p.castSucc := fun h => hup (Fin.castSucc_injective 9 h)
        set idx10 : Fin 10 := ⟨labelDigit z, by omega⟩
        have hv0 : tangentSample 9 b idx10.succ 0 = if b then 0 else z ^ 5 := by
          cases b
          · change (if h : labelDigit z < 9 then (node ⟨labelDigit z, h⟩) ^ 5 else 0) = z ^ 5
            rw [dite_eq_left hld, hnz]
          · change (if h : labelDigit z < 9 then (0 : F9) else 1) = 0
            rw [dite_eq_left hld]
        have hvk (k : Nat) (hk : k < 5) :
            tangentSample 9 b idx10.succ (⟨k, hk⟩ : Fin 5).succ = if b then 0 else z ^ k := by
          change (if b then 0 else base idx10 ⟨k, hk⟩) = _
          have hb : base idx10 ⟨k, hk⟩ = z ^ k := by
            match k, hk with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [base, idx10, hld, hnz]
            | _ + 5, h => omega
          rw [hb]
        have hl0 : tangentSample p.castSucc b u.castSucc.succ 0 = if b then 0 else z := by
          cases b <;> simp [tangentSample, rationalTangentDirection, u.isLt, p.isLt, huc, hxa, a, z]
        have hlk (k : Nat) (hk : k < 5) :
            tangentSample p.castSucc b u.castSucc.succ (⟨k, hk⟩ : Fin 5).succ =
            if b then 0 else (node u) ^ k := by
          change (if b then 0 else base u.castSucc ⟨k, hk⟩) = _
          have hb : base u.castSucc ⟨k, hk⟩ = (node u) ^ k := by
            match k, hk with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [base, u.isLt]
            | _ + 5, h => omega
          rw [hb]
        rw [hps]
        revert j
        refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_
        · rw [h0, hpl, hv0, hl0]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, z]; field_simp [hsub]
          · simp only [↓reduceIte, mul_zero]
        · rw [h1, hpl, show (5 : Fin 6) = (⟨4, by omega⟩ : Fin 5).succ from rfl, hvk 4 (by omega),
            show (1 : Fin 6) = (⟨0, by omega⟩ : Fin 5).succ from rfl, hlk 0 (by omega)]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, z]; field_simp [hsub]
          · simp only [↓reduceIte, mul_zero]
        · rw [h2, hpl, show (5 : Fin 6) = (⟨4, by omega⟩ : Fin 5).succ from rfl, hvk 4 (by omega),
            show (4 : Fin 6) = (⟨3, by omega⟩ : Fin 5).succ from rfl, hvk 3 (by omega),
            show (2 : Fin 6) = (⟨1, by omega⟩ : Fin 5).succ from rfl, hlk 1 (by omega)]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, z]; field_simp [hsub]; ring
          · simp only [↓reduceIte, mul_zero, add_zero]
        · rw [h3, hpl, show (5 : Fin 6) = (⟨4, by omega⟩ : Fin 5).succ from rfl, hvk 4 (by omega),
            show (4 : Fin 6) = (⟨3, by omega⟩ : Fin 5).succ from rfl, hvk 3 (by omega),
            show (3 : Fin 6) = (⟨2, by omega⟩ : Fin 5).succ from rfl, hvk 2 (by omega),
            hlk 2 (by omega)]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, z]; field_simp [hsub]; ring
          · simp only [↓reduceIte, mul_zero, add_zero]
        · rw [h4, hpl, show (5 : Fin 6) = (⟨4, by omega⟩ : Fin 5).succ from rfl, hvk 4 (by omega),
            show (4 : Fin 6) = (⟨3, by omega⟩ : Fin 5).succ from rfl, hvk 3 (by omega),
            show (3 : Fin 6) = (⟨2, by omega⟩ : Fin 5).succ from rfl, hvk 2 (by omega),
            show (2 : Fin 6) = (⟨1, by omega⟩ : Fin 5).succ from rfl, hvk 1 (by omega),
            hlk 3 (by omega)]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, z]; field_simp [hsub]; ring
          · simp only [↓reduceIte, mul_zero, add_zero]
        · rw [h5, hpl, show (5 : Fin 6) = (⟨4, by omega⟩ : Fin 5).succ from rfl, hvk 4 (by omega),
            show (4 : Fin 6) = (⟨3, by omega⟩ : Fin 5).succ from rfl, hvk 3 (by omega),
            show (3 : Fin 6) = (⟨2, by omega⟩ : Fin 5).succ from rfl, hvk 2 (by omega),
            show (2 : Fin 6) = (⟨1, by omega⟩ : Fin 5).succ from rfl, hvk 1 (by omega),
            show (1 : Fin 6) = (⟨0, by omega⟩ : Fin 5).succ from rfl, hvk 0 (by omega),
            hlk 4 (by omega)]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, z]; field_simp [hsub]; ring
          · simp only [↓reduceIte, mul_zero, add_zero]

/-- Inversion-translation transport from the infinity model tangent line to any
affine double-pole tangent line, preserving parameter `t` identically. -/
theorem affine_tangent_transport (φ : F9 →+* K) (p : Fin 9) (t : K) :
    (IsArc (rationalTangentLift φ p.castSucc t) ↔ IsArc (tangentLift φ t)) ∧
    (LiesOnNRC (rationalTangentLift φ p.castSucc t) ↔ LiesOnNRC (tangentLift φ t)) ∧
    (DegreeTwoDeficientArc (rationalTangentLift φ p.castSucc t) ↔
      DegreeTwoDeficientArc (tangentLift φ t)) := by
  let P := (coordChange (node p)).map φ
  let S := fun i => φ (pointScale (node p) i)
  have hP : P.det ≠ 0 := (RingHom.map_det φ (coordChange (node p))) ▸
    (map_ne_zero φ).mpr (Matrix.det_ne_zero_of_left_inverse (coordChange_undo p))
  have hs (i) : S i ≠ 0 := (map_ne_zero φ).mpr (pointScale_ne p i)
  have config : rationalTangentLift φ p.castSucc t =
      fun i => S i • P.mulVec (tangentLift φ t (tangentPerm p i)) := by
    funext i j
    rw [tangent_expansion, tangent_samples p false i j, tangent_samples p true i j,
      ← infinity_model]
    change _ = φ (pointScale (node p) i) * ∑ k, φ (coordChange (node p) j k) *
      rationalTangentLift φ 9 t (permLabel (node p) i) k
    simp only [tangent_expansion, mul_add, sum_add_distrib]
    have sep (b : Bool) : φ (pushTangentSample p b i j) =
        φ (pointScale (node p) i) * ∑ k, φ (coordChange (node p) j k) *
          φ (tangentSample 9 b (permLabel (node p) i) k) := by
      simp [pushTangentSample, Matrix.mulVec, dotProduct]
    rw [sep false, sep true]
    simp only [mul_left_comm (φ (coordChange (node p) j _)) t, ← mul_sum]
    ring
  rw [config]
  refine ⟨?_, ?_, degreeTwoDeficientArc_monomial_iff _ (tangentPerm p) P S hP hs⟩
  · rw [isArc_transform_iff hP hs]
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using isArc_comp_equiv h (tangentPerm p).symm
    · exact fun h => isArc_comp_equiv h (tangentPerm p)
  · rw [liesOnNRC_transform_iff hP hs]
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using liesOnNRC_comp_equiv h (tangentPerm p).symm
    · exact fun h => liesOnNRC_comp_equiv h (tangentPerm p)

private theorem sum_node_pow_zero (m : Nat) (hm : m < 4) :
    (∑ u : Fin 9, (node u) ^ m) = 0 := by
  interval_cases m <;> decide

private theorem base_apolar_zero : ∀ (p : Fin 10) (b : Bool) (i : Fin 3),
    (∑ k : Fin 3, (∑ u : Fin 10, base u ⟨i.val + k.val, by omega⟩ *
      rationalTangentDirection p b u) * rationalTangentApolar p k) = 0 := by
  intro p b i
  cases p using Fin.lastCases with
  | last =>
    fin_cases i <;> cases b <;> decide
  | cast p =>
    set a := node p
    have hswap :
        (∑ k : Fin 3, (∑ u : Fin 10, base u ⟨i.val + k.val, by omega⟩ *
            rationalTangentDirection p.castSucc b u) * rationalTangentApolar p.castSucc k) =
        ∑ u : Fin 10, rationalTangentDirection p.castSucc b u *
          ∑ k : Fin 3, base u ⟨i.val + k.val, by omega⟩ * rationalTangentApolar p.castSucc k := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => by ring
    rw [hswap, Fin.sum_univ_castSucc]
    have hlast : rationalTangentDirection p.castSucc b (Fin.last 9) = 0 := by
      cases b
      · simp [rationalTangentDirection, p.isLt]
      · have hne : (9 : Fin 10) ≠ p.castSucc := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [rationalTangentDirection, Fin.last, p.isLt, hne]
    rw [hlast, zero_mul, add_zero]
    have hpoly (u : Fin 9) :
        (∑ k : Fin 3, base u.castSucc ⟨i.val + k.val, by omega⟩ *
            rationalTangentApolar p.castSucc k) = (node u) ^ i.val * (node u - a) ^ 2 := by
      fin_cases i <;>
        simp [base, rationalTangentApolar, Fin.sum_univ_three, u.isLt, p.isLt, a] <;> ring
    simp_rw [hpoly]
    cases b with
    | true =>
      refine sum_eq_zero fun u _ => ?_
      by_cases hup : u = p
      · subst hup; simp [a]
      · have hne : u.castSucc ≠ p.castSucc := fun h => hup (Fin.castSucc_injective 9 h)
        simp [rationalTangentDirection, p.isLt, hne]
    | false =>
      have hterm (u : Fin 9) :
          rationalTangentDirection p.castSucc false u.castSucc *
            ((node u) ^ i.val * (node u - a) ^ 2) =
          (node u) ^ (i.val + 1) - a * (node u) ^ i.val := by
        simp only [rationalTangentDirection, Fin.val_castSucc, p.isLt, u.isLt, ↓reduceDIte,
          Bool.false_eq_true, ↓reduceIte, a]
        by_cases hxa : node u = node p
        · simp [hxa]; ring
        · simp only [hxa, ↓reduceIte]
          have hsub : node u - node p ≠ 0 := sub_ne_zero.mpr hxa
          field_simp [hsub]; ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum]
      rw [sum_node_pow_zero (i.val + 1) (by omega), sum_node_pow_zero i.val (by omega)]
      ring

private theorem apolar_ne_zero : ∀ p : Fin 10,
    ∃ k : Fin 3, rationalTangentApolar p k ≠ 0 := by
  intro p
  by_cases hp : p.val < 9
  · exact ⟨2, by simp [rationalTangentApolar, hp]⟩
  · exact ⟨0, by simp [rationalTangentApolar, hp]⟩

/-- The Hankel matrix along `rationalTangentHeight φ p t` annihilates `rationalTangentApolar p`. -/
theorem rationalTangent_hankel_apolar (φ : F9 →+* K) (p : Fin 10) (t : K) :
    (hankel φ (rationalTangentHeight φ p t)).mulVec
      (fun k => φ (rationalTangentApolar p k)) = 0 := by
  funext i
  change (∑ k : Fin 3, syndrome φ (rationalTangentHeight φ p t) ⟨i.val + k.val, by omega⟩ *
      φ (rationalTangentApolar p k)) = 0
  have hsyn (idx : Fin 5) :
      syndrome φ (rationalTangentHeight φ p t) idx =
        φ (∑ u : Fin 10, base u idx * rationalTangentDirection p false u) +
          t * φ (∑ u : Fin 10, base u idx * rationalTangentDirection p true u) := by
    change (∑ u : Fin 10, φ (base u idx) * rationalTangentHeight φ p t u) = _
    simp only [rationalTangentHeight, map_sum, map_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun u _ => by ring
  simp only [hsyn]
  calc
    (∑ k : Fin 3,
        (φ (∑ u : Fin 10, base u ⟨i.val + k.val, by omega⟩ *
            rationalTangentDirection p false u) +
          t * φ (∑ u : Fin 10, base u ⟨i.val + k.val, by omega⟩ *
            rationalTangentDirection p true u)) *
        φ (rationalTangentApolar p k))
      = φ (∑ k : Fin 3, (∑ u : Fin 10, base u ⟨i.val + k.val, by omega⟩ *
            rationalTangentDirection p false u) * rationalTangentApolar p k) +
        t * φ (∑ k : Fin 3, (∑ u : Fin 10, base u ⟨i.val + k.val, by omega⟩ *
            rationalTangentDirection p true u) * rationalTangentApolar p k) := by
        simp only [map_sum, map_mul, add_mul, sum_add_distrib]
        rw [mul_sum]
        congr 1
        refine sum_congr rfl fun k _ => by ring
    _ = 0 := by
        rw [base_apolar_zero p false i, base_apolar_zero p true i,
          map_zero, mul_zero, add_zero]

private theorem syndrome_changeHeight (φ : F9 →+* K) (a : K) (d : Fin 5 → K) (g : Fin 10 → K) :
    syndrome φ (changeHeight φ a d g) = a • syndrome φ g := by
  have hself : ∀ j l : Fin 5, (∑ u : Fin 10, base u j * base u l) = 0 := by
    intro j l; fin_cases j <;> fin_cases l <;> decide
  funext j
  change (∑ u : Fin 10, φ (base u j) * (a * g u + ∑ l : Fin 5, d l * φ (base u l))) =
    a * ∑ u : Fin 10, φ (base u j) * g u
  simp only [mul_add, sum_add_distrib, mul_sum]
  have hzero : (∑ u : Fin 10, ∑ l : Fin 5, φ (base u j) * (d l * φ (base u l))) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun l _ => ?_
    calc
      (∑ u : Fin 10, φ (base u j) * (d l * φ (base u l)))
        = d l * φ (∑ u : Fin 10, base u j * base u l) := by
          rw [map_sum, mul_sum]
          refine sum_congr rfl fun u _ => by rw [map_mul]; ring
      _ = 0 := by rw [hself j l, map_zero, mul_zero]
  rw [hzero, add_zero]
  refine sum_congr rfl fun u _ => by ring

theorem hankel_rank_of_sameHeightClass (φ : F9 →+* K) {h g : Fin 10 → K}
    (hc : SameHeightClass φ h g) : (hankel φ h).rank = (hankel φ g).rank := by
  obtain ⟨a, ha, d, rfl⟩ := hc
  have hmat : hankel φ (changeHeight φ a d g) =
      (a • (1 : Matrix (Fin 3) (Fin 3) K)) * hankel φ g := by
    ext i j
    change syndrome φ (changeHeight φ a d g) _ = _
    rw [syndrome_changeHeight, Pi.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.one_mul]
    rfl
  have hinv : hankel φ g =
      (a⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K)) * hankel φ (changeHeight φ a d g) := by
    rw [hmat, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ ha, one_smul]
  apply le_antisymm
  · rw [hmat]
    exact Matrix.rank_mul_le_right _ _
  · conv_lhs => rw [hinv]
    exact Matrix.rank_mul_le_right _ _

/-- Every nonrational parameter on any of the ten rational-tangent lines yields a
rank-two non-NRC 11-arc with trivial degree-two Chowdhury left kernel. -/
theorem rationalTangent_line_classification (φ : F9 →+* K) (p : Fin 10)
    (t : K) (ht : ∀ z : F9, t ≠ φ z) :
    IsArc (rationalTangentLift φ p t) ∧
    (hankel φ (rationalTangentHeight φ p t)).rank = 2 ∧
    ¬ ReciprocalClass φ (rationalTangentHeight φ p t) ∧
    ¬ LiesOnNRC (rationalTangentLift φ p t) ∧
    ¬ ∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel (rationalTangentLift φ p t) 2 y := by
  cases p using Fin.lastCases with
  | last =>
    exact tangent_model_classification φ t ht
  | cast p =>
    obtain ⟨harc_iff, hnrc_iff, hdef_iff⟩ := affine_tangent_transport φ p t
    obtain ⟨harc0, _, _, hnrc0, hpar0⟩ := tangent_model_classification φ t ht
    have harc := harc_iff.mpr harc0
    have hnrc := fun h => hnrc0 (hnrc_iff.mp h)
    have hrec : ¬ ReciprocalClass φ (rationalTangentHeight φ p.castSucc t) := by
      intro hr
      exact hnrc ((normalLift_nrc_iff_reciprocal φ _ harc).mpr hr)
    have hpar : ¬ ∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧
        InChowdhuryLeftKernel (rationalTangentLift φ p.castSucc t) 2 y := by
      intro hy
      have hdef : DegreeTwoDeficientArc (rationalTangentLift φ p.castSucc t) := ⟨harc, hy⟩
      exact hpar0 (hdef_iff.mp hdef).2
    have hrank : (hankel φ (rationalTangentHeight φ p.castSucc t)).rank = 2 := by
      let M := hankel φ (rationalTangentHeight φ p.castSucc t)
      have hle3 : M.rank ≤ 3 := M.rank_le_card_width
      have hne3 : M.rank ≠ 3 := by
        intro hr3
        have hu := Matrix.mulVec_surjective_iff_isUnit.mp
          (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr3)
        have hdet : M.det ≠ 0 := (M.isUnit_iff_isUnit_det.mp hu).ne_zero
        have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdet
          (rationalTangent_hankel_apolar φ p.castSucc t)
        obtain ⟨k, hk⟩ := apolar_ne_zero p.castSucc
        exact ((map_ne_zero φ).mpr hk) (congrFun hzero k)
      have hgt1 : ¬ M.rank ≤ 1 := by
        intro hr1
        have minor_eq (i k j l : Fin 3) : M i j * M k l = M i l * M k j := by
          let A := M.submatrix ![i, k] ![j, l]
          have hle := M.rank_submatrix_le ![i, k] ![j, l]
          have hz : A.det = 0 := by
            by_contra hc
            have he : A.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hc
            change A.rank ≤ M.rank at hle
            omega
          rw [Matrix.det_fin_two] at hz
          exact sub_eq_zero.mp hz
        exact hrec (reciprocalClass_of_syndrome_minors φ _ harc
          (minor_eq 0 1 0 1) (minor_eq 0 1 0 2) (minor_eq 0 2 0 2) (minor_eq 1 2 1 2))
      change M.rank = 2
      omega
    exact ⟨harc, hrank, hrec, hnrc, hpar⟩

/-- Statement of parent Chowdhury rigidity across all ten rational-tangent lines
and their projective height classes over any extension field `K`. -/
def RationalTangents.Statement (K : Type*) [Field K] : Prop :=
  ∀ (φ : F9 →+* K) (p : Fin 10) (t : K), (∀ x : F9, t ≠ φ x) →
    ∀ (h : Fin 10 → K), SameHeightClass φ h (rationalTangentHeight φ p t) →
      IsArc (normalLift φ h) ∧
      (hankel φ h).rank = 2 ∧
      ¬ ReciprocalClass φ h ∧
      ¬ LiesOnNRC (normalLift φ h) ∧
      ¬ ∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel (normalLift φ h) 2 y

/-- Every projective height class on any of the ten rational-tangent lines over any
extension of `GF(9)` gives a rank-two non-NRC 11-arc with full row rank `462/462`. -/
theorem rational_tangents_classification : RationalTangents.Statement K := by
  intro φ p t ht h hclass
  obtain ⟨ha, hr, hn, hd⟩ := height_class_invariants φ hclass
  obtain ⟨arc0, rank0, nrec0, nnrc0, npar0⟩ := rationalTangent_line_classification φ p t ht
  exact ⟨ha.mpr arc0,
    (hankel_rank_of_sameHeightClass φ hclass).trans rank0,
    fun hrec => nrec0 (hr.mp hrec),
    fun hnrc => nnrc0 (hn.mp hnrc),
    fun hpar => npar0 (hd.mp hpar)⟩

end TruthMines.FanSubfieldObstruction.NrcSecant
