import TruthMines.FanSubfieldObstruction.NrcTangentRigidity
import TruthMines.FanSubfieldObstruction.GlynnMonomialActions

/-!
# Rigidity of all ten rational-tangent lines over every extension of `GF(9)`

For each of the ten points `p` of the projective line over `GF(9)`, the
rational-tangent pencil `rationalTangentHeight φ p t` fixes nine points on a
ten-point normal rational quintic through the projection center and varies the
height `t` at `p`. Inversion-translation monomial symmetries in `PGL(2, 9)`
transport each of the nine affine double-pole lines onto the infinity model
line `tangentLift φ t`, establishing parent Chowdhury rigidity across the
entire rational-tangent stratum over every extension field.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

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

/-- Full eleven-point lift along the rational-tangent line at `p : Fin 10`. -/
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

private theorem perm_undo : ∀ (p : Fin 9) (i : Fin 11),
    let a := node p
    permInv a (permLabel a i) = i ∧ permLabel a (permInv a i) = i := by
  decide +kernel

private def tangentPerm (p : Fin 9) : Equiv.Perm (Fin 11) where
  toFun := permLabel (node p)
  invFun := permInv (node p)
  left_inv i := (perm_undo p i).1
  right_inv i := (perm_undo p i).2

private theorem coordChange_undo : ∀ p : Fin 9,
    coordChangeInv (node p) * coordChange (node p) = 1 := by
  intro p
  fin_cases p <;> decide +kernel

private theorem pointScale_ne : ∀ (p : Fin 9) (i : Fin 11),
    pointScale (node p) i ≠ 0 := by decide +kernel

private def pushTangentSample (p : Fin 9) (b : Bool) (i : Fin 11) (j : Fin 6) : F9 :=
  pointScale (node p) i *
    (coordChange (node p)).mulVec (tangentSample 9 b (permLabel (node p) i)) j

private theorem tangent_samples : ∀ (p : Fin 9) (b : Bool) (i : Fin 11) (j : Fin 6),
    tangentSample p.castSucc b i j = pushTangentSample p b i j := by
  intro p
  fin_cases p <;> decide +kernel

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

private theorem base_apolar_zero : ∀ (p : Fin 10) (b : Bool) (i : Fin 3),
    (∑ k : Fin 3, (∑ u : Fin 10, base u ⟨i.val + k.val, by omega⟩ *
      rationalTangentDirection p b u) * rationalTangentApolar p k) = 0 := by
  decide +kernel

private theorem apolar_ne_zero : ∀ p : Fin 10,
    ∃ k : Fin 3, rationalTangentApolar p k ≠ 0 := by decide +kernel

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
  have hself : ∀ j l : Fin 5, (∑ u : Fin 10, base u j * base u l) = 0 := by decide +kernel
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
rank-two non-NRC eleven-arc with trivial degree-two Chowdhury left kernel. -/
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
extension of `GF(9)` gives a rank-two non-NRC eleven-arc with full row rank `462/462`. -/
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
