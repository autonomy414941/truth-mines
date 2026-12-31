module

public import TruthMines.Results.FanSubfieldObstruction.NrcSecantReciprocal
public import TruthMines.Results.FanSubfieldObstruction.Nrc11Kernel

/-!
# Reciprocal lifts of the full quartic NRC

A reciprocal word at any nonrational pole gives 11 affine NRC parameters
in the coordinate `z = 1/(x-t-1)`. Scaling and coordinate shifts preserve
the NRC and transport its boundary kernel to the original height.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs TruthMines.Core.LinearAlgebra.ArcMatrix.NormalRationalCurves

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

private def affine (z : K) : Fin 6 → K := fun j => z ^ j.val

private def changeBasis (b : K) : Matrix (Fin 6) (Fin 6) K :=
  ![![0,0,0,0,0,1], ![0,0,0,0,1,1], ![0,0,0,1,b+1,b],
    ![0,0,1,2*b+1,b^2+2*b,b^2], ![0,1,3*b+1,3*b^2+3*b,b^3+3*b^2,b^3],
    ![1,4*b+1,6*b^2+4*b,4*b^3+6*b^2,b^4+4*b^3,b^4]]

private theorem changeBasis_apply (b z : K) : (changeBasis b).mulVec (affine z) =
    ![z^5, (1+z)*z^4, (1+z)*(1+b*z)*z^3, (1+z)*(1+b*z)^2*z^2,
      (1+z)*(1+b*z)^3*z, (1+z)*(1+b*z)^4] := by
  ext j
  fin_cases j <;> simp [affine,changeBasis,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

private theorem changeBasis_det (b : K) : (changeBasis b).det ≠ 0 := by
  let A := (changeBasis b).submatrix Fin.revPerm id
  have hu : A.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; revert hij; decide
  have hn : A.det ≠ 0 := hu.det_ne_zero_iff.mpr (by
    intro i
    fin_cases i <;> exact one_ne_zero)
  rw [show A = (changeBasis b).submatrix Fin.revPerm id by rfl, det_permute] at hn
  exact right_ne_zero_of_mul hn

private def word (φ : F9 →+* K) (t : K) (u : Fin 10) : K :=
  if h : u.val < 9 then (φ (node ⟨u.val,h⟩) - t)⁻¹ else 0

private theorem parameter_injective (φ : F9 →+* K) (t : K) (ht : ∀ s, t ≠ φ s) :
    Function.Injective (Fin.cons (-1) (word φ (t+1))) := by
  have hden (x : F9) : φ x - (t+1) ≠ 0 := by
    intro e
    apply ht (x-1)
    rw [map_sub,map_one]
    linear_combination -e
  have hc (u : Fin 10) : word φ (t+1) u ≠ -1 := by
    unfold word
    split
    next h =>
      intro eq
      have eq' := congrArg Inv.inv eq
      simp at eq'
      apply ht (node ⟨u.val,h⟩)
      linear_combination -eq'
    next h => exact neg_ne_zero.mpr one_ne_zero |>.symm
  have hi : Function.Injective (word φ (t+1)) := by
    intro u v e
    unfold word at e
    split at e <;> rename_i hu <;> split at e <;> rename_i hv
    · have eq := φ.injective (sub_left_inj.mp (inv_inj.mp e))
      have hn : ∀ i j : Fin 9, node i = node j → i = j := by decide
      exact Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) (hn _ _ eq))
    · exact False.elim ((inv_ne_zero (hden _)) e)
    · exact False.elim ((inv_ne_zero (hden _)) e.symm)
    · exact Fin.ext (by omega)
  intro i j eq
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ v => exact False.elim (hc v eq.symm)
  | succ u =>
    cases j using Fin.cases with
    | zero => exact False.elim (hc u eq)
    | succ v => exact congrArg Fin.succ (hi eq)

private theorem affine_model (φ : F9 →+* K) (t : K) (ht : ∀ s, t ≠ φ s)
    :
    ∃ (z : Fin 11 → K) (P : Matrix (Fin 6) (Fin 6) K) (s : Fin 11 → K),
      Function.Injective z ∧ P.det ≠ 0 ∧ (∀ i, s i ≠ 0) ∧
      normalLift φ (word φ t) = fun i => s i • P.mulVec (affine (z i)) := by
  let b := t+1
  let z : Fin 11 → K := Fin.cons (-1) fun u =>
    if h : u.val < 9 then (φ (node ⟨u.val,h⟩) - b)⁻¹ else 0
  let q : Fin 11 → K := Fin.cons (-1) fun u =>
    if h : u.val < 9 then
      let x := φ (node ⟨u.val,h⟩)
      (x - t) / (x - b)^5 else 1
  have hb (x : F9) : φ x - b ≠ 0 := by
    intro e
    apply ht (x-1)
    rw [map_sub,map_one]
    dsimp only [b] at e
    linear_combination -e
  have hq : ∀ i, q i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact neg_ne_zero.mpr one_ne_zero
    | succ u =>
      by_cases h : u.val < 9
      · simpa only [q,Fin.cons_succ,dite_eq_left h] using
          div_ne_zero (sub_ne_zero.mpr (ht (node ⟨u.val,h⟩)).symm) (pow_ne_zero 5 (hb _))
      · simp [q,h]
  have hv (i : Fin 11) : (changeBasis b).mulVec (affine (z i)) = q i • normalLift φ (word φ t) i := by
    rw [changeBasis_apply]
    cases i using Fin.cases with
    | zero =>
      ext j
      fin_cases j <;> norm_num [q,z,normalLift,Pi.single_apply]
    | succ u =>
      by_cases h : u.val < 9
      · let i : Fin 9 := ⟨u.val,h⟩
        let x := φ (node i)
        have he : word φ t u = (x-t)⁻¹ := by simp [word,h,x,i]
        have ht' : x-t ≠ 0 := sub_ne_zero.mpr (ht _).symm
        have hb' : x-b ≠ 0 := hb _
        have hbase : (fun j => φ (base u j)) = ![1,x,x^2,x^3,x^4] := by
          ext j
          fin_cases j <;> simp [base,h,x,i]
        simp only [z, Fin.cons_succ, dite_eq_left h]
        change ![((x-b)⁻¹)^5, (1+(x-b)⁻¹)*((x-b)⁻¹)^4,
          (1+(x-b)⁻¹)*(1+b*(x-b)⁻¹)*((x-b)⁻¹)^3,
          (1+(x-b)⁻¹)*(1+b*(x-b)⁻¹)^2*((x-b)⁻¹)^2,
          (1+(x-b)⁻¹)*(1+b*(x-b)⁻¹)^3*(x-b)⁻¹,
          (1+(x-b)⁻¹)*(1+b*(x-b)⁻¹)^4] = _
        simp only [q, Fin.cons_succ, dite_eq_left h, normalLift, hbase, he]
        ext j
        fin_cases j
        · change ((x-b)⁻¹)^5 = (x-t)/(x-b)^5 * (x-t)⁻¹
          field_simp [ht',hb']
        · change (1+(x-b)⁻¹)*((x-b)⁻¹)^4 = (x-t)/(x-b)^5 * 1
          field_simp [hb']; dsimp only [b]; ring
        · change (1+(x-b)⁻¹)*(1+b*(x-b)⁻¹)*((x-b)⁻¹)^3 = (x-t)/(x-b)^5 * x
          field_simp [hb']; dsimp only [b]; ring
        · change (1+(x-b)⁻¹)*(1+b*(x-b)⁻¹)^2*((x-b)⁻¹)^2 = (x-t)/(x-b)^5 * x^2
          field_simp [hb']; dsimp only [b]; ring
        · change (1+(x-b)⁻¹)*(1+b*(x-b)⁻¹)^3*(x-b)⁻¹ = (x-t)/(x-b)^5 * x^3
          field_simp [hb']; dsimp only [b]; ring
        · change (1+(x-b)⁻¹)*(1+b*(x-b)⁻¹)^4 = (x-t)/(x-b)^5 * x^4
          field_simp [hb']; dsimp only [b]; ring
      · ext j
        fin_cases j <;> simp [z,q,normalLift,base,word,h] <;> first | exact (map_zero φ).symm | exact (map_one φ).symm
  let s := fun i => (q i)⁻¹
  have he : normalLift φ (word φ t) = fun i => s i • (changeBasis b).mulVec (affine (z i)) := by
    funext i
    change _ = (q i)⁻¹ • _
    rw [hv,inv_smul_smul₀ (hq i)]
  exact ⟨z,changeBasis b,s,parameter_injective φ t ht,changeBasis_det b,
    fun i => inv_ne_zero (hq i),he⟩

private theorem word_geometry (φ : F9 →+* K) (t : K) (ht : ∀ s, t ≠ φ s)
    [CharP K 3] :
    IsArc (normalLift φ (word φ t)) ∧ LiesOnNRC (normalLift φ (word φ t)) ∧ ∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel (normalLift φ (word φ t)) 2 y := by
  obtain ⟨z,P,s,hz,hP,hs,he⟩ := affine_model φ t ht
  rw [he, isArc_transform_iff hP hs, liesOnNRC_transform_iff hP hs, inChowdhuryLeftKernel_transform_iff hP hs]
  refine ⟨?_,?_,?_⟩
  · intro idx hinj
    change (Matrix.vandermonde (fun i => z (idx i))).det ≠ 0
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (hz.comp hinj)
  · refine ⟨1,fun _ => 1,z,fun _ => 1, by simp,fun _ => one_ne_zero,?_,?_⟩
    · intro i j h
      simpa using sub_ne_zero.mpr (hz.ne h)
    · intro i
      ext j
      simp [affine,homMomentVec]
  · exact affineNrc_chowdhury_kernel_nonzero_boundary (p := 3) (r := 4) (e := 2) (by decide) hz

private def shear (a : K) (c : Fin 5 → K) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of (Fin.cons (Fin.cons a c) (fun j => Pi.single j.succ 1))

private theorem shear_det (a : K) (ha : a ≠ 0) (c : Fin 5 → K) : (shear a c).det ≠ 0 := by
  have hu : (shear a c).IsUpperTriangular := by
    intro i j h
    cases i using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero j h)
    | succ i =>
      change j < i.succ at h
      simp [shear,h.ne]
  apply hu.det_ne_zero_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i => simp [Matrix.diag,shear]

/-- Every reciprocal height class is an 11-arc on an NRC with a nonzero parent kernel. -/
theorem reciprocal_has_kernel (φ : F9 →+* K) [CharP K 3] (h : Fin 10 → K)
    (hr : ReciprocalClass φ h) :
    IsArc (normalLift φ h) ∧ LiesOnNRC (normalLift φ h) ∧
      ∃ y, (∃ C, C.card = 5 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel (normalLift φ h) 2 y := by
  obtain ⟨t,ht,a,ha,c,hh⟩ := hr
  let scale : Fin 11 → K := Fin.cons a⁻¹ (fun _ => 1)
  have hs : ∀ i, scale i ≠ 0 := by
    intro i
    cases i using Fin.cases with
    | zero => exact inv_ne_zero ha
    | succ i => exact one_ne_zero
  have he : normalLift φ h = fun i => scale i • (shear a c).mulVec (normalLift φ (word φ t) i) := by
    funext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [normalLift,scale,shear,ha]
      | succ j => simp [normalLift,scale,shear]
    | succ u =>
      cases j using Fin.cases with
      | zero =>
        have e := hh u
        change h u = (∑ j, c j * φ (base u j)) + a * word φ t u at e
        simpa [normalLift,scale,shear,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,add_comm] using e
      | succ j =>
        simp [normalLift,scale,shear,Matrix.mulVec,dotProduct,Pi.single_apply,ite_mul]
  have hd := shear_det a ha c
  rw [he,isArc_transform_iff hd hs,liesOnNRC_transform_iff hd hs,
    inChowdhuryLeftKernel_transform_iff hd hs]
  exact word_geometry φ t ht

end TruthMines.FanSubfieldObstruction.NrcSecant
