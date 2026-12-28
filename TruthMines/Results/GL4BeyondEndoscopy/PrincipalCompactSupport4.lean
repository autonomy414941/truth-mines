-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.TrivialTraceEntryShell4
public import TruthMines.Results.GL4BeyondEndoscopy.SplitVietaChambers4

/-! # Compact support in the actual determinant-slice principal chart

The central quotient support has a compact normalized image in real entry
space.  Conjugation by the compact orthogonal subgroup and restriction to
upper triangular matrices of fixed nonzero determinant give a compact set
on which the diagonal and upper entry ratios recover the root coordinates. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3 → ℝ
local notation "N6" => Fin 6 → ℝ
local notation "K4" => orthInGL 4
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

private theorem normedMat4_centerInvariant (z : posCenterSubgroup4) (g : RealGL4) :
    normedMat4 (z.val*g).val = normedMat4 g.val := by
  rcases z with ⟨_,u,hu,rfl⟩
  have h : ((scalarGL4Hom u)*g).val = (u:ℝ) • g.val := by
    change Matrix.scalar (Fin 4) (u:ℝ)*g.val = _
    ext i j
    simp [Matrix.scalar_apply]
  rw [h,normedMat4_pos_smul hu]

theorem continuous_normedMat4_group : Continuous (fun g : RealGL4 => normedMat4 g.val) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have hD : ContinuousAt (fun x : RealGL4 => x.val.det^2) g :=
    ((realGL_chart 4).continuous.matrix_det.pow 2).continuousAt
  have h := hD.rpow_const (p := -(1:ℝ)/8)
    (Or.inl (pow_ne_zero 2 g.det_ne_zero))
  exact h.smul (realGL_chart 4).continuous.continuousAt

theorem normedMat4_eq_self_of_abs_det (g : RealGL4) (hg : |g.val.det| = 1) :
    normedMat4 g.val = g.val := by
  have hh : g.val.det^2 = 1 := by nlinarith [sq_abs g.val.det]
  simp [normedMat4,hh]

/-- A compact set containing every nonzero test value on the genuine
absolute determinant-one slice. -/
theorem admissibleArchTest4_compact_detOne (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    ∃ L : Set M4, IsCompact L ∧
      ∀ g : RealGL4, |g.val.det| = 1 → f g ≠ 0 → g.val ∈ L := by
  let N := descend posCenterSubgroup4 (fun g : RealGL4 => normedMat4 g.val) normedMat4_centerInvariant
  have hN : Continuous N := Continuous.quotient_lift
    (continuous_normedMat4_group.comp continuous_inv) _
  let F := descend posCenterSubgroup4 f hf.center_inv
  refine ⟨N '' tsupport F,hf.compact_mod_center.image hN,?_⟩
  intro g hg hn
  refine ⟨inverseCoset posCenterSubgroup4 g,subset_tsupport F ?_,?_⟩
  · change F (inverseCoset posCenterSubgroup4 g) ≠ 0
    simpa only [F,descend_inverseCoset] using hn
  · rw [show N (inverseCoset posCenterSubgroup4 g) = normedMat4 g.val from
      descend_inverseCoset posCenterSubgroup4 _ _ _,normedMat4_eq_self_of_abs_det g hg]

theorem upperUnitriangularMat4_det_one (n : N6) : (upperUnitriangularMat4 n).det = 1 := by
  have htri : (upperUnitriangularMat4 n).IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> try omega
    all_goals rfl
  rw [Matrix.det_of_isUpperTriangular htri,Fin.prod_univ_four]
  norm_num [upperUnitriangularMat4]

def splitPrincipalEntryMatrix4 (ε : ℝ) (u : V3) (n : N6) : M4 :=
  Matrix.diagonal (splitRoots4 ε u) * upperUnitriangularMat4 n

theorem splitPrincipalEntryMatrix4_upper (ε : ℝ) (u : V3) (n : N6) :
    (splitPrincipalEntryMatrix4 ε u n).IsUpperTriangular := by
  intro i j hij
  rw [splitPrincipalEntryMatrix4,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> dsimp at hij <;> try omega
  all_goals simp [upperUnitriangularMat4]

theorem splitPrincipalEntryMatrix4_det (ε : ℝ) (u : V3) (hu : u ∈ splitRootDomain4) (n : N6) :
    (splitPrincipalEntryMatrix4 ε u n).det = ε := by
  rw [splitPrincipalEntryMatrix4,Matrix.det_mul,Matrix.det_diagonal,
    splitRoots4_prod ε u hu,upperUnitriangularMat4_det_one,mul_one]

theorem splitPrincipalEntryMatrix4_val (ε : ℝ) (hε : |ε| = 1) (u : V3)
    (hu : u ∈ splitRootDomain4) (n : N6) :
    (splitSliceDiag4 ε hε u hu*upperUnitriangularGL4 n).val =
      splitPrincipalEntryMatrix4 ε u n := by
  rw [splitPrincipalEntryMatrix4,Units.val_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def upperFixedDetSlice4 (ε : ℝ) : Set M4 := {A | A.IsUpperTriangular ∧ A.det = ε}

theorem isClosed_upperFixedDetSlice4 (ε : ℝ) : IsClosed (upperFixedDetSlice4 ε) := by
  have he : upperFixedDetSlice4 ε =
      (⋂ i : Fin 4, ⋂ j : Fin 4, ⋂ _ : j < i, {A : M4 | A i j = 0}) ∩ {A | A.det = ε} := by
    ext A
    simp only [upperFixedDetSlice4,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,Matrix.IsUpperTriangular]
    tauto
  rw [he]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)

theorem upperFixedDetSlice4_diagonal_ne_zero (ε : ℝ) (hε : ε ≠ 0)
    (A : M4) (hA : A ∈ upperFixedDetSlice4 ε) (i : Fin 4) :
    A i i ≠ 0 := by
  have h := hA.2
  rw [Matrix.det_of_isUpperTriangular hA.1] at h
  exact fun hi => hε (h.symm.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi))

def principalExtract4 (A : M4) : V3 × N6 :=
  (![A 0 0,A 1 1,A 2 2],
   ![A 0 1/A 0 0,A 0 2/A 0 0,A 0 3/A 0 0,A 1 2/A 1 1,A 1 3/A 1 1,A 2 3/A 2 2])

theorem continuousOn_principalExtract4 (ε : ℝ) (hε : ε ≠ 0) :
    ContinuousOn principalExtract4 (upperFixedDetSlice4 ε) := by
  apply ContinuousOn.prodMk
  · apply continuousOn_pi.mpr
    intro i
    fin_cases i <;> exact (by fun_prop : Continuous (fun A : M4 => A _ _)).continuousOn
  · apply continuousOn_pi.mpr
    intro i
    fin_cases i
    all_goals
      apply ContinuousOn.div
      · exact (by fun_prop : Continuous (fun A : M4 => A _ _)).continuousOn
      · exact (by fun_prop : Continuous (fun A : M4 => A _ _)).continuousOn
      · exact fun A hA => upperFixedDetSlice4_diagonal_ne_zero ε hε A hA _

theorem principalExtract4_mem_domain (ε : ℝ) (hε : ε ≠ 0) (A : M4)
    (hA : A ∈ upperFixedDetSlice4 ε) : (principalExtract4 A).1 ∈ splitRootDomain4 :=
  ⟨upperFixedDetSlice4_diagonal_ne_zero ε hε A hA 0,
    upperFixedDetSlice4_diagonal_ne_zero ε hε A hA 1,
    upperFixedDetSlice4_diagonal_ne_zero ε hε A hA 2⟩

theorem principalExtract4_leftInverse (ε : ℝ) (u : V3) (hu : u ∈ splitRootDomain4) (n : N6) :
    principalExtract4 (splitPrincipalEntryMatrix4 ε u n) = (u,n) := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [principalExtract4,splitPrincipalEntryMatrix4,Matrix.diagonal_mul,
      splitRoots4,upperUnitriangularMat4]
  · funext i
    fin_cases i <;> simp [principalExtract4,splitPrincipalEntryMatrix4,Matrix.diagonal_mul,
      splitRoots4,upperUnitriangularMat4,mul_div_cancel_left₀,hu.1,hu.2.1,hu.2.2]

def principalParameterDomain4 : Set (V3 × (N6 × K4)) := {p | p.1 ∈ splitRootDomain4}

/-- Every nonzero value in the principal slice is contained in a compact
parameter set bounded away from zero diagonal entries. -/
theorem admissibleArchTest4_compact_principalParameters (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε| = 1) :
    ∃ L : Set (V3 × (N6 × K4)), IsCompact L ∧ L ⊆ principalParameterDomain4 ∧
      ∀ (u : V3) (hu : u ∈ splitRootDomain4) (n : N6) (k : K4),
        f (k.val⁻¹*splitSliceDiag4 ε hε u hu*upperUnitriangularGL4 n*k.val) ≠ 0 →
          (u,n,k) ∈ L := by
  let : CompactSpace K4 := isCompact_iff_compactSpace.mp (isCompact_orthInGL 4)
  have hε' : ε ≠ 0 := abs_ne_zero.mp (by rw [hε]; norm_num)
  obtain ⟨S,hS,hSc⟩ := admissibleArchTest4_compact_detOne f hf
  let J (p : K4 × M4) : M4 := p.1.val.val*p.2*(p.1.val⁻¹).val
  let B := J '' ((Set.univ : Set K4) ×ˢ S)
  have hJ : Continuous J := by
    apply Continuous.mul
    · exact (((realGL_chart 4).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_snd)
    · exact (realGL_chart 4).continuous.comp ((continuous_subtype_val.comp continuous_fst).inv)
  have hB : IsCompact B := (isCompact_univ.prod hS).image hJ
  let T := B ∩ upperFixedDetSlice4 ε
  have hT : IsCompact T := hB.inter_right (isClosed_upperFixedDetSlice4 ε)
  let E := principalExtract4 '' T
  have hE : IsCompact E := hT.image_of_continuousOn
    ((continuousOn_principalExtract4 ε hε').mono inter_subset_right)
  let L := (fun p : (V3 × N6) × K4 => (p.1.1,p.1.2,p.2)) '' (E ×ˢ (Set.univ : Set K4))
  have hL : IsCompact L := (hE.prod isCompact_univ).image (by fun_prop)
  refine ⟨L,hL,?_,?_⟩
  · rintro p ⟨⟨q,k⟩,⟨⟨A,hA,rfl⟩,_⟩,rfl⟩
    exact principalExtract4_mem_domain ε hε' A hA.2
  · intro u hu n k hn
    let g := k.val⁻¹*splitSliceDiag4 ε hε u hu*upperUnitriangularGL4 n*k.val
    have hg : |g.val.det| = 1 := by
      have hd : g.val.det = ε := by
        calc
          _ = (k.val⁻¹*(splitSliceDiag4 ε hε u hu*upperUnitriangularGL4 n)*k.val).val.det := by
            congr 1; congr 1; dsimp only [g]; group
          _ = (splitSliceDiag4 ε hε u hu*upperUnitriangularGL4 n).val.det := by
            simp only [Units.val_mul,Matrix.det_mul]
            have h : (k.val⁻¹).val.det*k.val.val.det = 1 := by
              rw [← Matrix.det_mul]
              change (k.val⁻¹*k.val).val.det = 1
              simp
            rw [mul_right_comm,h,one_mul]
          _ = ε := by rw [splitPrincipalEntryMatrix4_val ε hε u hu n,splitPrincipalEntryMatrix4_det ε u hu n]
      rwa [hd]
    have hgS : g.val ∈ S := hSc g hg hn
    have hA : splitPrincipalEntryMatrix4 ε u n ∈ T := by
      refine ⟨⟨(k,g.val),⟨Set.mem_univ _,hgS⟩,?_⟩,
        splitPrincipalEntryMatrix4_upper ε u n,splitPrincipalEntryMatrix4_det ε u hu n⟩
      rw [← splitPrincipalEntryMatrix4_val ε hε u hu n]
      change (k.val*g*k.val⁻¹).val = _
      congr 1
      dsimp only [g]
      group
    exact ⟨((u,n),k),⟨⟨splitPrincipalEntryMatrix4 ε u n,hA,principalExtract4_leftInverse ε u hu n⟩,
      Set.mem_univ _⟩,rfl⟩

end TruthMines.Results.GL4BeyondEndoscopy
