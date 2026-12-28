/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingIntrinsicHessian5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingClosedRange5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def hessOfEntries (m : Fin 4→Fin 4→ℝ) : Hess4 :=
  ∑ i : Fin 4, (proj4CLM i).smulRight (∑ j : Fin 4, m i j • proj4CLM j)

lemma hessOfEntries_eval (m : Fin 4→Fin 4→ℝ) (u v : Vec4) :
    hessOfEntries m u v=∑ i : Fin 4,∑ j : Fin 4,m i j*u i*v j := by
  simp only [hessOfEntries,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    change u i * (m i j * v j)=_
    ring

lemma hessOfEntries_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {m : E→Fin 4→Fin 4→ℝ}
    (hm : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => m q i j) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => hessOfEntries (m q)) U := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  simp only [hessOfEntries_eval]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((hm i j).mul contDiffOn_const).mul contDiffOn_const

lemma hess_ext {A B : Hess4} (h : ∀ i j : Fin 4, A (basisVec4 i) (basisVec4 j)=B (basisVec4 i) (basisVec4 j)) :
    A=B := by
  ext u v
  change A u v=B u v
  rw [chart4_frame u,chart4_frame v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  simp_rw [h]

lemma hess_fderiv_entries {U : Set Vec4} (hU : IsOpen U) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {q : Vec4} (hq : q∈U) (i j : Fin 4) :
    fderiv ℝ (fderiv ℝ f) q (basisVec4 i) (basisVec4 j)=pderiv4 i (pderiv4 j f) q := by
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hd := ((hs.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  have hh := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=q) (c:=basisVec4 j))
  change HasFDerivAt (pderiv4 j f) _ q at hh
  change _=fderiv ℝ (pderiv4 j f) q (basisVec4 i)
  rw [hh.fderiv]
  simp

lemma hess_of_entries_actual {U : Set Vec4} (hU : IsOpen U) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {q : Vec4} (hq : q∈U) :
    hessOfEntries (fun i j => pderiv4 i (pderiv4 j f) q)=fderiv ℝ (fderiv ℝ f) q := by
  apply hess_ext
  intro i j
  rw [hess_fderiv_entries hU hf hq,hessOfEntries_eval]
  fin_cases i <;> fin_cases j <;> simp [basisVec4,EuclideanSpace.single]

def normalProj4 (S : CompactT2HorizonShell3) (q : Vec4) : Vec4→L[ℝ] Vec4 :=
  ∑ i : Fin 4, (proj4CLM i).smulRight (S.gradR4 q i • S.gradR4 q)

def tangentProj4CLM (S : CompactT2HorizonShell3) (q : Vec4) : Vec4→L[ℝ] Vec4 :=
  ContinuousLinearMap.id ℝ Vec4-normalProj4 S q

lemma normalProj4_apply (S : CompactT2HorizonShell3) (q v : Vec4) :
    normalProj4 S q v=(@inner ℝ Vec4 _ (S.gradR4 q) v) • S.gradR4 q := by
  unfold normalProj4
  ext i
  simp [PiLp.inner_apply,Fin.sum_univ_four,proj4CLM]
  ring

lemma tangentProj4CLM_apply (S : CompactT2HorizonShell3) (q v : Vec4) :
    tangentProj4CLM S q v=S.tangentProj4 q v := by
  unfold tangentProj4CLM CompactT2HorizonShell3.tangentProj4
  rw [_root_.sub_apply,normalProj4_apply]
  rfl

lemma tangentProj4CLM_smooth (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (tangentProj4CLM S) S.U_shell := by
  have hn := S.contDiffOn_gradR4
  have hc (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => S.gradR4 q i) S.U_shell :=
    (proj4CLM i).contDiff.comp_contDiffOn hn
  have he : ∀ q : Vec4, normalProj4 S q=∑ i : Fin 4,
      S.gradR4 q i • (proj4CLM i).smulRight (S.gradR4 q) := by
    intro q
    ext v j
    simp [normalProj4,Fin.sum_univ_four]
    ring
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ContinuousLinearMap.id ℝ Vec4-normalProj4 S q) S.U_shell
  apply contDiffOn_const.sub
  rw [show normalProj4 S=(fun q => ∑ i : Fin 4, S.gradR4 q i • (proj4CLM i).smulRight (S.gradR4 q)) from funext he]
  have hsm (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => (proj4CLM i).smulRight (S.gradR4 q)) S.U_shell :=
    ((ContinuousLinearMap.smulRightL ℝ Vec4 Vec4 (proj4CLM i)).contDiff.comp_contDiffOn hn)
  exact ContDiffOn.sum fun i _ => (hc i).smul (hsm i)

lemma tangentProj4CLM_normal (S : CompactT2HorizonShell3) {q : Vec4} (hq : q∈S.U_shell) :
    tangentProj4CLM S q (S.gradR4 q)=0 := by
  rw [tangentProj4CLM_apply]
  unfold CompactT2HorizonShell3.tangentProj4
  rw [S.inner_gradR4_self hq,one_smul,sub_self]

lemma tangentProj4CLM_fixed (S : CompactT2HorizonShell3) {q v : Vec4}
    (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0) : tangentProj4CLM S q v=v := by
  rw [tangentProj4CLM_apply]
  unfold CompactT2HorizonShell3.tangentProj4
  rw [hv,zero_smul,sub_zero]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
