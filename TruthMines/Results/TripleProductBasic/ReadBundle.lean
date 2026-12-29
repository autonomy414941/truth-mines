/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ReadAmbient
public import TruthMines.Results.TripleProductBasic.FrameTopology
public import TruthMines.Results.TripleProductBasic.ContinuousInput

/-!
# Restriction to the triangular chart without assuming chart regularity
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

variable {v} {b : Physical v} {F : Bundle v} {ξ : Scale v}

public lemma read_smooth (hr : physicalSmooth v b) :
    smooth v (restriction v (normalized v b)) := by
  intro x
  let p : Domain v → Ambient v := fun z =>
    coordinates v (fun i => x.T i) (fun i => x.κ i) z.1 z.2.2
  have hp : Continuous p :=
    continuous_coordinates _ _ continuous_fst continuous_snd.snd
  have ho (z) : p z ∈ openOrbit v :=
    ⟨_,_,_,_,1,(turn_one (p z)).symm⟩
  let g : Domain v → Groups v := fun z i =>
    shear v (z.2.1 i) * iwasawaDiagonal v (x.diagonal i)
  have hg : Continuous g := by
    have hy : Continuous (shear v) := continuous_root v _ _ (by decide)
    exact continuous_pi fun i =>
      (hy.comp ((continuous_apply i).comp continuous_snd.fst)).mul continuous_const
  exact (IsLocallyConstant.const _).mul
    (hr.comp_continuous ((hp.subtype_mk ho).prodMk hg))

public lemma matrix_level {m : Exponents} {u : Uppers v} {T κ : Orders}
    {w : Angles v} {d : LocalField v} (h : integralModel v F)
    (hn : F T κ w d (matrixTuple u m 1) ≠ 0) :
    (Base.read T κ m).diagonal = m := by
  have he (i) := (h _ _ _ _ _ hn).2 i
  funext i
  have hd := (he i).1
  have hu := (he i).2
  simp only [matrixTuple,Pi.one_apply,Subgroup.coe_one,mul_one,Units.val_mul] at hd hu
  have h₀ : m i 0 + m i 1 + m i 2 = 0 := by
    rw [Matrix.det_mul,unitriangular_det,one_mul] at hd
    change ‖(Matrix.diagonal (fun j => power v (m i j))).det‖ = 1 at hd
    rw [Matrix.det_diagonal,norm_prod,Fin.prod_univ_three,norm_power,norm_power,norm_power,
      ← zpow_add₀ v.step_pos.ne',← zpow_add₀ v.step_pos.ne',← zpow_zero v.step] at hd
    have hi := (step_cmp v _ _).mp hd.le
    have hj := (step_cmp v _ _).mp hd.ge
    omega
  have hl (j : B) (hj : j ≠ 0) : 0 ≤ m i j := by
    have hb := hu j hj j
    change ‖((u i).val.val * Matrix.diagonal (fun l => power v (m i l))) j j‖ ≤ 1 at hb
    rw [Matrix.mul_diagonal,Upper.lower _ le_rfl,ite_eq_left rfl,one_mul,norm_power,
      ← zpow_zero v.step,step_cmp] at hb
    omega
  funext j
  have h₁ := hl 1 (by decide)
  have h₂ := hl 2 (by decide)
  fin_cases j <;> simp [Base.diagonal,Base.read] <;> omega

public lemma read_chart (hr : compactRight v F) (hu : radical v ξ F)
    (hi : integralModel v F) : Lifts ξ (restriction v F) F := by
  intro T κ w d u m k
  have he : matrixTuple u m k = fun i => matrixTuple u m 1 i * (k i).val := by
    funext i
    simp [matrixTuple]
  rw [he,hr,value]
  split
  next hm =>
    let r := fun i => Upper.translate (lastRoot u i)
    let a : Uppers v := u * r⁻¹
    have ha (i) : (a i).val.val 1 2 = 0 := by
      simp only [a,r,Pi.mul_apply,Pi.inv_apply,Upper.second,Upper.second_inv,
        Upper.translate_second,lastRoot,add_neg_cancel]
    have hq : TruthMines.Results.TripleProductBasic.charge v ξ T a =
        TruthMines.Results.TripleProductBasic.charge v ξ T u := by
      simp only [TruthMines.Results.TripleProductBasic.charge,a,r,Pi.mul_apply,Pi.inv_apply,
        Upper.first,Upper.first_inv,Upper.translate_first,neg_zero,add_zero]
    let g : Groups v := fun i => shear v (lastRoot u i) * iwasawaDiagonal v (m i)
    have hg : matrixTuple u m 1 = fun i => (a i).val * g i := by
      funext i
      change (u i).val * iwasawaDiagonal v (m i) * 1 = (u i).val * (r i).val⁻¹ *
        ((r i).val * iwasawaDiagonal v (m i))
      group
    rw [restriction,hm,hg,hu _ _ _ _ _ _ ha,hq]
    rfl
  next hm =>
    by_contra hn
    exact hm (matrix_level hi hn)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
