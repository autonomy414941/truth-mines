/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTimePrimitiveDrift5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingRadialOperator5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

local instance : NormedAddCommGroup Grad4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Grad4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] ℝ))
local instance : NormedAddCommGroup Hess4 := inferInstanceAs (NormedAddCommGroup (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))
local instance : NormedSpace ℝ Hess4 := inferInstanceAs (NormedSpace ℝ (Vec4→L[ℝ] Vec4→L[ℝ] ℝ))

lemma horizonP_add {S : CompactT2HorizonShell3} {g : Sym2Field5} {f h : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h S.U_shell)
    {q : Vec4} (hq : q∈S.U_shell) :
    horizonP S g (fun x => f x+h x) q=horizonP S g f q+horizonP S g h q := by
  have hd (x : Vec4) (hx : x∈S.U_shell) :
      fderiv ℝ (fun x => f x+h x) x=fderiv ℝ f x+fderiv ℝ h x :=
    (((hf.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.add
      ((hh.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hv : fderiv ℝ (fun x => f x+h x)=ᶠ[𝓝 q] fun x => fderiv ℝ f x+fderiv ℝ h x := by
    filter_upwards [S.isOpen_shell.mem_nhds hq] with x hx
    exact hd x hx
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) S.U_shell := hf.fderiv_of_isOpen S.isOpen_shell (by simp)
  have hdh : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ h) S.U_shell := hh.fderiv_of_isOpen S.isOpen_shell (by simp)
  have hdd : fderiv ℝ (fun x => fderiv ℝ f x+fderiv ℝ h x) q=
      fderiv ℝ (fderiv ℝ f) q+fderiv ℝ (fderiv ℝ h) q :=
    (((hdf.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.add
      ((hdh.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt).fderiv
  unfold horizonP
  rw [hv.fderiv_eq,hdd,hd q hq,connectionGradientHess_add,
    show fderiv ℝ (fderiv ℝ f) q+fderiv ℝ (fderiv ℝ h) q-
        (connectionGradientHess S g q (fderiv ℝ f q)+connectionGradientHess S g q (fderiv ℝ h q))=
      (fderiv ℝ (fderiv ℝ f) q-connectionGradientHess S g q (fderiv ℝ f q))+
      (fderiv ℝ (fderiv ℝ h) q-connectionGradientHess S g q (fderiv ℝ h q)) by abel,pullHess_add]

lemma horizonP_smul {S : CompactT2HorizonShell3} {g : Sym2Field5} {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) (c : ℝ)
    {q : Vec4} (hq : q∈S.U_shell) :
    horizonP S g (fun x => c*f x) q=c • horizonP S g f q := by
  have hd (x : Vec4) (hx : x∈S.U_shell) :
      fderiv ℝ (fun x => c*f x) x=c • fderiv ℝ f x :=
    fderiv_const_mul ((hf.contDiffAt (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)) c
  have hev : fderiv ℝ (fun x => c*f x)=ᶠ[𝓝 q] fun x => c • fderiv ℝ f x := by
    filter_upwards [S.isOpen_shell.mem_nhds hq] with x hx
    exact hd x hx
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) S.U_shell := hf.fderiv_of_isOpen S.isOpen_shell (by simp)
  have hdd : fderiv ℝ (fun x => c • fderiv ℝ f x) q=c • fderiv ℝ (fderiv ℝ f) q :=
    fderiv_const_smul ((hs.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)) c
  unfold horizonP
  rw [hev.fderiv_eq,hdd,hd q hq,connectionGradientHess_smul,←smul_sub,pullHess_smul]

lemma horizonP_const (S : CompactT2HorizonShell3) (g : Sym2Field5) (c : ℝ) (q : Vec4) :
    horizonP S g (fun _ => c) q=0 := by
  have hz := connectionGradientHess_smul S g q 0 (0:Grad4)
  simp only [zero_smul] at hz
  unfold horizonP
  have hf : fderiv ℝ (fun _ : Vec4 => c)=(fun _ => (0:Grad4)) := fderiv_const (𝕜:=ℝ) c
  have hh : fderiv ℝ (fun _ : Vec4 => (0:Grad4))=(fun _ => (0:Hess4)) := fderiv_const (𝕜:=ℝ) (0:Grad4)
  rw [hf,hh]
  change pullHess (tangentProj4CLM S q) (0-connectionGradientHess S g q 0)=0
  rw [hz,sub_zero]
  ext u v
  change pullHess (tangentProj4CLM S q) 0 u v=0
  simp

lemma ambientDrift_add {S : CompactT2HorizonShell3} {f h : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h S.U_shell)
    {q : Vec4} (hq : q∈S.U_shell) (Ω₁ Ω₂ : ℝ) :
    ambientDrift Ω₁ Ω₂ (fun x => f x+h x) q=
      ambientDrift Ω₁ Ω₂ f q+ambientDrift Ω₁ Ω₂ h q := by
  unfold ambientDrift
  rw [fderiv_fun_add ((hf.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp))
    ((hh.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp))]
  rfl

lemma ambientDrift_smul {S : CompactT2HorizonShell3} {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) (c : ℝ)
    {q : Vec4} (hq : q∈S.U_shell) (Ω₁ Ω₂ : ℝ) :
    ambientDrift Ω₁ Ω₂ (fun x => c*f x) q=c*ambientDrift Ω₁ Ω₂ f q := by
  unfold ambientDrift
  rw [fderiv_const_mul ((hf.contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp))]
  rfl

lemma ambientDrift_const (Ω₁ Ω₂ c : ℝ) (q : Vec4) :
    ambientDrift Ω₁ Ω₂ (fun _ => c) q=0 := by simp [ambientDrift]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
