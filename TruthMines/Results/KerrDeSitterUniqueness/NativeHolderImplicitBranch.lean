/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBaseZero
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBorderDerivative
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic

/-! # Local continuation of the genuine bordered equation

The ordinary Banach implicit function theorem is applied to the
external horizon-area parameter of the actual augmented map.
Invertibility of the full bordered derivative is discharged
separately by the actual Fredholm and infinitesimal kernel arguments.
The local branch stays in the positive reciprocal-modulus and common
corner-unit domain. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter
open scoped NNReal ContDiff Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus

section AbstractBranch

variable {D V:Type*}
  [NormedAddCommGroup D][NormedSpace ℝ D][CompleteSpace D]
  [NormedAddCommGroup V][NormedSpace ℝ V][CompleteSpace V]

theorem exists_local_zero_branch_unique (G:D×ℝ→V)(z₀:D)(a₀:ℝ)
    (hG:ContDiffAt ℝ ∞ G (z₀,a₀))(hzero:G (z₀,a₀)=0)
    (hInv:(fderiv ℝ (fun z:D=>G (z,a₀)) z₀).IsInvertible)
    (U:Set D)(hU:IsOpen U)(hz₀:z₀∈U):
    ∃ ψ:ℝ→D,ContDiffAt ℝ ∞ ψ a₀∧ψ a₀=z₀∧
      (∀ᶠ a in 𝓝 a₀,ψ a∈U∧G (ψ a,a)=0)∧
      (∀ᶠ w in 𝓝 (z₀,a₀),G w=0 ↔ ψ w.2=w.1):=by
  let F:ℝ×D→V:=fun w=>G (w.2,w.1)
  have hf:ContDiffAt ℝ ∞ F (a₀,z₀):=
    hG.comp (a₀,z₀) (contDiffAt_snd.prodMk contDiffAt_fst)
  let I:D→L[ℝ](ℝ×D):=ContinuousLinearMap.inr ℝ ℝ D
  have hi:HasFDerivAt (fun z:D=>(a₀,z)) I z₀:=
    (hasFDerivAt_const a₀ z₀).prodMk (hasFDerivAt_id z₀)
  have hd:HasFDerivAt (fun z:D=>G (z,a₀))
      ((fderiv ℝ F (a₀,z₀)).comp I) z₀:=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp z₀ hi
  have hInv':((fderiv ℝ F (a₀,z₀)).comp I).IsInvertible:=by
    rw [←hd.fderiv]
    exact hInv
  let ψ:=hf.implicitFunction (by simp) hInv'
  have hs:ContDiffAt ℝ ∞ ψ a₀:=hf.contDiffAt_implicitFunction (by simp) hInv'
  have he:ψ a₀=z₀:=hf.implicitFunction_apply_self (by simp) hInv'
  have heq:∀ᶠ a in 𝓝 a₀,G (ψ a,a)=0:=by
    simpa only [ψ,F,hzero] using hf.eventually_apply_implicitFunction (by simp) hInv'
  have hm:∀ᶠ a in 𝓝 a₀,ψ a∈U:=hs.continuousAt.tendsto (he.symm ▸ hU.mem_nhds hz₀)
  have H := hf.eventually_apply_eq_iff_implicitFunction (by simp) hInv'
  have ht : Tendsto (fun w:D×ℝ=>(w.2,w.1)) (𝓝 (z₀,a₀)) (𝓝 (a₀,z₀)) :=
    by exact (continuous_snd.prodMk continuous_fst).continuousAt
  refine ⟨ψ,hs,he,hm.and heq,?_⟩
  exact (ht.eventually H).mono (fun w hw=>by simpa only [F,ψ,hzero] using hw)

theorem exists_local_zero_branch (G:D×ℝ→V)(z₀:D)(a₀:ℝ)
    (hG:ContDiffAt ℝ ∞ G (z₀,a₀))(hzero:G (z₀,a₀)=0)
    (hInv:(fderiv ℝ (fun z:D=>G (z,a₀)) z₀).IsInvertible)
    (U:Set D)(hU:IsOpen U)(hz₀:z₀∈U):
    ∃ ψ:ℝ→D,ContDiffAt ℝ ∞ ψ a₀∧ψ a₀=z₀∧
      ∀ᶠ a in 𝓝 a₀,ψ a∈U∧G (ψ a,a)=0:=by
  obtain ⟨ψ,hs,he,hb,_⟩:=exists_local_zero_branch_unique G z₀ a₀ hG hzero hInv U hU hz₀
  exact ⟨ψ,hs,he,hb⟩

end AbstractBranch
end TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus

open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))
local notation "T" => ((Fin 4→Y)×(Fin 4→ℝ))

theorem nativeHolder_local_unique_branch (hα:0<α)(ha:α≤1)(S:Space)(T₀:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T₀) S.μ j.succ)
    (hInv:(fderiv ℝ
      (holderUnknownMap (m:=m) C hα ha S.Λ T₀.J
        (nativeHolderFields (n:=m+2) ha S T₀ 0) S.horizonAreaLeft)
      (nativeHolderFields (n:=m+2) ha S T₀,(S.μ⁻¹,0))).IsInvertible):
    let u₀:=nativeHolderFields (n:=m+2) ha S T₀
    ∃ ψ:ℝ→D,ContDiffAt ℝ ∞ ψ S.horizonAreaLeft∧
      ψ S.horizonAreaLeft=(u₀,(S.μ⁻¹,0))∧
      (∀ᶠ a in 𝓝 S.horizonAreaLeft,
        0<(ψ a).2.1∧
        (∀j,((ψ a).1,(ψ a).2.1)∈holderCornerDomain (m:=m) (C j) ha)∧
        holderAugmentedMap C hα ha S.Λ T₀.J (u₀ 0) (ψ a,a)=0)∧
      (∀ᶠ w in 𝓝 ((u₀,(S.μ⁻¹,0)),S.horizonAreaLeft),
        holderAugmentedMap C hα ha S.Λ T₀.J (u₀ 0) w=0↔ψ w.2=w.1):=by
  let u₀:=nativeHolderFields (n:=m+2) ha S T₀
  let z₀:D:=(u₀,(S.μ⁻¹,0))
  let A₀:=S.horizonAreaLeft
  let G:D×ℝ→T:=holderAugmentedMap (m:=m) C hα ha S.Λ T₀.J (u₀ 0)
  have hr(p:OrbitPlane):u₀ 0 p=(nativeRegularFields S T₀).r p:=
    (nativeHolderFields_values (n:=m+2) ha S T₀ p).1
  have hav(p:OrbitPlane):u₀ 1 p=(nativeRegularFields S T₀).a p:=
    (nativeHolderFields_values (n:=m+2) ha S T₀ p).2.1
  have hz(j:Fin 3):(u₀,S.μ⁻¹)∈holderCornerDomain (m:=m) (C j) ha:=
    holderCornerDomain_background (m:=m) (C j) ha hr hav rfl
  have hG:ContDiffAt ℝ ∞ G (z₀,A₀):=
    holderAugmentedMap_smoothAt (m:=m) C hα ha S.Λ T₀.J (u₀ 0) (w:=(z₀,A₀)) hz
  have h0:G (z₀,A₀)=0:=nativeHolderAugmentedMap_zero (m:=m) hα ha S T₀ C
  let U:Set D:={z|0<z.2.1}∩⋂j:Fin 3,(fun z:D=>(z.1,z.2.1))⁻¹'
    holderCornerDomain (m:=m) (C j) ha
  have hU:IsOpen U:=
    (isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)).inter
      (isOpen_iInter_of_finite fun j=>(holderCornerDomain_open (m:=m) (C j) ha).preimage
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hz₀:z₀∈U:=⟨inv_pos.mpr S.μ_pos,mem_iInter.mpr hz⟩
  obtain ⟨ψ,hs,he,hψ,huq⟩:=HolderMapCalculus.exists_local_zero_branch_unique
    G z₀ A₀ hG h0 hInv U hU hz₀
  refine ⟨ψ,hs,he,?_,huq⟩
  filter_upwards [hψ] with a ha'
  exact ⟨ha'.1.1,fun j=>mem_iInter.mp ha'.1.2 j,ha'.2⟩

theorem nativeHolder_local_branch (hα:0<α)(ha:α≤1)(S:Space)(T₀:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T₀) S.μ j.succ)
    (hInv:(fderiv ℝ
      (holderUnknownMap (m:=m) C hα ha S.Λ T₀.J
        (nativeHolderFields (n:=m+2) ha S T₀ 0) S.horizonAreaLeft)
      (nativeHolderFields (n:=m+2) ha S T₀,(S.μ⁻¹,0))).IsInvertible):
    let u₀:=nativeHolderFields (n:=m+2) ha S T₀
    ∃ ψ:ℝ→D,ContDiffAt ℝ ∞ ψ S.horizonAreaLeft∧
      ψ S.horizonAreaLeft=(u₀,(S.μ⁻¹,0))∧
      ∀ᶠ a in 𝓝 S.horizonAreaLeft,
        0<(ψ a).2.1∧
        (∀j,((ψ a).1,(ψ a).2.1)∈holderCornerDomain (m:=m) (C j) ha)∧
        holderAugmentedMap C hα ha S.Λ T₀.J (u₀ 0) (ψ a,a)=0:=by
  obtain ⟨ψ,hs,he,hb,_⟩:=nativeHolder_local_unique_branch (m:=m) hα ha S T₀ C hInv
  exact ⟨ψ,hs,he,hb⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
