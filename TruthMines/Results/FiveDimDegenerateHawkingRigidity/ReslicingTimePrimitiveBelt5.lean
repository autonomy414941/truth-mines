/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingNearHorizon5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-- Integrate along the actual orbit for an arbitrary signed length,
using a fixed compact integration interval. -/
def beltTimePrimitive (f : Vec3→ℝ) (Ω₁ Ω₂ t : ℝ) (x : Vec3) : ℝ :=
  t*(∫ s in (0:ℝ)..1, f (shiftBelt x (s*t*Ω₁) (s*t*Ω₂)))

def beltTimeShiftCLM (Ω₁ Ω₂ t : ℝ) : Vec3×ℝ→L[ℝ] Vec3 :=
  ContinuousLinearMap.fst ℝ Vec3 ℝ+
    (ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight (t • angularVector Ω₁ Ω₂)

lemma beltTimeShiftCLM_apply (Ω₁ Ω₂ t : ℝ) (p : Vec3×ℝ) :
    beltTimeShiftCLM Ω₁ Ω₂ t p=shiftBelt p.1 (p.2*t*Ω₁) (p.2*t*Ω₂) := by
  ext i
  fin_cases i <;> simp [beltTimeShiftCLM,shiftBelt,angularVector,basisVec3,EuclideanSpace.single] <;> ring

lemma beltTimePrimitive_smooth {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    (Ω₁ Ω₂ t : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (beltTimePrimitive f Ω₁ Ω₂ t) beltDomain3 := by
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ beltTimeShiftCLM Ω₁ Ω₂ t) (beltDomain3×ˢ univ) :=
    hf.comp (beltTimeShiftCLM Ω₁ Ω₂ t).contDiff.contDiffOn (fun p hp => by
      rw [beltTimeShiftCLM_apply]; exact shiftBelt_mem hp.1 _ _)
  unfold beltTimePrimitive
  apply contDiffOn_const.mul
  have h := contDiffOn_intervalIntegral_finiteDim isOpen_beltDomain3 zero_le_one (ε_s:=1) zero_lt_one
    (hf'.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  simpa only [Function.comp_apply,beltTimeShiftCLM_apply] using h

lemma beltTimePrimitive_partial {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    (Ω₁ Ω₂ t : ℝ) {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    pderiv3 a (beltTimePrimitive f Ω₁ Ω₂ t) x =
      beltTimePrimitive (pderiv3 a f) Ω₁ Ω₂ t x := by
  let L := beltTimeShiftCLM Ω₁ Ω₂ t
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ L) (beltDomain3×ˢ univ) :=
    hf.comp L.contDiff.contDiffOn (fun p hp => by
      change beltTimeShiftCLM Ω₁ Ω₂ t p∈beltDomain3
      rw [beltTimeShiftCLM_apply]; exact shiftBelt_mem hp.1 _ _)
  have hh : beltTimePrimitive f Ω₁ Ω₂ t=(fun x => t*(∫ s in (0:ℝ)..1,(f ∘ L) (x,s))) := by
    funext y
    unfold beltTimePrimitive
    simp [L,beltTimeShiftCLM_apply]
  rw [hh]
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∫ s in (0:ℝ)..1,(f ∘ L) (y,s)) beltDomain3 :=
    contDiffOn_intervalIntegral_finiteDim isOpen_beltDomain3 zero_le_one (ε_s:=1) zero_lt_one
      (hf'.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  unfold pderiv3 Coordinate.partialAlong
  rw [fderiv_const_mul ((hs.contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp))]
  simp only [_root_.smul_apply,smul_eq_mul]
  rw [fderiv_intervalIntegral_eval isOpen_beltDomain3 zero_le_one (ε_s:=1) zero_lt_one
    (hf'.mono (Set.prod_mono subset_rfl (Set.subset_univ _))) hx]
  unfold beltTimePrimitive
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have hm : L (x,s)∈beltDomain3 := by
    change beltTimeShiftCLM Ω₁ Ω₂ t (x,s)∈beltDomain3
    rw [beltTimeShiftCLM_apply]; exact shiftBelt_mem hx _ _
  have hd := ((hf.contDiffAt (isOpen_beltDomain3.mem_nhds hm)).differentiableAt (by simp))
  change fderiv ℝ (f ∘ L) (x,s) (basisVec3 a,0)=_
  rw [(hd.hasFDerivAt.comp (x,s) L.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  have hL : L (basisVec3 a,0)=basisVec3 a := by simp [L,beltTimeShiftCLM]
  rw [hL]
  rw [show L (x,s)=shiftBelt x (s*t*Ω₁) (s*t*Ω₂) from beltTimeShiftCLM_apply Ω₁ Ω₂ t (x,s)]

lemma beltTimePrimitive_ftc {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    (Ω₁ Ω₂ t : ℝ) {x : Vec3} (hx : x∈beltDomain3) :
    beltTimePrimitive (beltLie Ω₁ Ω₂ f) Ω₁ Ω₂ t x=
      f (shiftBelt x (t*Ω₁) (t*Ω₂))-f x := by
  let γ := fun s : ℝ => shiftBelt x (s*t*Ω₁) (s*t*Ω₂)
  have hγ (s : ℝ) : HasDerivAt γ (t • angularVector Ω₁ Ω₂) s := by
    have h := (hasDerivAt_id s).smul_const (t • angularVector Ω₁ Ω₂)
    rw [one_smul] at h
    have he : γ=fun s => x+s • (t • angularVector Ω₁ Ω₂) := by
      funext s
      unfold γ shiftBelt angularVector
      module
    rw [he]
    exact h.const_add x
  have hd (s : ℝ) : HasDerivAt (fun s => f (γ s))
      (t*beltLie Ω₁ Ω₂ f (γ s)) s := by
    have hm : γ s∈beltDomain3 := shiftBelt_mem hx _ _
    have h := ((hf.contDiffAt (isOpen_beltDomain3.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ s)
    change HasDerivAt (fun s => f (γ s)) _ s at h
    rw [map_smul,smul_eq_mul] at h
    exact h
  have hf' := beltLie_smooth hf Ω₁ Ω₂
  have hc : Continuous (fun s => beltLie Ω₁ Ω₂ f (γ s)) := by
    rw [←continuousOn_univ]
    exact hf'.continuousOn.comp (continuous_iff_continuousAt.mpr (fun s => (hγ s).continuousAt)).continuousOn
      (fun s _ => shiftBelt_mem hx _ _)
  unfold beltTimePrimitive
  rw [←intervalIntegral.integral_const_mul]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun s _ => hd s) ((hc.const_mul t).intervalIntegrable 0 1)
  change (∫ s in (0:ℝ)..1,t*beltLie Ω₁ Ω₂ f (γ s))=f (γ 1)-f (γ 0) at he
  simpa [γ,shiftBelt_zero] using he

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
