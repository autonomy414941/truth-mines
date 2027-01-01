/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductFiniteSolve
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductMean

/-! # The finite zero-mean solution on every power space

The actual unshifted Laplacian has mean zero on each power mode.
Induction on total degree proves that its finite-dimensional range,
together with the constants, spans the entire finite power space.
Consequently every finite zero-mean forcing has an exact solution.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1300000

open Set Function Submodule
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {k : ℝ} {α : ℝ≥0}
local notation "S" => sphereProduct (i:=i) (j:=j) k
local notation "X" => ZonalSpace (ZonalRadialSpace i)
local notation "Y" => ZonalSpace (ZonalRadialSpace j)
local notation "PS" => spherePowerSpace (i:=i) (j:=j) (k:=k)

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

theorem one_mem_powerSpace (N : ℕ) : (1:C(S,ℝ))∈PS N := by
  simpa [spherePowerMode] using spherePowerMode_mem (k:=k) (i:=i) (j:=j)
    axisUnit axisUnit axisUnit_norm axisUnit_norm (p:=0) (q:=0) (N:=N) (by omega)

def sphereConstant (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k)
    (m : ℕ) : SphereProductHolder χ m α :=
  powerModeHolder hk hα χ m axisUnit axisUnit 0 0

theorem restrictLinear_constant (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k)
    (m : ℕ) : restrictLinear χ m α (sphereConstant hk hα χ m)=1 := by
  rw [sphereConstant,restrictLinear_powerMode,spherePowerMode]
  simp

theorem laplace_zero_constant (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k) :
    laplaceCLM (m:=m) hk hα χ 0 (sphereConstant hk hα χ (m+2))=0 := by
  apply restrictLinear_injective hk
  rw [map_zero,sphereConstant,restrictLinear_laplaceMode hk hα χ m 0 axisUnit axisUnit
    axisUnit_norm axisUnit_norm]
  simp

/-- The native surface mean of the Laplacian of a genuine power mode
is zero. -/
theorem mean_laplaceMode_zero (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (a : X) (b : Y)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (p q : ℕ) :
    sphereMean hk (restrictLinear χ m α
      (laplaceCLM hk hα χ 0 (powerModeHolder hk hα χ (m+2) a b p q)))=0 := by
  rw [restrictLinear_laplaceMode hk hα χ m 0 a b ha hb p q]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,sphereMean_powerMode hk a b ha hb]
  calc
    _ = k^2*((p:ℝ)*((p:ℝ)-1)*latitudePowerMoment i (p-2) -
          (p:ℝ)*((p:ℝ)+i)*latitudePowerMoment i p)*latitudePowerMoment j q +
        latitudePowerMoment i p*((q:ℝ)*((q:ℝ)-1)*latitudePowerMoment j (q-2) -
          (q:ℝ)*((q:ℝ)+j)*latitudePowerMoment j q) := by ring
    _ = _ := by rw [latitudePowerMoment_recurrence i p,latitudePowerMoment_recurrence j q]; ring

private def zeroPowerMap (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k)
    (m N : ℕ) : PS N→ₗ[ℝ] C(S,ℝ) :=
  (restrictLinear χ m α).comp ((laplaceCLM hk hα χ 0).toLinearMap.comp
    (liftPowerSpace hk hα χ (m+2) N))

private theorem zeroPowerMap_mean_zero (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m N : ℕ) (v : PS N) :
    sphereMean hk (zeroPowerMap hk hα χ m N v)=0 := by
  let F := zeroPowerMap hk hα χ m N
  let Q := (sphereMean hk ∘ₗ F).ker
  have hsub : PS N≤Q.map (PS N).subtype := by
    apply span_le.mpr
    rintro u ⟨a,b,p,q,ha,hb,h,rfl⟩
    let v₀ : PS N := ⟨spherePowerMode a b p q,spherePowerMode_mem a b ha hb h⟩
    refine ⟨v₀,?_,rfl⟩
    change sphereMean hk (restrictLinear χ m α
      (laplaceCLM hk hα χ 0 (liftPowerSpace hk hα χ (m+2) N v₀)))=0
    rw [show liftPowerSpace hk hα χ (m+2) N v₀=powerModeHolder hk hα χ (m+2) a b p q
      from lift_powerMode_eq hk hα χ _ _ a b ha hb h]
    exact mean_laplaceMode_zero hk hα χ a b ha hb p q
  obtain ⟨w,hw,he⟩ := hsub v.property
  have h : w=v := Subtype.ext he
  exact h ▸ hw

private theorem zeroPowerRange_add_constants (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m N : ℕ) :
    PS N≤(zeroPowerMap hk hα χ m N).range ⊔ ℝ ∙ (1:C(S,ℝ)) := by
  let F := zeroPowerMap hk hα χ m N
  let Q : Submodule ℝ C(S,ℝ) := F.range ⊔ ℝ ∙ 1
  have hgen (a : X) (b : Y) (ha : ‖a‖=1) (hb : ‖b‖=1) (l : ℕ) :
      ∀ p q : ℕ,p+q=l → l≤N → spherePowerMode a b p q∈Q := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro p q hsum hN
      by_cases h0 : l=0
      · have hp : p=0 := by omega
        have hq : q=0 := by omega
        subst p; subst q
        exact (le_sup_right : ℝ ∙ (1:C(S,ℝ))≤Q) (by
          simp [spherePowerMode])
      · let lam : ℝ := k^2*(p:ℝ)*((p:ℝ)+i)+(q:ℝ)*((q:ℝ)+j)
        have hlam : 0<lam := by
          dsimp [lam]
          by_cases hp : p=0
          · have hq : 0<q := by omega
            simp only [hp,Nat.cast_zero, mul_zero,zero_mul,zero_add]
            positivity
          · have hp' : 0<(p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
            have hq : 0≤(q:ℝ) := by positivity
            positivity
        let v : PS N := ⟨spherePowerMode a b p q,spherePowerMode_mem a b ha hb (hsum.le.trans hN)⟩
        have hF : F v∈Q := (le_sup_left : F.range≤Q) ⟨v,rfl⟩
        have hFL : F v =
            (k^2*(p:ℝ)*((p:ℝ)-1)) • spherePowerMode a b (p-2) q +
            ((q:ℝ)*((q:ℝ)-1)) • spherePowerMode a b p (q-2) -
              lam • spherePowerMode a b p q := by
          change restrictLinear χ m α (laplaceCLM hk hα χ 0 (liftPowerSpace hk hα χ (m+2) N v))=_
          rw [show liftPowerSpace hk hα χ (m+2) N v=powerModeHolder hk hα χ (m+2) a b p q
            from lift_powerMode_eq hk hα χ _ _ a b ha hb (hsum.le.trans hN),
            restrictLinear_laplaceMode hk hα χ m 0 a b ha hb p q]
          simp [lam]
        have hx : (k^2*(p:ℝ)*((p:ℝ)-1)) • spherePowerMode a b (p-2) q∈Q := by
          by_cases hp : p<2
          · have hh : p=0 ∨ p=1 := by omega
            rcases hh with hp|hp <;> simp [hp]
          · exact smul_mem _ _ (ih ((p-2)+q) (by omega) (p-2) q rfl (by omega))
        have hy : ((q:ℝ)*((q:ℝ)-1)) • spherePowerMode a b p (q-2)∈Q := by
          by_cases hq : q<2
          · have hh : q=0 ∨ q=1 := by omega
            rcases hh with hq|hq <;> simp [hq]
          · exact smul_mem _ _ (ih (p+(q-2)) (by omega) p (q-2) rfl (by omega))
        have hlamm : lam • spherePowerMode a b p q∈Q := by
          have h' := sub_mem (add_mem hx hy) hF
          rw [hFL,sub_sub_cancel] at h'
          exact h'
        have hh := smul_mem Q lam⁻¹ hlamm
        simpa only [smul_smul,inv_mul_cancel₀ hlam.ne',one_smul] using hh
  change PS N≤Q
  apply span_le.mpr
  rintro v ⟨a,b,p,q,ha,hb,h,rfl⟩
  exact hgen a b ha hb (p+q) p q rfl h

/-- Exact solution of every mean-zero polynomial forcing. -/
theorem zeroShift_solve_powerSpace (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (N : ℕ) (f : SphereProductHolder χ m α)
    (hf : restrictLinear χ m α f∈PS N) (hm : sphereMean hk (restrictLinear χ m α f)=0) :
    ∃ u : SphereProductHolder χ (m+2) α,laplaceCLM hk hα χ 0 u=f := by
  let F := zeroPowerMap hk hα χ m N
  obtain ⟨g,hg,c,hc,he⟩ := mem_sup.mp (zeroPowerRange_add_constants hk hα χ m N hf)
  obtain ⟨v,hv⟩ := hg
  obtain ⟨r,hr⟩ := mem_span_singleton.mp hc
  have hmean : sphereMean hk g=0 := by rw [← hv]; exact zeroPowerMap_mean_zero hk hα χ m N v
  have hr0 : r=0 := by
    have h := congrArg (sphereMean hk) he
    rw [map_add,hmean,zero_add,← hr,map_smul,sphereMean_one,smul_eq_mul,mul_one,hm] at h
    exact h
  have hf' : g=restrictLinear χ m α f := by simpa only [← hr,hr0,zero_smul,add_zero] using he
  refine ⟨liftPowerSpace hk hα χ (m+2) N v,restrictLinear_injective hk ?_⟩
  exact hv.trans hf'

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
