module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.OpenTangents

/-!
# Linear division with one or two scalar remainders in the disk algebra
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

abbrev Remainders := ℂ × ℂ × A

def joinTwo : Remainders ≃L[ℂ] A :=
  ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr separate.symm).trans separate.symm

theorem join_one (a : ℂ) (f : A) : separate.symm (a,f) = a • (1:A) + Z*f := rfl

theorem joined (a b : ℂ) (f : A) :
    joinTwo (a,b,f) = a • (1:A) + b • Z + Z^2*f := by
  change separate.symm (a,separate.symm (b,f)) = _
  rw [join_one,join_one,mul_add,mul_smul_comm,mul_one,pow_two,← mul_assoc,add_assoc]

theorem constant_joinTwo (x : Remainders) : constant (joinTwo x) = x.1 := by
  change (separate (separate.symm _)).1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

def scaleOne (x : ℂ × A) := (Z+x.1 • (1:A))*(1+x.2)
def scaleTwo (x : Remainders) := (Z^2 + x.1 • (1:A) + x.2.1 • Z)*(1+x.2.2)

theorem zero_scaleOne : scaleOne 0 = Z := by simp [scaleOne]
theorem zero_scaleTwo : scaleTwo 0 = Z^2 := by simp [scaleTwo]

theorem holomorphic_scaleOne : AnalyticAt ℂ scaleOne 0 := by
  exact (analyticAt_const.add (analyticAt_fst.smul analyticAt_const)).mul
    (analyticAt_const.add analyticAt_snd)

theorem holomorphic_scaleTwo : AnalyticAt ℂ scaleTwo 0 := by
  have ha : AnalyticAt ℂ (fun x : Remainders => x.2.1) 0 :=
    analyticAt_fst.comp (f:=Prod.snd) analyticAt_snd
  have hb : AnalyticAt ℂ (fun x : Remainders => x.2.2) 0 :=
    analyticAt_snd.comp (f:=Prod.snd) analyticAt_snd
  exact ((analyticAt_const.add (analyticAt_fst.smul analyticAt_const)).add
    (ha.smul analyticAt_const)).mul (analyticAt_const.add hb)

theorem jacobian_one : fderiv ℂ scaleOne 0 = separate.symm.toContinuousLinearMap := by
  have ha : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ ℂ A) (0:ℂ × A) :=
    hasFDerivAt_fst
  have hb : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ ℂ A) (0:ℂ × A) :=
    hasFDerivAt_snd
  have hc := (hasFDerivAt_const (𝕜:=ℂ) (x:=(0:ℂ × A)) Z).add (ha.smul_const (1:A))
  have he := hc.mul ((hasFDerivAt_const (𝕜:=ℂ) (x:=(0:ℂ × A)) (1:A)).add hb)
  erw [he.fderiv]
  apply ContinuousLinearMap.ext
  rintro ⟨s,t⟩
  simp [join_one,smul_eq_mul,add_comm]

theorem jacobian_two : fderiv ℂ scaleTwo 0 = joinTwo.toContinuousLinearMap := by
  have hi := hasFDerivAt_id (𝕜:=ℂ) (0:Remainders)
  have hc := ((hasFDerivAt_const (𝕜:=ℂ) (x:=(0:Remainders)) (Z^2)).add
    (hi.fst.smul_const (1:A))).add (hi.snd.fst.smul_const Z)
  have he := hc.mul ((hasFDerivAt_const (𝕜:=ℂ) (x:=(0:Remainders)) (1:A)).add hi.snd.snd)
  erw [he.fderiv]
  apply ContinuousLinearMap.ext
  rintro ⟨s,t,u⟩
  simp [joined,smul_eq_mul,add_comm]

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
