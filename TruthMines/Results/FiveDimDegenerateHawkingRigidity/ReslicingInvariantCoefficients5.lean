/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBeltNormalized5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonReslicingCore5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def beltLie (Ω₁ Ω₂ : ℝ) (f : Vec3→ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (angularVector Ω₁ Ω₂)

lemma beltLie_eq (Ω₁ Ω₂ : ℝ) (f : Vec3→ℝ) (x : Vec3) :
    beltLie Ω₁ Ω₂ f x=Ω₁*pderiv3 1 f x+Ω₂*pderiv3 2 f x :=
  fderiv_eval_angular f x Ω₁ Ω₂

lemma beltLie_smooth {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3) (Ω₁ Ω₂ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (beltLie Ω₁ Ω₂ f) beltDomain3 :=
  (hf.fderiv_of_isOpen isOpen_beltDomain3 (by simp)).clm_apply contDiffOn_const

lemma pderiv3_congr_at {f g : Vec3→ℝ} {x : Vec3}
    (h : f=ᶠ[𝓝 x] g) (i : Fin 3) : pderiv3 i f x=pderiv3 i g x :=
  congr_arg (fun L => L (basisVec3 i)) (h.fderiv_eq (𝕜:=ℝ))

lemma pderiv3_shiftBelt {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (a b : ℝ) (i : Fin 3) :
    pderiv3 i (fun y => f (shiftBelt y a b)) x=pderiv3 i f (shiftBelt x a b) := by
  have hd := ((hf.contDiffAt (isOpen_beltDomain3.mem_nhds (shiftBelt_mem hx a b))).differentiableAt (by simp))
  have hγ : HasFDerivAt (fun y : Vec3 => shiftBelt y a b) (ContinuousLinearMap.id ℝ Vec3) x :=
    (hasFDerivAt_id x).add_const (angularVector a b)
  have hh := hd.hasFDerivAt.comp x hγ
  change HasFDerivAt (fun y => f (shiftBelt y a b)) _ x at hh
  unfold pderiv3 Coordinate.partialAlong
  rw [hh.fderiv]
  rfl

lemma beltPeriodic_pderiv3 {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    (hp : beltPeriodic f) (i : Fin 3) : beltPeriodic (pderiv3 i f) := by
  intro x hx
  constructor
  · rw [←pderiv3_shiftBelt hf hx (2*Real.pi) 0 i]
    apply pderiv3_congr_at
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact (hp y hy).1
  · rw [←pderiv3_shiftBelt hf hx 0 (2*Real.pi) i]
    apply pderiv3_congr_at
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact (hp y hy).2

def beltAngularInvariant (f : Vec3→ℝ) : Prop :=
  ∀ x∈beltDomain3, ∀ a b : ℝ, f (shiftBelt x a b)=f x

lemma beltAngularInvariant_pderiv3 {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    (hp : beltAngularInvariant f) (i : Fin 3) : beltAngularInvariant (pderiv3 i f) := by
  intro x hx a b
  rw [←pderiv3_shiftBelt hf hx a b i]
  apply pderiv3_congr_at
  filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
  exact hp y hy a b

lemma beltLie_eq_zero_of_angularInvariant {f : Vec3→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3) (hi : beltAngularInvariant f)
    (Ω₁ Ω₂ : ℝ) {x : Vec3} (hx : x∈beltDomain3) : beltLie Ω₁ Ω₂ f x=0 := by
  let w := angularVector Ω₁ Ω₂
  have hγ : HasDerivAt (fun t : ℝ => x+t • w) w 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const w
    rw [one_smul] at h
    exact h.const_add x
  have hd : DifferentiableAt ℝ f (x+(0:ℝ) • w) := by
    rw [zero_smul,add_zero]
    exact (hf.contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  change HasDerivAt (fun t : ℝ => f (x+t • w)) _ 0 at hh
  have heq : (fun t : ℝ => f (x+t • w))=fun _ => f x := by
    funext t
    have hsh : x+t • w=shiftBelt x (t*Ω₁) (t*Ω₂) := by
      simp [w,shiftBelt,angularVector_smul]
    rw [hsh,hi x hx]
  rw [heq] at hh
  simpa [beltLie,w] using hh.unique (hasDerivAt_const (0:ℝ) (f x))

lemma beltAngularInvariant_of_lie_zero {Ω₁ Ω₂ : ℝ}
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    (hp : beltPeriodic f) (hz : ∀ x∈beltDomain3, beltLie Ω₁ Ω₂ f x=0) :
    beltAngularInvariant f := by
  intro x hx a b
  have hcont := (smooth_shiftBelt_pair hx hf).continuous
  have hper1 (a b : ℝ) : f (shiftBelt x (a+2*Real.pi) b)=f (shiftBelt x a b) := by
    simpa only [shiftBelt_add,add_zero] using (hp (shiftBelt x a b) (shiftBelt_mem hx a b)).1
  have hper2 (a b : ℝ) : f (shiftBelt x a (b+2*Real.pi))=f (shiftBelt x a b) := by
    simpa only [shiftBelt_add,add_zero] using (hp (shiftBelt x a b) (shiftBelt_mem hx a b)).2
  have horb (t : ℝ) : f (shiftBelt x (t*Ω₁) (t*Ω₂))=f (shiftBelt x 0 0) := by
    let w := angularVector Ω₁ Ω₂
    let X : ℝ→Vec3 := fun t => x+t • w
    have hX (t : ℝ) : X t=shiftBelt x (t*Ω₁) (t*Ω₂) := by
      simp [X,w,shiftBelt,angularVector_smul]
    have hm (t : ℝ) : X t∈beltDomain3 := by rw [hX]; exact shiftBelt_mem hx _ _
    have hd (t : ℝ) : HasDerivAt (fun t => f (X t)) 0 t := by
      have hγ : HasDerivAt X w t := by
        have h := (hasDerivAt_id t).smul_const w
        rw [one_smul] at h
        exact h.const_add x
      have hfd := (hf.contDiffAt (isOpen_beltDomain3.mem_nhds (hm t))).differentiableAt (by simp)
      have hh := hfd.hasFDerivAt.comp_hasDerivAt t hγ
      change HasDerivAt (fun t => f (X t)) (beltLie Ω₁ Ω₂ f (X t)) t at hh
      rw [hz _ (hm t)] at hh
      exact hh
    have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    simpa only [hX,zero_mul] using hh
  have h := constant_on_torus2_of_orbit_const hΩ₁ hIrr
    (f := fun a b => f (shiftBelt x a b)) hcont hper1 hper2 horb a b
  simpa only [shiftBelt_zero] using h

lemma pderiv3_beltLie_comm {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    (Ω₁ Ω₂ : ℝ) {x : Vec3} (hx : x∈beltDomain3) (i : Fin 3) :
    pderiv3 i (beltLie Ω₁ Ω₂ f) x=beltLie Ω₁ Ω₂ (pderiv3 i f) x := by
  have heq : beltLie Ω₁ Ω₂ f = fun y => Ω₁*pderiv3 1 f y+Ω₂*pderiv3 2 f y :=
    funext (beltLie_eq Ω₁ Ω₂ f)
  have hd₁ := ((contDiffOn_pderiv3 isOpen_beltDomain3 hf 1).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hd₂ := ((contDiffOn_pderiv3 isOpen_beltDomain3 hf 2).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  rw [heq,beltLie_eq]
  change fderiv ℝ (fun y => Ω₁*pderiv3 1 f y+Ω₂*pderiv3 2 f y) x (basisVec3 i)=_
  have h := (hd₁.hasFDerivAt.const_mul Ω₁).add (hd₂.hasFDerivAt.const_mul Ω₂)
  change HasFDerivAt (fun y => Ω₁*pderiv3 1 f y+Ω₂*pderiv3 2 f y) _ x at h
  rw [h.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  have hc₁ := Coordinate.partial_comm basisVec3 isOpen_beltDomain3 hf hx i 1
  have hc₂ := Coordinate.partial_comm basisVec3 isOpen_beltDomain3 hf hx i 2
  change pderiv3 i (pderiv3 1 f) x=pderiv3 1 (pderiv3 i f) x at hc₁
  change pderiv3 i (pderiv3 2 f) x=pderiv3 2 (pderiv3 i f) x at hc₂
  change Ω₁*pderiv3 i (pderiv3 1 f) x+Ω₂*pderiv3 i (pderiv3 2 f) x=_
  rw [hc₁,hc₂]

/-- Twist after the first, now genuinely normalized, rescaling. -/
def rescaledTwist (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec3) (a : Fin 3) : ℝ :=
  nativeTwist S g x a+2*pderiv3 a (normalizedBeltF S g) x

lemma rescaledTwist_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => rescaledTwist S g x a) beltDomain3 :=
  (nativeTwist_smooth D a).add (contDiffOn_const.mul
    (contDiffOn_pderiv3 isOpen_beltDomain3 (normalizedBeltF_smooth D) a))

lemma rescaledTwist_lie_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a : Fin 3)
    {x : Vec3} (hx : x∈beltDomain3) :
    beltLie Ω₁ Ω₂ (fun y => rescaledTwist S g y a) x=0 := by
  have hF := normalizedBeltF_smooth D
  have hfβ := (nativeTwist_smooth D a).contDiffAt (isOpen_beltDomain3.mem_nhds hx)
  have hfd := (contDiffOn_pderiv3 isOpen_beltDomain3 hF a).contDiffAt (isOpen_beltDomain3.mem_nhds hx)
  have hh := hfβ.differentiableAt (by simp)
  have hd := hfd.differentiableAt (by simp)
  have h := hh.hasFDerivAt.add (hd.hasFDerivAt.const_mul 2)
  change HasFDerivAt (fun y => rescaledTwist S g y a) _ x at h
  unfold beltLie
  rw [h.fderiv]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change beltLie Ω₁ Ω₂ (fun y => nativeTwist S g y a) x+
      2*beltLie Ω₁ Ω₂ (pderiv3 a (normalizedBeltF S g)) x=0
  rw [←pderiv3_beltLie_comm hF Ω₁ Ω₂ hx]
  have hα : pderiv3 a (beltLie Ω₁ Ω₂ (normalizedBeltF S g)) x=pderiv3 a (beltAlpha S g) x := by
    apply pderiv3_congr_at
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact normalizedBeltF_drift D hy
  rw [hα,beltLie_eq]
  change Ω₁*pderiv3 1 (beltBeta S g a) x+Ω₂*pderiv3 2 (beltBeta S g a) x+
    2*pderiv3 a (beltAlpha S g) x=0
  linarith [vacuum_twist_gradient_constraint D hx a]

lemma rescaledTwist_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a : Fin 3) :
    beltPeriodic (fun x => rescaledTwist S g x a) := by
  intro x hx
  have hpβ := beltBeta_periodic D a x hx
  have hpF := beltPeriodic_pderiv3 (normalizedBeltF_smooth D) (normalizedBeltF_periodic D) a x hx
  constructor
  · simp only [rescaledTwist,nativeTwist]
    rw [hpβ.1,hpF.1]
  · simp only [rescaledTwist,nativeTwist]
    rw [hpβ.2,hpF.2]

lemma rescaledTwist_angularInvariant {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (a : Fin 3) :
    beltAngularInvariant (fun x => rescaledTwist S g x a) :=
  beltAngularInvariant_of_lie_zero hΩ₁ hIrr (rescaledTwist_smooth D a) (rescaledTwist_periodic D a)
    (fun _ hx => rescaledTwist_lie_zero D a hx)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
