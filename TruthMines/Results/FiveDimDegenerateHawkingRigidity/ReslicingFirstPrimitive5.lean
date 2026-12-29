/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.ParametricIntervalIntegral
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBeltCalculus5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-! An explicit primitive of the first cohomological equation.  The
radial angular path of integration is averaged over all group elements;
no inverse of the possibly small torus frequencies is used. -/

def primitiveKernel (β₁ β₂ : Vec3→ℝ) (p : ((Vec3×ℝ)×ℝ)×ℝ) : ℝ :=
  p.1.1.2*β₁ (shiftBelt p.1.1.1 (p.2*p.1.1.2) (p.2*p.1.2))+
    p.1.2*β₂ (shiftBelt p.1.1.1 (p.2*p.1.1.2) (p.2*p.1.2))

def primitivePath (β₁ β₂ : Vec3→ℝ) (p : (Vec3×ℝ)×ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, primitiveKernel β₁ β₂ (p,t)

def firstPrimitiveBelt (β₁ β₂ : Vec3→ℝ) (x : Vec3) : ℝ :=
  (1/2 : ℝ)*boxAverage (fun a b => primitivePath β₁ β₂ ((x,a),b))

lemma primitiveKernel_smooth {β₁ β₂ : Vec3→ℝ}
    (hb₁ : ContDiffOn ℝ (⊤ : ℕ∞) β₁ beltDomain3)
    (hb₂ : ContDiffOn ℝ (⊤ : ℕ∞) β₂ beltDomain3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (primitiveKernel β₁ β₂)
      (((beltDomain3×ˢ univ)×ˢ univ)×ˢ univ) := by
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Vec3×ℝ)×ℝ)×ℝ => p.1.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Vec3×ℝ)×ℝ)×ℝ => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Vec3×ℝ)×ℝ)×ℝ => p.1.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have hs := smooth_shiftBelt.comp ((hx.prodMk (contDiff_snd.mul ha)).prodMk (contDiff_snd.mul hb))
  have hm : MapsTo (fun p : ((Vec3×ℝ)×ℝ)×ℝ =>
      shiftBelt p.1.1.1 (p.2*p.1.1.2) (p.2*p.1.2))
      (((beltDomain3×ˢ univ)×ˢ univ)×ˢ univ) beltDomain3 :=
    fun p hp => shiftBelt_mem hp.1.1.1 _ _
  unfold primitiveKernel
  exact (ha.contDiffOn.mul (hb₁.comp hs.contDiffOn hm)).add
    (hb.contDiffOn.mul (hb₂.comp hs.contDiffOn hm))

lemma primitivePath_smooth {β₁ β₂ : Vec3→ℝ}
    (hb₁ : ContDiffOn ℝ (⊤ : ℕ∞) β₁ beltDomain3)
    (hb₂ : ContDiffOn ℝ (⊤ : ℕ∞) β₂ beltDomain3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (primitivePath β₁ β₂) ((beltDomain3×ˢ univ)×ˢ univ) :=
  TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim ((isOpen_beltDomain3.prod isOpen_univ).prod isOpen_univ)
    zero_le_one (ε_s := 1) one_pos
    ((primitiveKernel_smooth hb₁ hb₂).mono (Set.prod_mono subset_rfl (Set.subset_univ _)))

lemma firstPrimitiveBelt_smooth {β₁ β₂ : Vec3→ℝ}
    (hb₁ : ContDiffOn ℝ (⊤ : ℕ∞) β₁ beltDomain3)
    (hb₂ : ContDiffOn ℝ (⊤ : ℕ∞) β₂ beltDomain3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (firstPrimitiveBelt β₁ β₂) beltDomain3 :=
  contDiffOn_const.mul (contDiffOn_boxAverage isOpen_beltDomain3 (primitivePath_smooth hb₁ hb₂))

lemma fderiv_fixed_right {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : H×E→ℝ} {x : H} {q : E}
    (hF : DifferentiableAt ℝ F (x,q)) (v : H) :
    fderiv ℝ F (x,q) (v,0)=fderiv ℝ (fun y => F (y,q)) x v := by
  have hγ : HasFDerivAt (fun y : H => (y,q)) ((ContinuousLinearMap.id ℝ H).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const q x)
  have hh := hF.hasFDerivAt.comp x hγ
  change HasFDerivAt (fun y : H => F (y,q)) _ x at hh
  rw [hh.fderiv]
  rfl

lemma primitiveKernel_derivative {β₁ β₂ : Vec3→ℝ}
    (hb₁ : ContDiffOn ℝ (⊤ : ℕ∞) β₁ beltDomain3)
    (hb₂ : ContDiffOn ℝ (⊤ : ℕ∞) β₂ beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (a b t : ℝ) (v : Vec3) :
    fderiv ℝ (primitiveKernel β₁ β₂) (((x,a),b),t) (((v,0),0),0)=
      a*fderiv ℝ β₁ (shiftBelt x (t*a) (t*b)) v+
        b*fderiv ℝ β₂ (shiftBelt x (t*a) (t*b)) v := by
  have hbel := shiftBelt_mem hx (t*a) (t*b)
  let U := (((beltDomain3×ˢ (univ : Set ℝ))×ˢ (univ : Set ℝ))×ˢ (univ : Set ℝ))
  have hU : IsOpen U := (((isOpen_beltDomain3.prod isOpen_univ).prod isOpen_univ).prod isOpen_univ)
  have hp : (((x,a),b),t)∈U := ⟨⟨⟨hx,mem_univ a⟩,mem_univ b⟩,mem_univ t⟩
  have hd := ((primitiveKernel_smooth hb₁ hb₂).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  rw [fderiv_fixed_right hd]
  have hg₁ : DifferentiableAt ℝ (fun p : (Vec3×ℝ)×ℝ => (p,t)) ((x,a),b) :=
    differentiable_id.differentiableAt.prodMk (differentiableAt_const t)
  have hd' : DifferentiableAt ℝ (fun p : (Vec3×ℝ)×ℝ => primitiveKernel β₁ β₂ (p,t)) ((x,a),b) := by
    change DifferentiableAt ℝ ((primitiveKernel β₁ β₂) ∘ fun p : (Vec3×ℝ)×ℝ => (p,t)) ((x,a),b)
    exact hd.comp ((x,a),b) hg₁
  rw [fderiv_fixed_right hd']
  have hg₂ : DifferentiableAt ℝ (fun p : Vec3×ℝ => (p,b)) (x,a) :=
    differentiable_id.differentiableAt.prodMk (differentiableAt_const b)
  have hd'' : DifferentiableAt ℝ (fun p : Vec3×ℝ => primitiveKernel β₁ β₂ ((p,b),t)) (x,a) := by
    change DifferentiableAt ℝ ((fun p : (Vec3×ℝ)×ℝ => primitiveKernel β₁ β₂ (p,t)) ∘ fun p : Vec3×ℝ => (p,b)) (x,a)
    exact hd'.comp (x,a) hg₂
  rw [fderiv_fixed_right hd'']
  let c := angularVector (t*a) (t*b)
  have hshift : HasFDerivAt (fun y : Vec3 => y+c) (ContinuousLinearMap.id ℝ Vec3) x :=
    (hasFDerivAt_id x).add_const c
  have h1 := ((hb₁.contDiffAt (isOpen_beltDomain3.mem_nhds hbel)).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hb₂.contDiffAt (isOpen_beltDomain3.mem_nhds hbel)).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt β₁ _ (x+c) at h1
  change HasFDerivAt β₂ _ (x+c) at h2
  change fderiv ℝ (fun y => a*β₁ (y+c)+b*β₂ (y+c)) x v=_
  have hh := ((h1.comp x hshift).const_mul a).add ((h2.comp x hshift).const_mul b)
  change HasFDerivAt (fun y => a*β₁ (y+c)+b*β₂ (y+c)) _ x at hh
  rw [hh.fderiv]
  simp [shiftBelt,smul_eq_mul]

lemma fderiv_firstPrimitiveBelt {β₁ β₂ : Vec3→ℝ}
    (hb₁ : ContDiffOn ℝ (⊤ : ℕ∞) β₁ beltDomain3)
    (hb₂ : ContDiffOn ℝ (⊤ : ℕ∞) β₂ beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (v : Vec3) :
    fderiv ℝ (firstPrimitiveBelt β₁ β₂) x v =
      (1/2:ℝ)*boxAverage (fun a b => ∫ t in (0:ℝ)..1,
        a*fderiv ℝ β₁ (shiftBelt x (t*a) (t*b)) v+
          b*fderiv ℝ β₂ (shiftBelt x (t*a) (t*b)) v) := by
  unfold firstPrimitiveBelt
  have hh := ((contDiffOn_boxAverage isOpen_beltDomain3 (primitivePath_smooth hb₁ hb₂)).contDiffAt
    (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  rw [(hh.hasFDerivAt.const_mul (1/2:ℝ)).fderiv]
  simp only [_root_.smul_apply,smul_eq_mul]
  congr 1
  rw [fderiv_boxAverage isOpen_beltDomain3 (primitivePath_smooth hb₁ hb₂) hx v]
  congr 1
  funext a b
  unfold primitivePath
  rw [TruthMines.Core.Analysis.fderiv_intervalIntegral_eval ((isOpen_beltDomain3.prod isOpen_univ).prod isOpen_univ)
    zero_le_one (ε_s := 1) one_pos
    ((primitiveKernel_smooth hb₁ hb₂).mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
      ⟨⟨hx,mem_univ a⟩,mem_univ b⟩ ((v,0),0)]
  exact intervalIntegral.integral_congr fun t _ => primitiveKernel_derivative hb₁ hb₂ hx a b t v

lemma firstPrimitive_path_ftc {α β₁ β₂ : Vec3→ℝ}
    {Ω₁ Ω₂ : ℝ}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) α beltDomain3)
    (hβ₁ : ContDiffOn ℝ (⊤ : ℕ∞) β₁ beltDomain3)
    (hβ₂ : ContDiffOn ℝ (⊤ : ℕ∞) β₂ beltDomain3)
    (h₁ : ∀ x∈beltDomain3, pderiv3 1 α x =
      -(1/2:ℝ)*fderiv ℝ β₁ x (angularVector Ω₁ Ω₂))
    (h₂ : ∀ x∈beltDomain3, pderiv3 2 α x =
      -(1/2:ℝ)*fderiv ℝ β₂ x (angularVector Ω₁ Ω₂))
    {x : Vec3} (hx : x∈beltDomain3) (a b : ℝ) :
    (1/2:ℝ)*(∫ t in (0:ℝ)..1, a*fderiv ℝ β₁ (shiftBelt x (t*a) (t*b)) (angularVector Ω₁ Ω₂)+
      b*fderiv ℝ β₂ (shiftBelt x (t*a) (t*b)) (angularVector Ω₁ Ω₂)) =
      α x-α (shiftBelt x a b) := by
  let w := angularVector Ω₁ Ω₂
  let v := angularVector a b
  let X : ℝ→Vec3 := fun t => x+t • v
  let F : ℝ→ℝ := fun t => -α (X t)
  let G : ℝ→ℝ := fun t => (1/2:ℝ)*(a*fderiv ℝ β₁ (X t) w+b*fderiv ℝ β₂ (X t) w)
  have hX (t : ℝ) : X t=shiftBelt x (t*a) (t*b) := by
    simp [X,v,shiftBelt,angularVector_smul]
  have hm (t : ℝ) : X t∈beltDomain3 := by rw [hX]; exact shiftBelt_mem hx _ _
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    have hγ : HasDerivAt X v t := by
      have h := (hasDerivAt_id t).smul_const v
      rw [one_smul] at h
      exact h.const_add x
    have hh := (((ha.contDiffAt (isOpen_beltDomain3.mem_nhds (hm t))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ).neg
    change HasDerivAt F (-fderiv ℝ α (X t) v) t at hh
    dsimp [G]
    rw [fderiv_eval_angular] at hh
    rw [h₁ _ (hm t),h₂ _ (hm t)] at hh
    convert hh using 1
    ring
  have hcont (β : Vec3→ℝ) (hb : ContDiffOn ℝ (⊤ : ℕ∞) β beltDomain3) :
      Continuous (fun t => fderiv ℝ β (X t) w) := by
    rw [←continuousOn_univ]
    have hXc : Continuous X := continuous_const.add (continuous_id.smul continuous_const)
    exact ((hb.continuousOn_fderiv_of_isOpen isOpen_beltDomain3 (by simp)).comp
      hXc.continuousOn (fun t _ => hm t)).clm_apply continuousOn_const
  have hG : Continuous G := continuous_const.mul
    ((continuous_const.mul (hcont β₁ hβ₁)).add (continuous_const.mul (hcont β₂ hβ₂)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hG.intervalIntegrable (0:ℝ) 1)
  change (∫ t in (0:ℝ)..1,G t)=F 1-F 0 at hftc
  simp only [G,F,hX,zero_mul,one_mul,shiftBelt_zero] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
