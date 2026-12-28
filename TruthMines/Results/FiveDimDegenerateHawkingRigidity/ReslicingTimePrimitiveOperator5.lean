/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTimePrimitiveBelt5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def beltP (S : CompactT2HorizonShell3) (g : Sym2Field5) (f : Vec3→ℝ)
    (x : Vec3) (a b : Fin 3) : ℝ :=
  covHess (S.sectionChartMetric3 g) f x a b+
    (1/2:ℝ)*(rescaledTwist S g x a*pderiv3 b f x+rescaledTwist S g x b*pderiv3 a f x)

lemma pderiv3_native_smooth {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3) (a : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 a f) beltDomain3 :=
  (hf.fderiv_of_isOpen isOpen_beltDomain3 (by simp)).clm_apply contDiffOn_const

lemma beltTimeShift_continuous {f : Vec3→ℝ}
    (hf : ContinuousOn f beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (Ω₁ Ω₂ t : ℝ) :
    Continuous (fun s : ℝ => f (shiftBelt x (s*t*Ω₁) (s*t*Ω₂))) := by
  have hc : Continuous (fun s : ℝ => beltTimeShiftCLM Ω₁ Ω₂ t (x,s)) :=
    (beltTimeShiftCLM Ω₁ Ω₂ t).continuous.comp (continuous_const.prodMk (continuous_id (X:=ℝ)))
  rw [←continuousOn_univ]
  exact hf.comp (hc.continuousOn.congr fun s _ => (beltTimeShiftCLM_apply Ω₁ Ω₂ t (x,s)).symm)
    (fun _ _ => shiftBelt_mem hx _ _)

lemma beltTimePrimitive_add {f h : Vec3→ℝ} (hf : ContinuousOn f beltDomain3)
    (hh : ContinuousOn h beltDomain3) {x : Vec3} (hx : x∈beltDomain3)
    (Ω₁ Ω₂ t : ℝ) :
    beltTimePrimitive (fun y => f y+h y) Ω₁ Ω₂ t x=
      beltTimePrimitive f Ω₁ Ω₂ t x+beltTimePrimitive h Ω₁ Ω₂ t x := by
  unfold beltTimePrimitive
  rw [intervalIntegral.integral_add ((beltTimeShift_continuous hf hx Ω₁ Ω₂ t).intervalIntegrable _ _)
    ((beltTimeShift_continuous hh hx Ω₁ Ω₂ t).intervalIntegrable _ _)]
  ring

lemma beltTimePrimitive_sub {f h : Vec3→ℝ} (hf : ContinuousOn f beltDomain3)
    (hh : ContinuousOn h beltDomain3) {x : Vec3} (hx : x∈beltDomain3)
    (Ω₁ Ω₂ t : ℝ) :
    beltTimePrimitive (fun y => f y-h y) Ω₁ Ω₂ t x=
      beltTimePrimitive f Ω₁ Ω₂ t x-beltTimePrimitive h Ω₁ Ω₂ t x := by
  unfold beltTimePrimitive
  rw [intervalIntegral.integral_sub ((beltTimeShift_continuous hf hx Ω₁ Ω₂ t).intervalIntegrable _ _)
    ((beltTimeShift_continuous hh hx Ω₁ Ω₂ t).intervalIntegrable _ _)]
  ring

lemma beltTimePrimitive_const_mul (c : ℝ) (f : Vec3→ℝ) (Ω₁ Ω₂ t : ℝ) (x : Vec3) :
    beltTimePrimitive (fun y => c*f y) Ω₁ Ω₂ t x=c*beltTimePrimitive f Ω₁ Ω₂ t x := by
  unfold beltTimePrimitive
  rw [intervalIntegral.integral_const_mul]
  ring

lemma beltTimePrimitive_congr {f h : Vec3→ℝ} {x : Vec3}
    (Ω₁ Ω₂ t : ℝ)
    (he : ∀ s∈uIcc (0:ℝ) 1, f (shiftBelt x (s*t*Ω₁) (s*t*Ω₂))=h (shiftBelt x (s*t*Ω₁) (s*t*Ω₂))) :
    beltTimePrimitive f Ω₁ Ω₂ t x=beltTimePrimitive h Ω₁ Ω₂ t x := by
  unfold beltTimePrimitive
  rw [intervalIntegral.integral_congr he]

lemma beltP_timePrimitive {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (t : ℝ) (a b : Fin 3) :
    beltP S g (beltTimePrimitive f Ω₁ Ω₂ t) x a b=
      beltTimePrimitive (fun y => beltP S g f y a b) Ω₁ Ω₂ t x := by
  let Γ := fun c => christoffel3 (S.sectionChartMetric3 g) x c a b
  let B := fun c => rescaledTwist S g x c
  let G := fun y => pderiv3 a (pderiv3 b f) y-
      (∑ c : Fin 3, Γ c*pderiv3 c f y)+(1/2:ℝ)*(B a*pderiv3 b f y+B b*pderiv3 a f y)
  have he : beltTimePrimitive (fun y => beltP S g f y a b) Ω₁ Ω₂ t x=
      beltTimePrimitive G Ω₁ Ω₂ t x := by
    apply beltTimePrimitive_congr
    intro s _
    unfold beltP covHess covDerivCovec3 G
    simp only [Γ,B]
    simp_rw [sectionChristoffel_angularInvariant D hΩ₁ hIrr _ a b x hx,
      rescaledTwist_angularInvariant D hΩ₁ hIrr _ x hx]
  rw [he]
  have hh (c : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 c f) beltDomain3 := pderiv3_native_smooth hf c
  have hd (c : Fin 3) : ContinuousOn (fun y => Γ c*pderiv3 c f y) beltDomain3 :=
    continuousOn_const.mul (hh c).continuousOn
  have hsum : ContinuousOn (fun y => ∑ c : Fin 3, Γ c*pderiv3 c f y) beltDomain3 :=
    continuousOn_finsetSum _ fun c _ => hd c
  have h1 : ContinuousOn (pderiv3 a (pderiv3 b f)) beltDomain3 :=
    (pderiv3_native_smooth (hh b) a).continuousOn
  have h2 : ContinuousOn (fun y => B a*pderiv3 b f y+B b*pderiv3 a f y) beltDomain3 :=
    (continuousOn_const.mul (hh b).continuousOn).add (continuousOn_const.mul (hh a).continuousOn)
  unfold G
  have hs1 : ContinuousOn (fun y => pderiv3 a (pderiv3 b f) y-∑ c : Fin 3, Γ c*pderiv3 c f y) beltDomain3 := h1.sub hsum
  have hs2 : ContinuousOn (fun y => (1/2:ℝ)*(B a*pderiv3 b f y+B b*pderiv3 a f y)) beltDomain3 := continuousOn_const.mul h2
  have hb1 : ContinuousOn (fun y => B a*pderiv3 b f y) beltDomain3 := continuousOn_const.mul (hh b).continuousOn
  have hb2 : ContinuousOn (fun y => B b*pderiv3 a f y) beltDomain3 := continuousOn_const.mul (hh a).continuousOn
  rw [beltTimePrimitive_add hs1 hs2 hx,beltTimePrimitive_sub h1 hsum hx,beltTimePrimitive_const_mul,
    beltTimePrimitive_add hb1 hb2 hx]
  simp_rw [beltTimePrimitive_const_mul]
  have hsum' : beltTimePrimitive (fun y => ∑ c : Fin 3, Γ c*pderiv3 c f y) Ω₁ Ω₂ t x=
      ∑ c : Fin 3, Γ c*beltTimePrimitive (pderiv3 c f) Ω₁ Ω₂ t x := by
    unfold beltTimePrimitive
    rw [intervalIntegral.integral_finsetSum (fun c _ => (beltTimeShift_continuous (hd c) hx Ω₁ Ω₂ t).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul,Fin.sum_univ_three]
    ring
  rw [hsum']
  unfold beltP covHess covDerivCovec3
  have hp := beltTimePrimitive_partial hf Ω₁ Ω₂ t hx
  have hpp : pderiv3 a (pderiv3 b (beltTimePrimitive f Ω₁ Ω₂ t)) x=
      beltTimePrimitive (pderiv3 a (pderiv3 b f)) Ω₁ Ω₂ t x := by
    have hev : pderiv3 b (beltTimePrimitive f Ω₁ Ω₂ t)=ᶠ[𝓝 x]
        beltTimePrimitive (pderiv3 b f) Ω₁ Ω₂ t := by
      filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
      exact beltTimePrimitive_partial hf Ω₁ Ω₂ t hy b
    rw [pderiv3_congr_at hev a,beltTimePrimitive_partial (hh b) Ω₁ Ω₂ t hx a]
  rw [hpp]
  simp_rw [hp]
  rfl

lemma beltLie_timePrimitive {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (Ω₁ Ω₂ t : ℝ) :
    beltLie Ω₁ Ω₂ (beltTimePrimitive f Ω₁ Ω₂ t) x=
      f (shiftBelt x (t*Ω₁) (t*Ω₂))-f x := by
  have h1 : ContinuousOn (fun y => Ω₁*pderiv3 1 f y) beltDomain3 := continuousOn_const.mul (pderiv3_native_smooth hf 1).continuousOn
  have h2 : ContinuousOn (fun y => Ω₂*pderiv3 2 f y) beltDomain3 := continuousOn_const.mul (pderiv3_native_smooth hf 2).continuousOn
  rw [beltLie_eq,beltTimePrimitive_partial hf Ω₁ Ω₂ t hx,beltTimePrimitive_partial hf Ω₁ Ω₂ t hx,
    ←beltTimePrimitive_const_mul,←beltTimePrimitive_const_mul,←beltTimePrimitive_add h1 h2 hx]
  simp_rw [←beltLie_eq]
  exact beltTimePrimitive_ftc hf Ω₁ Ω₂ t hx

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
