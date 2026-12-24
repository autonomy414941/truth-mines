module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Signs

/-!
# The exterior chart at infinity and the order-ten generator

The period development uses the two reciprocal tenth roots.
Their common order of vanishing is one in the orbifold coordinate.
The generator interchanges them with the same tenth-root multiplier.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Cover

def northUnit (a b c : ℂ) (G : ℂ → ℂ) (p : ℂ × ℂ) :=
  limit a b c p.1 p.2 (G p.1) (G (p.2*p.1^2))

def north (a b c : ℂ) (G w : ℂ → ℂ) (p : ℂ × ℂ) :=
  p.1 / w (northUnit a b c G (p.1^5,p.2))

variable {a b c ζ : ℂ} {G w : ℂ → ℂ}

structure Tenth (w : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ w 1
  unit : w 1 = 1
  power : ∀ᶠ z in 𝓝 1, w z ^ 10 = z

theorem tenth : ∃ w, Tenth w := by
  obtain ⟨w,h,h₀,h₁⟩ := root_one (n:=10) (by norm_num)
  exact ⟨w,h,h₀,h₁⟩

@[simp] theorem unit_at_pole (a b c : ℂ) (G : ℂ → ℂ) (d : ℂ) :
    northUnit a b c G (0,d) = 1 := by simp [northUnit]

theorem central_north (a b c : ℂ) (G : ℂ → ℂ) (hw : Tenth w) (s : ℂ) :
    north a b c G w (s,0) = s := by simp [north,northUnit,limit,hw.unit]

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem unit_analytic (hg : RootAtInfinity a b c G) (d : ℂ) :
    AnalyticAt ℂ (northUnit a b c G) (0,d) := by
  have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => G p.1) (0,d) :=
    hg.analytic.comp (f:=fun p : ℂ × ℂ => p.1) (x:=(0,d)) analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => G (p.2*p.1^2)) (0,d) :=
    hg.analytic.comp_of_eq (f:=fun p : ℂ × ℂ => p.2*p.1^2) (by fun_prop) (by simp)
  have h₃ : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      1 + (1+2*A₁ a b c*p.1^2 + A₂ a b c*p.1^4)*p.2^2*p.1^2 +
      (2*A₃ a b c*p.1^2 + A₂ a b c)*p.2^4*p.1^8) (0,d) := by fun_prop
  have h₄ : AnalyticAt ℂ (fun p : ℂ × ℂ => (1-p.2^2*p.1^2)^2) (0,d) := by fun_prop
  exact (h₃.add ((((analyticAt_const.mul h₁).mul h₂).mul analyticAt_snd).mul
    analyticAt_fst)).div h₄ (by simp)

theorem nth_analytic (hg : RootAtInfinity a b c G) (hw : Tenth w) (d : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => w (northUnit a b c G (p.1^5,p.2))) (0,d) := by
  have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1^5,p.2)) (0,d) := by fun_prop
  have h₂ := (unit_analytic hg d).comp_of_eq h₁ (by simp)
  exact hw.analytic.comp_of_eq h₂ (by simp)

theorem north_analytic (hg : RootAtInfinity a b c G) (hw : Tenth w) (d : ℂ) :
    AnalyticAt ℂ (north a b c G w) (0,d) :=
  analyticAt_fst.div (nth_analytic hg hw d) (by simp [hw.unit])

theorem north_derivative (hg : RootAtInfinity a b c G) (hw : Tenth w) (d : ℂ) :
    HasDerivAt (fun s => north a b c G w (s,d)) 1 0 := by
  let A := fun s : ℂ => w (northUnit a b c G (s^5,d))
  have h : AnalyticAt ℂ A 0 := (nth_analytic hg hw d).comp
    (f:=fun x => (x,d)) (analyticAt_id.prod analyticAt_const)
  have ha : A 0 = 1 := by simp [A,hw.unit]
  have hd := (hasDerivAt_id' (0:ℂ)).div h.differentiableAt.hasDerivAt
    (by rw [ha];exact one_ne_zero)
  simpa [ha] using! hd

theorem north_sign (hg : RootAtInfinity a b c G) (s d : ℂ) :
    northUnit a b c G (-s,d) = northUnit a b c G (s,-d) := by
  simp only [northUnit,hg.even,neg_sq,neg_mul,infinity_sign]

theorem north_deck (hg : RootAtInfinity a b c G) (w : ℂ → ℂ) (hz : ζ^5 = -1) (s d : ℂ) :
    north a b c G w (ζ*s,d) = ζ * north a b c G w (s,-d) := by
  simp only [north,mul_pow,hz,neg_one_mul,north_sign hg,mul_div_assoc]

theorem north_equation (hg : RootAtInfinity a b c G) (hw : Tenth w) (d : ℂ) :
    ∀ᶠ p in 𝓝 ((0:ℂ),d), p.1 ≠ 0 →
      let r := p.1^5
      let t := (r^2)⁻¹
      let y := G r / r^3
      let h := p.2*r^2
      y^2 = cub a b c t ∧ 1-t*h^2 ≠ 0 ∧
        north a b c G w p ^ 10 * value a b c t y h (G h) = 1 := by
  have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1^5,p.2)) (0,d) := by fun_prop
  have h₂ := (unit_analytic hg d).comp_of_eq h₁ (by simp)
  have ht : Tendsto (fun p : ℂ × ℂ => northUnit a b c G (p.1^5,p.2))
      (𝓝 ((0:ℂ),d)) (𝓝 1) := by simpa using! h₂.continuousAt.tendsto
  have hr : Tendsto (fun p : ℂ × ℂ => p.1^5) (𝓝 ((0:ℂ),d)) (𝓝 0) := by
    simpa using h₁.continuousAt.fst.tendsto
  have hn : ∀ᶠ p in 𝓝 ((0:ℂ),d), 1-p.2^2*(p.1^5)^2 ≠ 0 := by
    have h : Continuous (fun p : ℂ × ℂ => 1-p.2^2*(p.1^5)^2) := by fun_prop
    exact h.continuousAt.eventually_ne (by simp)
  filter_upwards [hr.eventually hg.root,ht.eventually hw.power,
    ht.eventually (eventually_ne_nhds one_ne_zero),hn] with p hg' hm hp hd hs
  let r := p.1^5
  have h : r ≠ 0 := pow_ne_zero _ hs
  refine ⟨infinity_cover h hg',?_,?_⟩
  · rw [show (r^2)⁻¹*(p.2*r^2)^2 = p.2^2*r^2 by field_simp]
    exact hd
  · unfold north
    rw [div_pow,hm,div_mul_eq_mul_div,show p.1^10 = r^2 by rw [show 10=5*2 by rfl,pow_mul],
      infinity h]
    exact div_self hp

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
