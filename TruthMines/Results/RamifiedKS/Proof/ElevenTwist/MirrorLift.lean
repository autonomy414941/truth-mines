module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.SurfaceInverse
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Positive

/-!
# Local lifting of the family on the modified surface

The signed coordinate is a uniformizer on the cover. The lift
is taken in the integral rank-eight system and satisfies both
period relations on a whole neighborhood of each branch point.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Tilt

open Filter Metric
open scoped Topology

def folded (a : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1,p.2+a*p.1^2)

def mirrorSlope (u : ℝ) : ℂ := -(c (u:ℂ))^2

theorem slope_ne {u : ℝ} (hu : u^2 = u+1) (hp : 1 < u) : mirrorSlope u ≠ 0 := by
  have hh : (c (u:ℂ)) ≠ 0 := by
    have h := (tilt_pos hu hp).1.ne'
    unfold c at *
    exact_mod_cast h
  exact neg_ne_zero.mpr (pow_ne_zero _ hh)

theorem coord_flip {u : ℝ} (hu : u^2 = u+1) (r v : ℂ) :
    scalar ℂ axis4 *ᵥ period u (r,v) = period u (r,-v) :=
  line_signed (by exact_mod_cast hu) _ _ _ _

def GoodPeriod (u : ℝ) (p : ℂ × ℂ) : Prop :=
  let z := period u p
  scalar ℂ squareRoot *ᵥ z = (2*(u:ℂ)-1) • z ∧
  z ⬝ᵥ scalar ℂ eight *ᵥ z = 0 ∧ z ⬝ᵥ scalar ℂ scaled *ᵥ z = 0 ∧
  0 < value u eight p ∧ 0 < value u scaled p

theorem good_period {u : ℝ} (hu : u^2 = u+1) (hp : 1 < u) :
    ∀ᶠ p in 𝓝 0, GoodPeriod u p := by
  filter_upwards [period_pos hu hp] with p h
  exact ⟨eigen (by exact_mod_cast hu) _,(period_null hu hp p).1,(period_null hu hp p).2,h⟩

def LiftAt (u : ℝ) (B : ℂ × ℂ → ℂ) (b x : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = x ∧
    (∀ᶠ p in 𝓝 (x,(0:ℂ)), B (folded (mirrorSlope u) p) = b → p.1 = g p.2) ∧
    (∀ j, AnalyticAt ℂ (fun v : ℂ => period u (g (v^2),v) j) 0) ∧
    ∀ᶠ v : ℂ in 𝓝 0, B (folded (mirrorSlope u) (g (v^2),v^2)) = b ∧
      GoodPeriod u (g (v^2),v) ∧
      scalar ℂ axis4 *ᵥ period u (g (v^2),v) = period u (g ((-v)^2),-v)

variable {u : ℝ} (hu : u^2 = u+1) (hp : 1 < u)
  {B : ℂ × ℂ → ℂ} (hB : AnalyticAt ℂ B 0)

include hu hp hB

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem local_lifts :
    ∀ᶠ x : ℂ in 𝓝 0, deriv (B ∘ arc (mirrorSlope u)) x ≠ 0 →
      LiftAt u B (B (arc (mirrorSlope u) x)) x := by
  let a := mirrorSlope u
  have ht : Tendsto (arc a) (𝓝 0) (𝓝 0) := by
    simpa using (arc_deriv a 0).continuousAt.tendsto
  have hq : Tendsto (fun t : ℂ => (t,(0:ℂ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually hB.eventually_analyticAt,
    hq.eventually (eventually_eventually_nhds.mpr (good_period hu hp))] with x hx he hd
  have h₀ (r : ℂ) : folded a (r,0) = arc a r := by simp [folded,arc]
  have ha : AnalyticAt ℂ (B ∘ folded a) (x,0) :=
    AnalyticAt.comp (by rw [h₀]; exact hx) (by unfold folded; fun_prop)
  have h₁ : (fun r => (B ∘ folded a) (r,0)) = B ∘ arc a := by
    funext r; simp only [Function.comp_apply,h₀]
  obtain ⟨g,hg,hgx,hl,hr⟩ := solve_first ha (by rw [h₁]; exact hd)
  simp only [Function.comp_apply,h₀] at hl hr
  have hs : AnalyticAt ℂ (fun v : ℂ => v^2) 0 := by fun_prop
  have hg' : AnalyticAt ℂ (fun v : ℂ => g (v^2)) 0 :=
    AnalyticAt.comp (by simpa) hs
  have hpair := hg'.prod analyticAt_id
  refine ⟨g,hg,hgx,hr,fun j => (analytic_coord u _ j).comp hpair,?_⟩
  have hg₀ : Tendsto (fun v : ℂ => (g (v^2),v)) (𝓝 0) (𝓝 (x,(0:ℂ))) := by
    simpa [hgx] using hpair.continuousAt.tendsto
  have hs₀ : Tendsto (fun v : ℂ => v^2) (𝓝 0) (𝓝 0) := by simpa using hs.continuousAt.tendsto
  filter_upwards [hg₀.eventually he,hs₀.eventually hl] with v hv hv'
  exact ⟨hv',hv,by rw [neg_sq,coord_flip hu]⟩

theorem folded_family (hz : ∀ᶠ t : ℂ in 𝓝 0, B (t,0) = 0)
    (hn : fderiv ℂ B 0 (0,1) ≠ 0) :
    let f := B ∘ arc (mirrorSlope u)
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ b : ℂ in 𝓝[≠] 0,
      TwoBranches f R b ∧ ∀ x ∈ ball (0:ℂ) R, f x = b → LiftAt u B b x := by
  obtain ⟨ha,he⟩ := double_contact hB hz hn (slope_ne hu hp)
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (local_lifts hu hp hB)
  filter_upwards [split_double ha he,Ioo_mem_nhdsGT hε] with R hR hR'
  filter_upwards [hR] with b hb
  refine ⟨hb,?_⟩
  obtain ⟨x,_,y,_,_,hx,hy,hr⟩ := hb
  rintro r hrR rfl
  apply hs (ball_subset_ball hR'.2.le hrR)
  rcases (hr r hrR).mp rfl with rfl|rfl
  · exact hx
  · exact hy

end Tilt

end Bend

end

end TruthMines.ElevenTwist
