module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.FiniteCone

/-!
# The moving lifts at the order-ten mark

Use the joint reciprocal coordinate, so the two base values near
infinity use the same sign on the punctured disk as the finite
cone formulas.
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

variable {a b c ρ : ℂ} {G w : ℂ → ℂ} {X Y : ℂ → A}

def pole (a b c : ℂ) (G w : ℂ → ℂ) (ε : ℂ) (p : ℂ × ℂ) :=
  north a b c G w (p.1,ε*p.2)

theorem pole_analytic (hg : RootAtInfinity a b c G) (hw : Tenth w) (ε : ℂ) :
    AnalyticAt ℂ (pole a b c G w ε) 0 :=
  (north_analytic hg hw 0).comp_of_eq (f:=fun p : ℂ × ℂ => (p.1,ε*p.2))
    (analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)) (by simp)

theorem pole_projection (hg : RootAtInfinity a b c G) (hw : Tenth w) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 0, p.1 ≠ 0 →
    let l := pole a b c G w 1 p
    let r := pole a b c G w (-1) p
    l ≠ 0 ∧ r ≠ 0 ∧
      Projects a b c G (p.1^10)⁻¹ p.2 (l^10)⁻¹ (r^10)⁻¹ := by
  have hd : ContinuousAt (fun p : ℂ × ℂ => (p.1,-p.2)) 0 := by fun_prop
  have hn : ∀ᶠ p : ℂ × ℂ in 𝓝 0, p.1 ≠ 0 →
      let y := G (p.1^5)/(p.1^5)^3
      let h := p.2*(p.1^5)^2
      north a b c G w (p.1,-p.2) ^ 10 *
        value a b c ((p.1^5)^2)⁻¹ (-y) h (G h) = 1 := by
    have ht : Tendsto (fun p : ℂ × ℂ => (p.1,-p.2)) (𝓝 0) (𝓝 (0,(0:ℂ))) := by
      simpa using hd.tendsto
    filter_upwards [ht.eventually (north_equation hg hw 0)] with p hp hp'
    have h := (hp hp').2.2
    simpa only [flipped,neg_mul,hg.even] using h
  filter_upwards [north_equation hg hw 0,hn] with p hp hm hp'
  obtain ⟨h₁,h₂,h₃⟩ := hp hp'
  have h₄ := hm hp'
  have hne {z t : ℂ} (h : z^10*t = 1) : z ≠ 0 := by
    intro e
    simp [e] at h
  simp only [pole,one_mul,neg_one_mul]
  refine ⟨hne h₃,hne h₄,G (p.1^5)/(p.1^5)^3,?_⟩
  rw [show p.1^10 = (p.1^5)^2 by rw [show 10=5*2 by rfl,pow_mul],div_inv_eq_mul]
  exact ⟨h₁,inv_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp')),h₂,
    eq_inv_of_mul_eq_one_right h₃,eq_inv_of_mul_eq_one_right h₄⟩

structure PoleCone (a b c ρ : ℂ) (G : ℂ → ℂ) (X Y : ℂ → A)
    (J l r : ℂ × ℂ → ℂ) : Prop where
  coordinate : Rebase (reciprocal ρ X) J 0
  first : AnalyticAt ℂ l 0
  second : AnalyticAt ℂ r 0
  central : ∀ z, l (z,0) = z ∧ r (z,0) = z
  fixed : ∀ s, l (0,s) = 0 ∧ r (0,s) = 0
  turn : ∀ ζ : ℂ, ζ^5 = -1 → ∀ z s, l (ζ*z,s) = ζ*r (z,s) ∧ r (ζ*z,s) = ζ*l (z,s)
  base : ∀ᶠ p : ℂ × ℂ in 𝓝 0,
    let q := (J (cyc 10 p),p.2)
    let t := reciprocal ρ X q
    q.1 ∈ U ∧ t = p.1^10 ∧ (p.1 ≠ 0 → l p ≠ 0 ∧ r p ≠ 0 ∧
      Projects a b c G t⁻¹ (disturbance Y q) (l p^10)⁻¹ (r p^10)⁻¹)

theorem pole_cone (hρ : ρ ≠ 0) (hg : RootAtInfinity a b c G) (he : Exterior ρ X Y 0)
    (hy : AnalyticAt ℂ Y 0) (hy' : Y 0 = 0) :
    ∃ J l r, PoleCone a b c ρ G X Y J l r := by
  obtain ⟨J,hj⟩ := infinity_rebase hρ he
  obtain ⟨w,hw⟩ := tenth
  let P := tilted 10 J Y
  let f := fun ε => pole a b c G w ε ∘ P
  have hP : AnalyticAt ℂ P 0 := tilted_analytic (by decide) hj hy
  have h₀ (z) : P (z,0) = (z,0) := tilted_center hy' _ _ _
  have hu (ε) : AnalyticAt ℂ (f ε) 0 :=
    (pole_analytic hg hw ε).comp_of_eq hP (h₀ 0)
  have ht : Tendsto P (𝓝 0) (𝓝 0) := tilted_lim (by decide) hj hy hy'
  refine ⟨J,f 1,f (-1),hj,hu _,hu _,?_,?_,?_,?_⟩
  · intro z
    simp [f,h₀,pole,central_north _ _ _ _ hw]
  · intro s
    simp [f,P,tilted,pole,north]
  · intro ζ hζ z s
    have hz : ζ^10 = 1 := by rw [show 10=5*2 by rfl,pow_mul,hζ];norm_num
    have hd : P (ζ*z,s) = (ζ*z,(P (z,s)).2) := tilted_deck hz J Y z s
    simp only [f,Function.comp_apply,hd,pole,one_mul,neg_one_mul,north_deck hg w hζ,neg_neg]
    exact ⟨rfl,rfl⟩
  filter_upwards [uniformizes (n:=10) (by decide) hj,
    ht.eventually (pole_projection hg hw)] with p hp hq
  refine ⟨hp.1,hp.2,?_⟩
  rw [hp.2]
  exact hq

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
