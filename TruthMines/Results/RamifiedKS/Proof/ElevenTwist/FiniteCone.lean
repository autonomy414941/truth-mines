module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Cyclic

/-!
# The two moving lifts on a finite cone

The lift uses the exterior parameter obtained by matching on the
annulus. Both signs are computed using one and the same exterior
point and square root of the cubic.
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

variable {a b c ρ x : ℂ} {G L R : ℂ → ℂ} {X Y : ℂ → A}

def Projects (a b c : ℂ) (G : ℂ → ℂ) (t d l r : ℂ) : Prop :=
  ∃ y : ℂ, y^2 = cub a b c t ∧ t ≠ 0 ∧ 1-t*(d/t)^2 ≠ 0 ∧
    value a b c t y (d/t) (G (d/t)) = l ∧
    value a b c t (-y) (d/t) (G (d/t)) = r

structure FiniteCone (a b c ρ x : ℂ) (G : ℂ → ℂ) (X Y : ℂ → A)
    (J l r : ℂ × ℂ → ℂ) : Prop where
  coordinate : Rebase (finiteBase ρ X a) J x
  first : AnalyticAt ℂ l 0
  second : AnalyticAt ℂ r 0
  central : ∀ z, l (z,0) = z ∧ r (z,0) = z
  turn : ∀ z s, l (-z,s) = -r (z,s) ∧ r (-z,s) = -l (z,s)
  base : ∀ᶠ p : ℂ × ℂ in 𝓝 0,
    let q := (J (cyc 2 p),p.2)
    let t := (reciprocal ρ X q)⁻¹
    q.1 ∈ U ∧ t = a+p.1^2 ∧ (l p+r p = 0 ↔ p.1 = 0) ∧
      Projects a b c G t (disturbance Y q) (a+l p^2) (a+r p^2)

theorem finite_cone (ha : a ≠ 0) (hab : a ≠ b) (hac : a ≠ c)
    (hg : RootAtInfinity a b c G) (he : Exterior ρ X Y 0) (hy : AnalyticAt ℂ Y 0)
    (hy' : Y 0 = 0) (hm : Mark (reciprocal ρ X) a x) :
    ∃ J l r, FiniteCone a b c ρ x G X Y J l r := by
  obtain ⟨J,hj⟩ := finite_rebase ha he hm
  obtain ⟨A,B,C,h⟩ := factors hab hac hg
  let P := tilted 2 J Y
  let f := fun ε => localFactor a A B C ε ∘ P
  have hP : AnalyticAt ℂ P 0 := tilted_analytic two_ne_zero hj hy
  have h₀ (z) : P (z,0) = (z,0) := tilted_center hy' _ _ _
  have hu (ε) : AnalyticAt ℂ (f ε) 0 :=
    (local_analytic ha h ε).comp_of_eq hP (h₀ 0)
  have ht : Tendsto P (𝓝 0) (𝓝 0) := tilted_lim two_ne_zero hj hy hy'
  refine ⟨J,f 1,f (-1),hj,hu _,hu _,?_,?_,?_⟩
  · intro z
    simp only [f,Function.comp_apply,h₀,local_central h]
    trivial
  · intro z s
    have hd : P (-z,s) = (-z,(P (z,s)).2) := by simp [P,tilted,cyc]
    simp only [f,Function.comp_apply,hd,local_deck,neg_neg]
    exact ⟨rfl,rfl⟩
  filter_upwards [uniformizes two_ne_zero hj,ht.eventually (local_pair ha h)] with p hp hq
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩ := hq
  have ht' : (reciprocal ρ X (J (cyc 2 p),p.2))⁻¹ = a+p.1^2 :=
    sub_eq_iff_eq_add'.mp hp.2
  refine ⟨hp.1,ht',?_,?_⟩
  · change localFactor a A B C 1 (P p) + localFactor a A B C (-1) (P p) = 0 ↔ (P p).1 = 0
    have hz : (2:ℂ) ≠ 0 := two_ne_zero
    have hdiv (x y : ℂ) (hy₁ : y ≠ 0) : x/y = 0 ↔ x = 0 :=
      div_eq_zero_iff.trans (or_iff_left hy₁)
    rw [← hdiv _ 2 hz,h₇,hdiv _ _ h₃,mul_eq_zero,or_iff_left h₆]
  · rw [ht']
    exact ⟨localSign a A (P p),h₁,h₂,h₃,h₄,h₅⟩

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
