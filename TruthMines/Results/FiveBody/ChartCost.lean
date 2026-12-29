module

public import TruthMines.Results.FiveBody.FreeCenter
public import TruthMines.Results.FiveBody.DirectBudget
public import TruthMines.Results.FiveBody.EdgeScale

/-!
# Pointwise criterion in the physical coordinates of a labeled system
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

def outside (X : System) (m : Masses) (e : Arrangement) (t : ℝ) :=
  outerData m .triple e (tripleCenters X m t)

structure Core (X : System) (m : Masses) (t R N : ℝ) : Prop where
  length : ‖X.x.q t‖ ≤ R
  product : ‖X.x.q t‖ * ‖X.innerMomentum m t‖ ≤ N

def ChartCost (X : System) (m : Masses) (t F k : ℝ) (g : ENNReal) :=
  ∀ (e : Arrangement) (j : Test) (s : Shell) (a : ℝ), j.group = .triple →
    s.Bounded k → OuterBound (outside X m e t) s.Q s.R s.V → Core X m t s.r s.N →
    detail m e s F (k^2000) (outside X m e t) ((X.y m).q t) (X.momentum m t) (X.x.q t)
      (X.innerMomentum m t) j →
    aligned s ((X.y m).q t) (X.momentum m t) j →
    0 ≤ a → a * s.Price F (k^2000) j * (2^18*k) ≤ 1 → ENNReal.ofReal a ≤ g

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable [DecidableEq ι] {n : ℕ}

lemma chart_cost (h : Large F (scale n)) (hc : Common hm p (q t,u t) F) :
    ChartCost (labeled q u p) (labelMasses M hm p) t F (scale n)
      (cost hm F ((scale n)^2000) n (q t,u t)) := by
  intro e j s a hj hs ho hx hd ha hp hr
  have hh : (q t,u t) ∈ cell hm p e s F ((scale n)^2000) j := by
    simp only [cell,mem_ofPred_eq,hj]
    exact ⟨hc.center _ _,⟨hc.energy,hc.spin _ _,ho.last,ho.first,ho.fstMom,ho.sndMom,
      hx.length,hx.product⟩,hd⟩
  apply cost_pays hm p e h.pos (pow_pos h.kpos _) hs hh _ hp
  · cases j <;> first | exact hr | contradiction
  · rw [hj]
    exact ha

def doubleCenters (X : System) (m : Masses) (t : ℝ) : Centers :=
  ![((X.binary m).q t,(X.binary m).u t),(X.third.q t,X.third.u t),
    (m.outer.center (X.left.q t) (X.right.q t),m.outer.center (X.left.u t) (X.right.u t))]

def doubleOuter (X : System) (m : Masses) (e : Arrangement) (t : ℝ) :=
  outerData m .two e (doubleCenters X m t)

def secondMomentum (X : System) (m : Masses) (t : ℝ) := m.outer.μ • X.out.u t

structure OtherCore (X : System) (m : Masses) (t F v : ℝ) : Prop where
  positive : 0 < ‖X.out.q t‖
  length : v^2*‖X.out.q t‖ ≤ F
  energy : ‖secondMomentum X m t‖^2 * ‖X.out.q t‖ ≤ F

lemma two_cost (h : Large F (scale n)) (hc : Common hm p (q t,u t) F)
    {D : ℝ} (hl : 1/((scale n)^2000)^2 ≤ D) (hu : D ≤ (scale n)^3000)
    (X : System) (hX : X = labeled q u p) (m : Masses) (hm' : m = labelMasses M hm p)
    (e : Arrangement)
    (ho : OuterBound (doubleOuter X m e t) (F*D) (F*(scale n)^2000) (F*(scale n)^2000))
    (hx : Core X m t (F/((scale n)^2000)^2) (F/(scale n)^2000))
    (hy : OtherCore X m t F ((scale n)^2000)) :
    ENNReal.ofReal (directRate F ((scale n)^2000) D *
      (1+‖secondMomentum X m t‖/(scale n)^2000)) ≤
      cost hm F ((scale n)^2000) n (q t,u t) := by
  subst X m
  refine double_paid hm p e (a := (q t,u t)) h hl hu ?_
  exact ⟨hc.center .two e,⟨hc.energy,hc.spin .two e,ho.last,ho.first,ho.fstMom,ho.sndMom,
    hx.length,hx.product⟩,hy.positive,hy.length,hy.energy⟩

end PhaseChange
end TruthMines.FiveBody
