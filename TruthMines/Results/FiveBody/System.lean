module

public import TruthMines.Results.FiveBody.Motion

/-!
# Five-body system with a designated binary, messenger and two outer labels

These designations specify an order of the labels. The equations
include all ten pair interactions without a distance truncation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

structure Masses where
  pair : PairMass
  third : ℝ
  positive : 0 < third
  outer : PairMass

namespace Masses

def triple (m : Masses) : PairMass := ⟨m.pair.total,m.third,m.pair.total_pos,m.positive⟩
def total (m : Masses) := m.pair.total + m.third + m.outer.total
def external (m : Masses) : Fin 3 → ℝ := ![m.third,m.outer.a,m.outer.b]
def internal (m : Masses) : Fin 3 → ℝ := ![m.pair.a,m.pair.b,m.third]

variable (m : Masses)
lemma total_pos : 0 < m.total := add_pos (add_pos m.pair.total_pos m.positive) m.outer.total_pos
lemma external_pos (i : Fin 3) : 0 < m.external i := by
  fin_cases i
  · exact m.positive
  · exact m.outer.ha
  · exact m.outer.hb

lemma internal_pos (i : Fin 3) : 0 < m.internal i := by
  fin_cases i
  · exact m.pair.ha
  · exact m.pair.hb
  · exact m.positive

lemma external_sum : ∑ i, m.external i ≤ m.total := by
  simp [external, Fin.sum_univ_succ,total,PairMass.total]
  linarith [m.pair.ha,m.pair.hb]

lemma internal_sum : ∑ i, m.internal i ≤ m.total := by
  simp [internal, Fin.sum_univ_succ,total,PairMass.total]
  linarith [m.outer.ha,m.outer.hb]

end Masses

structure System where
  first : Motion
  second : Motion
  third : Motion
  left : Motion
  right : Motion

namespace System

variable (X : System) (m : Masses)

def external (t : ℝ) : Fin 3 → Space := ![X.third.q t,X.left.q t,X.right.q t]
def internal (t : ℝ) : Fin 3 → Space := ![X.first.q t,X.second.q t,X.third.q t]
def binary := Motion.bary m.pair X.first X.second
def cluster := Motion.bary m.triple (X.binary m) X.third

def x := X.second - X.first
def y := X.third - X.binary m
def out := X.right - X.left

def energy (t : ℝ) := m.pair.energy (X.x.q t) (X.x.u t)
def momentum (t : ℝ) := m.triple.μ • (X.y m).u t

def thirdForce (t : ℝ) :=
  m.pair.a • grav (X.first.q t - X.third.q t) +
  m.pair.b • grav (X.second.q t - X.third.q t) +
  m.outer.a • grav (X.left.q t - X.third.q t) +
  m.outer.b • grav (X.right.q t - X.third.q t)

/-- Newton's equations in position and velocity variables, with G = 1. -/
structure Newton (t : ℝ) : Prop where
  q₁ : X.first.Moves t
  q₂ : X.second.Moves t
  q₃ : X.third.Moves t
  q₄ : X.left.Moves t
  q₅ : X.right.Moves t
  u₁ : X.first.Accel t (m.pair.b • grav (X.second.q t - X.first.q t) +
    field m.external (X.external t) (X.first.q t))
  u₂ : X.second.Accel t (m.pair.a • grav (X.first.q t - X.second.q t) +
    field m.external (X.external t) (X.second.q t))
  u₃ : X.third.Accel t (X.thirdForce m t)
  u₄ : X.left.Accel t (m.outer.b • grav (X.right.q t - X.left.q t) +
    field m.internal (X.internal t) (X.left.q t))
  u₅ : X.right.Accel t (m.outer.a • grav (X.left.q t - X.right.q t) +
    field m.internal (X.internal t) (X.right.q t))

variable {X m} {t : ℝ}

lemma Newton.binary (h : X.Newton m t) : (X.binary m).Moves t :=
  h.q₁.bary m.pair h.q₂

lemma Newton.binary_accel (h : X.Newton m t) :
    (X.binary m).Accel t (m.pair.center (field m.external (X.external t) (X.first.q t))
      (field m.external (X.external t) (X.second.q t))) := by
  rw [← PairMass.center_acceleration]
  exact h.u₁.bary m.pair h.u₂

lemma Newton.relative (h : X.Newton m t) : (X.y m).Moves t := h.q₃.sub h.binary
lemma Newton.inner (h : X.Newton m t) : X.x.Moves t := h.q₂.sub h.q₁
lemma Newton.exterior (h : X.Newton m t) : X.out.Moves t := h.q₅.sub h.q₄

def offsets (X : System) (m : Masses) (t : ℝ) (i : Fin 3) :=
  X.external t i - (X.binary m).q t

lemma Newton.inner_accel (h : X.Newton m t) :
    X.x.Accel t (m.pair.acceleration (X.x.q t)
      (m.pair.externalForce m.external (X.x.q t) (X.offsets m t))) := by
  have he := h.u₂.sub h.u₁
  rw [PairMass.relative_acceleration] at he
  exact he

lemma Newton.outer_accel (h : X.Newton m t) :
    X.out.Accel t ((-m.outer.total) • grav (X.out.q t) +
      (field m.internal (X.internal t) (X.right.q t) -
        field m.internal (X.internal t) (X.left.q t))) := by
  have he := h.u₅.sub h.u₄
  rw [PairMass.relative_acceleration,PairMass.acceleration,← PairMass.field_difference,
    ← neg_smul] at he
  exact he

end System
end TruthMines.FiveBody
