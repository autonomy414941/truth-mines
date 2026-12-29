module

public import TruthMines.Results.MetricVoting.ThreeTypes.Triangle
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Maximizing the marginal test among choices of interval lengths -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Mix

open Set

variable {F G H : Axis} {m A B C d p t : ℝ}

def blend (p u v : ℝ) : ℝ := p*u + (1-p)*v

theorem between_blend (hp : 0 ≤ p) (hu : p ≤ 1) (le : d ≤ C) :
    d ≤ blend p C d ∧ blend p C d ≤ C := by
  unfold blend
  exact ⟨by linarith only [mul_nonneg hp (sub_nonneg.mpr le)],
    by linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr le)]⟩

structure Length (F : Axis) (m A : ℝ) : Prop where
  nn : 0 ≤ A
  bound : A ≤ F.bound
  cap : A ≤ m

structure Fits (F G H : Axis) (m A B C d p : ℝ) : Prop where
  x : Length F m A
  y : Length G m B
  z : Length H m C
  lo : 0 ≤ d
  le : d ≤ C
  pn : 0 ≤ p
  pu : p ≤ 1
  eq : A+B+blend p C d=2*m

def score (F G H : Axis) (A B C d p : ℝ) : ℝ :=
  F.pre A + G.pre B + blend p (H.pre C) (H.pre d)

def Upper (F G H : Axis) (m t : ℝ) : Prop :=
  ∀ A B C d p, Fits F G H m A B C d p → score F G H A B C d p ≤ t

theorem Upper.mono {s : ℝ} (h : Upper F G H m t) (le : t ≤ s) : Upper F G H m s :=
  fun _ _ _ _ _ hh => (h _ _ _ _ _ hh).trans le

theorem Upper.swap (h : Upper F G H m t) : Upper G F H m t := by
  intro B A C d p f
  have g : Fits F G H m A B C d p :=
    ⟨f.y,f.x,f.z,f.lo,f.le,f.pn,f.pu,by rw [add_comm A B,f.eq]⟩
  simpa only [score,add_comm (F.pre A) (G.pre B)] using h _ _ _ _ _ g

theorem Length.shorten {u : ℝ} (h : Length F m A) (h₀ : 0 ≤ u) (h₁ : u ≤ A) :
    Length F m u := ⟨h₀,h₁.trans h.bound,h₁.trans h.cap⟩

theorem Fits.cycle (f : Fits F G H m A B C d p) :
    Fits G H F m B (blend p C d) A A 1 := by
  obtain ⟨h₀,h₁⟩ := between_blend f.pn f.pu f.le
  refine ⟨f.y,f.z.shorten (f.lo.trans h₀) h₁,f.x,f.x.nn,le_rfl,zero_le_one,le_rfl,?_⟩
  rw [show blend 1 A A = A by simp [blend]]
  linarith only [f.eq]

/-- Compactness also at atoms, because the averages use a fixed parameter interval. -/
theorem maximum (f : Fits F G H m A B C d p) :
    ∃ a b c e q, Fits F G H m a b c e q ∧ Upper F G H m (score F G H a b c e q) := by
  let X := Icc 0 (min F.bound m)
  let Y := Icc 0 (min G.bound m)
  let Z := Icc 0 (min H.bound m)
  let S := X ×ˢ Y ×ˢ Z ×ˢ Z ×ˢ (Icc 0 1 : Set ℝ)
  let K := S ∩ {u | u.2.2.2.1 ≤ u.2.2.1} ∩
    {u | u.1 + u.2.1 + blend u.2.2.2.2 u.2.2.1 u.2.2.2.1 = 2*m}
  have compact : IsCompact K := by
    refine ((isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)))).inter_right (isClosed_le ?_ ?_)).inter_right
      (isClosed_eq ?_ continuous_const) <;> (try unfold blend) <;> fun_prop
  have mem {a b c e q : ℝ} (fit : Fits F G H m a b c e q) : (a,b,c,e,q) ∈ K :=
    ⟨⟨⟨⟨fit.x.nn,le_min fit.x.bound fit.x.cap⟩,⟨fit.y.nn,le_min fit.y.bound fit.y.cap⟩,
      ⟨fit.z.nn,le_min fit.z.bound fit.z.cap⟩,
      ⟨fit.lo,fit.le.trans (le_min fit.z.bound fit.z.cap)⟩,fit.pn,fit.pu⟩,fit.le⟩,fit.eq⟩
  let obj := fun u : ℝ × ℝ × ℝ × ℝ × ℝ =>
    score F G H u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2
  have cont : Continuous obj := by
    unfold obj score blend
    have hf := F.cont_pre
    have hg := G.cont_pre
    have hh := H.cont_pre
    fun_prop
  obtain ⟨⟨a,b,c,e,q⟩,hk,hm⟩ := compact.exists_isMaxOn ⟨_,mem f⟩ cont.continuousOn
  obtain ⟨⟨⟨ha,hb,hc,he,hq⟩,hle⟩,eq⟩ := hk
  exact ⟨a,b,c,e,q,⟨⟨ha.1,(le_min_iff.mp ha.2).1,(le_min_iff.mp ha.2).2⟩,
    ⟨hb.1,(le_min_iff.mp hb.2).1,(le_min_iff.mp hb.2).2⟩,
    ⟨hc.1,(le_min_iff.mp hc.2).1,(le_min_iff.mp hc.2).2⟩,he.1,hle,hq.1,hq.2,eq⟩,
    fun _ _ _ _ _ h => hm (mem h)⟩

end TruthMines.MetricVoting.ThreeTypes.Mix

end
