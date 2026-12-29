module

public import TruthMines.Results.SandglassCoupling.Node
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Core.InformationTheory.SubsetEntropy

/-!
# Extending a nodal inequality along an edge

Interpolate the five heights linearly. The score is separately
convex in the resulting data. Its entropy coefficient stays
nonnegative even after including the gain term, which explains
why the product test uses the interpolated entropy ceiling.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

open TruthMines.Sandglass.Grid TruthMines.Core.InformationTheory.Grid

structure Profile where
  x : ℝ
  h : ℝ
  g : ℝ
  m : ℝ
  j : ℝ

def Node.data (a : Node) : Profile :=
  ⟨a.k.v.x,a.k.v.h,a.k.v.g,TruthMines.Core.InformationTheory.Grid.val a.m,TruthMines.Core.InformationTheory.Grid.val a.j⟩

namespace Profile

def curve (x : ℝ) : Profile :=
  ⟨x,binEntropy x,phi (odds*x),gain x^2,x*binEntropy x⟩

structure Valid (a : Profile) : Prop where
  x0 : 0 ≤ a.x
  h0 : 0 ≤ a.h
  m0 : 0 ≤ a.m
  j0 : 0 ≤ a.j
  mx : a.m ≤ a.x

theorem node_valid {a : Node} (ha : a.good = true) : a.data.Valid := by
  simp only [Node.good,Bool.and_eq_true,Nat.ble_eq] at ha
  exact ⟨val_nonneg _,val_nonneg _,val_nonneg _,val_nonneg _,
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ha.1.1.2) scale_pos.le⟩

theorem curve_valid {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : (curve x).Valid := by
  have hh := binEntropy_nonneg hx hx1
  refine ⟨hx,hh,sq_nonneg _,mul_nonneg hx hh,?_⟩
  exact (pow_le_pow_left₀ (gain_nonneg _) (gain_left hx) 2).trans (by change x^2 ≤ x; nlinarith)

def coeff (x : ℝ) := 0.6203088*x + 0.1766912*x^2

def score (a b : Profile) :=
  coeff a.x*b.h + coeff b.x*a.h - 0.27608*(a.m*b.j+b.m*a.j) -
    0.519*(a.x*b.g+b.x*a.g) + 0.088122*((1-a.x)*b.x+(1-b.x)*a.x) +
    0.657284*(odds*a.x*b.x) - 0.089383*(1+odds*a.x*b.x)

theorem swap (a b : Profile) : score a b = score b a := by
  unfold score
  ring

def blend (s t : ℝ) (a b : Profile) : Profile :=
  ⟨s*a.x+t*b.x,s*a.h+t*b.h,s*a.g+t*b.g,s*a.m+t*b.m,s*a.j+t*b.j⟩

theorem convex {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    {a b c : Profile} (hc : c.Valid) (ha : score a c ≤ 0) (hb : score b c ≤ 0) :
    score (blend s t a b) c ≤ 0 := by
  have hh := mul_le_mul_of_nonneg_right (mix_square hs ht hst a.x b.x) hc.h0
  simp only [blend,score,coeff] at ha hb ⊢
  linear_combination s*ha + t*hb + 0.1766912*hh - (0.088122*c.x-0.089383)*hst

theorem compare {a c : Profile} (hc : c.Valid) (hx : a.x ≤ 1)
    (hh : binEntropy a.x ≤ a.h) (hg : a.g ≤ phi (odds*a.x))
    (hm : a.m ≤ gain a.x^2) (hj : a.j ≤ a.x*a.h) :
    score (curve a.x) c ≤ score a c := by
  have hpos : 0 ≤ coeff c.x - 0.27608*c.m*a.x := by
    unfold coeff
    linarith only [hc.x0,hc.mx,sq_nonneg c.x,mul_le_of_le_one_right hc.m0 hx]
  simp only [score,curve]
  have h₁ := mul_le_mul_of_nonneg_left hh hpos
  have h₂ := mul_le_mul_of_nonneg_left hg hc.x0
  have h₃ := mul_le_mul_of_nonneg_right hm hc.j0
  have h₄ := mul_le_mul_of_nonneg_left hj hc.m0
  linear_combination h₁ + 0.519*h₂ + 0.27608*h₃ + 0.27608*h₄

theorem interpolate {a b : Node} {l : Line} (ha : a.good = true) (hb : b.good = true)
    (hl : a.edge b l = true) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (ha' : a.data.x ≤ x) (hb' : x ≤ b.data.x)
    {c : Profile} (hc : c.Valid) (hac : score a.data c ≤ 0) (hbc : score b.data c ≤ 0) :
    score (curve x) c ≤ 0 := by
  have mix : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t=1 ∧ s*a.data.x+t*b.data.x = x := by
    rcases ha'.eq_or_lt with he|hlt
    · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by simpa using he⟩
    have hr : 0 < b.data.x-a.data.x := sub_pos.mpr (hlt.trans_le hb')
    exact ⟨(b.data.x-x)/(b.data.x-a.data.x),(x-a.data.x)/(b.data.x-a.data.x),
      div_nonneg (sub_nonneg.mpr hb') hr.le,div_nonneg (sub_nonneg.mpr hlt.le) hr.le,
      by field_simp; ring,by field_simp; ring⟩
  obtain ⟨s,t,hs,ht,hst,he⟩ := mix
  let d := blend s t a.data b.data
  have hd : d.x = x := he
  have hj := Node.times_height ha hb hl hs ht hst
  simp only [Node.edge,Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨hl,hu⟩,hv⟩,hw⟩,_⟩ := hl
  have hH : binEntropy d.x ≤ d.h := by
    rw [hd]
    refine (l.majorant hl hx hx1).trans (le_trans (le_of_eq ?_)
      (add_le_add (mul_le_mul_of_nonneg_left (Line.fitted hu (Node.knot ha)) hs)
        (mul_le_mul_of_nonneg_left (Line.fitted hv (Node.knot hb)) ht)))
    unfold Line.eval
    change s*a.k.v.x+t*b.k.v.x = x at he
    linear_combination -TruthMines.Core.InformationTheory.Grid.val l.z*hst + (TruthMines.Core.InformationTheory.Grid.val l.z-TruthMines.Core.InformationTheory.Grid.val l.o)*he
  have hG : d.g ≤ phi (odds*d.x) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (Knot.lower (Node.knot ha)) hs)
      (mul_le_mul_of_nonneg_left (Knot.lower (Node.knot hb)) ht)).trans ?_
    have h₁ := mul_nonneg odds_pos.le (val_nonneg a.k.x)
    have h₂ := mul_nonneg odds_pos.le (val_nonneg b.k.x)
    refine (phi_mix h₁ h₂ hs ht hst).trans_eq (congrArg phi ?_)
    change s*(odds*a.k.v.x) + t*(odds*b.k.v.x) = odds*(s*a.k.v.x+t*b.k.v.x)
    ring
  rw [← hd]
  exact (compare (a := d) hc (hd.trans_le hx1) hH hG (Node.moment ha hb hw hs ht hst) hj).trans
    (convex hs ht hst hc hac hbc)

end Profile


end TruthMines.Sandglass.Antithetic
