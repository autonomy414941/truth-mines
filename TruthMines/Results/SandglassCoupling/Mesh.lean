module

public import TruthMines.Results.SandglassCoupling.Profile
public import TruthMines.Results.SandglassCoupling.Combine

/-!
# Integer certificate for the continuous inequality

Each link gives one entropy line and enough data to interpolate both
product terms. Extend the comparison first along rows, then along
columns. The test at a pair of nodes uses denominator 7 · 10⁷ · scale³.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open scoped Classical

open TruthMines.Sandglass.Grid TruthMines.Core.InformationTheory.Grid Profile

def test (a b : Node) : Bool :=
  (7*((6203088*scale+1766912*a.k.x)*a.k.x*b.k.h +
    (6203088*scale+1766912*b.k.x)*b.k.x*a.k.h) +
    7*881220*scale^2*(a.k.x+b.k.x) + 13*6572840*scale*a.k.x*b.k.x).ble
  (7*2760800*scale*(a.m*b.j+b.m*a.j) + 7*5190000*scale*(a.k.x*b.k.g+b.k.x*a.k.g) +
    14*881220*scale*a.k.x*b.k.x + 893830*scale*(7*scale^2+13*a.k.x*b.k.x))

theorem test_valid {a b : Node} (h : test a b = true) : score a.data b.data ≤ 0 := by
  rw [test,Nat.ble_eq] at h
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hh
  have hs := scale_pos
  simp only [score,coeff,Node.data,Knot.v,odds,TruthMines.Core.InformationTheory.Grid.val]
  field_simp
  linarith only [hh]

abbrev Chain := List (Line × Node)

def linked : Node → Chain → Bool
  | _, [] => false
  | a,(l,b)::rest => a.edge b l && (b.k.x == scale || linked b rest)

def nodes (a : Node) (e : Chain) := a :: e.map Prod.snd

def mesh (a : Node) (e : Chain) : Bool :=
  a.k.x == 0 && linked a e && (nodes a e).all Node.good

def pairs (v : List Node) : Bool := v.all fun a ↦ v.all (test a)

private theorem cover {a : Node} {e : Chain} (hl : linked a e = true)
    (hg : ∀ b ∈ nodes a e, b.good = true) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hax : a.data.x ≤ x)
    {c : Profile} (hc : c.Valid) (h : ∀ b ∈ nodes a e, score b.data c ≤ 0) :
    score (curve x) c ≤ 0 := by
  induction e generalizing a with
  | nil => simp [linked] at hl
  | cons p rest ih =>
    obtain ⟨l,b⟩ := p
    simp only [linked,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hl
    obtain ⟨hl,he⟩ := hl
    rcases le_or_gt x b.data.x with hxb|hbx
    · exact interpolate (hg a (by simp [nodes])) (hg b (by simp [nodes])) hl hx hx1 hax hxb
        hc (h a (by simp [nodes])) (h b (by simp [nodes]))
    rcases he with he|he
    · have h1 : b.data.x = 1 := by
        change TruthMines.Core.InformationTheory.Grid.val b.k.x = 1
        rw [he,TruthMines.Core.InformationTheory.Grid.val,div_self scale_pos.ne']
      exact False.elim (hbx.not_ge (hx1.trans_eq h1.symm))
    · have hm : ∀ d ∈ nodes b rest, d ∈ nodes a ((l,b)::rest) :=
        fun d hd ↦ List.mem_cons_of_mem _ hd
      exact ih he (fun d hd ↦ hg d (hm d hd)) hbx.le (fun d hd ↦ h d (hm d hd))

theorem square {a : Node} {e : Chain} (hm : mesh a e = true) (hp : pairs (nodes a e) = true)
    {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    score (curve x) (curve y) ≤ 0 := by
  simp only [mesh,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hm
  obtain ⟨⟨ha,hc⟩,hg⟩ := hm
  simp only [pairs,List.all_eq_true] at hp
  have he : a.data.x = 0 := by simp [Node.data,Knot.v,ha,TruthMines.Core.InformationTheory.Grid.val]
  refine cover hc hg hx hx1 (he.trans_le hx) (curve_valid hy hy1) ?_
  intro b hb
  rw [Profile.swap]
  refine cover hc hg hy hy1 (he.trans_le hy) (node_valid (hg b hb)) ?_
  exact fun d hd ↦ test_valid (hp d hd b hb)

def LocalBound : Prop := ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
  localCost a b + localCost b a + 0.088122*((1-a)*b + (1-b)*a) + 0.657284*(odds*a*b) ≤
    0.089383 * (1+odds*a*b)

theorem local_of_mesh {a : Node} {e : Chain}
    (hm : mesh a e = true) (hp : pairs (nodes a e) = true) : LocalBound := by
  intro x y hx hx1 hy hy1
  have hh := square hm hp hx hx1 hy hy1
  simp only [score,curve,coeff] at hh
  unfold localCost combined credit baseline variance
  linarith only [hh]


end TruthMines.Sandglass.Antithetic
