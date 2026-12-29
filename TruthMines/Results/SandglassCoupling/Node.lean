module

public import TruthMines.Results.SandglassCoupling.Interpolation
public import TruthMines.Results.Sandglass.Vertex

/-!
# Additional data for the scalar certificate

A node extends an entropy knot with a center witness, a lower height
for the gain, a lower interpolant for its square, and a lower
interpolant for the coordinate times the chosen entropy ceiling.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open scoped Classical

open TruthMines.Sandglass.Grid TruthMines.Core.InformationTheory.Grid

structure Node where
  k : Knot
  c : ℕ
  r : ℕ
  m : ℕ
  j : ℕ

namespace Node

def good (a : Node) : Bool :=
  a.k.good && a.m.ble a.k.x && (scale*a.m).ble (a.r*a.r) &&
    (scale*a.j).ble (a.k.x*a.k.h)

def witness (a : Node) : Bool :=
  scale.ble a.c && a.c.ble (2*scale) &&
  (60*scale*a.r + 175*a.k.x^2 + 15*a.c^2).ble (8*scale^2 + 40*scale*a.k.x + 90*a.k.x*a.c)

def bridge (a b : Node) : Bool :=
  (a.m == 0 && b.m == 0) ||
  (a.witness && b.witness && (scale*(a.m+b.m)).ble (a.r*b.r+b.r*a.r))

def edge (a b : Node) (l : Line) : Bool :=
  l.good && l.fits a.k && l.fits b.k && a.bridge b &&
    (scale*(a.j+b.j)).ble (a.k.x*b.k.h+b.k.x*a.k.h)

theorem knot {a : Node} (ha : a.good = true) : a.k.good = true := by
  simp only [good,Bool.and_eq_true] at ha
  exact ha.1.1.1

theorem cap_lower {a : Node} (h : a.witness = true) : TruthMines.Core.InformationTheory.Grid.val a.r ≤ cap a.k.v.x := by
  simp only [witness,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨hx,hy⟩,hh⟩ := h
  have hs := scale_pos
  have hl : 1/3 ≤ TruthMines.Core.InformationTheory.Grid.val a.c / 3 := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr hx
    unfold TruthMines.Core.InformationTheory.Grid.val
    field_simp
    linarith
  have hr : TruthMines.Core.InformationTheory.Grid.val a.c / 3 ≤ 2/3 := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr hy
    push_cast at hu
    unfold TruthMines.Core.InformationTheory.Grid.val
    field_simp
    linarith
  have hu := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast at hu
  refine le_trans ?_ (cap_max _ hl hr)
  simp only [Knot.v,parabola,TruthMines.Core.InformationTheory.Grid.val]
  field_simp
  linarith only [hu]

private theorem height {x y z : ℕ} (h : scale*x ≤ y*z) :
    TruthMines.Core.InformationTheory.Grid.val x ≤ TruthMines.Core.InformationTheory.Grid.val y * TruthMines.Core.InformationTheory.Grid.val z := by
  have hs := scale_pos
  have hu := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hu
  unfold TruthMines.Core.InformationTheory.Grid.val
  field_simp
  linarith only [hu]

private theorem cross {x y a b c d : ℕ} (h : scale*(x+y) ≤ a*b+c*d) :
    TruthMines.Core.InformationTheory.Grid.val x + TruthMines.Core.InformationTheory.Grid.val y ≤ TruthMines.Core.InformationTheory.Grid.val a * TruthMines.Core.InformationTheory.Grid.val b + TruthMines.Core.InformationTheory.Grid.val c * TruthMines.Core.InformationTheory.Grid.val d := by
  have hs := scale_pos
  have hu := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hu
  unfold TruthMines.Core.InformationTheory.Grid.val
  field_simp
  linarith only [hu]

theorem moment {a b : Node} (ha : a.good = true) (hb : b.good = true)
    (h : a.bridge b = true) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) :
    s*TruthMines.Core.InformationTheory.Grid.val a.m + t*TruthMines.Core.InformationTheory.Grid.val b.m ≤ gain (s*a.k.v.x+t*b.k.v.x)^2 := by
  simp only [bridge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at h
  rcases h with ⟨h₁,h₂⟩|⟨⟨hx,hy⟩,hc⟩
  · simp only [h₁,h₂,TruthMines.Core.InformationTheory.Grid.val,Nat.cast_zero,zero_div,mul_zero,add_zero]
    exact sq_nonneg _
  simp only [good,Bool.and_eq_true,Nat.ble_eq] at ha hb
  exact mix_moment hs ht hst (val_nonneg _) (val_nonneg _) (cap_lower hx) (cap_lower hy)
    (height ha.1.2) (height hb.1.2) (cross hc)

theorem times_height {a b : Node} {l : Line} (ha : a.good = true) (hb : b.good = true)
    (h : a.edge b l = true) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) :
    s*TruthMines.Core.InformationTheory.Grid.val a.j + t*TruthMines.Core.InformationTheory.Grid.val b.j ≤
      (s*a.k.v.x + t*b.k.v.x)*(s*a.k.v.h + t*b.k.v.h) := by
  simp only [good,edge,Bool.and_eq_true,Nat.ble_eq] at ha hb h
  exact mix_product hs ht hst (height ha.2) (height hb.2) (cross h.2)

end Node


end TruthMines.Sandglass.Antithetic
