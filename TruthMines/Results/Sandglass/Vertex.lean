module

public import TruthMines.Results.Sandglass.Log
public import TruthMines.Results.Sandglass.Tangent
public import TruthMines.Results.Sandglass.Side
public import TruthMines.Results.Sandglass.Edges

/-!
# Checks on one endpoint and one entropy tangent

Each knot stores a coordinate, an upper height for binary entropy,
a lower height for φ, and the two logarithm witnesses for that lower
height. A line through the interval uses a common reference probability
for both endpoints. All data have denominator 10⁹.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

namespace Grid

structure Vertex where
  x : ℝ
  h : ℝ
  g : ℝ

def point (x : ℝ) : Vertex := ⟨x,binEntropy x,phi (odds*x)⟩

structure Knot where
  x : ℕ
  h : ℕ
  g : ℕ
  z : ℕ
  o : ℕ

def Knot.v (a : Knot) : Vertex := ⟨val a.x,val a.h,val a.g⟩

def Knot.good (a : Knot) : Bool :=
  a.x.ble scale &&
  (if a.x == 0 then a.g == 0 else
    lower (7*scale+13*a.x) (7*scale) a.z &&
    lower (7*scale+13*a.x) (13*a.x) a.o &&
    (7*scale*a.g).ble (7*scale*a.z + 13*a.x*a.o))

theorem Knot.lower {a : Knot} (ha : a.good = true) : a.v.g ≤ phi (odds * a.v.x) := by
  change val a.g ≤ phi (odds * val a.x)
  rw [good,Bool.and_eq_true] at ha
  have hh := ha.2
  split at hh
  · rename_i hx
    rw [beq_iff_eq] at hx hh
    simp [val,hx,hh]
  rename_i hx
  have hp : 0 < (a.x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using hx))
  simp only [Bool.and_eq_true,Nat.ble_eq] at hh
  obtain ⟨⟨hz,ho⟩,hg⟩ := hh
  have hs := scale_pos
  have hz' : val a.z ≤ log (1+odds*val a.x) := by
    refine (log_lower hz).trans_eq (congrArg log ?_)
    push_cast
    unfold odds val
    field_simp
  have ho' : val a.o ≤ log ((1+odds*val a.x)/(odds*val a.x)) := by
    refine (log_lower ho).trans_eq (congrArg log ?_)
    push_cast
    unfold odds val
    field_simp
  have hpos : 0 < odds * val a.x := by
    have := odds_pos
    unfold val
    positivity
  rw [log_div (by positivity) hpos.ne'] at ho'
  have hg' : 7*(scale : ℝ)*a.g ≤ 7*(scale : ℝ)*a.z + 13*(a.x : ℝ)*a.o := by
    exact_mod_cast hg
  have he : val a.g ≤ val a.z + odds * val a.x * val a.o := by
    unfold val odds
    field_simp
    linarith only [hg']
  unfold phi
  linarith only [he,hz',mul_le_mul_of_nonneg_left ho' hpos.le]

structure Line where
  p : ℕ
  z : ℕ
  o : ℕ

def Line.good (l : Line) : Bool :=
  upper scale (scale-l.p) l.z && upper scale l.p l.o

def Line.eval (l : Line) (x : ℝ) := (1-x) * val l.z + x * val l.o

def Line.fits (l : Line) (a : Knot) : Bool :=
  ((scale-a.x)*l.z + a.x*l.o).ble (scale*a.h)

theorem Line.fitted {l : Line} {a : Knot} (hl : l.fits a = true) (ha : a.good = true) :
    l.eval a.v.x ≤ a.v.h := by
  rw [Knot.good,Bool.and_eq_true] at ha
  have ha' := ha.1
  rw [Nat.ble_eq] at ha'
  rw [fits,Nat.ble_eq] at hl
  have he : ((scale : ℝ)-a.x)*l.z + (a.x : ℝ)*l.o ≤ (scale : ℝ)*a.h := by
    rw [← Nat.cast_sub ha']
    exact_mod_cast hl
  have hs := scale_pos
  simp only [eval,Knot.v,val]
  field_simp
  linarith only [he]

theorem Line.majorant {l : Line} (hl : l.good = true) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    binEntropy x ≤ l.eval x := by
  rw [good,Bool.and_eq_true] at hl
  obtain ⟨hz,ho⟩ := hl
  have hh : 1 ≤ scale-l.p := by
    simp only [upper,Bool.and_eq_true,Nat.ble_eq] at hz
    exact hz.1.2
  have hp : 1 ≤ l.p := by
    simp only [upper,Bool.and_eq_true,Nat.ble_eq] at ho
    exact ho.1.2
  have hs := scale_pos
  have hps : l.p < scale := by omega
  have hp0 : 0 < (l.p : ℝ) := Nat.cast_pos.mpr hp
  have hp' : val l.p < 1 := by rw [val,div_lt_iff₀ hs,one_mul]; exact_mod_cast hps
  have hz' : -log (1-val l.p) ≤ val l.z := by
    rw [← log_inv]
    refine le_trans (le_of_eq (congrArg log ?_)) (log_upper hz)
    rw [Nat.cast_sub hps.le,val,show 1-(l.p:ℝ)/scale = (scale-l.p : ℝ)/scale by
      rw [sub_div,div_self hs.ne'],inv_div]
  have ho' : -log (val l.p) ≤ val l.o := by
    rw [← log_inv,val,inv_div]
    exact log_upper ho
  have ht := tangent hx hx1 (by unfold val; positivity : 0 < val l.p) hp'
  unfold eval
  linarith only [ht,sq_nonneg (x-val l.p),mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hx1),
    mul_le_mul_of_nonneg_left ho' hx]

end Grid

end TruthMines.Sandglass
