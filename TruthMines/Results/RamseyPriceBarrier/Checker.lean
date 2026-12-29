module

public import TruthMines.Results.RamseyPriceBarrier.Polygon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer tests for the two entropy parameters and the endpoint inequalities

Coordinates and entropies have denominator S, the arguments of the two
polygon evaluations have denominator S², and their values have
denominator S³. The final inequality is cleared by S⁵.
-/

@[expose] public section

open Real Set TruthMines.Results.DiagonalRamsey.Cert

namespace TruthMines.Results.RamseyPriceBarrier

private noncomputable def sqVal (n : ℕ) : ℝ := n / (scale : ℝ)^2

private theorem sq_mul (x y : ℕ) : sqVal (x*y) = val x * val y := by
  simp only [sqVal, Nat.cast_mul, val]
  ring

private theorem sq_add (x y : ℕ) : sqVal (x+y) = sqVal x + sqVal y := by
  simp only [sqVal, Nat.cast_add, add_div]

private theorem sq_sub {x y : ℕ} (h : y ≤ x) : sqVal (x-y) = sqVal x - sqVal y := by
  simp only [sqVal, Nat.cast_sub h, sub_div]

private theorem sq_lt {x y : ℕ} (h : x < y) : sqVal x < sqVal y :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (pow_pos scale_pos _)

private theorem sq_le {x y : ℕ} (h : x ≤ y) : sqVal x ≤ sqVal y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (pow_nonneg scale_pos.le _)

structure Trial where
  q : ℕ
  logQ : ℕ
  logR : ℕ
  h : ℕ

def Trial.check (t : Trial) : Bool :=
  decide (0 < t.q ∧ t.q < scale ∧ 0 < t.h ∧ t.h*scale ≤ t.q*t.logQ+(scale-t.q)*t.logR) &&
  minus t.q scale t.logQ && minus (scale-t.q) scale t.logR

theorem Trial.sound {t : Trial} (h : t.check) :
    val t.q ∈ Ioo (0 : ℝ) 1 ∧ 0 < val t.h ∧ val t.h ≤ entropy (val t.q) := by
  simp only [Trial.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq,hq',hh,he⟩,h₁⟩,h₂⟩ := h
  have hp := val_pos hq
  have hr := val_lt_one hq'
  have ha := (log_lt_iff_lt_exp hp).mpr (minus_sound h₁ (by decide))
  have hb := log_complement h₂ hq'
  refine ⟨⟨hp,hr⟩,val_pos hh,?_⟩
  have hc := sq_le he
  rw [sq_add, sq_mul, sq_mul, sq_mul, val_sub hq'.le, val_scale, mul_one] at hc
  unfold entropy
  linarith only [hc, mul_lt_mul_of_pos_left ha hp, mul_lt_mul_of_pos_left hb (sub_pos.mpr hr)]

structure Point where
  x : ℕ
  y : ℕ

def Point.check (base : Line) (ls : List Line) (l : Line) (a b : Trial) (d : Point) : Bool :=
  let x := d.x
  let y := d.y
  let q := a.q
  let h := a.h
  let z := b.q
  let k := b.h
  let r := scale - q
  let t := scale - z
  let u := scale - x
  let f := rawPolygon base ls (x*h-q*y) (u*h)
  let g := rawPolygon base ls (x*h) (u*h-r*y)
  decide (x ≤ scale ∧ 0 < y ∧ q*y < x*h ∧ r*y < u*h ∧ l.a*x + l.b*u ≤ y*scale ∧
    (z*r+t*q)*(h*y*scale) ≤ q*r*k*y*scale + z*r*f + t*q*g)

private theorem balance {q r h z t k y f g : ℕ}
    (hc : (z*r+t*q)*(h*y*scale) ≤ q*r*k*y*scale + z*r*f + t*q*g) :
    val z*val r * (val h*val y - f/(scale : ℝ)^3) +
    val t*val q * (val h*val y - g/(scale : ℝ)^3) ≤ val q*val r*val k*val y := by
  have hcast := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hcast
  have hh := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcast) (pow_nonneg scale_pos.le 5)
  rw [← sub_nonpos]
  convert hh using 1
  unfold val
  have hs := scale_pos
  field_simp
  ring

theorem Point.sound {base : Line} {ls : List Line} {l : Line} {a b : Trial} {d : Point}
    (ha : a.q ≤ scale) (hb : b.q ≤ scale) (hc : d.check base ls l a b) :
    Endpoint (polygon base ls) (val a.q) (val a.h) (val b.q) (val b.h) (val d.x) (val d.y) ∧
      val l.a*val d.x + val l.b*(1-val d.x) ≤ val d.y := by
  obtain ⟨hx,hy,h₁,h₂,hu,he⟩ := of_decide_eq_true hc
  have h₁' := sq_lt h₁
  have h₂' := sq_lt h₂
  have hu' := sq_le hu
  simp only [sq_add, sq_mul, val_sub hx, val_sub ha, val_scale, mul_one] at h₁' h₂' hu'
  refine ⟨⟨val_pos hy,h₁',h₂',?_⟩,hu'⟩
  have hh := balance he
  rw [← raw_eq, ← raw_eq] at hh
  have pull (n : ℕ) : (n : ℝ) / (scale : ℝ)^2 = sqVal n := rfl
  simp only [pull, sq_sub h₁.le, sq_sub h₂.le, sq_mul, val_sub hx, val_sub ha, val_sub hb,
    val_scale] at hh
  exact hh

/-- One line giving the upper estimate, two endpoint values, and the
two entropy tests common to the entire interval. -/
structure Piece where
  line : Line
  left : Point
  right : Point
  a : Trial
  b : Trial

def Piece.check (base : Line) (ls : List Line) (d : Piece) : Bool :=
  d.a.check && d.b.check && decide (d.left.x < d.right.x) &&
    d.left.check base ls d.line d.a d.b && d.right.check base ls d.line d.a d.b

theorem Piece.witness {base : Line} {ls : List Line} {d : Piece}
    (hc : d.check base ls) (hl : d.line ∈ ls) {x : ℝ} (hx : x ∈ Icc (val d.left.x) (val d.right.x)) :
    Witness (polygon base ls) x := by
  simp only [Piece.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hord⟩,h₁⟩,h₂⟩ := hc
  have bound {t : Trial} (h : t.check) : t.q ≤ scale := by
    simp only [Trial.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2.1.le
  obtain ⟨hq,hh,hq'⟩ := Trial.sound ha
  obtain ⟨hz,_,hz'⟩ := Trial.sound hb
  obtain ⟨ha₁,ha₂⟩ := Point.sound (bound ha) (bound hb) h₁
  obtain ⟨hb₁,hb₂⟩ := Point.sound (bound ha) (bound hb) h₂
  exact segment (polygon_shape base ls) hq hh hq' hz hz' (fun t => polygon_le base hl t (1-t))
    ha₁ hb₁ ha₂ hb₂ (val_lt hord) hx

def chain (start stop : ℕ) : List Piece → Bool
  | [] => false
  | d :: ds => decide (d.left.x = start) &&
      if ds.isEmpty then decide (d.right.x = stop) else chain d.right.x stop ds

private theorem chain_covers {start stop : ℕ} {ds : List Piece} (hc : chain start stop ds)
    {x : ℝ} (hx : x ∈ Icc (val start) (val stop)) :
    ∃ d ∈ ds, x ∈ Icc (val d.left.x) (val d.right.x) := by
  induction ds generalizing start with
  | nil => simp [chain] at hc
  | cons d ds ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl,h⟩ := hc
    rcases le_total x (val d.right.x) with h' | h'
    · exact ⟨d,List.mem_cons_self, hx.1,h'⟩
    cases ds with
    | nil =>
      simp at h
      exact ⟨d,List.mem_cons_self,by rwa [h]⟩
    | cons e es =>
      obtain ⟨p,hp,hx'⟩ := ih h ⟨h',hx.2⟩
      exact ⟨p,List.mem_cons_of_mem _ hp,hx'⟩

def check (base : Line) (ds : List Piece) : Bool :=
  let ls := ds.map Piece.line
  decide (base.b = 0 ∧ 2*base.a ≤ 9*scale) &&
    base.high && ls.all Line.high &&
    chain (scale/100) (scale/2) ds && ds.all (Piece.check base ls)

theorem check_sound {base : Line} {ds : List Piece} (hc : check base ds)
    {F : ℝ → ℝ} (hf : Cover F) : 2692/1000 < exp (2 * F (1/2)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hb,ha⟩,hb'⟩,hl⟩,hchain⟩,hd⟩ := hc
  let ls := ds.map Piece.line
  have hedge (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1/100)) : polygon base ls t (1-t) ≤ (9/2)*t := by
    apply (polygon_base _ _ _ _).trans
    rw [hb, show val 0 = 0 by simp [val], zero_mul, add_zero]
    apply mul_le_mul_of_nonneg_right _ ht.1
    rw [val, div_le_div_iff₀ scale_pos (by norm_num), mul_comm]
    exact_mod_cast ha
  have hw (x : ℝ) (hx : x ∈ Icc (1/100 : ℝ) (1/2)) : Witness (polygon base ls) x := by
    have hh : x ∈ Icc (val (scale/100)) (val (scale/2)) := by
      norm_num [val, scale] at hx ⊢
      exact hx
    obtain ⟨d,hd',hx'⟩ := chain_covers hchain hh
    exact Piece.witness (List.all_eq_true.mp hd d hd') (List.mem_map.mpr ⟨d,hd',rfl⟩) hx'
  have hu := compare_profile hf (polygon_shape base ls) hedge hw (1/2) (by norm_num)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hu
  exact (high_center hb' hl).trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by norm_num)))

end TruthMines.Results.RamseyPriceBarrier
