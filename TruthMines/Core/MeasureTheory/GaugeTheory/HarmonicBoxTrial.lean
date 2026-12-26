module
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-!
# Rational trial field for a four-cell box with four pi background flux

The links are Cayley perturbations on horizontal edges. A row of the trial is
a three-tuple of imaginary coefficients on the three interior transverse sites
of a line in a horizontal plane. The fourth root of unity phases below are
the adjoint transports along the background plaquette. All arithmetic here
is integer arithmetic on numerators with positive denominators.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBox.Trial

abbrev Z := ℤ × ℤ

def xEdges : List Z :=
  [(-4,0),(2,5),(3,-3),(-5,-4),(4,8),(0,-6),(0,-6),(4,8),(-5,-4),(3,-3),(2,5),(-4,0)]

def yEdges : List Z :=
  [(-3,-3),(0,6),(4,-5),(-4,0),(5,-2),(-8,4),(8,-4),(-5,2),(0,4),(-5,-4),(6,0),(-3,3)]

def xEdge (x y : ℕ) : Z :=
  if y = 0 ∨ y = 4 then (0,0) else xEdges[3*x+y-1]?.getD (0,0)

def yEdge (x y : ℕ) : Z :=
  if x = 0 ∨ x = 4 then (0,0) else yEdges[4*(x-1)+y]?.getD (0,0)

def rot (n : ℕ) (v : Z) : Z :=
  match n%4 with
  | 0 => v
  | 1 => (-v.2,v.1)
  | 2 => (-v.1,-v.2)
  | _ => (v.2,-v.1)

structure Q where
  w : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  den : ℤ

def cayley (t : ℤ) (v : Z) : Q :=
  let a := t*v.1
  let b := t*v.2
  let r := a*a+b*b
  ⟨102400-r,0,640*a,640*b,102400+r⟩

def mul (a b : Q) : Q :=
  ⟨a.w*b.w-a.i*b.i-a.j*b.j-a.k*b.k, a.w*b.i+a.i*b.w+a.j*b.k-a.k*b.j,
   a.w*b.j-a.i*b.k+a.j*b.w+a.k*b.i, a.w*b.k+a.i*b.j-a.j*b.i+a.k*b.w, a.den*b.den⟩

def face (t : ℤ) (x y : ℕ) : Q :=
  mul (mul (cayley t (xEdge x y)) (cayley t (yEdge (x+1) y)))
    (mul (cayley t (rot (x+3) (xEdge x (y+1)))) (cayley t (rot 3 (yEdge x y))))

/-- Lower enclosure, in millionths, before the factor 1/√2. -/
def horizontal (t : ℤ) : ℤ :=
  ([0,1,2,3] : List ℕ).foldl (fun r x =>
    ([0,1,2,3] : List ℕ).foldl (fun s y =>
      let p := face t x y
      s + (1000000*(p.w-p.i-p.den))/p.den) r) 0

/-- Upper enclosure, in millionths, for a step between two layers. -/
def vertical (s t : ℤ) : ℤ :=
  (xEdges ++ yEdges).foldl (fun r v =>
    let p := mul (cayley s v) (cayley (-t) v)
    r - (1000000*(p.w-p.den))/p.den) 0

theorem horizontal_four : 590180 ≤ horizontal 4 := by decide +kernel
theorem horizontal_six : 1229680 ≤ horizontal 6 := by decide +kernel
theorem horizontal_nine : 2324090 ≤ horizontal 9 := by decide +kernel

theorem vertical_zero_four : vertical 0 4 ≤ 272940 := by decide +kernel
theorem vertical_four_six : vertical 4 6 ≤ 67110 := by decide +kernel
theorem vertical_zero_six : vertical 0 6 ≤ 608330 := by decide +kernel
theorem vertical_six_nine : vertical 6 9 ≤ 146490 := by decide +kernel

theorem den_pos (t : ℤ) (v : Z) : 0 < (cayley t v).den := by
  simp only [cayley]
  nlinarith [mul_self_nonneg (t*v.1), mul_self_nonneg (t*v.2)]

theorem face_pos (t : ℤ) (x y : ℕ) : 0 < (face t x y).den :=
  mul_pos (mul_pos (den_pos ..) (den_pos ..)) (mul_pos (den_pos ..) (den_pos ..))

noncomputable def gain (t : ℤ) : ℝ :=
  (([0,1,2,3] : List ℕ).map fun x =>
    (([0,1,2,3] : List ℕ).map fun y =>
      let p := face t x y
      ((p.w:ℝ)-p.i-p.den)/p.den).sum).sum

noncomputable def loss (s t : ℤ) : ℝ :=
  ((xEdges ++ yEdges).map fun v =>
    let p := mul (cayley s v) (cayley (-t) v)
    ((p.den:ℝ)-p.w)/p.den).sum

private theorem round_down (u v : ℤ) (hv : 0 < v) :
    ((1000000*u/v : ℤ) : ℝ) ≤ 1000000*((u:ℝ)/v) := by
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hv : 0 < (v:ℝ))]
  exact_mod_cast Int.ediv_mul_le (1000000*u) hv.ne'

private theorem fold_bound {α : Type*} (l : List α) (f : α → ℤ) (g : α → ℝ)
    (h : ∀ a, (f a : ℝ) ≤ 1000000*g a) (z : ℤ) :
    (l.foldl (fun r a => r + f a) z : ℤ) ≤ (z:ℝ) + 1000000*(l.map g).sum := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hh := ih (z+f a)
    rw [Int.cast_add] at hh
    linarith only [hh, h a]

theorem gain_bound (t : ℤ) : (horizontal t : ℝ) ≤ 1000000 * gain t := by
  let f (x y : ℕ) := let p := face t x y; 1000000*(p.w-p.i-p.den)/p.den
  let g (x y : ℕ) := let p := face t x y; ((p.w:ℝ)-p.i-p.den)/p.den
  let L : List ℕ := [0,1,2,3]
  have h (x y : ℕ) : (f x y : ℝ) ≤ 1000000*g x y := by
    simpa only [f,g,Int.cast_sub] using round_down
      ((face t x y).w-(face t x y).i-(face t x y).den) _ (face_pos t x y)
  have aux (l : List ℕ) (z : ℤ) :
      ((l.foldl (fun r x => L.foldl (fun s y => s+f x y) r) z : ℤ) : ℝ) ≤
        (z:ℝ)+1000000*(l.map (fun x => (L.map (g x)).sum)).sum := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hh := ih (L.foldl (fun s y => s+f a y) z)
      linarith only [hh, fold_bound L (f a) (g a) (h a) z]
  simpa only [Int.cast_zero, zero_add] using! aux L 0

theorem loss_bound (s t : ℤ) : 1000000 * loss s t ≤ (vertical s t : ℝ) := by
  let P (v : Z) := mul (cayley s v) (cayley (-t) v)
  let f (v : Z) := 1000000*((P v).w-(P v).den)/(P v).den
  let g (v : Z) := (((P v).den:ℝ)-(P v).w)/(P v).den
  have h (v : Z) : (f v : ℝ) ≤ -(1000000*g v) := by
    have hp : 0 < (P v).den := mul_pos (den_pos ..) (den_pos ..)
    have hh := round_down ((P v).w-(P v).den) _ hp
    rw [Int.cast_sub] at hh
    unfold f g
    rw [← mul_neg, ← neg_div, neg_sub]
    exact hh
  have aux (l : List Z) (z : ℤ) :
      (z:ℝ)+1000000*(l.map g).sum ≤ ((l.foldl (fun r v => r-f v) z : ℤ) : ℝ) := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hh := ih (z-f a)
      rw [Int.cast_sub] at hh
      linarith only [hh,h a]
  simpa only [Int.cast_zero, zero_add] using! aux (xEdges ++ yEdges) 0

/-- The action saved on horizontal faces exceeds the transverse cost by over one
in the Wilson convention 1 minus normalized trace. -/
theorem trial_decrease :
    21/20 < (4*gain 4 + 4*gain 6 + gain 9) * (Real.sqrt 2 / 2) -
      4*(2*(loss 0 4 + loss 4 6) + loss 0 6 + loss 6 9) := by
  have low : 9603/1000 < 4*gain 4 + 4*gain 6 + gain 9 := by
    have h4 : (590180:ℝ) ≤ horizontal 4 := by exact_mod_cast horizontal_four
    have h6 : (1229680:ℝ) ≤ horizontal 6 := by exact_mod_cast horizontal_six
    have h9 : (2324090:ℝ) ≤ horizontal 9 := by exact_mod_cast horizontal_nine
    linarith only [h4,h6,h9,gain_bound 4,gain_bound 6,gain_bound 9]
  have high : 4*(2*(loss 0 4 + loss 4 6) + loss 0 6 + loss 6 9) ≤ 574/100 := by
    have h1 : (vertical 0 4 : ℝ) ≤ 272940 := by exact_mod_cast vertical_zero_four
    have h2 : (vertical 4 6 : ℝ) ≤ 67110 := by exact_mod_cast vertical_four_six
    have h3 : (vertical 0 6 : ℝ) ≤ 608330 := by exact_mod_cast vertical_zero_six
    have h4 : (vertical 6 9 : ℝ) ≤ 146490 := by exact_mod_cast vertical_six_nine
    linarith only [h1,h2,h3,h4,loss_bound 0 4,loss_bound 4 6,loss_bound 0 6,loss_bound 6 9]
  have h : 7071/10000 < Real.sqrt 2/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  linarith only [high, mul_lt_mul_of_pos_right low (show 0 < Real.sqrt 2/2 by positivity), h]

end TruthMines.Core.MeasureTheory.GaugeTheory.HarmonicBox.Trial
