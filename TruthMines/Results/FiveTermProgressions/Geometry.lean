module

public import TruthMines.Results.SixTermProgressions.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Tapered arcs for five observations

Here a full turn is 12p in the first coordinate and 4p in the second.
The odd positions of a positive carry are shifted back by 3p. Both
upper edges use the line (10p+5t)/16, once directly and once reflected.
-/

@[expose] public section

namespace TruthMines.Results.FiveTermProgressions
open SevenTermProgressions SixTermProgressions

def Low (p t u : ℤ) : Prop :=
  0 ≤ u ∧ u < p ∧ 16*u < 10*p+5*t ∧
  (p ≤ 3*t ∨ (5*p-5*t ≤ 32*u ∧
    (16*u < 8*p+5*t ∨ (p ≤ 16*t ∧ 64*u < 33*p+30*t) ∨
     (p ≤ 5*t ∧ 64*u < 23*p+80*t))))

def Depth (p t v : ℤ) : Prop :=
  0 < v ∧ 4*v ≤ p ∧ 16*v ≤ 6*p-5*(t-3*p)

def Region (p t u : ℤ) : Prop :=
  0 ≤ t ∧ t < 4*p ∧ ((t < 3*p ∧ Low p t u) ∨
    (3*p ≤ t ∧ (Depth p t (-u) ∨ Depth p t (p-u))))

variable {p a b c d e u v w x y : ℤ}

theorem Region.bounds (h : Region p a u) : -p ≤ 4*u ∧ u < p := by
  unfold Region Low Depth at h
  omega

private theorem low_of (h : Region p a u) (ha : a < 3*p) : Low p a u :=
  (h.2.2.resolve_right (fun k => by omega)).2

private theorem high_of (h : Region p a u) (ha : 3*p ≤ a) :
    Depth p a (-u) ∨ Depth p a (p-u) :=
  (h.2.2.resolve_left (fun k => by omega)).2

private theorem upper (h : Region p a u) : 16*u < 10*p+5*a := by
  have H := h.bounds
  unfold Region Low at h
  omega

/-- If both odd values are high, they have to lie on the same arc.
The shared slope then rules out the first congruence. -/
private theorem two (ha : Region p a u) (hb : Region p b v) (hc : Region p c w)
    (hd : Region p d x) (he : Region p e y)
    (B : 3*p ≤ b) (D : 3*p ≤ d)
    (l : a+3*c = 3*b+d-12*p)
    (L : Short (4*p) (u+3*w-3*v-x)) (R : Short (4*p) (y+3*w-v-3*x)) :
    False := by
  have au := ha.bounds
  have ey := he.bounds
  have aw := upper ha
  have cw := upper hc
  have nz : 0 ≤ u+3*w := by
    have H := hb.2.1
    have K := hd.2.1
    have T := ha.1
    have cp : c < 3*p := by omega
    have I := low_of hc cp
    unfold Low at I
    by_cases h : a < 3*p
    · have uu := (low_of ha h).1
      omega
    omega
  have bv := high_of hb B
  have dx := high_of hd D
  clear ha hb hc hd he
  unfold Depth at bv dx
  unfold Short at L R
  omega

/-- The extra three sloping edges enforce the upper estimate on E
when the second odd observation is below the cut. -/
private theorem edge (ha : Low p a u) (hc : Low p c w) (he : Low p e y)
    (hv : Depth p b v) (j : 3*c < p) (e0 : 0 ≤ e)
    (h : 3*e+6*c < a) (k : 3*a+6*c = 8*(b-3*p)+e) :
    3*u+6*w+8*v < 8*p+y := by
  have A := ha.2.1
  have A' := ha.2.2.1
  have Y := he.1
  have Y' : p ≤ 3*e ∨ 5*p-5*e ≤ 32*y := he.2.2.2.imp_right And.left
  clear ha he
  unfold Low at hc
  unfold Depth at hv
  omega

private theorem one (ha : Region p a u) (hb : Region p b v) (hc : Region p c w)
    (hd : Region p d x) (he : Region p e y)
    (B : 3*p ≤ b) (D : d < 3*p)
    (l : a+3*c = 3*b+d-12*p) (r : e+3*c = b+3*d-12*p)
    (L : Short (4*p) (u+3*w-3*v-x)) (R : Short (4*p) (y+3*w-v-3*x)) :
    False := by
  have A := ha.1
  have C := hc.1
  have E := he.1
  have F := hb.2.1
  have I := low_of ha (by omega)
  have J := low_of hc (by omega)
  have K := low_of hd D
  have M := low_of he (by omega)
  have V := high_of hb B
  have aux (z : ℤ) (hz : Depth p b z) :
      0 < u+3*w+3*z ∧ u+3*w+3*z < 4*p ∧
      y < 3*u+6*w+8*z ∧ 3*u+6*w+8*z < 8*p+y := by
    have h := edge I J M hz (by omega) E (by omega) (by omega)
    have h₁ := I.1
    have h₂ := I.2.1
    have h₃ := M.2.2.1
    unfold Depth at hz
    unfold Low at J
    omega
  have X := K.1
  have X' := K.2.1
  have U := I.1
  have W := J.1
  have Y := M.1
  have Y' := M.2.1
  clear ha hb hc hd he I J K M
  unfold Short at L R
  rcases V with h|h
  · have H := aux _ h
    unfold Depth at h
    omega
  · have H := aux _ h
    unfold Depth at h
    omega

private theorem positive (ha : Region p a u) (hb : Region p b v) (hc : Region p c w)
    (hd : Region p d x) (he : Region p e y)
    (l : a+3*c = 3*b+d-12*p) (r : e+3*c = b+3*d-12*p)
    (L : Short (4*p) (u+3*w-3*v-x)) (R : Short (4*p) (y+3*w-v-3*x)) :
    False := by
  by_cases B : 3*p ≤ b
  · rcases lt_or_ge d (3*p) with D|D
    · exact one ha hb hc hd he B D l r L R
    · exact two ha hb hc hd he B D l L R
  have A := ha.1
  have C := hc.1
  have D : 3*p ≤ d := by omega
  apply one he hd hc hb ha D (by omega) (by omega) (by omega) <;> unfold Short at * <;> omega

private theorem row_aux
    (ha : Region p a u) (hb : Region p b v) (hc : Region p c w)
    (hd : Region p d x) (he : Region p e y)
    (l : 12*p ∣ -a+3*b-3*c+d) (r : 12*p ∣ -b+3*c-3*d+e)
    (L : 4*p ∣ -u+3*v-3*w+x) (R : 4*p ∣ -v+3*w-3*x+y) :
    -a+3*b-3*c+d ≤ 0 ∧ -a+2*b-2*d+e = 0 := by
  have A := ha.1
  have A' := ha.2.1
  have B := hb.1
  have B' := hb.2.1
  have C := hc.1
  have C' := hc.2.1
  have D := hd.1
  have D' := hd.2.1
  have E := he.1
  have E' := he.2.1
  have h := zero_of_dvd (Int.dvd_add l r) (by omega) (by omega)
  refine ⟨?_,by omega⟩
  have z := short_of_dvd (by omega) l (by omega) (by omega)
  unfold Short at z
  by_contra! hpos
  have hu := ha.bounds
  have hv := hb.bounds
  have hw := hc.bounds
  have hx := hd.bounds
  have hy := he.bounds
  have s := short_of_dvd (by omega) L (by omega) (by omega)
  have t := short_of_dvd (by omega) R (by omega) (by omega)
  apply positive ha hb hc hd he (by omega) (by omega) <;> unfold Short at * <;> omega

/-- Keep the same periods and origin as the six-position coordinate code. -/
def Allowed (p t u : ℤ) := Region (48*p) (16*t) (3*u)

theorem Allowed.bounds (h : Allowed p a u) : 0 ≤ a ∧ a < 12*p ∧ -4*p ≤ u ∧ u < 16*p := by
  have h₁ := h.1
  have h₂ := h.2.1
  have h₃ := Region.bounds h
  omega

def CircleAt (p : ℤ) (g : Seq) : Prop := ∀ i < 2, p ∣ d3 g i

variable {T U : Seq}

theorem first_sign (h : ∀ i < 5, Allowed p (T i) (U i))
    (ht : CircleAt (36*p) T) (hu : CircleAt (64*p) U) :
    d3 T 0 ≤ 0 ∧ d3 T 0 + d3 T 1 = 0 := by
  obtain ⟨l,hl⟩ := ht 0 (by decide)
  obtain ⟨r,hr⟩ := ht 1 (by decide)
  obtain ⟨k,hk⟩ := hu 0 (by decide)
  obtain ⟨m,hm⟩ := hu 1 (by decide)
  norm_num [d3] at hl hr hk hm ⊢
  have H := row_aux (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
    (h 3 (by decide)) (h 4 (by decide))
    ⟨l, by linear_combination 16*hl⟩ ⟨r, by linear_combination 16*hr⟩
    ⟨k, by linear_combination 3*hk⟩ ⟨m, by linear_combination 3*hm⟩
  omega

private theorem arc {l : ℤ} (h : ∀ i < 5, l ≤ T i ∧ 4*(T i-l) < p)
    (ht : CircleAt p T) : QuadAt 0 T := by
  intro i hi
  have a := h i (by omega)
  have b := h (i+1) (by omega)
  have c := h (i+2) (by omega)
  have d := h (i+3) (by omega)
  apply zero_of_dvd (ht i hi) <;> unfold d3 <;> omega

theorem second_lift (h : ∀ i < 5, Allowed p (T i) (U i))
    (hu : CircleAt (64*p) U) (same : ∀ i < 5, T i < 9*p ↔ T 0 < 9*p) :
    QuadAt 0 (fun i => 4*U i - 64*p*shift p (T i) (U i)) := by
  by_cases k : T 0 < 9*p
  · have H : QuadAt 0 U := by
      apply arc (l := 0) _ hu
      intro i hi
      have e := (same i hi).mpr k
      have g := low_of (h i hi) (by omega)
      exact ⟨by have := g.1; omega, by have := g.2.1; omega⟩
    have z (i : ℕ) (hi : i < 5) : shift p (T i) (U i) = 0 :=
      ite_eq_right (fun e => (not_lt.mpr e.1) ((same i hi).mpr k))
    intro i hi
    simp only [d3, z i (by omega), z (i+1) (by omega), z (i+2) (by omega),
      z (i+3) (by omega)]
    have q := H i hi
    unfold d3 at q
    linarith only [q]
  · apply arc (p := 64*p) (l := -(16*p))
    · intro i hi
      have hi' := same i hi
      have e := high_of (h i hi) (by omega)
      unfold Depth at e
      unfold shift
      split <;> simp <;> omega
    · intro i hi
      obtain ⟨b,hb⟩ := hu i hi
      let g := fun j => shift p (T j) (U j)
      refine ⟨4*b - d3 g i, ?_⟩
      unfold d3 at hb ⊢
      dsimp only [g]
      linear_combination 4 * hb

end TruthMines.Results.FiveTermProgressions
