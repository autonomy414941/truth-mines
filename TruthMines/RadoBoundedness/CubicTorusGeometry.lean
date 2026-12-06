module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Nine colours on the torus for a cubic root of unity

The rotation `(x,y) ↦ (y,−x−y)` preserves the triangular lattice.
The vertices below use units of one forty-second of a period.
Each open triangle has one colour. The last, degenerate triangle represents
a zero term after reduction at the minimum valuation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.RadoBoundedness.CubicTorus

abbrev Point := ℤ × ℤ

structure Triangle where
  a : Point
  b : Point
  c : Point

def triangle : ℕ → Triangle
  | 0 => ⟨(-6, 30), (0, 21), (12, 24)⟩
  | 1 => ⟨(-6, 30), (12, 24), (0, 42)⟩
  | 2 => ⟨(0, 21), (6, 12), (14, 14)⟩
  | 3 => ⟨(0, 21), (14, 14), (12, 24)⟩
  | 4 => ⟨(6, 12), (18, -6), (21, 0)⟩
  | 5 => ⟨(12, 24), (18, 36), (0, 42)⟩
  | 6 => ⟨(14, 14), (6, 12), (21, 0)⟩
  | 7 => ⟨(14, 14), (21, 21), (12, 24)⟩
  | 8 => ⟨(18, -6), (6, 12), (0, 0)⟩
  | 9 => ⟨(21, 21), (14, 14), (24, 6)⟩
  | 10 => ⟨(21, 21), (18, 36), (12, 24)⟩
  | 11 => ⟨(21, 21), (24, 6), (30, 18)⟩
  | 12 => ⟨(21, 21), (28, 28), (18, 36)⟩
  | 13 => ⟨(21, 42), (36, 30), (24, 48)⟩
  | 14 => ⟨(24, 6), (14, 14), (21, 0)⟩
  | 15 => ⟨(24, 6), (42, 0), (30, 18)⟩
  | 16 => ⟨(28, 28), (21, 21), (30, 18)⟩
  | 17 => ⟨(28, 28), (21, 42), (18, 36)⟩
  | 18 => ⟨(36, 30), (21, 42), (28, 28)⟩
  | 19 => ⟨(36, 30), (28, 28), (42, 21)⟩
  | 20 => ⟨(36, 30), (42, 42), (24, 48)⟩
  | 21 => ⟨(42, 0), (48, 12), (30, 18)⟩
  | 22 => ⟨(42, 21), (28, 28), (30, 18)⟩
  | 23 => ⟨(48, 12), (42, 21), (30, 18)⟩
  | _ => ⟨(0, 0), (0, 0), (0, 0)⟩

def slot (colour : Fin 9) (member : Fin 4) : ℕ :=
  ![![0, 2, 3, 24],
    ![1, 5, 24, 24],
    ![7, 9, 11, 24],
    ![15, 20, 24, 24],
    ![10, 12, 16, 24],
    ![19, 22, 23, 24],
    ![4, 6, 14, 24],
    ![8, 21, 24, 24],
    ![13, 17, 18, 24]] colour member

def direction : Fin 11 → Point :=
  ![(1, 0), (0, 1), (1, -4), (1, -1), (1, 2), (1, 3), (2, -1), (2, 1), (3, 2), (4, 5), (5, 1)]

def dot (d x : Point) : ℤ := d.1*x.1+d.2*x.2

/-- A negative rotated input contributes `(−y,x+y)`. -/
def project (d : Point) (turned : Bool) (x : Point) : ℤ :=
  if turned then dot d (-x.2,x.1+x.2) else dot d x

def lower (i : ℕ) (d : Point) (turned : Bool) : ℤ :=
  let T := triangle i
  min (project d turned T.a) (min (project d turned T.b) (project d turned T.c))

def upper (i : ℕ) (d : Point) (turned : Bool) : ℤ :=
  let T := triangle i
  max (project d turned T.a) (max (project d turned T.b) (project d turned T.c))

def edge (A B : Point) (p : ℤ) (x : Point) : ℤ :=
  (B.1-A.1)*(42*x.2-A.2*p)-(B.2-A.2)*(42*x.1-A.1*p)

def inside (i : ℕ) (p : ℤ) (x : Point) : Prop :=
  let T := triangle i
  0 < edge T.a T.b p x ∧ 0 < edge T.b T.c p x ∧ 0 < edge T.c T.a p x

private def area (T : Triangle) : ℤ :=
  (T.b.1-T.a.1)*(T.c.2-T.a.2)-(T.b.2-T.a.2)*(T.c.1-T.a.1)

private theorem triangles_nondegenerate :
    ∀ i : Fin 24, 0 < area (triangle i) ∧ ∀ d : Fin 11, ∀ t : Bool,
      lower i (direction d) t < upper i (direction d) t := by decide

private theorem weighted_min {x y z a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hne : min x (min y z) < max x (max y z)) :
    (a+b+c)*min x (min y z) < a*x+b*y+c*z := by
  let m := min x (min y z)
  have hx : m ≤ x := min_le_left ..
  have hy : m ≤ y := (min_le_right ..).trans (min_le_left ..)
  have hz : m ≤ z := (min_le_right ..).trans (min_le_right ..)
  have pos : m < x ∨ m < y ∨ m < z := by unfold m at *; omega
  change (a+b+c)*m < _
  rcases pos with h|h|h
  · nlinarith [mul_pos ha (sub_pos.mpr h), mul_nonneg hb.le (sub_nonneg.mpr hy), mul_nonneg hc.le (sub_nonneg.mpr hz)]
  · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx), mul_pos hb (sub_pos.mpr h), mul_nonneg hc.le (sub_nonneg.mpr hz)]
  · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx), mul_nonneg hb.le (sub_nonneg.mpr hy), mul_pos hc (sub_pos.mpr h)]

private theorem weighted_max {x y z a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hne : min x (min y z) < max x (max y z)) :
    a*x+b*y+c*z < (a+b+c)*max x (max y z) := by
  have H := weighted_min (x := -x) (y := -y) (z := -z) ha hb hc (by omega)
  rw [show min (-x) (min (-y) (-z)) = -max x (max y z) by omega] at H
  linarith

/-- Every projected coordinate lies between the extremal vertex values.
The strict margin on an integer projection is one. -/
def Slabs (i : ℕ) (p : ℤ) (X : Point) : Prop :=
  ∀ d : Fin 11, ∀ t : Bool,
    lower i (direction d) t*p + (if i=24 then 0 else 1) ≤ 42*project (direction d) t X ∧
    42*project (direction d) t X ≤ upper i (direction d) t*p - (if i=24 then 0 else 1)

theorem slabs_zero (p : ℤ) : Slabs 24 p (0,0) := by
  intro d t
  cases t <;> simp [lower, upper, triangle, project, dot]

theorem slabs_of_inside {i : ℕ} (hi : i < 24) {p : ℤ} {X : Point}
    (h : inside i p X) : Slabs i p X := by
  let T := triangle i
  let a := edge T.b T.c p X
  let b := edge T.c T.a p X
  let c := edge T.a T.b p X
  change 0 < c ∧ 0 < a ∧ 0 < b at h
  have sum : a+b+c=area T*p := by dsimp [a,b,c,edge,area]; ring
  obtain ⟨hpos,width⟩ := triangles_nondegenerate ⟨i,hi⟩
  change 0 < area T at hpos
  intro d t
  let f := project (direction d) t
  have sumf : a*f T.a+b*f T.b+c*f T.c = area T*(42*f X) := by
    cases t <;> dsimp [a,b,c,edge,area,f,project,dot] <;> ring
  have lo := weighted_min (x := f T.a) (y := f T.b) (z := f T.c) h.2.1 h.2.2 h.1 (width d t)
  have hi' := weighted_max (x := f T.a) (y := f T.b) (z := f T.c) h.2.1 h.2.2 h.1 (width d t)
  change (a+b+c)*(lower i (direction d) t) < a*f T.a+b*f T.b+c*f T.c at lo
  change a*f T.a+b*f T.b+c*f T.c < (a+b+c)*(upper i (direction d) t) at hi'
  rw [sum,sumf,mul_assoc] at lo hi'
  have l := (Int.mul_lt_mul_left hpos).mp lo
  have u := (Int.mul_lt_mul_left hpos).mp hi'
  rw [mul_comm p] at l u
  change _ ≤ 42*f X ∧ 42*f X ≤ _
  have ne : i ≠ 24 := by omega
  simp only [ite_eq_right_iff.mpr (fun e => (ne e).elim)]
  omega

/-- A point away from triangle edges admits a representative in one of the
nine coloured regions, after translation by periods of the torus. -/
theorem cover {p x y : ℤ} (hx : 0 < x ∧ x < p) (hy : 0 < y ∧ y < p)
    (off : ∀ d : Fin 9, ∀ k : ℤ, 42*dot (direction ⟨d.val+2,by omega⟩) (x,y) ≠ k*p) :
    ∃ k : Fin 9, ∃ j : Fin 4, ∃ s t : ℤ,
      slot k j < 24 ∧ Slabs (slot k j) p (x+s*p,y+t*p) := by
  rcases lt_or_gt_of_ne (off 3 (84)) with h0 | h0
  · change 42*((1)*x+(3)*y) < (84)*p at h0
    rcases lt_or_gt_of_ne (off 4 (42)) with h1 | h1
    · change 42*((2)*x+(-1)*y) < (42)*p at h1
      rcases lt_or_gt_of_ne (off 6 (42)) with h2 | h2
      · change 42*((3)*x+(2)*y) < (42)*p at h2
        rcases lt_or_gt_of_ne (off 3 (42)) with h3 | h3
        · change 42*((1)*x+(3)*y) < (42)*p at h3
          rcases lt_or_gt_of_ne (off 4 (0)) with h4 | h4
          · change 42*((2)*x+(-1)*y) < (0)*p at h4
            refine ⟨7,1,1,0,by decide,slabs_of_inside (i := 21) (by decide) ?_⟩
            norm_num [inside, triangle, edge]; omega
          · change 42*((2)*x+(-1)*y) > (0)*p at h4
            refine ⟨7,0,0,0,by decide,slabs_of_inside (i := 8) (by decide) ?_⟩
            norm_num [inside, triangle, edge]; omega
        · change 42*((1)*x+(3)*y) > (42)*p at h3
          refine ⟨5,2,1,0,by decide,slabs_of_inside (i := 23) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
      · change 42*((3)*x+(2)*y) > (42)*p at h2
        rcases lt_or_gt_of_ne (off 0 (-84)) with h3 | h3
        · change 42*((1)*x+(-4)*y) < (-84)*p at h3
          refine ⟨0,0,0,0,by decide,slabs_of_inside (i := 0) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
        · change 42*((1)*x+(-4)*y) > (-84)*p at h3
          rcases lt_or_gt_of_ne (off 7 (84)) with h4 | h4
          · change 42*((4)*x+(5)*y) < (84)*p at h4
            refine ⟨6,0,0,0,by decide,slabs_of_inside (i := 4) (by decide) ?_⟩
            norm_num [inside, triangle, edge]; omega
          · change 42*((4)*x+(5)*y) > (84)*p at h4
            rcases lt_or_gt_of_ne (off 8 (126)) with h5 | h5
            · change 42*((5)*x+(1)*y) < (126)*p at h5
              rcases lt_or_gt_of_ne (off 0 (-42)) with h6 | h6
              · change 42*((1)*x+(-4)*y) < (-42)*p at h6
                rcases lt_or_gt_of_ne (off 8 (84)) with h7 | h7
                · change 42*((5)*x+(1)*y) < (84)*p at h7
                  rcases lt_or_gt_of_ne (off 2 (42)) with h8 | h8
                  · change 42*((1)*x+(2)*y) < (42)*p at h8
                    refine ⟨0,1,0,0,by decide,slabs_of_inside (i := 2) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
                  · change 42*((1)*x+(2)*y) > (42)*p at h8
                    refine ⟨0,2,0,0,by decide,slabs_of_inside (i := 3) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
                · change 42*((5)*x+(1)*y) > (84)*p at h7
                  rcases lt_or_gt_of_ne (off 1 (0)) with h8 | h8
                  · change 42*((1)*x+(-1)*y) < (0)*p at h8
                    refine ⟨2,0,0,0,by decide,slabs_of_inside (i := 7) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
                  · change 42*((1)*x+(-1)*y) > (0)*p at h8
                    refine ⟨2,1,0,0,by decide,slabs_of_inside (i := 9) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
              · change 42*((1)*x+(-4)*y) > (-42)*p at h6
                rcases lt_or_gt_of_ne (off 5 (42)) with h7 | h7
                · change 42*((2)*x+(1)*y) < (42)*p at h7
                  refine ⟨6,1,0,0,by decide,slabs_of_inside (i := 6) (by decide) ?_⟩
                  norm_num [inside, triangle, edge]; omega
                · change 42*((2)*x+(1)*y) > (42)*p at h7
                  rcases lt_or_gt_of_ne (off 7 (126)) with h8 | h8
                  · change 42*((4)*x+(5)*y) < (126)*p at h8
                    refine ⟨6,2,0,0,by decide,slabs_of_inside (i := 14) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
                  · change 42*((4)*x+(5)*y) > (126)*p at h8
                    refine ⟨2,1,0,0,by decide,slabs_of_inside (i := 9) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
            · change 42*((5)*x+(1)*y) > (126)*p at h5
              refine ⟨2,2,0,0,by decide,slabs_of_inside (i := 11) (by decide) ?_⟩
              norm_num [inside, triangle, edge]; omega
    · change 42*((2)*x+(-1)*y) > (42)*p at h1
      rcases lt_or_gt_of_ne (off 3 (42)) with h2 | h2
      · change 42*((1)*x+(3)*y) < (42)*p at h2
        rcases lt_or_gt_of_ne (off 6 (84)) with h3 | h3
        · change 42*((3)*x+(2)*y) < (84)*p at h3
          refine ⟨8,0,0,1,by decide,slabs_of_inside (i := 13) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
        · change 42*((3)*x+(2)*y) > (84)*p at h3
          refine ⟨3,1,0,1,by decide,slabs_of_inside (i := 20) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
      · change 42*((1)*x+(3)*y) > (42)*p at h2
        rcases lt_or_gt_of_ne (off 6 (126)) with h3 | h3
        · change 42*((3)*x+(2)*y) < (126)*p at h3
          refine ⟨3,0,0,0,by decide,slabs_of_inside (i := 15) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
        · change 42*((3)*x+(2)*y) > (126)*p at h3
          refine ⟨7,1,0,0,by decide,slabs_of_inside (i := 21) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
  · change 42*((1)*x+(3)*y) > (84)*p at h0
    rcases lt_or_gt_of_ne (off 4 (0)) with h1 | h1
    · change 42*((2)*x+(-1)*y) < (0)*p at h1
      rcases lt_or_gt_of_ne (off 3 (126)) with h2 | h2
      · change 42*((1)*x+(3)*y) < (126)*p at h2
        rcases lt_or_gt_of_ne (off 6 (84)) with h3 | h3
        · change 42*((3)*x+(2)*y) < (84)*p at h3
          refine ⟨1,0,0,0,by decide,slabs_of_inside (i := 1) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
        · change 42*((3)*x+(2)*y) > (84)*p at h3
          refine ⟨1,1,0,0,by decide,slabs_of_inside (i := 5) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
      · change 42*((1)*x+(3)*y) > (126)*p at h2
        rcases lt_or_gt_of_ne (off 6 (126)) with h3 | h3
        · change 42*((3)*x+(2)*y) < (126)*p at h3
          refine ⟨7,0,0,-1,by decide,slabs_of_inside (i := 8) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
        · change 42*((3)*x+(2)*y) > (126)*p at h3
          refine ⟨6,0,0,-1,by decide,slabs_of_inside (i := 4) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
    · change 42*((2)*x+(-1)*y) > (0)*p at h1
      rcases lt_or_gt_of_ne (off 6 (168)) with h2 | h2
      · change 42*((3)*x+(2)*y) < (168)*p at h2
        rcases lt_or_gt_of_ne (off 0 (-42)) with h3 | h3
        · change 42*((1)*x+(-4)*y) < (-42)*p at h3
          rcases lt_or_gt_of_ne (off 7 (294)) with h4 | h4
          · change 42*((4)*x+(5)*y) < (294)*p at h4
            rcases lt_or_gt_of_ne (off 8 (126)) with h5 | h5
            · change 42*((5)*x+(1)*y) < (126)*p at h5
              refine ⟨4,0,0,0,by decide,slabs_of_inside (i := 10) (by decide) ?_⟩
              norm_num [inside, triangle, edge]; omega
            · change 42*((5)*x+(1)*y) > (126)*p at h5
              rcases lt_or_gt_of_ne (off 0 (-84)) with h6 | h6
              · change 42*((1)*x+(-4)*y) < (-84)*p at h6
                rcases lt_or_gt_of_ne (off 5 (84)) with h7 | h7
                · change 42*((2)*x+(1)*y) < (84)*p at h7
                  rcases lt_or_gt_of_ne (off 7 (252)) with h8 | h8
                  · change 42*((4)*x+(5)*y) < (252)*p at h8
                    refine ⟨4,1,0,0,by decide,slabs_of_inside (i := 12) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
                  · change 42*((4)*x+(5)*y) > (252)*p at h8
                    refine ⟨8,1,0,0,by decide,slabs_of_inside (i := 17) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
                · change 42*((2)*x+(1)*y) > (84)*p at h7
                  refine ⟨8,2,0,0,by decide,slabs_of_inside (i := 18) (by decide) ?_⟩
                  norm_num [inside, triangle, edge]; omega
              · change 42*((1)*x+(-4)*y) > (-84)*p at h6
                rcases lt_or_gt_of_ne (off 8 (168)) with h7 | h7
                · change 42*((5)*x+(1)*y) < (168)*p at h7
                  rcases lt_or_gt_of_ne (off 1 (0)) with h8 | h8
                  · change 42*((1)*x+(-1)*y) < (0)*p at h8
                    refine ⟨4,1,0,0,by decide,slabs_of_inside (i := 12) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
                  · change 42*((1)*x+(-1)*y) > (0)*p at h8
                    refine ⟨4,2,0,0,by decide,slabs_of_inside (i := 16) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
                · change 42*((5)*x+(1)*y) > (168)*p at h7
                  rcases lt_or_gt_of_ne (off 2 (84)) with h8 | h8
                  · change 42*((1)*x+(2)*y) < (84)*p at h8
                    refine ⟨5,1,0,0,by decide,slabs_of_inside (i := 22) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
                  · change 42*((1)*x+(2)*y) > (84)*p at h8
                    refine ⟨5,0,0,0,by decide,slabs_of_inside (i := 19) (by decide) ?_⟩
                    norm_num [inside, triangle, edge]; omega
          · change 42*((4)*x+(5)*y) > (294)*p at h4
            refine ⟨8,0,0,0,by decide,slabs_of_inside (i := 13) (by decide) ?_⟩
            norm_num [inside, triangle, edge]; omega
        · change 42*((1)*x+(-4)*y) > (-42)*p at h3
          refine ⟨5,2,0,0,by decide,slabs_of_inside (i := 23) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
      · change 42*((3)*x+(2)*y) > (168)*p at h2
        rcases lt_or_gt_of_ne (off 3 (126)) with h3 | h3
        · change 42*((1)*x+(3)*y) < (126)*p at h3
          refine ⟨0,0,-1,0,by decide,slabs_of_inside (i := 0) (by decide) ?_⟩
          norm_num [inside, triangle, edge]; omega
        · change 42*((1)*x+(3)*y) > (126)*p at h3
          rcases lt_or_gt_of_ne (off 4 (42)) with h4 | h4
          · change 42*((2)*x+(-1)*y) < (42)*p at h4
            refine ⟨3,1,0,0,by decide,slabs_of_inside (i := 20) (by decide) ?_⟩
            norm_num [inside, triangle, edge]; omega
          · change 42*((2)*x+(-1)*y) > (42)*p at h4
            refine ⟨1,0,-1,0,by decide,slabs_of_inside (i := 1) (by decide) ?_⟩
            norm_num [inside, triangle, edge]; omega

end TruthMines.RadoBoundedness.CubicTorus
