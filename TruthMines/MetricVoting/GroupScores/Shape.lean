module

public import TruthMines.MetricVoting.GroupScores.Slopes
public import TruthMines.MetricVoting.GroupScores.ScalarGrid
public import TruthMines.MetricVoting.GroupScores.BoxInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-dimensional tests on the witness

All sign and slope inequalities here concern knots of the scalar mesh
inside the unit interval. The exterior convention is constant extension
of the piecewise linear functions and linear extension of the primitives.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

structure Ends (f : Tables) (m : Mesh) (X : ℝ → ℝ) : Prop where
  A : m.ConstantEnds f.A
  W : m.ConstantEnds f.W
  T : m.ConstantEnds f.T
  e : m.ConstantEnds f.e
  h : m.ConstantEnds f.h
  density : m.ConstantEnds X

structure Shape (f : Tables) (m : Mesh) (X : ℝ → ℝ) : Prop where
  half : m.knot (1/2)
  fifth : m.knot (1/5)
  A : m.Steps f.A
  W : m.Steps f.W
  T : m.Steps f.T
  h : m.Steps f.h
  density : m.Steps X
  net : m.Steps (fun x => f.A x - cap*X x)
  low : m.Steps (fun x => f.e x - (-(7/50))*f.A x)
  high : m.Steps (fun x => f.A x - 4*f.e x)
  sign : f.A 1 - cap*X 1 ≤ 0
  W0 : f.W 0 = 0
  T0 : f.T 0 = 0
  T1 : f.T 1 = f.L - f.Q 1
  Q0 : f.Q 0 = 0
  J0 : f.J 0 = 0
  h0 : f.h 0 = 0
  h_le : f.h (1/4) ≤ cap * f.T 1
  D0 : 0 ≤ f.D
  D1 : f.D ≤ 7/50
  e : ∀ x, m.Edge x x → 0 ≤ f.e x ∧ (x ≤ 1/2 → f.e x ≤ f.D * (-f.A x)) ∧
    (1/2 ≤ x → f.e x = 0)
  mult : ∀ x, m.Edge x x →
    0 < f.d x ∧ 0 ≤ f.c x ∧ -f.d x ≤ f.t x ∧ f.t x ≤ f.d x ∧
    -(7/50)*f.t x ≤ f.c x ∧ f.t x/4 ≤ f.c x
  t : ∀ x y, m.Edge x y → 0 ≤ f.A y → 0 ≤ f.t x
  large : ∀ q, m.knot q → 0 ≤ q → q ≤ 1/5 → cap * (f.A q + f.L - f.Q q) ≤ f.J q

variable {f : Tables} {m : Mesh} {X H : ℝ → ℝ}

theorem Shape.monotone (h : Shape f m X) (p : Pieces f m X H)
    (e : Ends f m X) (hx : m.LinearOn X) : Density f X := by
  have hm := hx.monotone e.density h.density
  have hc := (p.A.sub_mul cap hx).monotone (e.A.sub_mul cap e.density) h.net
  refine ⟨hm,fun k _ hk x y hxy => ?_⟩
  have he := hc hxy
  dsimp only at he ⊢
  linarith only [he,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr (hm hxy))]

theorem Shape.adjust (h : Shape f m X) (p : Pieces f m X H) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ f.e x ∧ f.e x ≤ f.D * max (-f.A x) 0 := by
  obtain ⟨E,v,hv⟩ := m.draw x
  have he (t) := h.e _ (hv.edge hx hx' t t)
  rw [← hv.linear p.e]
  refine ⟨E.lower fun t => (he t).1, ?_⟩
  rcases le_total x (1/2) with hl | hr
  · have hh := E.mono (fun t => (he t).2.1 ((hv.atShift t).upper h.half hl))
    rw [E.mulLeft, E.neg, hv.linear p.A] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h.D0)
  · exact (E.upper (fun t => ((he t).2.2 ((hv.atShift t).lower h.half hr)).le)).trans
      (mul_nonneg h.D0 (le_max_right _ _))

theorem Shape.slope (h : Shape f m X) (p : Pieces f m X H) (e : Ends f m X)
    (x y : ℝ) (hxy : x ≤ y) : -(7/50)*(f.A y - f.A x) ≤ f.e y - f.e x ∧
    f.e y - f.e x ≤ (f.A y - f.A x)/4 := by
  have hl := (p.e.sub_mul _ p.A).monotone (e.e.sub_mul _ e.A) h.low hxy
  have hu := (p.A.sub_mul _ p.e).monotone (e.A.sub_mul _ e.e) h.high hxy
  dsimp only at hl hu
  constructor <;> linarith only [hl,hu]

theorem Shape.multipliers (h : Shape f m X) (p : Pieces f m X H)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < f.d x ∧ 0 ≤ f.c x ∧ -f.d x ≤ f.t x ∧ f.t x ≤ f.d x ∧
    -(7/50)*f.t x ≤ f.c x ∧ f.t x/4 ≤ f.c x ∧ (0 ≤ f.A x → 0 ≤ f.t x) := by
  obtain ⟨E,v,hv⟩ := m.draw x
  have he (t) := h.mult _ (hv.edge hx hx' t t)
  have hc := hv.linear p.c
  have hd := hv.linear p.d
  have ht := hv.linear p.t
  rw [← hc,← hd,← ht]
  refine ⟨(E.const 0).symm.trans_lt (E.lt fun t => (he t).1),
    E.lower fun t => (he t).2.1, ?_, E.mono fun t => (he t).2.2.2.1, ?_, ?_, ?_⟩
  · rw [← E.neg]
    exact E.mono fun t => (he t).2.2.1
  · rw [← E.mulLeft]
    exact E.mono fun t => (he t).2.2.2.2.1
  · rw [← E.div]
    exact E.mono fun t => (he t).2.2.2.2.2
  · intro hA
    have hu : ∃ t, 0 ≤ f.A (v t) := by
      by_contra! hno
      exact hA.not_gt ((hv.linear p.A).symm.trans_lt ((E.lt hno).trans_eq (E.const _)))
    obtain ⟨u,hu⟩ := hu
    exact E.lower fun t => h.t _ _ (hv.edge hx hx' t u) hu

theorem Shape.prefix (h : Shape f m X) (p : Pieces f m X H) (hd : Density f X)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/5) : cap * (f.A q + f.L - f.Q q) ≤ f.J q := by
  obtain ⟨E,v,hv⟩ := m.draw q
  have he (t) : cap * (f.A (v t) + f.L) + f.net cap (v t) ≤ 0 := by
    have hl := h.large _ (hv.atShift t).1 ((hv.atShift t).lower m.zero hq)
      ((hv.atShift t).upper h.fifth hq')
    unfold Tables.net
    linarith only [hl]
  have hc := hv.convex (Tables.primitive_net p.J p.Q cap) (hd.net cap cap_pos.le le_rfl)
  have hu := E.upper he
  rw [E.add,E.mulLeft,E.add,hv.linear p.A,E.const] at hu
  rw [Tables.net] at hc
  linarith only [hu,hc]

end TruthMines.MetricVoting.GroupScores
