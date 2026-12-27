module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEuler
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.LinearCombination

/-!
# Differential algebra and elimination of the lapse
-/

@[expose] public section
noncomputable section

namespace TruthMines.SubextremalKerrHorizonGluing.Latitude

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ## The differential algebra of smooth functions on the open interval -/

/-- We only identify functions on the interior. In particular the algebra can
contain the two reciprocal pole factors. -/
abbrev Smooth (f : Fn) := ContDiffOn ℝ (⊤ : ℕ∞) f inside

def algebra : Subalgebra ℂ (inside → ℂ) where
  carrier := {p | ∃ f : Fn, Smooth f ∧ ∀ z : inside, p z = f z}
  zero_mem' := ⟨0, contDiffOn_const, fun _ => rfl⟩
  one_mem' := ⟨1, contDiffOn_const, fun _ => rfl⟩
  add_mem' := by
    rintro p q ⟨f, hf, ep⟩ ⟨g, hg, eq⟩
    exact ⟨f+g, hf.add hg, fun z => congrArg₂ (· + ·) (ep z) (eq z)⟩
  mul_mem' := by
    rintro p q ⟨f, hf, ep⟩ ⟨g, hg, eq⟩
    exact ⟨f*g, hf.mul hg, fun z => congrArg₂ (· * ·) (ep z) (eq z)⟩
  algebraMap_mem' c := ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩

abbrev A := ↥algebra

def sectionOf (f : Fn) (hf : Smooth f) : A := ⟨fun z => f z, f, hf, fun _ => rfl⟩

def restrict (f : Fn) (hf : Regular f) : A := sectionOf f (hf.mono Ioo_subset_Icc_self)

def ev (z : inside) : A →+* ℂ := (Pi.evalRingHom _ z).comp algebra.val.toRingHom

def C : ℂ →+* A := algebraMap ℂ A

@[simp] lemma ev_C (z : inside) (c : ℂ) : ev z (C c) = c := rfl
@[simp] lemma ev_section (z : inside) (f : Fn) (hf : Smooth f) :
    ev z (sectionOf f hf) = f z := rfl
@[simp] lemma ev_restrict (z : inside) (f : Fn) (hf : Regular f) :
    ev z (restrict f hf) = f z := rfl

@[ext] lemma ext {f g : A} (h : ∀ z, ev z f = ev z g) : f = g :=
  Subtype.ext (funext h)

def extend (f : A) : Fn := fun z => if hz : z ∈ inside then ev ⟨z,hz⟩ f else 0

lemma extend_eq {f : A} {z : ℝ} (hz : z ∈ inside) : extend f z = ev ⟨z,hz⟩ f := dite_eq_left hz

lemma extend_smooth (f : A) : Smooth (extend f) := by
  obtain ⟨g, hg, eg⟩ := f.property
  exact hg.congr (fun z hz => (extend_eq hz).trans (eg ⟨z,hz⟩))

lemma deriv_smooth {f : Fn} (hf : Smooth f) : Smooth (deriv f) := by
  exact (hf.derivWithin isOpen_Ioo.uniqueDiffOn (by simp)).congr
    (fun _ hz => (derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hz)).symm)

def D (f : A) : A := sectionOf (deriv (extend f)) (deriv_smooth (extend_smooth f))

lemma D_at (f : A) (z : inside) : HasDerivAt (extend f) (ev z (D f)) z :=
  ((extend_smooth f).contDiffAt (isOpen_Ioo.mem_nhds z.property)).differentiableAt
    (by simp) |>.hasDerivAt

lemma D_eq {f g : A} {u : Fn}
    (he : ∀ z : inside, ev z f = u z)
    (hd : ∀ z : inside, HasDerivAt u (ev z g) z) : D f = g := by
  apply ext
  intro z
  refine (D_at f z).unique ((hd z).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds z.property] with x hx
  exact (extend_eq hx).trans (he ⟨x,hx⟩)

@[simp] lemma D_C (c : ℂ) : D (C c) = 0 :=
  D_eq (u := fun _ => c) (fun _ => rfl) (fun _ => hasDerivAt_const _ _)

@[simp] lemma D_add (f g : A) : D (f+g) = D f + D g :=
  D_eq (u := extend f + extend g)
    (fun z => by simp [extend_eq z.property])
    (fun z => by rw [map_add]; exact (D_at f z).add (D_at g z))

@[simp] lemma D_sub (f g : A) : D (f-g) = D f - D g :=
  D_eq (u := extend f - extend g)
    (fun z => by simp [extend_eq z.property])
    (fun z => by rw [map_sub]; exact (D_at f z).sub (D_at g z))

@[simp] lemma D_mul (f g : A) : D (f*g) = D f * g + f * D g :=
  D_eq (u := extend f * extend g)
    (fun z => by simp [extend_eq z.property])
    (fun z => by simpa only [map_add, map_mul, extend_eq z.property] using (D_at f z).mul (D_at g z))

lemma D_restrict (f : Fn) (hf : Regular f) :
    D (restrict f hf) = restrict (slope f)
      (hf.derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)) :=
  D_eq (u := f) (fun _ => rfl) (fun z => derivative hf z.property)

/-- First-order operator in a scalar connection. -/
def L (p f : A) := D f + p*f

lemma L_mul (p a f : A) : L p (a*f) = D a * f + a * L p f := by
  simp only [L, D_mul]
  ring

/-! ## Eliminating the lapse without solving an auxiliary boundary problem -/

abbrev twice (p f : A) := L p (L p f)
abbrev thrice (p f : A) := L p (twice p f)
abbrev powerFour (p f : A) := L p (thrice p f)

@[simp] lemma D_zero : D 0 = 0 := by simpa using D_C 0
@[simp] lemma L_zero (p : A) : L p 0 = 0 := by simp [L]
lemma L_sub (p f g : A) : L p (f-g) = L p f - L p g := by simp [L, mul_sub]; ring
lemma L_add (p f g : A) : L p (f+g) = L p f + L p g := by simp [L, mul_add]; ring
lemma L_shift (p q f : A) : L p f = L q f + (p-q)*f := by unfold L; ring

lemma shift_twice {u : A} (du : D u = -u*u) (v f : A) :
    twice (v+u) f = twice v f + u * L v f + u * L v f := by
  simp only [twice, L, D_add, D_mul, du]
  ring

lemma shift_thrice {u : A} (du : D u = -u*u) (v f : A) :
    thrice (v+u) f = L (v+3*u) (twice v f) := by
  unfold thrice
  rw [shift_twice du, L_add, L_add, L_mul, du, L_shift (v+u) v, L_shift (v+u) v,
    L_shift (v+3*u) v]
  unfold twice
  ring

/-- Four scalar differential identities used by one of the two helicities.
They are independent of the incident fields. -/
structure Relations (x y v u p c : A) : Prop where
  du : D u = -u*u
  dp : D p + (v+3*u-y)*p = 0
  mix : D (x-y) + (v+3*u-y)*(x-y) - p = c
  dc : D c + (v+u-y)*c = 0

/-- One shear equation together with the trace equation. -/
structure Sources (x y v p a g w : A) : Prop where
  shear : L y (L x a) + p*a = twice y w
  trace : twice x a + twice v g = L x (L y w) - p*w

namespace Sources
variable {x y v u p c a g w : A} (h : Sources x y v p a g w)

include h in
lemma first : L y (L y w - L x a) = p*a := by
  rw [L_sub]
  exact sub_eq_iff_eq_add'.mpr h.shear.symm

include h in
lemma second : twice v g = p*(a-w) + (x-y)*(L y w - L x a) := by
  have ht : twice x a + twice v g = L x (L y w) - p*w := h.trace
  have he := h.first
  rw [← sub_eq_iff_eq_add'.mpr (show L x (L y w) - p*w = twice x a + twice v g from ht.symm)]
  unfold twice
  rw [sub_right_comm, ← L_sub, L_shift x y, he]
  ring

include h in
theorem third (r : Relations x y v u p c) :
    thrice (v+u) g = c * (L y w - L x a) := by
  rw [shift_thrice r.du, h.second, L_add, L_mul, L_mul, L_shift (v+3*u) y (a-w),
    L_shift (v+3*u) y (L y w - L x a), h.first, L_sub, L_shift y x a]
  linear_combination (a-w)*r.dp + (L y w - L x a)*r.mix

include h in
theorem fourth (r : Relations x y v u p c) :
    powerFour (v+u) g = c*p*a := by
  rw [powerFour, h.third r, L_mul, L_shift (v+u) y, h.first]
  linear_combination (L y w - L x a)*r.dc

include h in
theorem lapse (r : Relations x y v u p c)
    (hp : ∀ z, ev z p ≠ 0) (hc : ∀ z, ev z c ≠ 0)
    (ha : a = 0) (hg : g = 0) : w = 0 := by
  have h₃ := h.third r
  have h₂ := h.second
  subst a g
  simp only [thrice, twice, L_zero, sub_zero] at h₃ h₂
  have hy : L y w = 0 := by
    apply ext
    intro z
    have he := congrArg (ev z) h₃.symm
    rw [map_mul, map_zero, mul_eq_zero] at he
    rw [map_zero]
    exact he.resolve_left (hc z)
  simp only [hy, mul_zero, add_zero, zero_sub] at h₂
  apply ext
  intro z
  have he := congrArg (ev z) h₂
  simp only [map_mul, map_zero, map_neg, mul_eq_zero, neg_eq_zero, eq_comm (a := (0:ℂ))] at he
  rw [map_zero]
  exact he.resolve_left (hp z)

end Sources

end TruthMines.SubextremalKerrHorizonGluing.Latitude
