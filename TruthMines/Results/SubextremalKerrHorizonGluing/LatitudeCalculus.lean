module

public import TruthMines.Results.SubextremalKerrHorizonGluing.LatitudeEuler
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The differential algebra of smooth functions on the open interval
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Latitude
open Filter Set Topology
open scoped ContDiff RealInnerProductSpace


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

lemma extend_section {f : Fn} {hf : Smooth f} :
    EqOn (extend (sectionOf f hf)) f inside := fun _ hz => extend_eq hz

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

end TruthMines.SubextremalKerrHorizonGluing.Latitude
