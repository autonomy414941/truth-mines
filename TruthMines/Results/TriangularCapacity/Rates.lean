module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Rates for packings in a region

A single use gives a box with a two-element side on each axis.
An arbitrary number of uses is indexed by a finite type T. Requiring
at least c times the nominal count at **every** length lets us mix
codes on different regions, with c independent of the length.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TriangularCapacity

abbrev Box (A X : Type) := A → Bool → X
abbrev Region (A X : Type) := (A → X) → Prop

variable {A X Y I J T : Type}

def point (v : Box A X) (w : A → Bool) : A → X := fun a => v a (w a)

structure Code (P : Region A X) (T : Type) where
  I : Type
  finite : Fintype I
  box : I → T → Box A X
  fits : ∀ i t w, P (point (box i t) w)
  sep : ∀ i j (w z : T → A → Bool),
    (∀ t, point (box i t) (w t) = point (box j t) (z t)) → i = j ∧ w = z

attribute [instance] Code.finite

def Rate (P : Region A X) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ c : ℝ, 0 < c ∧ ∀ (T : Type) [Fintype T],
    ∃ C : Code P T, c * r ^ Fintype.card T ≤ Fintype.card C.I

def Full (X : Type) (r : ℝ) := Rate (A := Unit) (X := X) (fun _ => True) r

variable {P Q : Region A X} {r s : ℝ}

theorem Rate.weaken (h : Rate P r) (ns : 0 ≤ s) (hs : s ≤ r) : Rate P s := by
  obtain ⟨_, c, hc, h⟩ := h
  refine ⟨ns, c, hc, fun T _ => ?_⟩
  obtain ⟨C, hC⟩ := h T
  exact ⟨C, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ns hs _) hc.le).trans hC⟩

theorem Rate.map {U : Region A Y} (h : Rate P r) (f : X → Y) (hf : Function.Injective f)
    (hu : ∀ x, P x → U (f ∘ x)) : Rate U r := by
  obtain ⟨nr,c,hc,h⟩ := h
  refine ⟨nr,c,hc,fun T _ => ?_⟩
  obtain ⟨C,hC⟩ := h T
  let D : Code U T := {
    I := C.I
    finite := C.finite
    box := fun i t a b => f (C.box i t a b)
    fits := fun i t w => hu _ (C.fits i t w)
    sep := fun i j w z eq => C.sep i j w z fun t =>
      funext fun a => hf (congrFun (eq t) a) }
  exact ⟨D,hC⟩

theorem Full.equiv (h : Full X r) (e : X ≃ Y) : Full Y r :=
  Rate.map h e e.injective (fun _ _ => trivial)

theorem repeated [Fintype I] (v : I → Box A X)
    (fits : ∀ i w, P (point (v i) w))
    (sep : ∀ i j w z, point (v i) w = point (v j) z → i = j ∧ w = z) :
    Rate P (Fintype.card I) := by
  refine ⟨by positivity, 1, one_pos, fun T _ => ?_⟩
  let C : Code P T := {
    I := T → I
    finite := inferInstance
    box := fun i t => v (i t)
    fits := fun i t => fits (i t)
    sep := fun _ _ _ _ eq => ⟨funext fun t => (sep _ _ _ _ (eq t)).1,
      funext fun t => (sep _ _ _ _ (eq t)).2⟩ }
  exact ⟨C, by simp [C]⟩

/-- All the pairs in an even alphabet can be used in parallel. -/
theorem paired [Fintype I] : Full (I × Bool) (Fintype.card I) := by
  apply repeated (fun (i : I) _ b => (i,b)) (fun _ _ => trivial)
  intro i j w z e
  have eq := congrFun e ()
  exact ⟨congrArg Prod.fst eq, funext fun _ => congrArg Prod.snd eq⟩

theorem symbol_injective (C : Code (A := Unit) (X := Y) (fun _ => True) T)
    (i : C.I) (t : T) : Function.Injective (C.box i t ()) := by
  intro b c h
  let w := fun u : T => fun _ : Unit => if u = t then b else c
  have eq (u : T) : point (C.box i u) (w u) = point (C.box i u) (fun _ => c) := by
    funext a
    by_cases e : u = t
    · simpa [e, w, point] using h
    · simp [w, e, point]
  have e := (C.sep i i w (fun _ _ => c) eq).2
  simpa [w] using congrFun (congrFun e t) ()

end TruthMines.Results.TriangularCapacity
