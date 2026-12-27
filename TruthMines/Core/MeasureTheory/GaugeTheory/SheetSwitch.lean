module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Changing the gluing on a double cover of a product space

For each factor subtract a common minorant invariant under every exchange
of its two copies at the individual occurrences. Call a factor active
when using the remainder. A pattern of active factors has identical
integrals on both covers whenever its sheet constraints admit a solution.
The model may have hard zeros and different occurrences of the same site
in a single long interaction. The site measures need not be discrete.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch

open _root_.MeasureTheory

variable {I J X U : Type*}

def turn (a : Bool) (p : X × X) := if a then p.swap else p

def change (s : I → Bool) (x : I → X × X) (i : I) := turn (s i) (x i)

def pair (w : (U → X) → ℝ) (z : U → X × X) : ℝ :=
  w (fun u => (z u).1) * w (fun u => (z u).2)

theorem constant_turn (w : (U → X) → ℝ) (z : U → X × X) (a : Bool) :
    pair w (change (fun _ => a) z) = pair w z := by
  cases a
  · rfl
  simpa only [turn, change, pair, ↓reduceIte, Prod.fst_swap, Prod.snd_swap] using
    mul_comm (w (fun u => (z u).2)) (w (fun u => (z u).1))

theorem compose (s t : I → Bool) (x : I → X × X) :
    change t (change s x) = change (fun i => xor (s i) (t i)) x := by
  funext i
  simp only [change]
  cases s i <;> cases t i <;> rfl

section Measure

variable [MeasurableSpace X] [Fintype I] (μ : I → Measure X) [∀ i, SigmaFinite (μ i)]

def ground (μ : I → Measure X) : Measure (I → X × X) :=
  Measure.pi fun i => (μ i).prod (μ i)

def relabel (s : I → Bool) : (I → X × X) ≃ᵐ (I → X × X) :=
  MeasurableEquiv.piCongrRight fun i =>
    if s i then MeasurableEquiv.prodComm else MeasurableEquiv.refl _

theorem preserving (s : I → Bool) :
    MeasurePreserving (relabel s) (ground μ) (ground μ) := by
  unfold ground
  exact measurePreserving_pi (fun i => (μ i).prod (μ i)) (fun i => (μ i).prod (μ i))
    (f := fun i => ⇑(if s i then MeasurableEquiv.prodComm (α := X) (β := X)
      else MeasurableEquiv.refl _)) (by
    intro i
    split
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _)

omit [Fintype I] in
theorem relabel_eq (s : I → Bool) (x : I → X × X) : relabel s x = change s x := by
  funext i
  change (if s i then MeasurableEquiv.prodComm (α := X) (β := X)
    else MeasurableEquiv.refl _) (x i) = turn (s i) (x i)
  cases s i <;> rfl

theorem double (f : (I → X) → ℝ) :
    (∫ x, pair f x ∂ground μ) = (∫ y, f y ∂Measure.pi μ)^2 := by
  have h := measurePreserving_arrowProdEquivProdArrow X X I μ μ
  let F := fun z : (I → X) × (I → X) => f z.1 * f z.2
  refine (h.integral_comp' F).trans ?_
  unfold F
  rw [integral_prod_mul, sq]

end Measure

/-- A single factor and an optional common part. Zero is always
admissible. A large common part can make winding much less likely. -/
structure Split (X U : Type*) where
  w : (U → X) → ℝ
  m : (U → X × X) → ℝ
  lo : ∀ z, 0 ≤ m z
  hi : ∀ z, m z ≤ pair w z
  inv : ∀ s z, m (change s z) = m z

/-- Source coordinates are occurrences, rather than a subset of sites. -/
structure System (X I J : Type*) (E : J → Type*) where
  atSite : ∀ j, E j → I
  twist : ∀ j, E j → Bool
  part : ∀ j, Split X (E j)

namespace System

variable {E : J → Type*} (A : System X I J E)

/-- Every active factor sees a single exchange of both its full copies
after sitewise relabeling. -/
def Consistent (S : Finset J) : Prop :=
  ∃ s : I → Bool, ∀ j ∈ S, ∃ c : Bool, ∀ u, xor (s (A.atSite j u)) (A.twist j u) = c

def view (b : Bool) (j : J) (x : I → X × X) :=
  change (fun u => b && A.twist j u) (x ∘ A.atSite j)

def free (j : J) (x : I → X × X) := (A.part j).m (x ∘ A.atSite j)

def active (b : Bool) (j : J) (x : I → X × X) :=
  pair (A.part j).w (A.view b j x) - A.free j x

theorem free_change (s : I → Bool) (j : J) (x : I → X × X) :
    A.free j (change s x) = A.free j x :=
  (A.part j).inv (s ∘ A.atSite j) (x ∘ A.atSite j)

theorem active_nonneg (b : Bool) (j : J) (x : I → X × X) : 0 ≤ A.active b j x := by
  have h := (A.part j).hi (A.view b j x)
  unfold view at h
  rw [(A.part j).inv] at h
  exact sub_nonneg.mpr h

variable [Fintype J] [DecidableEq J]

def term (b : Bool) (S : Finset J) (x : I → X × X) :=
  (∏ j ∈ S, A.active b j x) * ∏ j ∈ Sᶜ, A.free j x

def total (b : Bool) (x : I → X × X) := ∏ j, pair (A.part j).w (A.view b j x)

def single (y : I → X) := ∏ j, (A.part j).w (y ∘ A.atSite j)

omit [DecidableEq J] in
theorem trivial_cover : A.total false = pair A.single := by
  funext x
  unfold total
  simp only [pair, Finset.prod_mul_distrib]
  rfl

theorem expansion (b : Bool) (x : I → X × X) :
    A.total b x = ∑ S : Finset J, A.term b S x := by
  have e (j) : pair (A.part j).w (A.view b j x) = A.active b j x + A.free j x :=
    (sub_add_cancel _ _).symm
  simp only [total, e, Fintype.prod_add, term]

theorem term_nonneg (b : Bool) (S : Finset J) (x : I → X × X) :
    0 ≤ A.term b S x := by
  exact mul_nonneg (Finset.prod_nonneg (fun j _ => A.active_nonneg b j x))
    (Finset.prod_nonneg (fun j _ => (A.part j).lo _))

theorem switch {S : Finset J} (h : A.Consistent S) :
    ∃ s, ∀ x, A.term true S (change s x) = A.term false S x := by
  obtain ⟨s,h⟩ := h
  refine ⟨s, fun x => ?_⟩
  unfold term
  simp only [free_change]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨c,hc⟩ := h j hj
  have e : A.view true j (change s x) = change (fun _ => c) (A.view false j x) := by
    change change (A.twist j) (change (s ∘ A.atSite j) (x ∘ A.atSite j)) =
      change (fun _ => c) (x ∘ A.atSite j)
    rw [compose]
    exact congrArg (fun t => change t (x ∘ A.atSite j)) (funext hc)
  rw [active, active, free_change, e, constant_turn]

end System

end TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch
