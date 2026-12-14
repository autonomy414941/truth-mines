import TruthMines.CubicSurfaces.Transfer
import TruthMines.CubicSurfaces.Determinant
import TruthMines.CubicSurfaces.Heights
import TruthMines.Core.NumberTheory.Vojta.Unbounded.RelativeJacobian

/-! # From the relative Jacobian theorem to a rational inequality -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
  TruthMines.Core.NumberTheory.Vojta.Unbounded
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {ι L : Type} [Field L] {m : ℕ} {F : Form} {K l n : ℕ}
  {z : Slot m → L} {c : Fin m → L} {u : Ultrafilter ι} {w : ι → Batch F m K l n}
  {φ : L →+* Limit u}

lemma rep_eval (φ : L →+* Limit u) :
    ArithmeticJacobian.IsEval (F := fun _ => ℚ) u (fun a => (φ a).rep) := by
  constructor
  · exact Ultrafield.mk_eq_zero.mp (by rw [Ultrafield.mk_rep,map_zero])
  · apply Ultrafield.mk_eq_mk.mp
    rw [Ultrafield.mk_rep,map_one]
    exact (map_one (up u)).symm
  · intro a b
    apply Ultrafield.mk_eq_mk.mp
    rw [Ultrafield.mk_rep,map_add]
    exact ((map_add (up u) (φ a).rep (φ b).rep).trans (by simp [up])).symm
  · intro a b
    apply Ultrafield.mk_eq_mk.mp
    rw [Ultrafield.mk_rep,map_mul]
    exact ((map_mul (up u) (φ a).rep (φ b).rep).trans (by simp [up])).symm

variable [NeZero m]

def income (w : Batch F m K l n) (v : Place ℚ) (a : Mode m) :=
  v.weight * (Real.log (v.abv (jac F w.coord w.last a)) -
    ArithmeticJacobian.penalty v (functions w.coord w.last a))

def Estimate (w : Batch F m K l n) :=
  ∀ sel : Place ℚ → Mode m, (∀ v, Valid F w.coord w.last (sel v)) →
    (∑ᶠ v, income w v (sel v)) ≤ Real.log w.size

omit [NeZero m] in
lemma Link.valid (d : Link u w φ z c) :
    ∀ᶠ i in u, ∀ a : Mode m, Valid F (w i).coord (w i).last a → Valid F z c a := by
  have he : ∀ᶠ i in u, ∀ j k, grad F z c j k = 0 →
      grad F (w i).coord (w i).last j k = 0 := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : grad F z c j k = 0
    · have h' := Ultrafield.mk_eq_zero.mp ((d.gval j k).trans (by rw [h,map_zero]))
      exact h'.mono fun _ e _ => e
    · exact .of_forall fun _ h' => (h h').elim
  filter_upwards [he] with i hi a ha
  cases a with
  | none => trivial
  | some k => exact fun j h => ha j (hi _ _ h)

variable [CharZero L] [Algebra.EssFiniteType ℚ L]

theorem Link.estimate (d : Link u w φ z c) (h : F.IsHomogeneous 3)
    (s : Model F z c) (ht : Tendsto (scale w) u atTop)
    (hc : ∀ x : L, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * scale w i) :
    ∀ᶠ i in u, Estimate (w i) := by
  let A := {a : Mode m // Valid F z c a}
  have : Nonempty A := ⟨⟨none,trivial⟩⟩
  have hm (a : A) := s.available (shear_ne s.basis) a.property
  have cost : NegligibleFieldCost u (scale w) (fun _ => ℚ) :=
    ⟨fun _ => 1, fun _ => zero_lt_one, fun _ => ht.eventually (eventually_ge_atTop _)⟩
  have hJ := relativeJacobianBound (F := fun _ => ℚ) (E := fun _ => ℚ)
    (rep_eval φ) ⟨1,fun i => (Module.finrank_self ℚ).le⟩ ht cost hc
    (kaehlerBasis s.basis) (fun a : A => functions z c a.val) (fun a => (hm a).1)
    (fun a => jac F z c a.val) (fun a => s.determinant h a.val) (fun a => (hm a).2)
    zero_lt_one
  have he := eventually_all.mpr fun a => eventually_all.mpr fun j =>
    Ultrafield.mk_eq_iff.mp (d.fval a j)
  have he' := eventually_all.mpr fun a => Ultrafield.mk_eq_iff.mp (d.jval a)
  filter_upwards [hJ,d.valid,he,he'] with i hJ hv he he' sel hs
  specialize hJ (fun v => ⟨sel v,hv _ (hs v)⟩)
  rw [charge_self,zero_add,one_mul] at hJ
  have hh (a) : functions (w i).coord (w i).last a = fun j =>
      (φ (functions z c a j)).rep i := funext (he a)
  simp only [income,he',hh]
  exact hJ

end CubicSurfaces
