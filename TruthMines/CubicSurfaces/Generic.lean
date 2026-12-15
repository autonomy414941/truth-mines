import TruthMines.CubicSurfaces.Tuples
import TruthMines.Core.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
import TruthMines.Core.NumberTheory.Transcendence.Fields.Kaehler
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Data.Finsupp.Encodable

/-! # Generic congruent tuples in an ultrafield -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} {ι : Type}

abbrev Limit (u : Ultrafilter ι) := Ultrafield u (fun _ => ℚ)

abbrev up (u : Ultrafilter ι) : (ι → ℚ) →+* Limit u := Ultrafield.mk

def coordinates (u : Ultrafilter ι) (w : ι → Batch F m K l n) (j : Slot m) : Limit u :=
  up u fun i => (w i).coord j

lemma eval_up (u : Ultrafilter ι) (w : ι → Batch F m K l n)
    (p : MvPolynomial (Slot m) ℚ) :
    aeval (coordinates u w) p = up u (fun i => eval (w i).coord p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C,eval_C]
    have he := (up u).toRatAlgHom.commutes a
    exact he.symm
  | add p r hp hr =>
    rw [map_add,hp,hr,← map_add]
    exact congrArg (up u) (funext fun i => (map_add _ _ _).symm)
  | mul_X p j hp =>
    rw [map_mul,hp,aeval_X,coordinates,← map_mul]
    exact congrArg (up u) (funext fun i => by simp)

theorem few_of_limits (h : F.IsHomogeneous 3) (hl : budget n ≤ l)
    (hk : budget n + (K+3) ≤ stock l n)
    (lim : ∀ {ι : Type} (u : Ultrafilter ι) (w : ι → Batch F m K l n),
      Tendsto (fun i => (w i).size) u atTop →
      AlgebraicIndependent ℚ (coordinates u w) → False) : Few F K l n := by
  by_contra hn
  let ρ := {p : MvPolynomial (Slot m) ℚ // p ≠ 0}
  let κ := ℕ × Finset ρ
  let u : Ultrafilter κ := Ultrafilter.of atTop
  have ge (a : κ) : ∀ᶠ i in u, a ≤ i := (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  let g (i : κ) := ∏ p ∈ i.2, p.val
  have hg (i : κ) : g i ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
  choose w hw hw' using fun i : κ => tuple_exists h hl hk hn i.1 (hg i)
  apply lim u w
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [ge (k,∅)] with i hi
    exact hi.1.trans (hw i)
  refine algebraicIndependent_iff.mpr fun p hz => ?_
  by_contra hp
  rw [eval_up,up,Ultrafield.mk_eq_zero] at hz
  let r : ρ := ⟨p,hp⟩
  obtain ⟨i,hi,hpi⟩ := ((ge (0,{r})).and hz).exists
  apply hw' i
  rw [show g i = ∏ q ∈ i.2, q.val from rfl,map_prod]
  exact prod_eq_zero (hi.2 (mem_singleton_self r)) hpi

end CubicSurfaces
