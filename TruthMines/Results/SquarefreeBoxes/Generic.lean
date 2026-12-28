module

public import TruthMines.Core.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Kaehler
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Data.Finsupp.Encodable

/-!
# Adjoining a generic sequence of integer tuples

An estimate for a generic sequence in the ultraproduct gives a single
exceptional polynomial, independent of the side of the box.
-/

@[expose] public section

open Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith

noncomputable section
namespace SquarefreeBoxes

variable {α : Type}

def point (x : α → ℕ) (j : α) : ℚ := x j

def Inside (H : ℝ) (x : α → ℕ) : Prop := ∀ j, 0 < x j ∧ (x j : ℝ) ≤ H

def Generic (P : ℝ → (α → ℕ) → Prop) : Prop :=
  ∃ (H₀ : ℝ) (g : MvPolynomial α ℚ), g ≠ 0 ∧
    ∀ H, H₀ ≤ H → ∀ x, Inside H x → aeval (point x) g ≠ 0 → P H x

variable {κ : Type} {u : Ultrafilter κ}

abbrev Limit (u : Ultrafilter κ) := Ultrafield u (fun _ => ℚ)

def coord (u : Ultrafilter κ) (x : κ → α → ℕ) (j : α) : Limit u :=
  Ultrafield.mk (fun i => point (x i) j)

lemma eval_mk (u : Ultrafilter κ) (x : κ → α → ℕ) (p : MvPolynomial α ℚ) :
    aeval (coord u x) p = Ultrafield.mk (u := u) (fun i => aeval (point (x i)) p) := by
  let e : MvPolynomial α ℚ →ₐ[ℚ] (κ → ℚ) := AlgHom.pi (fun i => aeval (point (x i)))
  let q : (κ → ℚ) →ₐ[ℚ] Limit u := Ultrafield.mk.toRatAlgHom
  have he : aeval (coord u x) = q.comp e := by
    ext j
    rw [aeval_X, AlgHom.comp_apply]
    have h : e (X j) = fun i => point (x i) j := by
      funext i
      exact aeval_X _ _
    rw [h]
    rfl
  rw [he]
  rfl

theorem generic_of_limits {P : ℝ → (α → ℕ) → Prop}
    (h : ∀ {κ : Type} (u : Ultrafilter κ) (H : κ → ℝ) (x : κ → α → ℕ),
      Tendsto H u atTop → (∀ i, Inside (H i) (x i)) →
      AlgebraicIndependent ℚ (coord u x) → ∀ᶠ i in u, P (H i) (x i)) : Generic P := by
  classical
  by_contra hn
  unfold Generic at hn
  push Not at hn
  let ρ := {p : MvPolynomial α ℚ // p ≠ 0}
  let ι := ℕ × Finset ρ
  let v : Ultrafilter ι := Ultrafilter.of atTop
  have ge (a : ι) : ∀ᶠ i in v, a ≤ i := (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  let g (i : ι) := ∏ p ∈ i.2, p.val
  have hg (i : ι) : g i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.property
  choose H hH x hx hne hp using fun i : ι => hn i.1 (g i) (hg i)
  have ht : Tendsto H v atTop := by
    refine tendsto_atTop.2 fun y => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge y
    filter_upwards [ge (n, ∅)] with i hi
    exact hn.trans ((Nat.cast_le.mpr hi.1).trans (hH i))
  have ha : AlgebraicIndependent ℚ (coord v x) := by
    refine algebraicIndependent_iff.mpr fun p hzero => ?_
    by_contra hnz
    rw [eval_mk, Ultrafield.mk_eq_zero] at hzero
    let r : ρ := ⟨p, hnz⟩
    obtain ⟨i, hi, hpi⟩ := ((ge (0, {r})).and hzero).exists
    apply hne i
    rw [show g i = ∏ q ∈ i.2, q.val from rfl, map_prod]
    exact Finset.prod_eq_zero (hi.2 (Finset.mem_singleton_self r)) hpi
  obtain ⟨i, hi⟩ := (h v H x ht hx ha).exists
  exact hp i hi

end SquarefreeBoxes
