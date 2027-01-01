module

public import TruthMines.Results.RationalTwists.Independence
public import TruthMines.Core.NumberTheory.Vojta.Geometry.Ultrafield.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Specialization of generic pairs

For a family of rational pairs, a property witnessed at every
algebraically independent ultraproduct point has finitely many
witnesses away from a single proper plane curve.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.Vojta.Geometry

abbrev Plane := MvPolynomial Bool ℚ

variable {ι : Type} (u : Ultrafilter ι)

abbrev Ultra (u : Ultrafilter ι) := Ultrafield u (fun _ => ℚ)

abbrev liftQ : (ι → ℚ) →+* Ultra u := Ultrafield.mk

lemma liftQ_rat (r : ℚ) : liftQ u (fun _ => r) = (r : Ultra u) := by
  have he : (fun _ : ι => r) = algebraMap ℚ (ι → ℚ) r := by ext; simp
  rw [he]
  exact (liftQ u).toRatAlgHom.commutes r

lemma liftQ_ne {x : ι → ℚ} (h : ∀ i, x i ≠ 0) : liftQ u x ≠ 0 :=
  Ultrafield.mk_ne_zero.mpr (Eventually.of_forall h)

lemma liftQ_poly (x : ι → ℚ) (P : ℚ[X]) :
    aeval (liftQ u x) P = liftQ u (fun i => P.eval (x i)) := by
  let f := (liftQ u).toRatAlgHom
  change aeval (f x) P = f _
  rw [aeval_algHom,AlgHom.comp_apply,aeval_pi_apply]
  simp

lemma liftQ_plane (x y : ι → ℚ) (P : Plane) :
    MvPolynomial.aeval (duo (liftQ u x) (liftQ u y)) P =
      liftQ u (fun i => MvPolynomial.aeval (duo (x i) (y i)) P) := by
  let e : Plane →ₐ[ℚ] (ι → ℚ) := AlgHom.pi fun i => MvPolynomial.aeval (duo (x i) (y i))
  have he : MvPolynomial.aeval (duo (liftQ u x) (liftQ u y)) =
      (liftQ u).toRatAlgHom.comp e := by
    ext j
    rw [MvPolynomial.aeval_X,AlgHom.comp_apply]
    have hj : e (MvPolynomial.X j) = fun i => duo (x i) (y i) j :=
      funext fun _ => MvPolynomial.aeval_X _ _
    rw [hj]
    cases j <;> rfl
  rw [he]
  rfl

lemma eventual_rational {x : ι → ℚ} (h : IsAlgebraic ℚ (liftQ u x)) :
    ∃ r : ℚ, ∀ᶠ i in u, x i = r := by
  obtain ⟨P,hP,h⟩ := h
  rw [liftQ_poly,show liftQ u = Ultrafield.mk from rfl,Ultrafield.mk_eq_zero] at h
  have he : ∀ᶠ i in u, ∃ r ∈ P.roots.toFinset, x i = r := h.mono fun i hi =>
    ⟨x i,by rw [Multiset.mem_toFinset,mem_roots hP,IsRoot.def]; exact hi,rfl⟩
  obtain ⟨r,_,hr⟩ := (Ultrafilter.eventually_exists_mem_iff P.roots.toFinset.finite_toSet).mp he
  exact ⟨r,hr⟩

theorem finite_witness {τ : Type} (x y : ι → ℚ) (R : ι → τ → Prop)
    (h : ∀ {κ : Type} (v : Ultrafilter κ) (e : κ → ι),
      IndependentPair (liftQ v (x ∘ e)) (liftQ v (y ∘ e)) →
      ∃ t : τ, ∀ᶠ j in v, R (e j) t) :
    ∃ P : Plane, P ≠ 0 ∧ ∃ s : Finset τ, ∀ i,
      MvPolynomial.aeval (duo (x i) (y i)) P = 0 ∨ ∃ t ∈ s, R i t := by
  by_contra hn
  push Not at hn
  let G := {P : Plane // P ≠ 0}
  let κ := Finset G × Finset τ
  let v : Ultrafilter κ := Ultrafilter.of atTop
  have ge (a : κ) : ∀ᶠ i in v, a ≤ i := (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  let g (i : κ) := ∏ P ∈ i.1, P.val
  have hg (i : κ) : g i ≠ 0 := prod_ne_zero_iff.mpr fun P _ => P.property
  choose e hne he using fun i : κ => hn (g i) (hg i) i.2
  have ha : IndependentPair (liftQ v (x ∘ e)) (liftQ v (y ∘ e)) := by
    refine algebraicIndependent_iff.mpr fun P hp => ?_
    by_contra hP
    rw [liftQ_plane,show liftQ v = Ultrafield.mk from rfl,Ultrafield.mk_eq_zero] at hp
    let r : G := ⟨P,hP⟩
    obtain ⟨i,hi,hpi⟩ := ((ge ({r},∅)).and hp).exists
    apply hne i
    rw [show g i = ∏ Q ∈ i.1, Q.val from rfl,map_prod]
    exact prod_eq_zero (hi.1 (mem_singleton_self r)) hpi
  obtain ⟨t,ht⟩ := h v e ha
  obtain ⟨i,hi,hri⟩ := ((ge (∅,{t})).and ht).exists
  exact he i t (hi.2 (mem_singleton_self t)) hri

theorem plane_constraint (x y : ι → ℚ)
    (h : ∀ {κ : Type} (v : Ultrafilter κ) (e : κ → ι),
      ¬IndependentPair (liftQ v (x ∘ e)) (liftQ v (y ∘ e))) :
    ∃ P : Plane, P ≠ 0 ∧ ∀ i, MvPolynomial.aeval (duo (x i) (y i)) P = 0 := by
  obtain ⟨P,hP,s,hs⟩ := finite_witness x y (fun _ (_ : Unit) => False)
    (fun v e h' => (h v e h').elim)
  exact ⟨P,hP,fun i => (hs i).resolve_right (by simp)⟩

end RationalTwists
