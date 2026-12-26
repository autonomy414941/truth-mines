module

public import TruthMines.Core.Automata.Krylov

/-!
# Short returns cannot respect a nonconstant labeling

Write `R = Qv`. If every return `uv` with `u` short takes differently labeled
points of `R` to differently labeled points, a transversal always remains a
transversal. A linear equation on the image of the transversal would have to
hold even for a reset word. This is the short-word obstruction from §4 of
[Gu](https://doi.org/10.5281/zenodo.25196201), phrased using labels.
-/

@[expose] public section

open Finset TruthMines.Core.Automata
open scoped Classical

namespace TruthMines.Results.FourRendezvous

variable {Q α β : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq β]
  {A : Automaton Q α} {v : List α}

omit [Fintype Q] [DecidableEq Q] in
private lemma transversal (R : Finset Q) (g : Q → β) :
    ∃ S ⊆ R, Set.InjOn g S ∧ S.image g = R.image g := by
  have hh : Set.SurjOn g (R : Set Q) (g '' (R : Set Q)) := Set.Subset.rfl
  obtain ⟨U, hU, hi, he⟩ := hh.exists_subset_injOn_image_eq
  let S := (R.finite_toSet.subset hU).toFinset
  have hs : (S : Set Q) = U := by simp [S]
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [← coe_subset, hs]
    exact hU
  · rwa [hs]
  · rwa [← coe_inj, coe_image, coe_image, hs]

private def totalOn (f : Q → ℚ) : (Q → ℚ) →ₗ[ℚ] ℚ where
  toFun z := ∑ x, z x * f x
  map_add' z z' := by simp [add_mul, sum_add_distrib]
  map_smul' c z := by simp [mul_assoc, mul_sum]

private lemma totalOn_set (f : Q → ℚ) (S : Finset Q) :
    totalOn f (indicatorVec S) = ∑ x ∈ S, f x := by
  change (∑ x, (if x ∈ S then (1:ℚ) else 0) * f x) = _
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  simp

/-- It suffices to rule out identifications between different labels. -/
lemma unique_label (hsync : A.IsSynchronizing) (g : Q → β)
    (h : ∀ u : List α, u.length ≤ Fintype.card Q + 1 →
      ∀ x ∈ A.image univ v, ∀ y ∈ A.image univ v,
      g (A.eval x (u ++ v)) = g (A.eval y (u ++ v)) → g x = g y) :
    ∀ x ∈ A.image univ v, ∀ y ∈ A.image univ v, g x = g y := by
  let R := A.image univ v
  obtain ⟨S, hs, hi, he⟩ := transversal R g
  let p := fun x => g (A.eval x v)
  have hc : #(R.image g) = S.card := he ▸ card_image_of_injOn hi
  have hshort (u : List α) (hu : u.length ≤ Fintype.card Q + 1) :
      #(A.image S u) = S.card ∧ (A.image S u).image p = R.image g ∧
        Set.InjOn p (A.image S u) := by
    have hk : Set.InjOn (p ∘ fun x => A.eval x u) S := by
      intro x hx y hy heq
      apply hi hx hy
      apply h u hu x (hs hx) y (hs hy)
      rw [A.eval_append, A.eval_append]
      exact heq
    have hcard : #((A.image S u).image p) = S.card := by
      unfold Automaton.image
      rw [image_image, card_image_of_injOn hk]
    have hle : #((A.image S u).image p) ≤ #(A.image S u) := card_image_le
    have hc' := A.card_image_le S u
    refine ⟨by omega, eq_of_subset_of_card_le ?_ (by omega), card_image_iff.mp (by omega)⟩
    intro b hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨A.eval x v, A.mem_image.mpr ⟨x,mem_univ _,rfl⟩, rfl⟩
  obtain ⟨w, z, hw⟩ := hsync
  have hall (x : Q) (hx : x ∈ R) : g x = p z := by
    by_contra hne
    let l := fun b : β => if g x = b then (1 : ℚ) else 0
    let f := l ∘ p
    have hone (u : List α) (hu : u.length ≤ Fintype.card Q + 1) :
        totalOn f (indicatorVec (A.image S u)) = 1 := by
      obtain ⟨_, him, hinj⟩ := hshort u hu
      rw [totalOn_set]
      change (∑ q ∈ A.image S u, l (p q)) = 1
      rw [← sum_image hinj, him]
      simp [l, mem_image_of_mem g hx]
    have hS : totalOn f (indicatorVec S) = 1 := by simpa using hone [] (by simp)
    let W := LinearMap.ker (totalOn f)
    have hdim : Module.finrank ℚ W ≤ Fintype.card Q :=
      W.finrank_le.trans (Module.finrank_pi ℚ).le
    have hpush := A.subspace_stabilization_obstruction S W (Fintype.card Q) hdim
      (fun u hu => (hshort u hu).1) (by
        intro u hu
        apply LinearMap.mem_ker.mpr
        rw [map_sub, hone u hu, hS, sub_self]) w
    have heq := LinearMap.mem_ker.mp hpush
    rw [map_sub, hS, A.pushMap_indicatorVec_of_reset S w hw] at heq
    have hz : f z = 0 := by simp [f, l, hne]
    simp [totalOn, ite_mul, hz] at heq
  intro x hx y hy
  exact (hall x hx).trans (hall y hy).symm

end TruthMines.Results.FourRendezvous
