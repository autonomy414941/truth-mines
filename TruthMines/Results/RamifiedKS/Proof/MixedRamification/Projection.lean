module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Specialize

/-!
# Zariski density of a source coordinate chart

The affine projection is required to have interior. On such a chart
a finite list of nonzero polynomial conditions can be avoided at once.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset Filter Asymptotics Metric
open scoped Topology

variable {n : ℕ} {I T : Type} [Fintype I]

def Projects (P : Coordinates I T) (a : Fin n → I) (o : I) : Prop :=
  ∃ (x : Chart n) (r : ℝ), 0 < r ∧
    ∀ y ∈ ball x r, ∃ t, P.val t o ≠ 0 ∧ affine a o (P.val t) = y

theorem polynomial_on_ball {p : MvPolynomial (Fin n) ℂ} {x : Chart n} {r : ℝ}
    (hr : 0 < r) (h : ∀ y ∈ ball x r, MvPolynomial.eval y p = 0) : p = 0 := by
  apply MvPolynomial.funext_set (fun i => ball (x i) r)
  · intro i
    exact infinite_of_mem_nhds (x i) (ball_mem_nhds (x i) hr)
  intro y hy
  rw [map_zero]
  apply h
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
  intro i
  have he : y i ∈ ball (x i) r := hy i (Set.mem_univ i)
  rwa [mem_ball, dist_eq_norm] at he

theorem Projects.avoid {P : Coordinates I T} {a : Fin n → I} {o : I} (h : Projects P a o)
    {J : Type} [Fintype J] (p : J → MvPolynomial (Fin n) ℂ) (hn : ∀ j, p j ≠ 0) :
    ∃ t, P.val t o ≠ 0 ∧ ∀ j, MvPolynomial.eval (affine a o (P.val t)) (p j) ≠ 0 := by
  obtain ⟨x,r,hr,he⟩ := h
  have hp : ∏ j, p j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hn j
  by_contra h
  apply hp
  apply polynomial_on_ball (x := x) hr
  intro y hy
  obtain ⟨t,ht,rfl⟩ := he y hy
  rw [map_prod]
  by_contra hk
  exact h ⟨t,ht,fun j => Finset.prod_ne_zero_iff.mp hk j (mem_univ _)⟩

end Graph

end

end TruthMines.MixedRamification
