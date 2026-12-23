module

public import TruthMines.OddTrace.Transpose
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The correspondence over the second rational plane

A fiber of the second quotient is exhausted by all powers of one
rotation on an arbitrary lift. Its five distinct points occur with
coefficient one. In particular, the sum is independent of the lift.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open Cover
open scoped Classical

variable {k : Type*} [Field k] [CharZero k] {g σ ζ : k}
  (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1)

def vertex (a : Cover g) (i : Fin 5) : Surface g σ :=
  project hs (step h (i.val : ℤ) a)

theorem vertex_injective (a : Cover g) : Function.Injective (vertex h hs a) := by
  intro i j hij
  have e := orbit_injective hs a (fifth_power h (i.val : ℤ)) (fifth_power h (j.val : ℤ)) hij
  rw [zpow_natCast,zpow_natCast] at e
  exact Fin.ext (h.pow_inj i.isLt j.isLt e)

theorem vertex_plane (a : Cover g) (i : Fin 5) :
    plane (vertex h hs a i) = plane (project hs a) :=
  plane_turn hs _ _

theorem vertex_range [IsAlgClosed k] (hg : g ≠ 2*σ)
    (a : Cover g) (y : Surface g σ) :
    y ∈ Set.range (vertex h hs a) ↔ plane y = plane (project hs a) := by
  constructor
  · rintro ⟨i,rfl⟩
    exact vertex_plane h hs a i
  · intro e
    obtain ⟨r,hr,rfl⟩ := (second_fiber hs hg y a).mp e
    obtain ⟨i,hi,ei⟩ := h.eq_pow_of_pow_eq_one hr
    refine ⟨⟨i,hi⟩,?_⟩
    subst r
    unfold vertex step
    simp only [zpow_natCast]

omit [CharZero k] in
theorem cyclic_sum (f : Fin 5 → Cycles g σ) :
    ∑ i, f i = f 0 + (f 1 + f 4) + (f 2 + f 3) := by
  simp [Fin.sum_univ_succ]
  abel

omit [CharZero k] in
theorem coeff_sum (f : Fin 5 → Surface g σ) (hf : Function.Injective f)
    (y : Surface g σ) :
    (∑ i, pt (f i)) y = if y ∈ Set.range f then 1 else 0 := by
  have he : (∑ i, pt (f i)) y = ∑ i, pt (f i) y :=
    map_sum (Finsupp.lapply y : Cycles g σ →ₗ[ℤ] ℤ) (fun i => pt (f i)) Finset.univ
  rw [he]
  by_cases e : y ∈ Set.range f
  · rw [ite_eq_left e]
    obtain ⟨j,rfl⟩ := e
    rw [Finset.sum_eq_single j]
    · simp [pt]
    · intro i _ hij
      exact Finsupp.single_eq_of_ne (fun em => hij (hf em.symm))
    · simp
  · rw [ite_eq_right e]
    exact Finset.sum_eq_zero (fun i _ =>
      Finsupp.single_eq_of_ne (fun eq => e ⟨i,eq.symm⟩))

variable [IsAlgClosed k]

theorem full_fiber (a : Cover g) :
    pentagon h g hs (pt (project hs a)) = ∑ i, pt (vertex h hs a i) := by
  rw [cyclic_sum]
  simp only [pentagon,LinearMap.add_apply,LinearMap.id_apply,adjacent,distant,link_self]
  have hu : step h 4 a = step h (-1) a := by
    have e := step_five h (-1) a
    norm_num at e
    exact e
  have hv : step h 3 a = step h (-2) a := step_three h a
  change _ = pt (project hs (step h 0 a)) + (pt (project hs (step h 1 a)) +
    pt (project hs (step h 4 a))) + (pt (project hs (step h 2 a)) +
    pt (project hs (step h 3 a)))
  rw [hu,hv,step_zero]

theorem pentagon_coeff (hg : g ≠ 2*σ) (x y : Surface g σ) :
    pentagon h g hs (pt x) y = if plane y = plane x then 1 else 0 := by
  obtain ⟨a,rfl⟩ := project_surjective hs x
  rw [full_fiber,coeff_sum _ (vertex_injective h hs a)]
  exact if_congr (vertex_range h hs hg a y) rfl rfl

end Twist

end

end TruthMines.OddTrace
