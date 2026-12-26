module

public import TruthMines.Results.MultilinearStrength.Kernels
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Filter.Finite

/-! Simultaneously attain finitely many individually possible open
conditions by moving on an affine line over an infinite field. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Finset Filter Polynomial
noncomputable section

variable {K A B I : Type} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [Fintype I]

def along (x y : A) (t : K) := (1-t) • x + t • y

def OpenLine (K : Type) [Field K] [Module K A] (P : A → Prop) : Prop :=
  ∀ x y, P x ∨ P y → ∀ᶠ t : K in cofinite, P (along x y t)

theorem OpenLine.comp {P : B → Prop} (h : OpenLine K P) (f : A →ₗ[K] B) :
    OpenLine K (fun a => P (f a)) := by
  intro x y he
  simpa [along] using h (f x) (f y) he

theorem poly_open (f : A → K)
    (h : ∀ x y, ∃ p : K[X], ∀ t, f (along x y t) = eval t p) :
    OpenLine K (fun a => f a ≠ 0) := by
  intro x y hn
  obtain ⟨p,hp⟩ := h x y
  have he : p ≠ 0 := by
    intro hz
    rcases hn with hx | hy
    · exact hx (by simpa [along,hz] using hp 0)
    · exact hy (by simpa [along,hz] using hp 1)
  exact (eventually_eval_ne_zero_cofinite he).mono fun t ht => by change f _ ≠ 0; rwa [hp]

theorem nonzero_open : OpenLine K (fun a : A => a ≠ 0) := by
  intro x y hn
  obtain ⟨f,hf⟩ : ∃ f : A →ₗ[K] K, f x ≠ 0 ∨ f y ≠ 0 := by
    rcases hn with h | h
    · obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K h
      exact ⟨f,Or.inl (hf ▸ one_ne_zero)⟩
    · obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K h
      exact ⟨f,Or.inr (hf ▸ one_ne_zero)⟩
  have ho : OpenLine K (fun a => f a ≠ 0) :=
    poly_open _ (fun x y => ⟨(1-X) * C (f x) + X * C (f y),fun t => by simp [along]; ring⟩)
  exact (ho _ _ hf).mono fun t ht hz => ht (hz ▸ map_zero f)

theorem dot_open : OpenLine K (fun v : V K => dot v.1 v.2 ≠ 0) := by
  apply poly_open (fun v : V K => dot v.1 v.2)
  intro x y
  refine ⟨∑ i, ((1-X)*C (x.1 i) + X*C (y.1 i))*((1-X)*C (x.2 i) + X*C (y.2 i)),?_⟩
  intro t
  simp [along,dot,eval_finsetSum]
  exact sum_congr rfl fun _ _ => by ring

theorem pf_open : OpenLine K (fun v : W K => pf v ≠ 0) := by
  apply poly_open pf
  intro x y
  refine ⟨∑ i, ((1-X)*C (x.1 i) + X*C (y.1 i))*((1-X)*C (x.2 i) + X*C (y.2 i)),?_⟩
  intro t
  simp [along,pf,eval_finsetSum]
  exact sum_congr rfl fun _ _ => by ring

theorem choose_generic [Infinite K] (U : Submodule K A) (P : I → A → Prop)
    (h : ∀ i, OpenLine K (P i)) :
    ∃ x ∈ U, ∀ i, (∃ y ∈ U, P i y) → P i x := by
  classical
  suffices hh : ∀ s : Finset I, ∃ x ∈ U, ∀ i ∈ s, (∃ y ∈ U, P i y) → P i x by
    simpa using hh univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,hg⟩ := ih
    by_cases hi : ∃ y ∈ U, P i y
    · obtain ⟨y,hy,hiy⟩ := hi
      have hh : ∀ᶠ t : K in cofinite, ∀ j ∈ s, (∃ u ∈ U, P j u) → P j (along x y t) := by
        apply (eventually_all_finset s).mpr
        intro j hj
        by_cases hp : ∃ u ∈ U, P j u
        · exact (h j x y (.inl (hg j hj hp))).mono fun _ ht _ => ht
        exact Eventually.of_forall fun _ he => (hp he).elim
      obtain ⟨t,ht,ht'⟩ := (hh.and (h i x y (.inr hiy))).exists
      refine ⟨along x y t,U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy),?_⟩
      intro j hj hp
      rcases mem_insert.mp hj with rfl | hj
      · exact ht'
      exact ht j hj hp
    refine ⟨x,hx,fun j hj hp => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact (hi hp).elim
    exact hg j hj hp

end
end TruthMines.Results.MultilinearStrength
