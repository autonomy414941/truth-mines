module

public import TruthMines.Results.SymplecticTorus.RealForms
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


variable {ι : Type}

def value (A : Action G V Λ) (x y : Λ) : A.orbSecond →ₗ[ℚ] ℚ where
  toFun w := entry w x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ V] in
lemma real_relation (w : ι → A.orbSecond) (f : ι → V →ₗ[ℝ] V)
    (he : ∀ i (u v : Λ), ⟪f i u,(v:V)⟫ = (entry (w i) v u : ℝ))
    (s : Finset ι) (r : ι → ℝ) (h : ∑ i ∈ s, r i • f i = 0)
    (p : ℝ →ₗ[ℚ] ℚ) (u v : Λ) : entry (∑ i ∈ s, p (r i) • w i) u v = 0 := by
  have h₁ : ∑ i ∈ s, r i * (entry (w i) u v : ℝ) = 0 := by
    have e : ⟪(∑ i ∈ s, r i • f i) v,(u:V)⟫ = 0 := by rw [h, LinearMap.zero_apply,inner_zero_left]
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,real_inner_smul_left, he] using e
  have h₂ := congrArg p h₁
  rw [map_sum,map_zero] at h₂
  change A.value u v (∑ i ∈ s, p (r i) • w i) = 0
  rw [map_sum]
  refine (Finset.sum_congr rfl ?_).trans h₂
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  change entry (w i) u v • p (r i) = _
  rw [← map_smul,Rat.smul_def,mul_comm]

omit [FiniteDimensional ℝ V] in
lemma sum_skew (A : Action G V Λ) (w : ι → A.orbSecond) (f : ι → V →ₗ[ℝ] V)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (he : ∀ i (u v : Λ), ⟪f i u,(v:V)⟫ = (entry (w i) v u : ℝ))
    (s : Finset ι) (r : ι → ℝ) :
    A.Equivariant (∑ i ∈ s, r i • f i) ∧ Skew (∑ i ∈ s, r i • f i) := by
  constructor
  · intro k x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply,map_sum,map_smul]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (r i • ·) (equivariant_of_entries (w i) (he i) k x)
  · intro x y
    rw [LinearMap.sum_apply,LinearMap.sum_apply, sum_inner,inner_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,
      real_inner_smul_right,skew_of_entries (w i) (he i) x y,mul_neg]

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- A real dependence of the extended forms descends by applying a
rational functional nonzero on a specified real coefficient. -/
lemma independent_coordinates (hs : ∀ g x, ¬ A.sector g x) {w : ι → A.orbSecond}
    (hw : LinearIndependent ℚ w) : ∃ y : ι → Fin 6 → ℝ, LinearIndependent ℝ y := by
  classical
  choose f he using fun i => representative (w i)
  obtain ⟨l,hl⟩ := A.six_tests
  refine ⟨fun i => l (f i), linearIndependent_iff'.mpr ?_⟩
  intro s r h j hj
  by_contra hn
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  have ⟨hi,ha⟩ := sum_skew A w f he s r
  have hz := hl _ hi ha (by rw [map_sum]; simp only [map_smul]; exact h)
  have h₁ : ∑ i ∈ s, p (r i) • w i = 0 := second_zero (real_relation w f he s r hz p)
    (fun g x => (∑ i ∈ s, p (r i) • w i : A.orbSecond).property.2.1 g x (hs g x))
  have h₂ := linearIndependent_iff'.mp hw s (fun i => p (r i)) h₁ j hj
  exact one_ne_zero (hp.symm.trans h₂)

lemma no_sector (hs : ∀ g x, ¬ A.sector g x) :
    FiniteDimensional ℚ A.orbSecond ∧ finrank ℚ A.orbSecond ≤ 6 := by
  classical
  let b := Basis.ofVectorSpace ℚ A.orbSecond
  obtain ⟨y,hy⟩ := independent_coordinates hs b.linearIndependent
  let := hy.finite
  let := Fintype.ofFinite (Basis.ofVectorSpaceIndex ℚ A.orbSecond)
  have h := hy.fintype_card_le_finrank
  rw [finrank_pi,Fintype.card_fin] at h
  exact ⟨Module.Finite.of_basis b, (finrank_eq_card_basis b).le.trans h⟩

end TruthMines.Results.SymplecticTorus.Action
