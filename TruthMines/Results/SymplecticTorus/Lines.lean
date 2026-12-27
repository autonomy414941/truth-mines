module

public import TruthMines.Results.SymplecticTorus.Affine
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


lemma i_skew (A : Action G V Λ) (x y : V) : ⟪A.I x, y⟫ = -⟪x, A.I y⟫ := by
  simpa only [A.sqI, inner_neg_right, neg_eq_iff_eq_neg] using A.I.inner_map_map x (A.I y)

lemma j_skew (A : Action G V Λ) (x y : V) : ⟪A.J x, y⟫ = -⟪x, A.J y⟫ := by
  simpa only [A.sqJ, inner_neg_right, neg_eq_iff_eq_neg] using A.J.inner_map_map x (A.J y)

lemma k_skew (A : Action G V Λ) (x y : V) : ⟪A.I (A.J x), y⟫ = -⟪x, A.I (A.J y)⟫ := by
  rw [i_skew, j_skew, A.anti y, inner_neg_right, neg_neg]

lemma i_ortho (A : Action G V Λ) (x : V) : ⟪x, A.I x⟫ = 0 := by
  linarith [A.i_skew x x, real_inner_comm x (A.I x)]

lemma j_ortho (A : Action G V Λ) (x : V) : ⟪x, A.J x⟫ = 0 := by
  linarith [A.j_skew x x, real_inner_comm x (A.J x)]

lemma k_ortho (A : Action G V Λ) (x : V) : ⟪x, A.I (A.J x)⟫ = 0 := by
  linarith [A.k_skew x x, real_inner_comm x (A.I (A.J x))]

variable [FiniteDimensional ℝ V]

/-- Any nonzero vector on a reflection line generates it over the quaternions. -/
lemma Mirror.line_span (hg : A.Mirror g) (hx : x ∈ A.normal g) (hne : x ≠ 0) :
    Submodule.span ℝ (Set.range ![x, A.I x, A.J x, A.I (A.J x)]) = A.normal g := by
  let q : Fin 4 → V := ![x, A.I x, A.J x, A.I (A.J x)]
  have hi : A.I x ≠ 0 := fun h => hne (A.I.injective (h.trans (map_zero _).symm))
  have hj : A.J x ≠ 0 := fun h => hne (A.J.injective (h.trans (map_zero _).symm))
  have hk : A.I (A.J x) ≠ 0 := fun h => hj (A.I.injective (h.trans (map_zero _).symm))
  have h₁ : ⟪A.I x, A.J x⟫ = 0 := by rw [i_skew, k_ortho, neg_zero]
  have h₂ : ⟪A.I x, A.I (A.J x)⟫ = 0 := by rw [A.I.inner_map_map, j_ortho]
  have hq : LinearIndependent ℝ q := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> first | exact hne | exact hi | exact hj | exact hk
    · intro i j hij
      have h₃ := A.i_ortho x
      have h₄ := A.j_ortho x
      have h₅ := A.k_ortho x
      have h₆ := A.i_ortho (A.J x)
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | assumption | rwa [real_inner_comm]
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> first | exact hx | exact normal_I hx | exact normal_J hx | exact normal_I (normal_J hx)
  · rw [hg.dim, finrank_span_eq_card hq, Fintype.card_fin]

lemma Mirror.line_induction (hg : A.Mirror g) (hx : x ∈ A.normal g) (hn : x ≠ 0)
    {P : V → Prop} (hp : P x) (hi : P (A.I x)) (hj : P (A.J x))
    (hk : P (A.I (A.J x))) (hz : P 0)
    (ha : ∀ u v, P u → P v → P (u + v)) (hs : ∀ (r : ℝ) u, P u → P (r • u))
    {y} (hy : y ∈ A.normal g) : P y := by
  rw [← hg.line_span hx hn] at hy
  refine Submodule.span_induction (p := fun u _ => P u) ?_ hz ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> first | exact hp | exact hi | exact hj | exact hk
  · exact fun u v _ _ => ha u v
  · exact fun r u _ => hs r u

lemma Mirror.extend (hg : A.Mirror g) (hx : x ∈ A.normal g) (hn : x ≠ 0)
    (f : V →ₗ[ℝ] V) (fi : ∀ y, f (A.I y) = A.I (f y))
    (fj : ∀ y, f (A.J y) = A.J (f y)) {r : ℝ} (he : f x = r • x)
    {y} (hy : y ∈ A.normal g) : f y = r • y := by
  refine hg.line_induction hx hn (P := fun z => f z = r • z) he ?_ ?_ ?_ ?_ ?_ ?_ hy
  · rw [fi, he, map_smul]
  · rw [fj, he, map_smul]
  · rw [fi, fj, he, map_smul, map_smul]
  · rw [map_zero, smul_zero]
  · intro u v hu hv
    rw [map_add, hu, hv, smul_add]
  · intro a u h
    rw [map_smul, h, smul_comm]

lemma Mirror.scalar (hg : A.Mirror g) (f : V →ₗ[ℝ] V)
    (hf : ∀ y ∈ A.normal g, f y ∈ A.normal g)
    (fi : ∀ y, f (A.I y) = A.I (f y)) (fj : ∀ y, f (A.J y) = A.J (f y))
    (hs : ∀ y ∈ A.normal g, ∀ z ∈ A.normal g, ⟪f y, z⟫ = ⟪y, f z⟫) :
    ∃ r : ℝ, ∀ y ∈ A.normal g, f y = r • y := by
  obtain ⟨v,hv,hn⟩ := hg.exists_ne
  let r := ⟪f v, v⟫ / ⟪v, v⟫
  have h₁ : ⟪f v, A.I v⟫ = 0 := by
    have e := hs v hv _ (normal_I hv)
    rw [fi, ← real_inner_comm v (A.I (f v))] at e
    linarith [A.i_skew (f v) v]
  have h₂ : ⟪f v, A.J v⟫ = 0 := by
    have e := hs v hv _ (normal_J hv)
    rw [fj, ← real_inner_comm v (A.J (f v))] at e
    linarith [A.j_skew (f v) v]
  have h₃ : ⟪f v, A.I (A.J v)⟫ = 0 := by
    have e := hs v hv _ (normal_I (normal_J hv))
    rw [fi, fj, ← real_inner_comm v (A.I (A.J (f v)))] at e
    linarith [A.k_skew (f v) v]
  have he : f v = r • v := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hy := (A.normal g).sub_mem (hf _ hv) ((A.normal g).smul_mem r hv)
    refine hg.line_induction hv hn (P := fun u => ⟪f v - r • v, u⟫ = 0)
      ?_ ?_ ?_ ?_ (inner_zero_right _) ?_ ?_ hy
    · have hn' : ⟪v, v⟫ ≠ 0 := (inner_self_eq_zero (𝕜 := ℝ)).not.mpr hn
      rw [inner_sub_left, real_inner_smul_left, show r = ⟪f v, v⟫ / ⟪v, v⟫ from rfl, div_mul_cancel₀ _ hn', sub_self]
    · rw [inner_sub_left, real_inner_smul_left, i_ortho, h₁, mul_zero, sub_zero]
    · rw [inner_sub_left, real_inner_smul_left, j_ortho, h₂, mul_zero, sub_zero]
    · rw [inner_sub_left, real_inner_smul_left, k_ortho, h₃, mul_zero, sub_zero]
    · intro u w hu hw
      rw [inner_add_right, hu, hw, add_zero]
    · intro a w hw
      rw [real_inner_smul_right, hw, mul_zero]
  exact ⟨r, fun _ hy => hg.extend hv hn f fi fj he hy⟩

end TruthMines.Results.SymplecticTorus.Action
