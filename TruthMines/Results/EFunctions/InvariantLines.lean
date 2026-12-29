module

public import TruthMines.Results.EFunctions.RationalLines
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A uniform finite model for invariant polynomial lines

Choose a maximal independent family of generators of invariant lines.
The ratio of any two coordinates of another generator solves a fixed
first-order equation. Fixing a nonzero coordinate and clearing the
denominators thus puts a representative in a fixed rational vector space.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Polynomial Finset Module

structure Connection (g : Poly) (V : Type) [AddCommGroup V] [Module ℚ V] [Module Poly V] where
  op : V →ₗ[ℚ] V
  rule (f : Poly) (x : V) : op (f • x) = (g * derivative f) • x + f • op x

namespace Connection

variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Module Poly V]
    {g : Poly} {D : Connection g V} [Fintype I]

def Invariant (D : Connection g V) (x : V) : Prop := ∃ a : Poly, D.op x = a • x

private lemma coords {a d : Poly} {v : V} {u : I → V} {b c : I → Poly}
    (hu : LinearIndependent Poly u) (hb : ∀ i, D.op (u i) = b i • u i)
    (ha : D.op v = a • v) (hc : ∑ i, c i • u i = d • v) (i : I) :
    d * (g * derivative (c i) + c i * b i) = (g * derivative d + d * a) * c i := by
  let f (i : I) := g * derivative (c i) + c i * b i
  let e := g * derivative d + d * a
  have hh : ∑ i, f i • u i = e • v := by
    have h := congrArg D.op hc
    simpa only [map_sum, D.rule, hb, ha, smul_smul, ← add_smul] using h
  have hz : ∑ j, (d * f j - e * c j) • u j = 0 := by
    simp only [sub_smul, sum_sub_distrib, mul_smul, ← Finset.smul_sum]
    rw [hh, hc, smul_comm, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hu _ hz i)

private lemma coord_ratio {a d : Poly} {v : V} {u : I → V} {b c : I → Poly}
    (hu : LinearIndependent Poly u) (hb : ∀ i, D.op (u i) = b i • u i)
    (ha : D.op v = a • v) (hc : ∑ i, c i • u i = d • v) (hd : d ≠ 0) (i j : I) :
    g * (derivative (c i) * c j - c i * derivative (c j)) = (b j - b i) * c i * c j := by
  apply mul_left_cancel₀ hd
  linear_combination c j * coords hu hb ha hc i - c i * coords hu hb ha hc j

lemma independent_model [Module.Finite Poly V] (D : Connection g V) :
    ∃ (I : Type) (_ : Fintype I) (u : I → V) (b : I → Poly),
      LinearIndependent Poly u ∧ (∀ i, D.op (u i) = b i • u i) ∧
        ∀ x, D.Invariant x → ∃ d : Poly, d ≠ 0 ∧ ∃ c : I → Poly, ∑ i, c i • u i = d • x := by
  let T := {x : V // D.Invariant x}
  let f (x : T) : V := x.val
  obtain ⟨s,hs,hm⟩ := exists_maximal_linearIndepOn Poly f
  let u (i : s) := f i
  have hu : LinearIndependent Poly u := hs
  have : Finite s := hu.finite
  let : Fintype s := Fintype.ofFinite s
  choose b hb using (show ∀ i : s, ∃ a : Poly, D.op (u i) = a • u i from
    fun i => i.val.property)
  refine ⟨s, inferInstance, u, b, hu, hb, fun x hx => ?_⟩
  let y : T := ⟨x,hx⟩
  have h : ∃ d : Poly, d ≠ 0 ∧ d • x ∈ Submodule.span Poly (f '' s) := by
    by_cases hy : y ∈ s
    · exact ⟨1,one_ne_zero,by rw [one_smul]; exact Submodule.subset_span ⟨y,hy,rfl⟩⟩
    exact hm y hy
  obtain ⟨d,hd,h⟩ := h
  have he : f '' s = Set.range u := by ext; simp [u, Set.mem_image]
  rw [he] at h
  exact ⟨d,hd,(Submodule.mem_span_range_iff_exists_fun Poly).mp h⟩

/-- All invariant lines have representatives in one finite dimensional
rational space, with no bound assumed on their eigenvalues. -/
theorem finite_model [Module.Finite Poly V] [IsTorsionFree Poly V] [IsScalarTower ℚ Poly V]
    (D : Connection g V) (hg : g ≠ 0) :
    ∃ U : Submodule ℚ V, Module.Finite ℚ U ∧ ∀ x, x ≠ 0 → D.Invariant x →
      ∃ y ∈ U, ∃ p q : Poly, p ≠ 0 ∧ q ≠ 0 ∧ p • x = q • y := by
  classical
  obtain ⟨J,inst,u,b,hu,hb,hc⟩ := D.independent_model
  choose p q hq h using fun i j : J => ratio_model g (b j - b i) hg
  let z (ij : J × J) := ((∏ k ∈ univ.erase ij.1, q k ij.2) * p ij.1 ij.2) • u ij.1
  let U := Submodule.span ℚ (Set.range z)
  refine ⟨U, Module.Finite.span_of_finite _ (Set.finite_range _), fun x hx hInv => ?_⟩
  obtain ⟨d,hd,c,he⟩ := hc x hInv
  obtain ⟨a,ha⟩ := hInv
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact smul_ne_zero hd hx (by simpa [h] using he.symm)
  choose t ht using fun i => h i j (c i) (c j) hj (coord_ratio hu hb ha he hd i j)
  let Q := ∏ i, q i j
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hq i j)
  refine ⟨∑ i, t i • z (i,j), U.sum_mem (fun i _ => U.smul_mem _
    (Submodule.subset_span (Set.mem_range_self _))), Q * d, c j, mul_ne_zero hQ hd, hj, ?_⟩
  rw [mul_smul, ← he, Finset.smul_sum, Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [← IsScalarTower.algebraMap_smul Poly (t i), smul_smul, smul_smul]
  unfold z
  rw [smul_smul]
  congr 1
  change Q * c i = c j * C (t i) * ((∏ k ∈ univ.erase i, q k j) * p i j)
  rw [show Q = (∏ k ∈ univ.erase i, q k j) * q i j from
    (prod_erase_mul univ (fun k => q k j) (mem_univ i)).symm]
  linear_combination (∏ k ∈ univ.erase i, q k j) * ht i

end Connection
end TruthMines.EFunctions
