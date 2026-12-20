module

public import TruthMines.LinearUniformity.Superlinear
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Superlinear codimension in Green's density formulation

Here the tolerance is any sufficiently small positive real and the test
subspaces are hyperplanes of the restriction, both inside the ambient cube.
-/

@[expose] public section

open Filter Module Finset
open scoped Classical Topology
noncomputable section
namespace TruthMines.LinearUniformity

def density {n : ℕ} (A : Set (Cube n)) (V : Submodule F (Cube n)) : ℝ :=
  (∑ x : V, if (x : Cube n) ∈ A then (1 : ℝ) else 0) / Nat.card V

private lemma hyperplane {n : ℕ} (A : Set (Cube n)) (V : Submodule F (Cube n))
    (φ : V →ₗ[F] F) (hp : φ ≠ 0) :
    ∃ W ≤ V, finrank F W + 1 = finrank F V ∧
      density A W - density A V =
        (∑ x : V, if (x : Cube n) ∈ A then (if φ x = 0 then (1 : ℝ) else -1) else 0) /
          (Nat.card V : ℝ) := by
  let W := φ.ker.map V.subtype
  let e : φ.ker ≃ₗ[F] W := Submodule.equivMapOfInjective V.subtype V.subtype_injective φ.ker
  have hd : finrank F W + 1 = finrank F V := by
    rw [← e.finrank_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hp
  refine ⟨W, V.map_subtype_le _, hd, ?_⟩
  have hc : Nat.card V = Nat.card W * 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F), Module.natCard_eq_pow_finrank (K := F) (V := W),
      ← hd, pow_succ, Nat.card_eq_fintype_card, ZMod.card]
  let a (x : V) : ℝ := if (x : Cube n) ∈ A then 1 else 0
  have hs : (∑ x : W, if (x : Cube n) ∈ A then (1 : ℝ) else 0) =
      ∑ x : V, if φ x = 0 then a x else 0 := by
    rw [← sum_filter (fun y => φ y = 0) a]
    rw [sum_subtype _ (fun x => by simp : ∀ x, x ∈ univ.filter (fun y => φ y = 0) ↔ x ∈ φ.ker)]
    exact Fintype.sum_equiv e.symm.toEquiv _ _ fun y => by
      obtain ⟨x, rfl⟩ := e.surjective y
      simp only [LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]
      rfl
  have hsum : (∑ x : V, if (x : Cube n) ∈ A then (if φ x = 0 then (1 : ℝ) else -1) else 0) =
      2 * (∑ x : V, if φ x = 0 then a x else 0) - ∑ x, a x := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro x _
    unfold a
    split_ifs <;> norm_num
  have hw : (0 : ℝ) < Nat.card W := by rw [Nat.card_eq_fintype_card]; positivity
  unfold density
  rw [hs, hsum, hc]
  push_cast
  change _ - (∑ x, a x) / _ = _
  field_simp

/-- For every positive C and every sufficiently small positive ε some set
has a density change exceeding ε inside every linear restriction of
codimension at most C/ε. -/
theorem density_superlinear (C : ℝ) (hC : 0 < C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (n : ℕ) (A : Set (Cube n)),
      ∀ V : Submodule F (Cube n), ((n - finrank F V : ℕ) : ℝ) ≤ C / ε →
        ∃ W ≤ V, finrank F W + 1 = finrank F V ∧ ε < |density A W - density A V| := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2*C)
  have ht : Tendsto (fun ε : ℝ => ⌊ε⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [ht.eventually (superlinear M), ht.eventually (eventually_ge_atTop 1),
    self_mem_nhdsWithin] with ε h hT hε
  change 0 < ε at hε
  let T := ⌊ε⁻¹⌋₊
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ht' : (0 : ℝ) < T := by linarith
  obtain ⟨n, A, ha⟩ := h
  refine ⟨n, A, fun V hV => ?_⟩
  have hbudget : n - finrank F V ≤ M * T := by
    have hu : ε⁻¹ < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_eq_mul_inv] at hV
    have h' : ((n - finrank F V : ℕ) : ℝ) ≤ (M : ℝ) * T := by
      nlinarith [mul_lt_mul_of_pos_left hu hC, mul_lt_mul_of_pos_right hM ht']
    exact_mod_cast h'
  obtain ⟨φ, hp, hφ⟩ := ha V (by rw [Nat.add_comm]; exact Nat.sub_le_iff_le_add.mp hbudget)
  obtain ⟨W, hw, hd, he⟩ := hyperplane A V φ hp
  refine ⟨W, hw, hd, ?_⟩
  have hc : (0 : ℝ) < Nat.card V := by rw [Nat.card_eq_fintype_card]; positivity
  rw [he, abs_div, abs_of_pos hc, lt_div_iff₀ hc]
  refine lt_of_le_of_lt ?_ hφ
  have he' : (T : ℝ) ≤ ε⁻¹ := Nat.floor_le (by positivity)
  rw [le_div_iff₀ ht']
  calc
    _ ≤ ε * (Nat.card V : ℝ) * ε⁻¹ := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by field_simp

end TruthMines.LinearUniformity
