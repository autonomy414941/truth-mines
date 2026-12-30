module

import Mathlib.LinearAlgebra.AffineSpace.Independent

public import TruthMines.Results.IndependentBases.MarkedRates

/-!
# A square of independent monomials

Distinct pairs of growth rates give linear independence of S-unit
germs. For two sequences with linearly independent rate vectors
this applies to an entire square of monomials, hence to their
differences with the upper corner.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith Cobham PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open scoped Classical

open Core.NumberTheory.Transcendence.CurvePeriods

variable [Sampling] {K I : Type} [Field K] [NumberField K]
  {v w : Place K} {X Y : ℕ → K}

theorem independent_rates {u : I → ℕ → K} (hu : ∀ i, u i ∈ shifts K)
    (hi : Function.Injective fun i => (rate v (u i),rate w (u i))) :
    LinearIndependent K (atScale ∘ u) := by
  let L : (ℕ → K) →ₗ[K] Germ along K := ⟨⟨atScale,map_add _⟩,fun c x => atScale_smul c x⟩
  rw [linearIndependent_iff_notMem_span]
  intro i h
  let P (a b : ℝ) := (a,b) ≠ (rate v (u i),rate w (u i))
  have hm : atScale (u i) ∈ (band v w P).map L := by
    refine Submodule.span_le.mpr ?_ h
    rintro z ⟨j,hj,rfl⟩
    exact Submodule.mem_map.mpr ⟨u j,single_band (hu j) (fun he => hj.2 (hi he)),rfl⟩
  obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp hm
  change atScale z = atScale (u i) at he
  have hh : u i - z ∈ slower v (rate v (u i)) := by
    apply slow_congr (x := 0) ((slower _ _).zero_mem)
    · rw [sub_eq_add_neg,← neg_one_smul K z]
      exact (hu i).1.add ((Moderate.const (-1)).mul (coeff_moderate (band_coeff hz)))
    · rw [map_zero,map_sub,he,sub_self]
  have h₁ : u i ∈ band v w (fun a b => (a,b) = (rate v (u i),rate w (u i))) :=
    single_band (hu i) rfl
  have hn : u i ∉ slower v (rate v (u i)) :=
    fun ht => (lt_irrefl _) (ht.2 (shift_ne (hu i)))
  obtain ⟨a,b,_,ha,hb⟩ := common_pair h₁ hz hh hn
  exact hb ha

theorem shift_rate_pow (v : Place K) (h : X ∈ shifts K) (i : ℕ) :
    rate v (X^i) = i * rate v X := by
  induction i with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact rate_const v 1
  | succ i ih =>
    rw [pow_succ,shift_rate_mul _ ((shifts K).pow_mem h i) h,ih,Nat.cast_succ,add_mul,one_mul]

/-- Linear independence of the two vectors of local rates. -/
def TransverseRates (v w : Place K) (X Y : ℕ → K) : Prop :=
  rate v X * rate w Y ≠ rate v Y * rate w X

namespace Grid

abbrev Square (D : ℕ) := Fin (D+1) × Fin (D+1)
def corner (D : ℕ) : Square D := (Fin.last D,Fin.last D)
abbrev Index (D : ℕ) := {i : Square D // i ≠ corner D}

variable {D : ℕ}

def monomial (x y : K) (i : Square D) := x^i.1.val * y^i.2.val

def point (x y : K) (i : Index D) := monomial x y i.val - monomial x y (corner D)

omit [Sampling] in
theorem card (D : ℕ) : Fintype.card (Index D) = (D+1)*(D+1)-1 := by
  unfold Index Square
  rw [Fintype.card_subtype_compl (fun i => i = corner D),Fintype.card_subtype_eq,
    Fintype.card_prod,Fintype.card_fin]

theorem escapes_grid (D : ℕ) (hx : X ∈ shifts K) (hy : Y ∈ shifts K)
    (ht : TransverseRates v w X Y) : Escapes K (fun n => point (D := D) (X n) (Y n)) along := by
  let M (i : Square D) := X^i.1.val * Y^i.2.val
  have hM (i : Square D) : M i ∈ shifts K :=
    (shifts K).mul_mem ((shifts K).pow_mem hx _) ((shifts K).pow_mem hy _)
  have he (z : Place K) (i : Square D) :
      rate z (M i) = i.1.val * rate z X + i.2.val * rate z Y := by
    rw [show M i = _ from rfl,shift_rate_mul z ((shifts K).pow_mem hx _)
      ((shifts K).pow_mem hy _),shift_rate_pow _ hx,shift_rate_pow _ hy]
  have hi : Function.Injective (fun i => (rate v (M i),rate w (M i))) := by
    intro i j hh
    simp only [Prod.mk.injEq,he] at hh
    have hn := sub_ne_zero.mpr ht
    apply Prod.ext <;> apply Fin.ext <;> apply Nat.cast_injective (R := ℝ) <;>
      apply mul_right_cancel₀ hn
    · linear_combination rate w Y * hh.1 - rate v Y * hh.2
    · linear_combination rate v X * hh.2 - rate w X * hh.1
  have hs := (affineIndependent_iff_linearIndependent_vsub K _ (corner D)).mp
    ((independent_rates hM hi).affineIndependent K)
  apply TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.escapes (x := fun (i : Index D) => M i.val - M (corner D))
  simpa only [Function.comp_def,map_sub,vsub_eq_sub] using hs

end Grid

end TruthMines.IndependentBases
