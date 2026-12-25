module

public import TruthMines.Results.Estimation.DoubleBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Taking the double bracket modulo the solvable radical

The preimage of an abelian ideal of the quotient has solvable
commutator ideal. Thus the quotient has trivial radical, so Cartan's
criterion makes the trace argument applicable. -/

@[expose] public noncomputable section

open scoped Classical
open Finset LieAlgebra Module LinearMap
namespace TruthMines.Results.Estimation


variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]

theorem radical_brackets (I : LieIdeal ℝ G)
    (h : ∀ a ∈ I, ∀ b ∈ I, ⁅a, b⁆ ∈ radical ℝ G) : I ≤ radical ℝ G := by
  have hh : ⁅I, I⁆ ≤ radical ℝ G := (LieSubmodule.lie_le_iff ..).mpr h
  have : IsSolvable ↥⁅I, I⁆ := (LieIdeal.solvable_iff_le_radical ..).mpr hh
  obtain ⟨k, hk⟩ := IsSolvable.solvable ℝ ↥⁅I, I⁆
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  rw [← LieIdeal.solvable_iff_le_radical]
  refine IsSolvable.mk (k := k + 1) ((LieIdeal.derivedSeries_eq_bot_iff ..).mpr ?_)
  rw [derivedSeriesOfIdeal_add, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact hk

def project (I : LieIdeal ℝ G) : G →ₗ⁅ℝ⁆ G ⧸ I :=
  ⟨(LieSubmodule.Quotient.mk' I).toLinearMap, by intros; rfl⟩

private theorem quotient_trivial (G : Type*) [LieRing G] [LieAlgebra ℝ G]
    [FiniteDimensional ℝ G] : HasTrivialRadical ℝ (G ⧸ radical ℝ G) := by
  let R := radical ℝ G
  let π := project R
  rw [hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  have he : ⁅I, I⁆ = ⊥ := (LieSubmodule.lie_abelian_iff_lie_self_eq_bot I).mp hI
  have hh : LieIdeal.comap π I ≤ R := by
    apply radical_brackets
    intro a ha b hb
    have hu : ⁅π a, π b⁆ ∈ ⁅I, I⁆ := LieSubmodule.lie_mem_lie
      (LieIdeal.mem_comap.mp ha) (LieIdeal.mem_comap.mp hb)
    rw [he, LieSubmodule.mem_bot, ← LieHom.map_lie] at hu
    exact (LieSubmodule.Quotient.mk_eq_zero R).mp hu
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨a, rfl⟩ := LieSubmodule.Quotient.surjective_mk' R z
  exact (LieSubmodule.mem_bot _).mpr ((LieSubmodule.Quotient.mk_eq_zero R).mpr
    (hh (LieIdeal.mem_comap.mpr hz)))

theorem radical_double (x : G) (hx : ∀ a : G, ⁅x, ⁅x, ⁅x, a⁆⁆⁆ = 0) :
    ∃ b : G, x - ⁅x, ⁅x, b⁆⁆ ∈ radical ℝ G := by
  let R := radical ℝ G
  let π := project R
  let _ : HasTrivialRadical ℝ (G ⧸ R) := quotient_trivial G
  let _ : FiniteDimensional ℝ (G ⧸ R) :=
    Module.Finite.of_surjective π.toLinearMap (LieSubmodule.Quotient.surjective_mk' R)
  have hc : ∀ a : G ⧸ R, ⁅π x, ⁅π x, ⁅π x, a⁆⁆⁆ = 0 := by
    intro a
    obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' R a
    change ⁅π x, ⁅π x, ⁅π x, π y⁆⁆⁆ = 0
    rw [← LieHom.map_lie, ← LieHom.map_lie, ← LieHom.map_lie, hx, map_zero]
  obtain ⟨b, hb⟩ := killing_double (π x) hc
  obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' R b
  refine ⟨y, (LieSubmodule.Quotient.mk_eq_zero R).mp ?_⟩
  change π (x - ⁅x, ⁅x, y⁆⁆) = 0
  rw [map_sub, LieHom.map_lie, LieHom.map_lie, sub_eq_zero]
  exact hb.symm

end TruthMines.Results.Estimation
