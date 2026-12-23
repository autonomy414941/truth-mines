module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicCompactTests

/-!
# Restriction of a compact Whittaker test to a last-row fiber

Right translation identifies a row fiber with the previous-rank
mirabolic. Compact support modulo unipotents pulls down to its Levi, and
the genuine standard characters agree through the rank step.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {F : Type*} [Field F] {n : ℕ}

theorem mirabolicTopLeft_levi (A : Gn n F) :
    mirabolicTopLeft (mirabolicLevi n F A) = A := by
  apply Units.ext
  ext i j
  rw [mirabolicTopLeft_val_entry]
  exact mirabolicBlock_entry₁₁ A 0 i j

theorem mirabolicTopLeft_mul (a b : mirabolicSubgroup (n + 1) F) :
    mirabolicTopLeft (a * b) = mirabolicTopLeft a * mirabolicTopLeft b := by
  apply Units.ext
  ext i j
  rw [mirabolicTopLeft_val_entry]
  change (a.val.val * b.val.val) i.castSucc j.castSucc =
    ((mirabolicTopLeft a).val * (mirabolicTopLeft b).val) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, mirabolicTopLeft_val_entry]
  have hb := congrFun ((mem_mirabolicSubgroup_iff_lastMatrixRow b.val).1 b.prop) j.castSucc
  have hj : Fin.last n ≠ j.castSucc := by
    intro hh
    exact (Nat.ne_of_lt j.isLt) (congrArg Fin.val hh).symm
  have h0 : b.val.val (Fin.last n) j.castSucc = 0 := by
    simpa [lastMatrixRow, hj] using hb
  rw [h0, mul_zero, add_zero]

/-- The previous-rank upper-unipotent component of an upper-unipotent
matrix, via the actual top-left block. -/
noncomputable def mirabolicUnipotentTopLeft (u : Gn.N (n + 1) F) : Gn.N n F :=
  ⟨mirabolicTopLeft (mirabolicUnipotentInclusion n F u), (Gn.mem_N _).2 (by
    intro i j h
    rw [mirabolicTopLeft_val_entry]
    change u.val.val i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) F) i j
    rw [(Gn.mem_N u.val).1 u.prop (show j.castSucc ≤ i.castSucc from h)]
    simp [Matrix.one_apply])⟩

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

theorem compactTestWhittakerCharacter_levi (u : Gn.N n Fv) :
    (compactTestWhittakerCharacter v (n + 1) (mirabolicLeviUnipotent n Fv u)).val =
      (compactTestWhittakerCharacter v n u).val := by
  cases n with
  | zero =>
    have h : u = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      exact Fin.elim0 i
    simp only [h, map_one]
  | succ n => exact mirabolicWhittakerCharacter_levi v u

/-- Restrict to the fiber through S, then to the previous-rank Levi. -/
noncomputable def mirabolicFiberTest (S : Gn (n + 1) Fv) (f : Gn (n + 1) Fv → ℂ) :
    Gn n Fv → ℂ :=
  fun A => f ((mirabolicLevi n Fv A).val * S)

theorem IsMirabolicCompactTest.fiber {f : Gn (n + 1) Fv → ℂ}
    (hf : IsMirabolicCompactTest v f) (S : Gn (n + 1) Fv) :
    IsMirabolicCompactTest v (mirabolicFiberTest v S f) := by
  obtain ⟨hloc, hcov, C, hC, hsupp⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · exact hloc.comp_continuous
      ((continuous_subtype_val.comp continuous_mirabolicLevi).mul_const S)
  · intro u A
    unfold mirabolicFiberTest
    rw [map_mul]
    change f ((mirabolicLevi n Fv u.val).val * (mirabolicLevi n Fv A).val * S) = _
    rw [mul_assoc]
    have he := hcov (mirabolicLeviUnipotent n Fv u) ((mirabolicLevi n Fv A).val * S)
    change f ((mirabolicLevi n Fv u.val).val * ((mirabolicLevi n Fv A).val * S)) = _ at he
    simpa only [compactTestWhittakerCharacter_levi] using he
  · let p : mirabolicSubgroup (n + 1) Fv → Gn (n + 1) Fv := fun q => q.val * S
    have hp : IsClosedEmbedding p :=
      (Homeomorph.mulRight S).isClosedEmbedding.comp
        (IsClosedEmbedding.subtypeVal isClosed_mirabolic)
    refine ⟨mirabolicTopLeft '' (p ⁻¹' C), (hp.isCompact_preimage hC).image continuous_mirabolicTopLeft, ?_⟩
    intro A hA
    obtain ⟨u, c, hc, he⟩ := hsupp ((mirabolicLevi n Fv A).val * S) hA
    have hc' : c = u.val⁻¹ * ((mirabolicLevi n Fv A).val * S) := by
      rw [he, inv_mul_cancel_left]
    have hq : c * S⁻¹ ∈ mirabolicSubgroup (n + 1) Fv := by
      rw [hc']
      simp only [mul_assoc, mul_inv_cancel, mul_one]
      exact (mirabolicSubgroup (n + 1) Fv).mul_mem
        ((mirabolicSubgroup (n + 1) Fv).inv_mem (mirabolicUnipotentInclusion n Fv u).prop)
        (mirabolicLevi n Fv A).prop
    let q : mirabolicSubgroup (n + 1) Fv := ⟨c * S⁻¹, hq⟩
    have hq' : q ∈ p ⁻¹' C := by
      change (c * S⁻¹) * S ∈ C
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using hc
    have hmat : mirabolicLevi n Fv A = mirabolicUnipotentInclusion n Fv u * q := by
      apply Subtype.ext
      change (mirabolicLevi n Fv A).val = u.val * (c * S⁻¹)
      have he' := congrArg (fun g : Gn (n + 1) Fv => g * S⁻¹) he
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using he'
    refine ⟨mirabolicUnipotentTopLeft u, mirabolicTopLeft q, ⟨q, hq', rfl⟩, ?_⟩
    change A = mirabolicTopLeft (mirabolicUnipotentInclusion n Fv u) * mirabolicTopLeft q
    have he' := congrArg mirabolicTopLeft hmat
    simpa only [mirabolicTopLeft_levi, mirabolicTopLeft_mul] using he'

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
