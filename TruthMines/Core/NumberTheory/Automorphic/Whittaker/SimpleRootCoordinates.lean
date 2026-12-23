module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels

/-!
# Shared simple-root coordinates and finite-place Whittaker characters

The existing upper-unipotent coordinate sum and its comparison with the
longest-cell character are used by both local and global Whittaker
theory. No ambient matrix group or additive character is redefined.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

/-- Sum of the superdiagonal simple-root entries `∑_{i=0}^{n-2} u_{i, i+1}` of an
upper unitriangular matrix `u ∈ Gn.N n R`. -/
def globalSimpleRootSum {n : ℕ} {R : Type*} [CommRing R] (u : Gn.N n R) : R :=
  ∑ i : Fin (n - 1), u.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

@[simp] theorem globalSimpleRootSum_one (n : ℕ) (R : Type*) [CommRing R] :
    globalSimpleRootSum (1 : Gn.N n R) = 0 := by
  dsimp [globalSimpleRootSum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change (1 : Matrix (Fin n) (Fin n) R) ⟨i.val, _⟩ ⟨i.val + 1, _⟩ = 0
  exact Matrix.one_apply_ne fun h => by
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega

theorem globalSimpleRootSum_mul {n : ℕ} {R : Type*} [CommRing R] (u v : Gn.N n R) :
    globalSimpleRootSum (u * v) = globalSimpleRootSum u + globalSimpleRootSum v := by
  dsimp [globalSimpleRootSum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let rIdx : Fin n := ⟨i.val, by omega⟩
  let cIdx : Fin n := ⟨i.val + 1, by omega⟩
  have hlt : (Pattern.full n).lt rIdx cIdx := by
    change rIdx < cIdx
    exact Fin.lt_def.mpr (by dsimp [rIdx, cIdx]; omega)
  change (u.val.val * v.val.val) rIdx cIdx = u.val rIdx cIdx + v.val rIdx cIdx
  rw [u.property.mul_apply_of_lt v.property hlt]
  have hemp : (Pattern.full n).between rIdx cIdx = ∅ := by
    ext k
    simp only [Pattern.mem_between, Pattern.full_lt, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    have hv1 : rIdx.val < k.val := h1
    have hv2 : k.val < cIdx.val := h2
    dsimp [rIdx, cIdx] at hv1 hv2
    omega
  rw [hemp, Finset.sum_empty, add_zero]

/-- Over any field `F`, `globalSimpleRootSum` agrees with
`Whittaker.StandardCharacter.simpleRootSum` on `inversionUnipotent F Fin.revPerm`. -/
theorem globalSimpleRootSum_eq_simpleRootSum {F : Type*} [Field F] {n : ℕ}
    (u : Intertwining.inversionUnipotent F (Fin.revPerm (n := n))) :
    globalSimpleRootSum
      ⟨u.val, Whittaker.Exhaustion.longestInversion_eq_upperUnipotent (F := F) (n := n) ▸ u.property⟩ =
      Whittaker.StandardCharacter.simpleRootSum u := by
  dsimp [globalSimpleRootSum, Whittaker.StandardCharacter.simpleRootSum]
  refine Finset.sum_bij (fun (i : Fin (n - 1)) _ =>
    ((⟨i.val, by omega⟩ : Fin n), (⟨i.val + 1, by omega⟩ : Fin n))) ?_ ?_ ?_ ?_
  · intro i _
    simp [Whittaker.StandardCharacter.simpleRootPairs, Intertwining.IsSimpleRoot]
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (fun p : Fin n × Fin n => p.1.val) h)
  · rintro ⟨a, b⟩ hab
    have hs : a.val + 1 = b.val := (Finset.mem_filter.mp hab).2
    have ha_lt : a.val < n - 1 := by have := b.isLt; omega
    refine ⟨⟨a.val, ha_lt⟩, Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · rfl
    · exact Fin.ext hs
  · intro i _
    rfl


/-- The common coordinate sum at successor rank. -/
theorem globalSimpleRootSum_succ {n : ℕ} {R : Type*} [CommRing R] (u : Gn.N (n + 1) R) :
    globalSimpleRootSum u = ∑ i : Fin n, u.val.val i.castSucc i.succ :=
  rfl

namespace Whittaker

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- The finite-place standard Whittaker character on the canonical upper unipotent subgroup. -/
noncomputable def upperUnipotentWhittakerCharacter (n : ℕ) : Gn.N n Fv →* ℂˣ :=
  (StandardCharacter.standardGenericCharacter v).comp
    (Subgroup.inclusion (Exhaustion.longestInversion_eq_upperUnipotent (F := Fv) (n := n)).ge)

theorem upperUnipotentWhittakerCharacter_apply {n : ℕ} (u : Gn.N n Fv) :
    (upperUnipotentWhittakerCharacter v n u).val =
      (Place.fin v).psi (globalSimpleRootSum u) := by
  let t := (Subgroup.inclusion
    (Exhaustion.longestInversion_eq_upperUnipotent (F := Fv) (n := n)).ge) u
  have h : globalSimpleRootSum u = StandardCharacter.simpleRootSum t :=
    globalSimpleRootSum_eq_simpleRootSum t
  change (Place.fin v).psi (StandardCharacter.simpleRootSum t) = _
  rw [h]

end Whittaker

end TruthMines.Core.NumberTheory.Automorphic
