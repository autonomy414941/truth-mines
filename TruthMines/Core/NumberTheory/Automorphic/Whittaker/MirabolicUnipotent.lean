module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels

/-!
# Standard Whittaker character on mirabolic block coordinates

All embeddings use the existing full unitriangular subgroup and the
existing additive character at a finite place. In particular the last
column carries exactly the last simple-root coordinate.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix
open NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Intertwining

variable {F : Type*} [Field F] {n : ℕ}

/-- Include the existing standard upper unipotent subgroup into the mirabolic. -/
def mirabolicUnipotentInclusion (n : ℕ) (F : Type*) [Field F] :
    Gn.N (n + 1) F →* mirabolicSubgroup (n + 1) F :=
  Subgroup.inclusion (N_le_mirabolicSubgroup (n + 1) F)

/-- Include the last additive column into the existing upper unipotent subgroup. -/
noncomputable def mirabolicColumnUnipotent (n : ℕ) (F : Type*) [Field F] :
    Multiplicative (Fin n → F) →* Gn.N (n + 1) F :=
  ((mirabolicSubgroup (n + 1) F).subtype.comp (mirabolicColumn n F)).codRestrict _ (by
    intro b
    apply (Gn.mem_N _).2
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro j hj
      exact congrFun ((mem_mirabolicSubgroup_iff_lastMatrixRow _).1 (mirabolicColumn n F b).prop) j
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro h
        exact ((Fin.castSucc_lt_last i').not_ge h).elim
      · intro _
        change (mirabolicBlock (1 : Gn n F) (Matrix.of fun i _ => b.toAdd i)).val
          i'.castSucc j'.castSucc = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
            i'.castSucc j'.castSucc
        rw [mirabolicBlock_entry₁₁]
        simp [Matrix.one_apply])

/-- Standard block inclusion of upper unipotents when the rank increases by one. -/
noncomputable def mirabolicLeviUnipotent (n : ℕ) (F : Type*) [Field F] :
    Gn.N n F →* Gn.N (n + 1) F :=
  (((mirabolicSubgroup (n + 1) F).subtype.comp (mirabolicLevi n F)).comp (Gn.N n F).subtype).codRestrict _
    (by
      intro u
      apply (Gn.mem_N _).2
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j hj
        exact congrFun ((mem_mirabolicSubgroup_iff_lastMatrixRow _).1 (mirabolicLevi n F u.val).prop) j
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro h
          exact ((Fin.castSucc_lt_last i').not_ge h).elim
        · intro hj
          change (mirabolicBlock u.val 0).val i'.castSucc j'.castSucc =
            (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) i'.castSucc j'.castSucc
          rw [mirabolicBlock_entry₁₁, (Gn.mem_N u.val).1 u.prop (show j' ≤ i' from hj)]
          simp [Matrix.one_apply])

@[simp] theorem mirabolicUnipotentInclusion_column (b : Multiplicative (Fin n → F)) :
    mirabolicUnipotentInclusion n F (mirabolicColumnUnipotent n F b) =
      mirabolicColumn n F b :=
  Subtype.ext rfl

@[simp] theorem mirabolicUnipotentInclusion_levi (u : Gn.N n F) :
    mirabolicUnipotentInclusion n F (mirabolicLeviUnipotent n F u) =
      mirabolicLevi n F u.val :=
  Subtype.ext rfl

theorem simpleRootSum_eq_sum_adjacent
    (u : inversionUnipotent F (Fin.revPerm (n := n + 1))) :
    StandardCharacter.simpleRootSum u = ∑ i : Fin n, u.val.val i.castSucc i.succ := by
  let e : Fin n ↪ Fin (n + 1) × Fin (n + 1) :=
    ⟨fun i => (i.castSucc, i.succ),
      fun _ _ h => Fin.ext (congrArg (fun a : Fin (n + 1) × Fin (n + 1) => a.1.val) h)⟩
  have he : StandardCharacter.simpleRootPairs (n + 1) = Finset.univ.map e := by
    ext a
    rcases a with ⟨i, j⟩
    simp only [StandardCharacter.simpleRootPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    constructor
    · intro h
      have hij : i.val + 1 = j.val := h
      have hj := j.isLt
      let k : Fin n := ⟨i.val, by omega⟩
      exact ⟨k, Prod.ext (Fin.ext rfl) (Fin.ext hij)⟩
    · rintro ⟨k, hk⟩
      have h : IsSimpleRoot (e k).1 (e k).2 := rfl
      rw [hk] at h
      exact h
  rw [StandardCharacter.simpleRootSum, he, Finset.sum_map]
  rfl

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- The existing standard generic character on the canonical upper unipotents. -/
noncomputable def mirabolicWhittakerCharacter (n : ℕ) : Gn.N (n + 1) Fv →* ℂˣ :=
  (StandardCharacter.standardGenericCharacter v).comp
    (Subgroup.inclusion (Exhaustion.longestInversion_eq_upperUnipotent (F := Fv) (n := n + 1)).ge)

theorem mirabolicWhittakerCharacter_apply (u : Gn.N (n + 1) Fv) :
    (mirabolicWhittakerCharacter v n u).val =
      (Place.fin v).psi (∑ i : Fin n, u.val.val i.castSucc i.succ) := by
  change (Place.fin v).psi (StandardCharacter.simpleRootSum
    (Subgroup.inclusion (Exhaustion.longestInversion_eq_upperUnipotent
      (F := Fv) (n := n + 1)).ge u)) = _
  rw [simpleRootSum_eq_sum_adjacent]
  rfl

/-- The last-column character is the existing additive character of its
last coordinate. -/
theorem mirabolicWhittakerCharacter_column (b : Fin (n + 1) → Fv) :
    (mirabolicWhittakerCharacter v (n + 1)
      (mirabolicColumnUnipotent (n + 1) Fv (Multiplicative.ofAdd b))).val =
      (Place.fin v).psi (b (Fin.last n)) := by
  rw [mirabolicWhittakerCharacter_apply, Fin.sum_univ_castSucc]
  change (Place.fin v).psi
    ((∑ i : Fin n, (mirabolicBlock (1 : Gn (n + 1) Fv) (Matrix.of fun j _ => b j)).val
      i.castSucc.castSucc i.castSucc.succ) +
     (mirabolicBlock (1 : Gn (n + 1) Fv) (Matrix.of fun j _ => b j)).val
       (Fin.last n).castSucc (Fin.last n).succ) = _
  have h (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  have hl : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
  simp only [h, hl, mirabolicBlock_entry₁₁, mirabolicBlock_entry₁₂, Matrix.of_apply]
  have hs (i : Fin n) : i.castSucc ≠ i.succ := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
  simp [hs]

/-- Under the standard Levi embedding the characters at consecutive ranks agree. -/
theorem mirabolicWhittakerCharacter_levi (u : Gn.N (n + 1) Fv) :
    (mirabolicWhittakerCharacter v (n + 1) (mirabolicLeviUnipotent (n + 1) Fv u)).val =
      (mirabolicWhittakerCharacter v n u).val := by
  rw [mirabolicWhittakerCharacter_apply, mirabolicWhittakerCharacter_apply, Fin.sum_univ_castSucc]
  change (Place.fin v).psi
    ((∑ i : Fin n, (mirabolicBlock u.val 0).val i.castSucc.castSucc i.castSucc.succ) +
      (mirabolicBlock u.val 0).val (Fin.last n).castSucc (Fin.last n).succ) = _
  have h (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  have hl : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
  simp only [h, hl, mirabolicBlock_entry₁₁, mirabolicBlock_entry₁₂, Matrix.zero_apply, add_zero]

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
