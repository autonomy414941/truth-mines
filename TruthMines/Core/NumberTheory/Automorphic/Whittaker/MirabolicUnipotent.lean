module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.SimpleRootCoordinates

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

/-- Two covariant functions on the genuine mirabolic with the same
restriction to the Levi agree on the entire group. -/
theorem eq_of_mirabolic_covariant_eq_levi {W : Type*} [AddCommGroup W] [Module ℂ W]
    (χ : Gn.N (n + 1) F →* ℂˣ)
    {f g : mirabolicSubgroup (n + 1) F → W}
    (hf : ∀ u p, f (mirabolicUnipotentInclusion n F u * p) = (χ u).val • f p)
    (hg : ∀ u p, g (mirabolicUnipotentInclusion n F u * p) = (χ u).val • g p)
    (h : ∀ A, f (mirabolicLevi n F A) = g (mirabolicLevi n F A)) : f = g := by
  funext p
  obtain ⟨b, hb⟩ := mirabolic_eq_column_mul_levi p
  rw [hb, ← mirabolicUnipotentInclusion_column, hf, hg, h]

/-- The actual simple-root sum is unchanged under the standard block inclusion.
This coordinate identity works over every field, independently of the additive character. -/
theorem globalSimpleRootSum_mirabolicLevi (u : Gn.N n F) :
    globalSimpleRootSum (mirabolicLeviUnipotent n F u) = globalSimpleRootSum u := by
  cases n with
  | zero =>
    have h : u = 1 := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      exact Fin.elim0 i
    simp only [h, map_one, globalSimpleRootSum_one]
  | succ n =>
      simp only [globalSimpleRootSum_succ]
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin n, (mirabolicBlock u.val 0).val i.castSucc.castSucc i.castSucc.succ) +
          (mirabolicBlock u.val 0).val (Fin.last n).castSucc (Fin.last n).succ = _
      have h (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      have hl : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
      simp only [h, hl, mirabolicBlock_entry₁₁, mirabolicBlock_entry₁₂, Matrix.zero_apply, add_zero]

/-- The final column carries exactly its last simple-root coordinate;
this algebraic identity applies at every local place. -/
theorem globalSimpleRootSum_mirabolicColumn (b : Fin (n + 1) → F) :
    globalSimpleRootSum (mirabolicColumnUnipotent (n + 1) F (Multiplicative.ofAdd b)) =
      b (Fin.last n) := by
  rw [globalSimpleRootSum_succ, Fin.sum_univ_castSucc]
  change
    ((∑ i : Fin n, (mirabolicBlock (1 : Gn (n + 1) F) (Matrix.of fun j _ => b j)).val
      i.castSucc.castSucc i.castSucc.succ) +
     (mirabolicBlock (1 : Gn (n + 1) F) (Matrix.of fun j _ => b j)).val
       (Fin.last n).castSucc (Fin.last n).succ) = _
  have h (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  have hl : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
  simp only [h, hl, mirabolicBlock_entry₁₁, mirabolicBlock_entry₁₂, Matrix.of_apply]
  have hs (i : Fin n) : i.castSucc ≠ i.succ := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
  simp [hs]

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- The last-column character is the existing additive character of its
last coordinate. -/
theorem upperUnipotentWhittakerCharacter_column (b : Fin (n + 1) → Fv) :
    (upperUnipotentWhittakerCharacter v (n + 2)
      (mirabolicColumnUnipotent (n + 1) Fv (Multiplicative.ofAdd b))).val =
      (Place.fin v).psi (b (Fin.last n)) := by
  rw [upperUnipotentWhittakerCharacter_apply, globalSimpleRootSum_mirabolicColumn]

/-- Under the standard Levi embedding the characters at consecutive ranks agree. -/
theorem upperUnipotentWhittakerCharacter_levi_succ (u : Gn.N (n + 1) Fv) :
    (upperUnipotentWhittakerCharacter v (n + 2) (mirabolicLeviUnipotent (n + 1) Fv u)).val =
      (upperUnipotentWhittakerCharacter v (n + 1) u).val := by
  simp only [upperUnipotentWhittakerCharacter_apply, globalSimpleRootSum_mirabolicLevi]

theorem upperUnipotentWhittakerCharacter_levi (u : Gn.N n Fv) :
    (upperUnipotentWhittakerCharacter v (n + 1) (mirabolicLeviUnipotent n Fv u)).val =
      (upperUnipotentWhittakerCharacter v n u).val := by
  cases n with
  | zero => simp only [upperUnipotentWhittakerCharacter_apply, globalSimpleRootSum_mirabolicLevi]
  | succ n => exact upperUnipotentWhittakerCharacter_levi_succ v u

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
