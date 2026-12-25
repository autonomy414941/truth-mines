/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.CiFiniteExtension
public import TruthMines.Core.FieldTheory.C1.RationalFunction
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Lang--Nagata, arbitrary finite transcendence degree. Nagata's
1957 Theorem 2a: an extension of a C_i field of transcendence
degree r is C_{i+r}. This includes the full Tsen--Lang dimension
theorem over algebraically closed fields. -/

@[expose] public noncomputable section

namespace TruthMines.Core.FieldTheory.C1

set_option backward.isDefEq.respectTransparency false
universe u
variable {K F : Type u} [Field K] [Field F] [Algebra K F]

/-- Field-property propagation along a finite algebraically independent
family, shared by the single-form and weighted-system proofs. -/
theorem property_adjoin_independent
    (P : (E : Type u) → [Field E] → ℕ → Prop)
    (iso : ∀ {E L : Type u} [Field E] [Field L] {j : ℕ}, P E j → (E ≃+* L) → P L j)
    (rat : ∀ {E : Type u} [Field E] {j : ℕ}, P E j → P (RatFunc E) (j+1))
    {i r : ℕ} (hK : P K i) (x : Fin r → F) (hx : AlgebraicIndependent K x) :
    P (IntermediateField.adjoin K (Set.range x)) (i+r) := by
  classical
  induction r with
  | zero =>
    have h : Set.range x = ∅ := by simp
    rw [h,IntermediateField.adjoin_empty,Nat.add_zero]
    exact iso hK (IntermediateField.botEquiv K F).symm.toRingEquiv
  | succ r ih =>
    let y : Fin r → F := x ∘ Fin.castSucc
    let a := x (Fin.last r)
    let S := IntermediateField.adjoin K (Set.range y)
    have hy : AlgebraicIndependent K y := hx.comp Fin.castSucc (Fin.castSucc_injective r)
    have hS : P S (i+r) := ih y hy
    have hn : Fin.last r ∉ Set.range (Fin.castSucc : Fin r → Fin (r+1)) := by
      rintro ⟨j,hj⟩
      have hh := congrArg Fin.val hj
      exact (Nat.ne_of_lt j.isLt) hh
    have ht0 := hx.transcendental_adjoin hn
    have hrange : x '' Set.range (Fin.castSucc : Fin r → Fin (r+1)) = Set.range y := by
      ext b
      constructor
      · rintro ⟨_,⟨j,rfl⟩,rfl⟩
        exact ⟨j,rfl⟩
      · rintro ⟨j,rfl⟩
        exact ⟨Fin.castSucc j,⟨j,rfl⟩,rfl⟩
    have ht : Transcendental S a := by
      apply IntermediateField.transcendental_adjoin_iff.mpr
      rw [hrange] at ht0
      exact ht0
    let T := IntermediateField.adjoin S ({a} : Set F)
    have hT : P T ((i+r)+1) :=
      iso (rat hS) (RatFunc.algEquivOfTranscendental a ht).toRingEquiv
    have hEq : T.restrictScalars K = IntermediateField.adjoin K (Set.range x) := by
      rw [IntermediateField.restrictScalars_adjoin_eq_sup]
      change IntermediateField.adjoin K (Set.range y) ⊔ IntermediateField.adjoin K {a} = _
      rw [← IntermediateField.adjoin_union]
      congr 1
      ext b
      constructor
      · rintro (⟨j,rfl⟩ | h)
        · exact ⟨Fin.castSucc j,rfl⟩
        · have hb : b = a := Set.mem_singleton_iff.mp h
          rw [hb]
          exact ⟨Fin.last r,rfl⟩
      · rintro ⟨j,rfl⟩
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact Or.inr rfl
        · exact Or.inl ⟨k,rfl⟩
    change P (T.restrictScalars K) ((i+r)+1) at hT
    rw [hEq] at hT
    exact hT

/-- Adjoining r genuine independent parameters raises diophantine
dimension by at most r. -/
theorem IsCiField.adjoin_independent {i r : ℕ} (hK : IsCiField K i)
    (x : Fin r → F) (hx : AlgebraicIndependent K x) :
    IsCiField (IntermediateField.adjoin K (Set.range x)) (i+r) :=
  property_adjoin_independent IsCiField (fun h e => h.of_ringEquiv e) (fun h => h.ratFunc) hK x hx

/-- Propagation of a field property with prescribed rational and
algebraic extension steps along an arbitrary finite-transcendence-degree
extension. This isolates the common actual transcendence-basis argument. -/
theorem property_of_trdeg
    (P : (E : Type u) → [Field E] → ℕ → Prop)
    (iso : ∀ {E L : Type u} [Field E] [Field L] {j : ℕ}, P E j → (E ≃+* L) → P L j)
    (rat : ∀ {E : Type u} [Field E] {j : ℕ}, P E j → P (RatFunc E) (j+1))
    (alg : ∀ {E L : Type u} [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L]
      {j : ℕ}, P E j → P L j)
    {i r : ℕ} (hK : P K i)
    (htr : Algebra.trdeg K F = r) : P F (i+r) := by
  classical
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K F
  have hcard : Cardinal.mk s = (r : Cardinal.{u}) := hs.cardinalMk_eq_trdeg.trans htr
  letI : Finite s := Cardinal.lt_aleph0_iff_finite.mp (hcard.symm ▸ Cardinal.natCast_lt_aleph0)
  letI := Fintype.ofFinite s
  have hsize : Fintype.card s = r := by
    rw [Cardinal.mk_fintype] at hcard
    exact_mod_cast hcard
  let e : Fin r ≃ s := (finCongr hsize.symm).trans (Fintype.equivFin s).symm
  let x : Fin r → F := fun j => (e j).val
  have hx : AlgebraicIndependent K x := hs.1.comp e e.injective
  have hr : Set.range x = s := by
    ext a
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).prop
    · intro ha
      exact ⟨e.symm ⟨a,ha⟩,congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)⟩
  let S := IntermediateField.adjoin K (Set.range x)
  letI : Algebra.IsAlgebraic S F := by
    change Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range x)) F
    rw [hr]
    -- The actual transcendence basis makes F algebraic over its generated field.
    have h := hs.isAlgebraic_field
    rw [Subtype.range_val] at h
    exact h
  have hS : P S (i+r) := property_adjoin_independent P iso rat hK x hx
  exact alg hS

/-- Nagata's theorem: for any field extension of finite
transcendence degree r, C_i implies C_{i+r}. No finite-generation
or separability assumption is needed. -/
theorem IsCiField.of_trdeg {i r : ℕ} (hK : IsCiField K i)
    (htr : Algebra.trdeg K F = r) : IsCiField F (i+r) :=
  property_of_trdeg IsCiField (fun h e => h.of_ringEquiv e) (fun h => h.ratFunc)
    (fun h => h.algebraicExtension) hK htr

/-- The full Tsen--Lang theorem over algebraically closed constants,
in arbitrary finite transcendence degree. -/
theorem isCiField_of_isAlgClosed_trdeg [IsAlgClosed K] {r : ℕ}
    (htr : Algebra.trdeg K F = r) : IsCiField F r := by
  simpa using (isCiField_zero_of_isAlgClosed (K := K)).of_trdeg htr

/-- Function fields over finite constants, in arbitrary finite
transcendence degree r, are C_{r+1}. -/
theorem isCiField_of_finite_trdeg [Finite K] {r : ℕ}
    (htr : Algebra.trdeg K F = r) : IsCiField F (r+1) := by
  simpa [Nat.add_comm] using (isCiField_one_of_finite (K := K)).of_trdeg htr

end TruthMines.Core.FieldTheory.C1
