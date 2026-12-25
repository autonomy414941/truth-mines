module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.CycleNorm
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.MatrixFixed

/-!
# Lang surjectivity for GL over the algebraic closure of a finite field

A matrix has a finite coefficient period.  Its first Frobenius product
lies in the corresponding finite general linear group, so a larger
period has product one.  Apply matrix Hilbert 90 in that genuine
finite field and embed the solution back.  This discharges both Lang
inputs of the Shintani norm correspondence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {k L E : Type*} [Field k] [Fintype k] [Field L] [Field E]
variable [Algebra k L] [Algebra k E] [Algebra.IsAlgebraic k L] [Algebra.IsAlgebraic k E]

private theorem map_glFrob_pow (n : ℕ) (e : L →+* E) (t : ℕ) (A : GeneralLinearGroup (Fin n) L) :
    GeneralLinearGroup.map e ((glFrobenius k L n ^ t) A) =
      (glFrobenius k E n ^ t) (GeneralLinearGroup.map e A) := by
  induction t with
  | zero => rfl
  | succ t ht =>
    simp only [pow_succ', MulAut.mul_apply, map_glFrobenius, ht]

/-- Coefficient embeddings preserve the ordered Frobenius product. -/
theorem map_twistedNorm_glFrobenius (n : ℕ) (e : L →+* E) (t : ℕ) (A : GeneralLinearGroup (Fin n) L) :
    GeneralLinearGroup.map e (twistedNorm (glFrobenius k L n) t A) =
      twistedNorm (glFrobenius k E n) t (GeneralLinearGroup.map e A) := by
  induction t with
  | zero => simp [twistedNorm]
  | succ t ht =>
    rw [twistedNorm, twistedNorm, map_mul, ht, map_glFrob_pow]

variable [IsAlgClosed E]

/-- Lang's theorem for the actual general linear group over an algebraic
closure of any finite field. -/
theorem lang_surjective_glFrobenius (n : ℕ) (A : GeneralLinearGroup (Fin n) E) :
    ∃ a : GeneralLinearGroup (Fin n) E, glFrobenius k E n a = a * A := by
  classical
  let g := glFrobenius k E n
  obtain ⟨s, hs, hEntries⟩ :=
    exists_common_frob_period k E (fun i : Fin n × Fin n ↦ A i.1 i.2)
  have hAs : (g ^ s) A = A := by
    apply Units.ext
    ext i j
    change (glFrobenius k E n ^ s) A i j = A i j
    rw [glFrobenius, glCoefficients_pow_entry]
    exact hEntries (i, j)
  let D := twistedNorm g s A
  have hD : (g ^ s) D = D := twistedNorm_fixed g A s s hAs
  let S := frobFixedField k E s
  let : Finite S := finite_frobFixedField k E s hs
  let : Fintype (GeneralLinearGroup (Fin n) S) := Fintype.ofFinite _
  let es := matrixFixedGroupEquiv k E n s
  let D₀ := es.symm ⟨D, hD⟩
  let t := Fintype.card (GeneralLinearGroup (Fin n) S)
  have ht : 0 < t := Fintype.card_pos
  have hD₀ : GeneralLinearGroup.map (algebraMap S E) D₀ = D :=
    (matrixFixedGroupEquiv_apply k E n s D₀).symm.trans
      (congrArg Subtype.val (es.apply_symm_apply ⟨D, hD⟩))
  have hDt : D ^ t = 1 := by
    rw [← hD₀, ← map_pow, show D₀ ^ t = 1 from pow_card_eq_one, map_one]
  let m := s * t
  have hm : 0 < m := Nat.mul_pos hs ht
  have hAm : (g ^ m) A = A := by
    change (g ^ (s * t)) A = A
    rw [pow_mul]
    exact apply_pow_of_fixed (g ^ s) hAs t
  have hN : twistedNorm g m A = 1 :=
    (twistedNorm_mul_of_period g A s t hAs).trans hDt
  let T := frobFixedField k E m
  let : Finite T := finite_frobFixedField k E m hm
  have hd : Module.finrank k T = m := finrank_frobFixedField k E m hm
  let em := matrixFixedGroupEquiv k E n m
  let A₀ := em.symm ⟨A, hAm⟩
  let I : GeneralLinearGroup (Fin n) T →* GeneralLinearGroup (Fin n) E :=
    GeneralLinearGroup.map (algebraMap T E)
  have hI : I A₀ = A :=
    (matrixFixedGroupEquiv_apply k E n m A₀).symm.trans
      (congrArg Subtype.val (em.apply_symm_apply ⟨A, hAm⟩))
  have hN₀ : twistedNorm (glFrobenius k T n) (Module.finrank k T) A₀ = 1 := by
    rw [hd]
    have hi : Function.Injective I := Units.map_injective (Matrix.map_injective (algebraMap T E).injective)
    apply hi
    change GeneralLinearGroup.map (algebraMap T E) _ = GeneralLinearGroup.map (algebraMap T E) 1
    rw [map_twistedNorm_glFrobenius, hI, hN, map_one]
  obtain ⟨a₀, ha₀⟩ := finiteField_matrix_hilbert90 n A₀ hN₀
  refine ⟨I a₀, ?_⟩
  change glFrobenius k E n (GeneralLinearGroup.map (algebraMap T E) a₀) = I a₀ * A
  rw [← map_glFrobenius, ha₀, map_mul, hI]

/-- Arithmetic Frobenius relative to the actual degree-`m` fixed field
is the `m`-th power of arithmetic Frobenius over the base. -/
theorem glFrobenius_fixedField_eq_pow (n m : ℕ) (hm : 0 < m) :
    let T := frobFixedField k E m
    letI : Finite T := finite_frobFixedField k E m hm
    letI : Fintype T := Fintype.ofFinite _
    glFrobenius T E n = glFrobenius k E n ^ m := by
  let T := frobFixedField k E m
  let : Finite T := finite_frobFixedField k E m hm
  let : Fintype T := Fintype.ofFinite _
  change glFrobenius T E n = glFrobenius k E n ^ m
  have hc : Fintype.card T = Fintype.card k ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact card_frobFixedField k E m hm
  ext x : 1
  apply Units.ext
  ext i j
  rw [glFrobenius, glCoefficients_entry, glFrobenius, glCoefficients_pow_entry,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hc]

/-- The right Lang equation for the extension Frobenius, obtained from
Lang over its actual finite fixed field. -/
theorem right_lang_surjective_glFrobenius_pow (n m : ℕ) (hm : 0 < m)
    (Y : GeneralLinearGroup (Fin n) E) :
    ∃ a : GeneralLinearGroup (Fin n) E, (glFrobenius k E n ^ m) a = Y * a := by
  let T := frobFixedField k E m
  let : Finite T := finite_frobFixedField k E m hm
  let : Fintype T := Fintype.ofFinite _
  have hf : glFrobenius T E n = glFrobenius k E n ^ m := glFrobenius_fixedField_eq_pow n m hm
  obtain ⟨b, hb⟩ := lang_surjective_glFrobenius (k := T) n Y⁻¹
  refine ⟨b⁻¹, ?_⟩
  rw [← hf, map_inv, hb, _root_.mul_inv_rev, inv_inv]

/-- Shintani's norm equivalence for the genuine residue-field general
linear group. Both Lang equations have been discharged. -/
def glNormEquiv (n m : ℕ) (hm : 0 < m) :
    Quotient (twistedSetoid (glFrobenius k E n) m) ≃
      ConjClasses (fixedGroup (glFrobenius k E n)) :=
  normEquivOfLang (glFrobenius k E n) m
    (lang_surjective_glFrobenius (k := k) n)
    (right_lang_surjective_glFrobenius_pow (k := k) n m hm)

end TruthMines.Core.NumberTheory.Automorphic.Shintani
