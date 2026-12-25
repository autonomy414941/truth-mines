module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Native primitive-conductor indexing

Shared conductor/cofactor indexing for the pre-sifted large sieve and the
Bombieri conductor mean. The positive-level primitive index is injectively
induced; every native character is recovered by induction of its own
primitive character.
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve

open DirichletCharacter

/-- Induce the character from its conductor to the conductor times cofactor. -/
noncomputable def liftIndex (i : Σ q : ℕ, Σ _ : ℕ, DirichletCharacter ℂ q) :
    Σ m : ℕ, DirichletCharacter ℂ m :=
  ⟨i.1 * i.2.1, i.2.2.changeLevel (dvd_mul_right _ _)⟩

/-- Native induction is injective on indices with positive conductor and
cofactor and primitive character. -/
theorem liftIndex_injOn_primitive :
    Set.InjOn liftIndex {i | 0 < i.1 ∧ 0 < i.2.1 ∧ i.2.2.IsPrimitive} := by
  rintro ⟨q,r,χ⟩ hx ⟨q',r',χ'⟩ hy h
  have hq0 : q ≠ 0 := hx.1.ne'
  have hq'0 : q' ≠ 0 := hy.1.ne'
  have hr0 : r ≠ 0 := hx.2.1.ne'
  have hr'0 : r' ≠ 0 := hy.2.1.ne'
  have : NeZero (q*r) := ⟨mul_ne_zero hq0 hr0⟩
  have : NeZero (q'*r') := ⟨mul_ne_zero hq'0 hr'0⟩
  have hqχ : (χ.changeLevel (dvd_mul_right q r)).conductor = q := by
    rw [conductor_changeLevel]
    exact hx.2.2
  have hqχ' : (χ'.changeLevel (dvd_mul_right q' r')).conductor = q' := by
    rw [conductor_changeLevel]
    exact hy.2.2
  have hcon := congrArg (fun y : Σ m : ℕ, DirichletCharacter ℂ m => y.2.conductor) h
  dsimp [liftIndex] at hcon
  have hqq : q = q' := hqχ.symm.trans (hcon.trans hqχ')
  subst q'
  have hlev := congrArg Sigma.fst h
  change q*r = q*r' at hlev
  have hrr : r = r' := mul_left_cancel₀ hq0 hlev
  subst r'
  have hchar : χ.changeLevel (dvd_mul_right q r) = χ'.changeLevel (dvd_mul_right q r) := by
    have hh := (Sigma.mk.inj_iff.mp h).2
    exact eq_of_heq hh
  have he := changeLevel_injective (dvd_mul_right q r) hchar
  subst χ'
  rfl

/-- The conductor/cofactor index of the actual native primitive character. -/
noncomputable def primitiveIndex {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Σ r : ℕ, Σ _ : ℕ, DirichletCharacter ℂ r :=
  ⟨χ.conductor, q/χ.conductor, χ.primitiveCharacter⟩

private theorem changeLevel_heq {r m n : ℕ} (h : m=n) (χ : DirichletCharacter ℂ r)
    (hm : r∣m) (hn : r∣n) :
    HEq (χ.changeLevel hm) (χ.changeLevel hn) := by
  subst n
  rfl

/-- Induction of the primitive index recovers the original native character. -/
theorem liftIndex_primitiveIndex {q : ℕ} (χ : DirichletCharacter ℂ q) :
    liftIndex (primitiveIndex χ) = (⟨q,χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) := by
  unfold liftIndex primitiveIndex
  have h := Nat.mul_div_cancel' χ.conductor_dvd_level
  refine Sigma.ext h ?_
  exact (changeLevel_heq h χ.primitiveCharacter _ χ.conductor_dvd_level).trans
    (heq_of_eq χ.changeLevel_primitiveCharacter)

/-- The primitive conductor, cofactor and primitive character uniquely encode
the original character at a fixed modulus. -/
theorem primitiveIndex_injective (q : ℕ) :
    Function.Injective (primitiveIndex (q:=q)) := by
  intro χ ψ h
  have he := congrArg liftIndex h
  rw [liftIndex_primitiveIndex,liftIndex_primitiveIndex] at he
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
