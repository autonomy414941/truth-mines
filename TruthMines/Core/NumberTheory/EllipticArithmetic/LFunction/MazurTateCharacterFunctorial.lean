module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.MazurTateBirch
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.MazurTateConductorNorms
import Mathlib.GroupTheory.Coset.Basic

/-!
# Character evaluation of Mazur–Tate conductor projections and transfers

Evaluation commutes with conductor projection by pullback of a character.
A transfer evaluated at a pulled-back character multiplies the lower
value by the kernel size. A character not descending through the same
map kills the transfer, by multiplication by a kernel element at which
the character is not one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate

@[simp] theorem complexCharacterEvaluation_single {q : ℕ}
    (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) (a : ℂ) :
    complexCharacterEvaluation ψ (MonoidAlgebra.single u a) = a * ψ (u : ZMod q) := by
  simp only [complexCharacterEvaluation, MonoidAlgebra.lift_single, smul_eq_mul,
    MonoidHom.comp_apply, Units.coeHom_apply, MulChar.coe_toMonoidHom]

/-- Conductor projection is adjoint to inflating a finite character. -/
theorem complexCharacterEvaluation_projectConductor {m M : ℕ} (h : m ∣ M)
    (ψ : DirichletCharacter ℂ m) (x : MonoidAlgebra ℂ (ZMod M)ˣ) :
    complexCharacterEvaluation ψ (projectConductor ℂ h x) =
      complexCharacterEvaluation (DirichletCharacter.changeLevel h ψ) x := by
  change complexCharacterEvaluation ψ
      (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (reduceConductor h) x) =
    complexCharacterEvaluation (DirichletCharacter.changeLevel h ψ) x
  induction x using MonoidAlgebra.induction_on with
  | of u =>
    change complexCharacterEvaluation ψ
        (MonoidAlgebra.mapDomain (reduceConductor h) (MonoidAlgebra.single u 1)) =
      complexCharacterEvaluation (DirichletCharacter.changeLevel h ψ) (MonoidAlgebra.single u 1)
    rw [MonoidAlgebra.mapDomain_single, complexCharacterEvaluation_single,
      complexCharacterEvaluation_single, one_mul, one_mul]
    exact (DirichletCharacter.changeLevel_eq_cast_of_dvd ψ h u).symm
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- Projecting a transfer is multiplication by the size of the conductor kernel. -/
theorem projectConductor_transferConductor {m M : ℕ} [NeZero M] (h : m ∣ M)
    (x : MonoidAlgebra ℂ (ZMod m)ˣ) :
    projectConductor ℂ h (transferConductor ℂ h x) =
      (Nat.card (reduceConductor h).ker : ℂ) • x := by
  have : NeZero m :=
    ⟨fun hm ↦ NeZero.ne M (Nat.eq_zero_of_zero_dvd (hm ▸ h))⟩
  classical
  ext u
  rw [projectConductor_coeff, MonoidAlgebra.coeff_smul_apply]
  simp only [transferConductor_coeff]
  have hconst (v : {v : (ZMod M)ˣ // reduceConductor h v = u}) :
      x.coeff (reduceConductor h v.val) = x.coeff u := congrArg _ v.property
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul, smul_eq_mul]
  have hsurj : Function.Surjective (reduceConductor h) := ZMod.unitsMap_surjective h
  let e : {v : (ZMod M)ˣ // reduceConductor h v = u} ≃ (reduceConductor h).ker :=
    MonoidHom.fiberEquivKerOfSurjective hsurj u
  rw [Fintype.card_congr e]

theorem complexCharacterEvaluation_transferConductor_changeLevel {m M : ℕ} [NeZero M]
    (h : m ∣ M) (ψ : DirichletCharacter ℂ m) (x : MonoidAlgebra ℂ (ZMod m)ˣ) :
    complexCharacterEvaluation (DirichletCharacter.changeLevel h ψ) (transferConductor ℂ h x) =
      (Nat.card (reduceConductor h).ker : ℂ) * complexCharacterEvaluation ψ x := by
  rw [← complexCharacterEvaluation_projectConductor, projectConductor_transferConductor, map_smul,
    smul_eq_mul]

/-- A character with conductor not dividing the lower modulus annihilates transfer. -/
theorem complexCharacterEvaluation_transferConductor_eq_zero_of_not_factorsThrough
    {m M : ℕ} [NeZero M] (h : m ∣ M) (ψ : DirichletCharacter ℂ M)
    (hn : ¬ψ.FactorsThrough m) (x : MonoidAlgebra ℂ (ZMod m)ˣ) :
    complexCharacterEvaluation ψ (transferConductor ℂ h x) = 0 := by
  classical
  have hnot : ¬ (reduceConductor h).ker ≤ ψ.toUnitHom.ker := by
    intro hk
    exact hn ((DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := ψ) h).mpr hk)
  obtain ⟨k, hk, hk'⟩ := Set.not_subset.mp hnot
  have hred : reduceConductor h k = 1 := hk
  have hvalue : ψ (k : ZMod M) ≠ 1 := by
    intro hval
    apply hk'
    exact Units.ext hval
  let F (u : (ZMod M)ˣ) := ψ (u : ZMod M) * x.coeff (reduceConductor h u)
  have hterm (u : (ZMod M)ˣ) : F (k * u) = ψ (k : ZMod M) * F u := by
    unfold F
    rw [map_mul (reduceConductor h), hred, one_mul, Units.val_mul, map_mul, mul_assoc]
  have hsum : ψ (k : ZMod M) * (∑ u, F u) = ∑ u, F u := by
    calc
      _ = ∑ u, ψ (k : ZMod M) * F u := Finset.mul_sum _ _ _
      _ = ∑ u, F (k * u) := Finset.sum_congr rfl fun u _ ↦ (hterm u).symm
      _ = _ := Equiv.sum_comp (Equiv.mulLeft k) F
  have hz : (ψ (k : ZMod M) - 1) * (∑ u, F u) = 0 := by
    rw [sub_mul, one_mul, hsum, sub_self]
  rw [complexCharacterEvaluation_eq_sum]
  simp only [transferConductor_coeff]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hvalue)

end TruthMines.Core.NumberTheory.EllipticArithmetic.MazurTate
