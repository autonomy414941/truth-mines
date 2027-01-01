module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.WeaklyEtaleSequential
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.KummerSheaf
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The genuine affine cover adjoining all compatible roots of a unit

Adjoin the successive powers of a root of an invertible element via the
existing standard étale Kummer algebra. The transitions send a root to
the actual prime power of the later root. The actual algebra colimit
is weakly étale, and its affine spectrum is surjective because the
compatible roots exist in an algebraic closure of each residue field.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry Polynomial TensorProduct

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Tower

variable (R : Type u) [CommRing R]
variable (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : R)) (a : Rˣ)

/-- The real finite standard étale Kummer stage at a power of the
coefficient prime. -/
def rootTowerStage (n : ℕ) : StandardEtalePair R :=
  kummerStandardEtalePair R (l^n) (by simpa only [Nat.cast_pow] using hu.pow n)
    a (pow_pos hl n)

local notation "P" => rootTowerStage R l hl hu a
abbrev rootTowerStageRing (n : ℕ) : Type u := (P n).Ring
local notation "B" => rootTowerStageRing R l hl hu a

theorem rootTowerStage_pow (n : ℕ) :
    (P n).X ^ l^n = algebraMap R (B n) (a : R) :=
  kummerStandardEtalePair_X_pow R _ _ a _

/-- True transition of the affine Kummer algebra tower. -/
def rootTowerTransition (m n : ℕ) (h : m ≤ n) : B m →ₐ[R] B n :=
  (P m).lift ((P n).X ^ l^(n-m)) (by
    constructor
    · change aeval ((P n).X ^ l^(n-m)) (X^(l^m)-C (a : R)) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, ← pow_mul, ← pow_add,
        Nat.sub_add_cancel h, rootTowerStage_pow]
    · change IsUnit (aeval ((P n).X ^ l^(n-m)) (1 : R[X]))
      simp)

@[simp]
theorem rootTowerTransition_X (m n : ℕ) (h : m ≤ n) :
    rootTowerTransition R l hl hu a m n h (P m).X = (P n).X ^ l^(n-m) :=
  (P m).lift_X _ _

instance rootTower_directed :
    DirectedSystem B (rootTowerTransition R l hl hu a · · ·) where
  map_self := by
    intro i x
    have e : rootTowerTransition R l hl hu a i i le_rfl = AlgHom.id R (B i) :=
      (P i).hom_ext (by simp)
    rw [e]
    rfl
  map_map := by
    intro k j i hij hjk x
    have e : (rootTowerTransition R l hl hu a j k hjk).comp
        (rootTowerTransition R l hl hu a i j hij) =
        rootTowerTransition R l hl hu a i k (le_trans hij hjk) := by
      apply (P i).hom_ext
      simp only [AlgHom.comp_apply, rootTowerTransition_X, map_pow, ← pow_mul, ← pow_add]
      have ee : (k-j)+(j-i)=k-i := by omega
      rw [ee]
    exact congrArg (fun g : B i →ₐ[R] B k => g x) e

/-- The actual direct limit adjoining all compatible roots. -/
abbrev affineRootTowerAlgebra : Type u :=
  DirectLimit B (rootTowerTransition R l hl hu a)

local notation "D" => affineRootTowerAlgebra R l hl hu a

/-- The genuine map of each finite root algebra into the limit. -/
abbrev rootTowerInclusion (n : ℕ) : B n →ₐ[R] D :=
  DirectLimit.Algebra.of B (rootTowerTransition R l hl hu a) n

/-- The algebraic unit at each stage, mapped to the actual limit. -/
def affineRootTowerUnit (n : ℕ) : Dˣ :=
  Units.map (rootTowerInclusion R l hl hu a n).toMonoidHom
    (isUnit_kummerStandardEtalePair_X R _ _ a _).unit

@[simp]
theorem affineRootTowerUnit_val (n : ℕ) :
    (affineRootTowerUnit R l hl hu a n : D) =
      rootTowerInclusion R l hl hu a n (P n).X := rfl

/-- Every transition of the actual compatible root sequence is the
specified power, not just a chosen system of unrelated roots. -/
theorem affineRootTowerUnit_power (m n : ℕ) (h : m ≤ n) :
    affineRootTowerUnit R l hl hu a n ^ l^(n-m) =
      affineRootTowerUnit R l hl hu a m := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, affineRootTowerUnit_val, affineRootTowerUnit_val,
    ← map_pow, ← rootTowerTransition_X R l hl hu a m n h]
  exact DirectLimit.Algebra.of_f (G := B) (f := rootTowerTransition R l hl hu a) h (P m).X

theorem affineRootTowerUnit_initial :
    affineRootTowerUnit R l hl hu a 0 = Units.map (algebraMap R D).toMonoidHom a := by
  apply Units.ext
  rw [affineRootTowerUnit_val]
  have h : (P 0).X = algebraMap R (B 0) (a : R) := by
    have eq := rootTowerStage_pow R l hl hu a 0
    change (P 0).X ^ l^0 = algebraMap R (B 0) (a : R) at eq
    simpa only [pow_zero, pow_one] using eq
  rw [h]
  exact (rootTowerInclusion R l hl hu a 0).commutes (a : R)

/-- The actual limit algebra is weakly étale by the sequential
ind-étale theorem. -/
theorem affineRootTower_weaklyEtale : Algebra.WeaklyEtale R D := by
  let _ : ∀ n, Algebra.Etale R (B n) := fun n =>
    inferInstanceAs (Algebra.Etale R (P n).Ring)
  exact weaklyEtale_sequential_of_etale (rootTowerTransition R l hl hu a)

/-- The genuine affine root cover is weakly étale. -/
theorem affineRootTowerSpec_weaklyEtale :
    WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap R D))) := by
  let _ : Algebra.WeaklyEtale R D := affineRootTower_weaklyEtale R l hl hu a
  exact weaklyEtale_spec_of_algebra R D

end Tower

section ChosenRoots

variable {C : Type u} [Field C] [IsAlgClosed C]
variable (l : ℕ) (hl : 0 < l) (a : C)

/-- A system of compatible roots in an algebraically closed field.
The initial value is the prescribed element, not a primitive-root
tower or a restriction on the residue field. -/
def chosenPowerRoots : ℕ → C
  | 0 => a
  | n+1 => (IsAlgClosed.exists_pow_nat_eq (chosenPowerRoots n) hl).choose

theorem chosenPowerRoots_step (n : ℕ) :
    chosenPowerRoots l hl a (n+1)^l = chosenPowerRoots l hl a n :=
  (IsAlgClosed.exists_pow_nat_eq (chosenPowerRoots l hl a n) hl).choose_spec

theorem chosenPowerRoots_power (m n : ℕ) (h : m ≤ n) :
    chosenPowerRoots l hl a n ^ l^(n-m) = chosenPowerRoots l hl a m := by
  induction h with
  | refl => simp
  | @step n h ih =>
      rw [Nat.succ_sub h, pow_succ', pow_mul, chosenPowerRoots_step, ih]

end ChosenRoots

section Cover

variable (R : Type u) [CommRing R] (l : ℕ) (hl : 0 < l) (hu : IsUnit (l : R)) (a : Rˣ)
local notation "P" => rootTowerStage R l hl hu a
local notation "B" => rootTowerStageRing R l hl hu a
local notation "D" => affineRootTowerAlgebra R l hl hu a

/-- The actual affine morphism adjoining the whole root tower is
surjective: over any prime construct a homomorphism from the limit
to an algebraic closure of its residue field. -/
theorem affineRootTowerSpec_surjective :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R D))) := by
  constructor
  intro p
  let κ := p.asIdeal.ResidueField
  let C := AlgebraicClosure κ
  let v := chosenPowerRoots l hl (algebraMap R C (a : R))
  have hv (n : ℕ) : v n ^ l^n = algebraMap R C (a : R) := by
    simpa only [Nat.sub_zero, chosenPowerRoots, v] using
      chosenPowerRoots_power l hl (algebraMap R C (a : R)) 0 n (Nat.zero_le n)
  let ψ (n : ℕ) : B n →ₐ[R] C := (P n).lift (v n) (by
    constructor
    · change aeval (v n) (X^(l^n)-Polynomial.C (a : R)) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, hv, sub_self]
    · change IsUnit (aeval (v n) (1 : R[X]))
      simp)
  have hψ (m n : ℕ) (h : m ≤ n) (z : B m) :
      ψ n (rootTowerTransition R l hl hu a m n h z) = ψ m z := by
    have e : (ψ n).comp (rootTowerTransition R l hl hu a m n h) = ψ m :=
      (P m).hom_ext (by
        change ψ n (rootTowerTransition R l hl hu a m n h (P m).X) = _
        rw [rootTowerTransition_X, map_pow]
        change (P n).lift (v n) _ (P n).X ^ l^(n-m) =
          (P m).lift (v m) _ (P m).X
        rw [StandardEtalePair.lift_X, StandardEtalePair.lift_X]
        exact chosenPowerRoots_power l hl (algebraMap R C (a : R)) m n h)
    exact congrArg (fun f : B m →ₐ[R] C => f z) e
  let ψlim : D →ₐ[R] C :=
    DirectLimit.Algebra.lift B (rootTowerTransition R l hl hu a) C ψ hψ
  let θ : κ ⊗[R] D →ₐ[R] C :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R κ C) ψlim (fun _ _ => Commute.all _ _)
  let _ : Nontrivial (κ ⊗[R] D) := θ.toRingHom.domain_nontrivial
  exact (PrimeSpectrum.nontrivial_iff_mem_rangeComap p).mp inferInstance

end Cover

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
