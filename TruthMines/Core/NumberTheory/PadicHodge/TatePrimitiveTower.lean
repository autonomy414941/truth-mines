module

public import TruthMines.Core.NumberTheory.PadicHodge.TateIntegralScalars
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Compatible primitive roots of unity in a separable closure

For every prime different from the characteristic, the actual inverse
limit of roots of unity admits a compatible system of primitive roots.
The finite-level scalar coordinates relative to this system are unique.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic
open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] [IsSepClosed L]
variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : L) ≠ 0)

/-- The unit underlying a point at a finite root-of-unity level. -/
abbrev tateStageUnit (n : ℕ) (x : tateStages K L ℓ n) : Lˣ :=
  (show rootsOfUnity (ℓ^n) L from x).val

omit [IsGalois K L] in
include hℓ in
theorem exists_primitive_seed :
    ∃ x : tateStages K L ℓ 1, IsPrimitiveRoot (tateStageUnit K L ℓ 1 x) ℓ := by
  let : NeZero (ℓ : L) := ⟨hℓ⟩
  have : HasEnoughRootsOfUnity L ℓ := by
    simpa using (IsSepClosed.hasEnoughRootsOfUnity_pow L ℓ 1)
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L ℓ
  let u := (hζ.isUnit (Fact.out : ℓ.Prime).ne_zero).unit
  have hu : IsPrimitiveRoot u ℓ := hζ.isUnit_unit (Fact.out : ℓ.Prime).ne_zero
  exact ⟨⟨u, by simpa [pow_one] using hu.pow_eq_one⟩, hu⟩

/-- A sequence starting at a primitive root at level one, and choosing
compatible lifts through the surjective power maps. -/
def primitiveTail : (n : ℕ) → tateStages K L ℓ (n+1)
  | 0 => (exists_primitive_seed K L ℓ hℓ).choose
  | n+1 => (tateTransition_surjective K L ℓ hℓ (n+1) (primitiveTail n)).choose

omit [IsGalois K L] in
theorem primitiveTail_transition (n : ℕ) :
    (tateTransition K L ℓ (n+1)).hom (primitiveTail K L ℓ hℓ (n+1)) =
      primitiveTail K L ℓ hℓ n :=
  (tateTransition_surjective K L ℓ hℓ (n+1) (primitiveTail K L ℓ hℓ n)).choose_spec

omit [IsGalois K L] in
theorem primitiveTail_isPrimitive (n : ℕ) :
    IsPrimitiveRoot (tateStageUnit K L ℓ (n+1) (primitiveTail K L ℓ hℓ n)) (ℓ^(n+1)) := by
  induction n with
  | zero => simpa [primitiveTail] using (exists_primitive_seed K L ℓ hℓ).choose_spec
  | succ n ih =>
      let u := tateStageUnit K L ℓ (n+1+1) (primitiveTail K L ℓ hℓ (n+1))
      have hu : u^ℓ = tateStageUnit K L ℓ (n+1) (primitiveTail K L ℓ hℓ n) := by
        rw [← primitiveTail_transition K L ℓ hℓ n]
        exact (tateTransition_apply K L ℓ (n+1) _).symm
      have hnot : u ^ ℓ^(n+1) ≠ 1 := by
        rw [pow_succ', pow_mul, hu]
        exact ih.pow_ne_one_of_pos_of_lt
          (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
          (by rw [pow_succ]; simpa only [Nat.mul_one] using
            (Nat.mul_lt_mul_of_pos_left (Fact.out : ℓ.Prime).one_lt
              (pow_pos (Fact.out : ℓ.Prime).pos n)))
      have hp : u ^ ℓ^(n+1+1) = 1 :=
        (show rootsOfUnity (ℓ^(n+1+1)) L from primitiveTail K L ℓ hℓ (n+1)).prop
      rw [← orderOf_eq_prime_pow hnot hp]
      exact IsPrimitiveRoot.orderOf u

/-- A compatible primitive tower in the genuine topological Tate module. -/
def primitiveTateTower : integralTateModule K L ℓ :=
  ⟨(fun n => match n with
    | 0 => 0
    | n+1 => primitiveTail K L ℓ hℓ n), by
      intro n
      cases n with
      | zero => change (tateTransition K L ℓ 0).hom _ = (0 : tateStages K L ℓ 0)
                apply Subtype.ext
                change tateStageUnit K L ℓ 0
                  ((tateTransition K L ℓ 0).hom (primitiveTail K L ℓ hℓ 0)) = 1
                simpa using (show rootsOfUnity (ℓ^0) L from
                  (tateTransition K L ℓ 0).hom (primitiveTail K L ℓ hℓ 0)).prop
      | succ n => exact primitiveTail_transition K L ℓ hℓ n⟩

omit [IsGalois K L] in
/-- Every coordinate of the compatible tower is primitive, including the
trivial initial coordinate. -/
theorem primitiveTateTower_primitive (n : ℕ) :
    IsPrimitiveRoot (tateStageUnit K L ℓ n ((primitiveTateTower K L ℓ hℓ).val n)) (ℓ^n) := by
  cases n with
  | zero => exact IsPrimitiveRoot.one
  | succ n => exact primitiveTail_isPrimitive K L ℓ hℓ n

omit [IsGalois K L] [IsSepClosed L] in
/-- The scalar action on a finite coordinate is the actual power of its
root of unity by the finite reduction of the adic integer. -/
theorem tateStageUnit_smul (a : ℤ_[ℓ]) (x : integralTateModule K L ℓ) (n : ℕ) :
    tateStageUnit K L ℓ n ((a • x).val n) =
      tateStageUnit K L ℓ n (x.val n) ^ (PadicInt.toZModPow n a).val := by
  let M := fun j => (discreteTopRep (tateStages K L ℓ j) : Type)
  let : Fact (∀ n (x : M n), (ℓ^n : ℕ) • x = 0) := ⟨tateStage_annihilated K L ℓ⟩
  let : Module ℤ_[ℓ] (M n) := adicStageModule ℓ M n
  change tateStageUnit K L ℓ n (a • x.val n) = _
  rw [adicStage_smul_nsmul ℓ M n]
  rfl

/-- Each finite coordinate is a unique power of the chosen primitive
tower, with the exponent viewed in its actual residue ring. -/
theorem existsUnique_tateResidue (x : integralTateModule K L ℓ) (n : ℕ) :
    ∃! r : ZMod (ℓ^n), tateStageUnit K L ℓ n ((primitiveTateTower K L ℓ hℓ).val n)^r.val =
      tateStageUnit K L ℓ n (x.val n) := by
  let : NeZero (ℓ^n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let h := primitiveTateTower_primitive K L ℓ hℓ n
  obtain ⟨i,hi,he⟩ := h.eq_pow_of_mem_rootsOfUnity
    (show rootsOfUnity (ℓ^n) L from x.val n).prop
  refine ⟨(i : ZMod (ℓ^n)), ?_, ?_⟩
  · change tateStageUnit K L ℓ n ((primitiveTateTower K L ℓ hℓ).val n) ^
      (i : ZMod (ℓ^n)).val = tateStageUnit K L ℓ n (x.val n)
    rw [ZMod.val_natCast_of_lt hi]
    exact he
  ·
    intro r hr
    apply ZMod.val_injective
    rw [ZMod.val_natCast_of_lt hi]
    exact h.pow_inj (ZMod.val_lt r) hi (hr.trans he.symm)

/-- Coordinates relative to the chosen primitive tower. -/
def tateResidue (x : integralTateModule K L ℓ) (n : ℕ) : ZMod (ℓ^n) :=
  (existsUnique_tateResidue K L ℓ hℓ x n).exists.choose

theorem tateResidue_spec (x : integralTateModule K L ℓ) (n : ℕ) :
    tateStageUnit K L ℓ n ((primitiveTateTower K L ℓ hℓ).val n) ^
      (tateResidue K L ℓ hℓ x n).val = tateStageUnit K L ℓ n (x.val n) :=
  (existsUnique_tateResidue K L ℓ hℓ x n).exists.choose_spec

theorem tateResidue_unique (x : integralTateModule K L ℓ) (n : ℕ) (r : ZMod (ℓ^n))
    (hr : tateStageUnit K L ℓ n ((primitiveTateTower K L ℓ hℓ).val n)^r.val =
      tateStageUnit K L ℓ n (x.val n)) : r = tateResidue K L ℓ hℓ x n :=
  (existsUnique_tateResidue K L ℓ hℓ x n).unique hr (tateResidue_spec K L ℓ hℓ x n)

theorem tateResidue_step (x : integralTateModule K L ℓ) (n : ℕ) :
    ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ^n))
      (tateResidue K L ℓ hℓ x (n+1)) = tateResidue K L ℓ hℓ x n := by
  let : NeZero (ℓ^(n+1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  let a := tateResidue K L ℓ hℓ x (n+1)
  let e := primitiveTateTower K L ℓ hℓ
  have ht (v : integralTateModule K L ℓ) :
      tateStageUnit K L ℓ (n+1) (v.val (n+1))^ℓ =
        tateStageUnit K L ℓ n (v.val n) := by
    rw [← v.prop n]
    exact (tateTransition_apply K L ℓ n _).symm
  have hp : tateStageUnit K L ℓ n (e.val n)^a.val = tateStageUnit K L ℓ n (x.val n) := by
    have h := congrArg (· ^ ℓ) (tateResidue_spec K L ℓ hℓ x (n+1))
    change (tateStageUnit K L ℓ (n+1) (e.val (n+1))^a.val)^ℓ =
      (tateStageUnit K L ℓ (n+1) (x.val (n+1)))^ℓ at h
    rw [← pow_mul, Nat.mul_comm a.val ℓ, pow_mul, ht e, ht x] at h
    exact h
  apply tateResidue_unique K L ℓ hℓ x n
  change tateStageUnit K L ℓ n (e.val n)^
    (ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ n)) (ZMod (ℓ^n)) a).val = _
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast,
    (primitiveTateTower_primitive K L ℓ hℓ n).eq_orderOf]
  rw [pow_mod_orderOf]
  exact hp

/-- The coordinates are compatible under all finite reductions. -/
theorem tateResidue_compatible (x : integralTateModule K L ℓ) (m n : ℕ) (h : m ≤ n) :
    ZMod.castHom (pow_dvd_pow ℓ h) (ZMod (ℓ^m))
      (tateResidue K L ℓ hℓ x n) = tateResidue K L ℓ hℓ x m := by
  induction h with
  | refl => simp
  | @step n h ih =>
      rw [← ZMod.castHom_comp (pow_dvd_pow ℓ h) (pow_dvd_pow ℓ (Nat.le_succ n)),
        RingHom.comp_apply, tateResidue_step, ih]

/-- Powering the primitive tower by an adic integer has precisely the
integer's finite residue coordinates. -/
theorem tateResidue_smul_primitive (a : ℤ_[ℓ]) (n : ℕ) :
    tateResidue K L ℓ hℓ (a • primitiveTateTower K L ℓ hℓ) n =
      PadicInt.toZModPow n a := by
  symm
  apply tateResidue_unique K L ℓ hℓ
  exact (tateStageUnit_smul K L ℓ a (primitiveTateTower K L ℓ hℓ) n).symm

/-- A compatible root tower is determined by all its finite scalar
coordinates. -/
theorem tateResidue_injective : Function.Injective (fun x : integralTateModule K L ℓ =>
    tateResidue K L ℓ hℓ x) := by
  intro x y h
  apply Subtype.ext
  funext n
  apply Subtype.ext
  change tateStageUnit K L ℓ n (x.val n) = tateStageUnit K L ℓ n (y.val n)
  have hn : tateResidue K L ℓ hℓ x n = tateResidue K L ℓ hℓ y n := congrFun h n
  rw [← tateResidue_spec K L ℓ hℓ x, ← tateResidue_spec K L ℓ hℓ y, hn]

end TruthMines.Core.NumberTheory.PadicHodge
