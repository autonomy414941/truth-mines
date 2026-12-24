module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.GroupLayer
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Exact stabilizer transport in the Shintani correspondence

Here the conjugating element comes from the Lang equation. Conjugation
identifies the genuine twisted stabilizer and the ordinary centralizer
in the fixed groups, before taking any cardinalities.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {G : Type*} [Group G]

/-- The genuine twisted-conjugation left action. -/
@[instance_reducible] def frobTwistAction (F : MulAut G) : MulAction G G where
  smul u x := u * x * (F u)⁻¹
  one_smul x := by
    change (1 : G) * x * (F 1)⁻¹ = x
    simp
  mul_smul u v x := by
    change u * v * x * (F (u * v))⁻¹ = u * (v * x * (F v)⁻¹) * (F u)⁻¹
    rw [map_mul, _root_.mul_inv_rev]
    group

/-- Its actual action stabilizer is the fixed subgroup of the twisted
coefficient automorphism, in any group. -/
theorem stabilizer_frobTwistAction (F : MulAut G) (x : G) :
    @MulAction.stabilizer G G _ (frobTwistAction F) x = fixedGroup (MulAut.conj x * F) := by
  ext u
  change u * x * (F u)⁻¹ = x ↔ x * F u * x⁻¹ = u
  rw [mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  exact eq_comm

/-- Twisted stabilizer, viewed inside the full group. -/
def twistedCentralizer (F : MulAut G) (m : ℕ) (x : fixedGroup (F ^ m)) : Subgroup G :=
  fixedGroup (F ^ m) ⊓ ((MulAut.conj (x : G) * F).toMonoidHom.eqLocus (MonoidHom.id G))

/-- A full-period twisted stabilizer is the fixed group of the twisted automorphism. -/
theorem twistedCentralizer_of_period (F : MulAut G) (m : ℕ) (hF : F ^ m = 1)
    (x : fixedGroup (F ^ m)) :
    twistedCentralizer F m x = fixedGroup (MulAut.conj (x : G) * F) := by
  ext z
  change ((F ^ m) z = z ∧ _) ↔ _
  simp only [hF, MulAut.one_apply, true_and]
  rfl

/-- Membership in the full-period twisted centralizer is the usual
twisted commuting equation, in the actual group. -/
theorem mem_twistedCentralizer_iff_of_period (F : MulAut G) (m : ℕ) (hF : F ^ m = 1)
    (x : fixedGroup (F ^ m)) (g : G) :
    g ∈ twistedCentralizer F m x ↔ (x : G) * F g = g * x := by
  rw [twistedCentralizer_of_period F m hF]
  change (MulAut.conj (x : G) * F) g = g ↔ _
  rw [MulAut.mul_apply,MulAut.conj_apply]
  exact mul_inv_eq_iff_eq_mul

/-- Ordinary centralizer in the base fixed group, embedded in the full
group. -/
def fixedCentralizer (F : MulAut G) (y : fixedGroup F) : Subgroup G :=
  fixedGroup F ⊓ Subgroup.centralizer ({(y : G)} : Set G)

theorem twistedCentralizer_mem_iff_conj_mem
    (F : MulAut G) (m : ℕ) (x : fixedGroup (F ^ m)) (a : G) (ha : F a = a * x) (u : G) :
    u ∈ twistedCentralizer F m x ↔
      MulAut.conj a u ∈ fixedCentralizer F (normRepresentative F m x a ha) := by
  let y := normRepresentative F m x a ha
  let c := MulAut.conj a u
  have hc : c = a * u * a⁻¹ := rfl
  have hy : (y : G) = (F ^ m) a * a⁻¹ := rfl
  have hfa : (F ^ m) a = (y : G) * a := by
    rw [hy]
    group
  change ((F ^ m) u = u ∧ (x : G) * F u * (x : G)⁻¹ = u) ↔
    (F c = c ∧ c ∈ Subgroup.centralizer ({(y : G)} : Set G))
  rw [Subgroup.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨huM, huT⟩
    have hcf : F c = c := by
      rw [hc, map_mul, map_mul, map_inv, ha]
      calc
        (a * (x : G)) * F u * (a * (x : G))⁻¹ =
            a * ((x : G) * F u * (x : G)⁻¹) * a⁻¹ := by group
        _ = _ := by rw [huT]
    have hcm : (F ^ m) c = (y : G) * c * (y : G)⁻¹ := by
      rw [hc, map_mul, map_mul, map_inv, huM, hfa]
      group
    refine ⟨hcf, ?_⟩
    calc
      (y : G) * c = ((y : G) * c * (y : G)⁻¹) * (y : G) := by group
      _ = c * (y : G) := by rw [← hcm, apply_pow_of_fixed F hcf m]
  · rintro ⟨hcf, hcomm⟩
    have hcu : u = a⁻¹ * c * a := by
      rw [hc]
      group
    constructor
    · calc
        (F ^ m) u = ((y : G) * a)⁻¹ * c * ((y : G) * a) := by
          rw [hcu, map_mul, map_mul, map_inv, hfa, apply_pow_of_fixed F hcf m]
        _ = a⁻¹ * ((y : G)⁻¹ * ((y : G) * c)) * a := by
          rw [hcomm]
          group
        _ = u := by
          rw [hcu]
          group
    · rw [hcu, map_mul, map_mul, map_inv, ha, hcf]
      group

theorem map_twistedCentralizer_conj
    (F : MulAut G) (m : ℕ) (x : fixedGroup (F ^ m)) (a : G) (ha : F a = a * x) :
    (twistedCentralizer F m x).map (MulAut.conj a).toMonoidHom =
      fixedCentralizer F (normRepresentative F m x a ha) := by
  ext u
  rw [Subgroup.mem_map_equiv]
  have hu := twistedCentralizer_mem_iff_conj_mem F m x a ha ((MulAut.conj a).symm u)
  rwa [MulEquiv.apply_symm_apply] at hu

/-- Exact ordinary/twisted centralizer equivalence for the norm. -/
def centralizerEquiv
    (F : MulAut G) (m : ℕ) (x : fixedGroup (F ^ m)) (a : G) (ha : F a = a * x) :
    twistedCentralizer F m x ≃* fixedCentralizer F (normRepresentative F m x a ha) :=
  ((MulAut.conj a).subgroupMap _).trans (MulEquiv.subgroupCongr (map_twistedCentralizer_conj F m x a ha))

end TruthMines.Core.NumberTheory.Automorphic.Shintani
