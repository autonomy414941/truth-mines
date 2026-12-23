module

public import TruthMines.HodgeChernLifting.Cup
public import Mathlib.Algebra.DirectSum.Ring
import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRhamCup
import Mathlib.Tactic.Ring

/-!
# The graded algebra on the smooth (0,*) Dolbeault quotient

We use the actual shuffle wedge of the unique invariant representatives.
This gives a unital associative algebra with the usual Koszul sign.
It supplies a concrete central cochain algebra for the trace tests.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge
open TorusHodge TorusHodge.Spectral TorusHodgeRiemann
open scoped DirectSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] {k l m : ℕ}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem wedge_scales (a : Alt k E) (b : Alt l E) (r s : ℂ) :
    wedgeCovector (r • a) (s • b) = (r*s) • wedgeCovector a b := by
  apply ContinuousAlternatingMap.ext
  intro v
  change wedgeAlt (r • a) (s • b) v = r*s*wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, sum_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply]
    change (Equiv.Perm.sign σ) • (r * a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
        (s * b (fun i => v (finSumFinEquiv (σ (Sum.inr i)))))) =
      r*s * ((Equiv.Perm.sign σ) • (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
        b (fun i => v (finSumFinEquiv (σ (Sum.inr i))))))
    simp only [Units.smul_def, zsmul_eq_mul]
    ring

variable (L : Submodule ℤ E) [DiscreteTopology L] [FiniteDimensional ℝ E] [IsZLattice ℝ L]

theorem unit_exists : ∃ z : H L 0, ∀ v, rep z v = 1 := by
  let a : Alt 0 E := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1:ℂ)
  have h : a ∈ anti E 0 := by
    rw [mem_anti]
    apply ContinuousAlternatingMap.ext
    intro v
    simp [K_apply, weight]
  obtain ⟨z,hz⟩ := exists_class (L := L) h
  exact ⟨z,fun v => by rw [hz]; rfl⟩

def unitClass : H L 0 := (unit_exists L).choose

variable {L}

private theorem rep_cast (h : k = l) (a : H L k) (v : Fin l → E) :
    rep (cast (congrArg (H L) h) a) v = rep a (v ∘ finCongr h) := by
  cases h
  rfl

theorem cup_scales (a : H L k) (b : H L l) (r s : ℂ) :
    cup (r • a) (s • b) = (r*s) • cup a b := by
  apply rep_injective
  rw [rep_cup, map_smul, map_smul, map_smul, rep_cup, wedge_scales]

theorem cup_scale_left (a : H L k) (b : H L l) (r : ℂ) :
    cup (r • a) b = r • cup a b := by simpa using cup_scales a b r 1

theorem cup_scale_right (a : H L k) (b : H L l) (r : ℂ) :
    cup a (r • b) = r • cup a b := by simpa using cup_scales a b 1 r

theorem cup_add_left (a a' : H L k) (b : H L l) :
    cup (a+a') b = cup a b + cup a' b := by
  apply rep_injective
  rw [rep_cup, map_add, map_add, rep_cup, rep_cup, wedgeCovector_add_left]

theorem cup_add_right (a : H L k) (b b' : H L l) :
    cup a (b+b') = cup a b + cup a b' := by
  apply rep_injective
  rw [rep_cup, map_add, map_add, rep_cup, rep_cup, wedgeCovector_add_right]

theorem cup_comm (a : H L k) (b : H L l) :
    cast (congrArg (H L) (Nat.add_comm l k)) (cup b a) =
      ((-1:ℂ)^(k*l)) • cup a b := by
  apply rep_ext
  intro v
  rw [rep_cast (Nat.add_comm l k), map_smul, rep_cup b a, rep_cup a b, wedgeCovector_swap_eval,
    Complex.real_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  simp

theorem cup_assoc (a : H L k) (b : H L l) (c : H L m) :
    cast (congrArg (H L) (Nat.add_assoc k l m)) (cup (cup a b) c) = cup a (cup b c) := by
  apply rep_ext
  intro v
  rw [rep_cast (Nat.add_assoc k l m), rep_cup, rep_cup, rep_cup, rep_cup, wedgeCovector_assoc_eval]

theorem cup_one_left (a : H L k) :
    cast (congrArg (H L) (Nat.zero_add k)) (cup (unitClass L) a) = a := by
  apply rep_ext
  intro v
  rw [rep_cast (Nat.zero_add k), rep_cup, wedgeCovector_degreeZero_eval,
    show rep (unitClass L) Fin.elim0 = 1 from (unit_exists L).choose_spec _, one_mul]

theorem cup_one_right (a : H L k) : cup a (unitClass L) = a := by
  have h := cup_comm a (unitClass L)
  rw [show Nat.add_comm 0 k = Nat.zero_add k from rfl, cup_one_left, Nat.mul_zero, pow_zero,
    one_smul] at h
  exact h.symm

variable (L)

instance : GradedMonoid.GOne (H L) where
  one := unitClass L

instance : GradedMonoid.GMul (H L) where
  mul := cup

instance : GradedMonoid.GMonoid (H L) where
  one_mul a := by
    obtain ⟨k,a⟩ := a
    exact Sigma.ext (Nat.zero_add k) (heq_of_cast_eq _ (cup_one_left a))
  mul_one a := by
    obtain ⟨k,a⟩ := a
    exact Sigma.ext (Nat.add_zero k) (heq_of_eq (cup_one_right a))
  mul_assoc a b c := by
    obtain ⟨k,a⟩ := a
    obtain ⟨l,b⟩ := b
    obtain ⟨m,c⟩ := c
    exact Sigma.ext (Nat.add_assoc k l m) (heq_of_cast_eq _ (cup_assoc a b c))

instance : DirectSum.GNonUnitalNonAssocSemiring (H L) where
  mul_zero {i j} a := by
    have h := cup_scale_right a (0 : H L j) 0
    rw [zero_smul, zero_smul] at h
    exact h
  zero_mul {i j} b := by
    have h := cup_scale_left (0 : H L i) b 0
    rw [zero_smul, zero_smul] at h
    exact h
  mul_add := cup_add_right
  add_mul := cup_add_left

instance : DirectSum.GSemiring (H L) where
  natCast n := n • unitClass L
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n

instance : DirectSum.GRing (H L) where
  intCast
    | .ofNat n => n • unitClass L
    | .negSucc n => -((n+1) • unitClass L)
  intCast_ofNat _ := rfl
  intCast_negSucc_ofNat _ := rfl

/-- The direct sum of the actual Dolbeault groups in the antiholomorphic column. -/
abbrev Coh := ⨁ k, H L k

variable {L}

theorem homogeneous_mul (a : H L k) (b : H L l) :
    DirectSum.of (H L) k a * DirectSum.of (H L) l b =
      DirectSum.of (H L) (k+l) (cup a b) :=
  DirectSum.of_mul_of a b

end TruthMines.HodgeChernLifting.Torus
