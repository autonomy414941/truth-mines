/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite double-coset operators on fixed spaces

This shares the quotient, action, and representative-independence proof
with the existing hyperspecial fixed-space operators.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open scoped BigOperators

noncomputable section

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The genuine classes under right multiplication by `H` inside `H a H`. -/
def doubleCosetSupport (H : Subgroup G) (a : G) : Set (G ⧸ H) :=
  QuotientGroup.mk '' DoubleCoset.doubleCoset a (H : Set G) (H : Set G)

/-- A compact open subgroup has finite double-coset supports. -/
theorem doubleCosetSupport_finite_of_isCompact_isOpen [TopologicalSpace G] [ContinuousMul G]
    (H : Subgroup G) (a : G) (hCompact : IsCompact (H : Set G)) (hOpen : IsOpen (H : Set G)) :
    (doubleCosetSupport H a).Finite := by
  let proj : G → G ⧸ H := QuotientGroup.mk
  let F : H → G ⧸ H := fun k => proj (k.val*a)
  have hS : doubleCosetSupport H a = Set.range F := by
    ext c
    constructor
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
      refine ⟨⟨x,hx⟩,?_⟩
      change QuotientGroup.mk (s := H) (x*a) = QuotientGroup.mk (x*a*y)
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using hy
    · rintro ⟨x,rfl⟩
      exact ⟨x.val*a,DoubleCoset.mem_doubleCoset.mpr ⟨x.val,x.property,1,H.one_mem,by group⟩,rfl⟩
  rw [hS]
  let : CompactSpace H := isCompact_iff_compactSpace.mp hCompact
  let : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hOpen
  have hc : Continuous F := QuotientGroup.continuous_mk.comp
    (continuous_subtype_val.mul continuous_const)
  exact (isCompact_range hc).finite_of_discrete

/-- Representatives of the same class act identically on fixed vectors. -/
theorem subgroupAction_eq_of_coset_eq (H : Subgroup G)
    (ρ : Representation R G V) (w : (Representation.invariants (ρ.comp H.subtype)))
    {x y : G} (h : QuotientGroup.mk (s := H) x = QuotientGroup.mk y) :
    ρ x w.val = ρ y w.val := by
  have hm : x⁻¹*y ∈ H := QuotientGroup.eq.mp h
  have hy : ρ (x⁻¹*y) w.val = w.val := w.property ⟨_,hm⟩
  calc
    ρ x w.val = ρ x (ρ (x⁻¹*y) w.val) := by rw [hy]
    _ = ρ (x*(x⁻¹*y)) w.val := by
      exact congrArg (fun m : Module.End R V => m w.val) (map_mul ρ x (x⁻¹*y)).symm
    _ = ρ y w.val := by rw [← mul_assoc,mul_inv_cancel,one_mul]

/-- Left multiplication by an element of the subgroup preserves the double coset. -/
theorem doubleCosetSupport_smul_mem (H : Subgroup G) (a : G) (k : H)
    {c : G ⧸ H} (hc : c ∈ doubleCosetSupport H a) : k.val • c ∈ doubleCosetSupport H a := by
  obtain ⟨g,hg,rfl⟩ := hc
  obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  exact ⟨k.val*(x*a*y),DoubleCoset.mem_doubleCoset.mpr
    ⟨k.val*x,H.mul_mem k.property hx,y,hy,by group⟩,rfl⟩

theorem doubleCosetSum_mem_invariants (H : Subgroup G) (a : G)
    (hF : (doubleCosetSupport H a).Finite)
    (ρ : Representation R G V) (w : (Representation.invariants (ρ.comp H.subtype))) :
    (∑ c ∈ hF.toFinset, ρ (Quotient.out c) w.val) ∈ (Representation.invariants (ρ.comp H.subtype)) := by
  classical
  intro k
  let P := hF.toFinset
  let T : Equiv.Perm (G ⧸ H) := MulAction.toPerm k.val
  let f (c : G ⧸ H) : V := ρ (Quotient.out c) w.val
  have hP c : c ∈ P ↔ c ∈ doubleCosetSupport H a := by simp [P]
  have hperm : P.map T.toEmbedding = P := by
    ext c
    constructor
    · intro hc
      obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hc
      exact (hP _).mpr (doubleCosetSupport_smul_mem H a k ((hP _).mp hd))
    · intro hc
      refine Finset.mem_map.mpr ⟨T.symm c,?_,T.apply_symm_apply c⟩
      exact (hP _).mpr (doubleCosetSupport_smul_mem H a k⁻¹ ((hP _).mp hc))
  change ρ k.val (∑ c ∈ P, f c) = ∑ c ∈ P, f c
  rw [map_sum]
  calc
    _ = ∑ c ∈ P, f (T c) := by
      apply Finset.sum_congr rfl
      intro c _
      change ρ k.val (ρ (Quotient.out c) w.val) = ρ (Quotient.out (T c)) w.val
      rw [← Module.End.mul_apply,← map_mul]
      apply subgroupAction_eq_of_coset_eq H ρ w
      have hOut (d : G ⧸ H) : QuotientGroup.mk (Quotient.out d) = d := Quotient.out_eq d
      rw [hOut (T c)]
      change k.val • (QuotientGroup.mk (Quotient.out c) : G ⧸ H) = k.val • c
      rw [hOut c]
    _ = ∑ c ∈ P.map T.toEmbedding, f c := (Finset.sum_map P T.toEmbedding f).symm
    _ = _ := by rw [hperm]

/-- The representative-independent double-coset sum as an actual fixed-space
endomorphism, in the convention that `H` has volume one. -/
def doubleCosetOperator (H : Subgroup G) (a : G) (hF : (doubleCosetSupport H a).Finite)
    (ρ : Representation R G V) :
    ↥(Representation.invariants (ρ.comp H.subtype)) →ₗ[R] ↥(Representation.invariants (ρ.comp H.subtype)) where
  toFun w := ⟨∑ c ∈ hF.toFinset, ρ (Quotient.out c) w.val,
    doubleCosetSum_mem_invariants H a hF ρ w⟩
  map_add' x y := by
    apply Subtype.ext
    simp [map_add,Finset.sum_add_distrib]
  map_smul' r x := by
    apply Subtype.ext
    simp [Finset.smul_sum]

/-- Evaluate the actual fixed-space operator with an explicit parametrization
of its right-coset representatives. No choice of transversal enters the result. -/
theorem doubleCosetOperator_eval_of_equiv {ι W : Type*} [Fintype ι]
    [AddCommGroup W] [Module R W] (H : Subgroup G) (a : G)
    (hF : (doubleCosetSupport H a).Finite) (ρ : Representation R G V)
    (w : Representation.invariants (ρ.comp H.subtype)) (L : V →ₗ[R] W)
    (e : ι ≃ doubleCosetSupport H a) (x : ι → G)
    (hx : ∀ t, QuotientGroup.mk (s := H) (x t) = (e t).val) :
    L (doubleCosetOperator H a hF ρ w).val = ∑ t, L (ρ (x t) w.val) := by
  classical
  let : Fintype (doubleCosetSupport H a) := hF.fintype
  change L (∑ c ∈ hF.toFinset, ρ (Quotient.out c) w.val) = _
  rw [map_sum]
  calc
    _ = ∑ c : doubleCosetSupport H a, L (ρ (Quotient.out c.val) w.val) :=
      Finset.sum_subtype _ (by intro c; simp only [Set.Finite.mem_toFinset]) _
    _ = ∑ t : ι, L (ρ (Quotient.out (e t).val) w.val) :=
      (e.sum_comp (fun c => L (ρ (Quotient.out c.val) w.val))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      have hq : QuotientGroup.mk (s := H) (Quotient.out (e t).val) = (e t).val :=
        Quotient.out_eq _
      exact congrArg L (subgroupAction_eq_of_coset_eq H ρ w (hq.trans (hx t).symm))


end

end TruthMines.Core.NumberTheory.Automorphic
