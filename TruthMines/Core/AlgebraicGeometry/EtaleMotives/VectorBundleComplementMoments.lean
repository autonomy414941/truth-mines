/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleChowFormula

/-! # Separation of the constant column and a polarized hyperplane

Fiber moments on a rank r projective hyperplane detect every one of its
Chow classes. All the same moments vanish on the constant pullback column
of a rank r+1 bundle. Hence a base class restricting to zero on the affine
complement was already zero. No splitting of the vector bundle is used. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
universe u
variable {k : Type u} [Field k] {T D X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T]
  [_root_.AlgebraicGeometry.IsNoetherian D] [_root_.AlgebraicGeometry.IsNoetherian X]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem moments_detect (n : ℕ) (π : T ⟶ X) [IsProper π] [Flat π]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s] {M : T.Modules}
    (hM : IsRankOneSchemeModule M) (hr : FibersOfPureDimension π n)
    (h : IsPolarizedBundle n k π s M) (b : Graded.Family (π ≫ s))
    (hb : ∀ j : ℕ, j≤n → Graded.push π s (π ≫ s) rfl ((Graded.cap (π ≫ s) hM)^[j] b) = 0) : b=0 := by
  apply Columns.detect n (Graded.pull π s (π ≫ s) rfl hr) (Graded.cap (π ≫ s) hM)
    (Graded.push π s (π ≫ s) rfl) _ (familyProjectiveBundle_bijective n k π s hM hr h).2 b hb
  exact fun j hj a ↦ projective_moment_normalization n k π s hM hr h j hj a

theorem constant_disjoint_closed (n : ℕ) (i : D ⟶ T) [IsClosedImmersion i] (π : T ⟶ X)
    [IsProper π] [Flat π] [Flat (i ≫ π)] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
    {M : T.Modules} (hM : IsRankOneSchemeModule M) (hT : IsPolarizedBundle (n+1) k π s M)
    (hD : IsPolarizedBundle n k (i ≫ π) s ((Scheme.Modules.pullback i).obj M))
    (rT : FibersOfPureDimension π (n+1)) (rD : FibersOfPureDimension (i ≫ π) n)
    (a : Graded.Family s) (b : Graded.Family ((i ≫ π) ≫ s))
    (eq : Graded.pull π s (π ≫ s) rfl rT a =
      Graded.push i (π ≫ s) ((i ≫ π) ≫ s) (Category.assoc i π s).symm b) : a=0 ∧ b=0 := by
  let ei := (Category.assoc i π s).symm
  let L := Graded.push i (π ≫ s) ((i ≫ π) ≫ s) ei
  let P := Graded.push π s (π ≫ s) rfl
  let C := Graded.cap (π ≫ s) hM
  let V := Graded.cap ((i ≫ π) ≫ s) (isRankOneSchemeModule_pullback i hM)
  have hc : Semiconj L V C := fun z ↦ Graded.push_cap i (π ≫ s) ((i ≫ π) ≫ s) ei hM z
  have hb : b=0 := by
    apply moments_detect n (i ≫ π) s (isRankOneSchemeModule_pullback i hM) rD hD
    intro j hj
    change Graded.push (i ≫ π) s ((i ≫ π) ≫ s) rfl (V^[j] b) = 0
    rw [← Graded.push_comp i π s (π ≫ s) rfl ((i ≫ π) ≫ s) ei]
    change P (L (V^[j] b)) = 0
    rw [hc.iterate_right j b]
    change P (C^[j] (Graded.push i (π ≫ s) _ ei b)) = 0
    rw [← eq]
    change Graded.integrate π s (π ≫ s) rfl rT hM j a = 0
    rw [projective_moment_normalization (n+1) k π s hM rT hT j (by omega),ite_eq_right (by omega)]
  refine ⟨?_,hb⟩
  have hm := projective_moment_normalization (n+1) k π s hM rT hT (n+1) le_rfl a
  rw [ite_eq_left (by simp)] at hm
  change P (C^[n+1] (Graded.pull π s (π ≫ s) rfl rT a)) = a at hm
  rw [eq,hb,map_zero,Function.iterate_fixed (map_zero C),map_zero] at hm
  exact hm.symm

variable {V : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian V]

/-- The restriction of the flat cylinder to the complementary open is
injective, by projective moments and the real closed/open localization sequence. -/
theorem complement_pull_injective (n : ℕ) (i : D ⟶ T) [IsClosedImmersion i]
    (j : V ⟶ T) [IsOpenImmersion j] (hc : Set.range i = (Set.range j)ᶜ)
    (π : T ⟶ X) [IsProper π] [Flat π] [Flat (i ≫ π)]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
    {M : T.Modules} (hM : IsRankOneSchemeModule M) (hT : IsPolarizedBundle (n+1) k π s M)
    (hD : IsPolarizedBundle n k (i ≫ π) s ((Scheme.Modules.pullback i).obj M))
    (rT : FibersOfPureDimension π (n+1)) (rD : FibersOfPureDimension (i ≫ π) n)
    (v : V ⟶ Spec (.of k)) [LocallyOfFiniteType v] (ev : j ≫ π ≫ s = v) :
    Function.Injective ((Graded.restrict j (π ≫ s) v ev).comp
      (Graded.pull π s (π ≫ s) rfl rT)) := by
  subst v
  intro x y hxy
  apply sub_eq_zero.mp
  have h0 : Graded.restrict j (π ≫ s) (j ≫ π ≫ s) rfl (Graded.pull π s (π ≫ s) rfl rT (x-y)) = 0 := by
    change ((Graded.restrict j (π ≫ s) (j ≫ π ≫ s) rfl).comp (Graded.pull π s (π ≫ s) rfl rT)) (x-y) = 0
    rw [map_sub,hxy,sub_self]
  obtain ⟨b,hb⟩ := ((Graded.localization (π ≫ s) i j hc _ (Category.assoc i π s).symm _ rfl).1 _).mp h0
  exact (constant_disjoint_closed n i π s hM hT hD rT rD _ b hb.symm).1

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
