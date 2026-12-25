/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Homology of a directed union of subcomplexes

Assume a compatible directed family of maps of module cochain complexes
is degreewise injective, and every element of the target complex is in
some image. Then the actual homology of the target is the direct limit
of the actual homologies. This uses the cokernel universal property of
the native homology and a common later stage for every boundary.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k : Type u} [CommRing k]
variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
variable (C : I → CochainComplex (ModuleCat.{u} k) ℕ)
    (D : CochainComplex (ModuleCat.{u} k) ℕ)
    (t : ∀ i j, i ≤ j → (C i ⟶ C j)) (p : ∀ i, C i ⟶ D)
    (hp : ∀ i j h, t i j h ≫ p j = p i)
    (hi : ∀ i n, Function.Injective ((p i).f n))
    (hs : ∀ (n : ℕ) (x : D.X n), ∃ i y, (p i).f n y = x)

omit [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I] in
include hi hs in
/-- A class in the target comes from some stage. -/
theorem directedHomology_surj (n : ℕ) (x : D.homology n) :
    ∃ i y, homologyMap (p i) n y = x := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (D.homologyπ n)).1 inferInstance x
  obtain ⟨i,a,ha⟩ := hs n (D.iCycles n z)
  have hzero : (C i).d n (n+1) a = 0 := by
    apply hi i (n+1)
    rw [map_zero]
    have h := congrArg (fun f : (C i).X n ⟶ D.X (n+1) => f a)
      ((p i).comm n (n+1))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ha] at h
    exact h.symm.trans (show D.d n (n+1) (D.iCycles n z) = 0 from
      congrArg (fun f : D.cycles n ⟶ D.X (n+1) => f z) (D.iCycles_d n (n+1)))
  let z' := (C i).cyclesMk a (n+1) (by simp) hzero
  have hz' : cyclesMap (p i) n z' = z := by
    apply (ModuleCat.mono_iff_injective (D.iCycles n)).1 inferInstance
    rw [← ConcreteCategory.comp_apply, cyclesMap_i, ConcreteCategory.comp_apply]
    have hz : (C i).iCycles n z' = a :=
      (C i).i_cyclesMk a (n+1) (by simp) hzero
    rw [hz]
    exact ha
  refine ⟨i,(C i).homologyπ n z',?_⟩
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply, hz']

omit [Nonempty I] [DecidableEq I] in
include hp hi hs in
/-- Each element of the kernel of a stage map vanishes at some later
stage depending on that element; the stage homology maps need not be injective. -/
theorem directedHomology_eventually_zero (n : ℕ) (i : I)
    (x : (C i).homology n) (hx : homologyMap (p i) n x = 0) :
    ∃ j, ∃ h : i ≤ j, homologyMap (t i j h) n x = 0 := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((C i).homologyπ n)).1 inferInstance x
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply] at hx
  let m := (ComplexShape.up ℕ).prev n
  let S := ShortComplex.mk (D.toCycles m n) (D.homologyπ n)
    (D.toCycles_comp_homologyπ m n)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S (D.homologyIsCokernel m n rfl)
  obtain ⟨w,hw⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
    (cyclesMap (p i) n z)).mp hx
  change D.toCycles m n w = cyclesMap (p i) n z at hw
  obtain ⟨j,b,hb⟩ := hs m w
  obtain ⟨l,hil,hjl⟩ := exists_ge_ge i j
  let z' := cyclesMap (t i l hil) n z
  let b' := (t j l hjl).f m b
  have hz' : cyclesMap (p l) n z' = cyclesMap (p i) n z := by
    change cyclesMap (p l) n (cyclesMap (t i l hil) n z) = _
    rw [← ConcreteCategory.comp_apply, ← cyclesMap_comp, hp]
  have hb' : (p l).f m b' = w := by
    change (p l).f m ((t j l hjl).f m b) = w
    rw [← ConcreteCategory.comp_apply]
    exact (congrArg (fun q : C j ⟶ D => q.f m b) (hp j l hjl)).trans hb
  have heq : (C l).toCycles m n b' = z' := by
    apply (ModuleCat.mono_iff_injective ((C l).iCycles n)).1 inferInstance
    apply hi l n
    calc
      (p l).f n ((C l).iCycles n ((C l).toCycles m n b')) =
          (p l).f n ((C l).d m n b') := by
        congr 1
        exact congrArg (fun f : (C l).X m ⟶ (C l).X n => f b') ((C l).toCycles_i m n)
      _ = D.d m n ((p l).f m b') :=
        (congrArg (fun f : (C l).X m ⟶ D.X n => f b') ((p l).comm m n)).symm
      _ = D.d m n w := by rw [hb']
      _ = D.iCycles n (D.toCycles m n w) :=
        (congrArg (fun f : D.X m ⟶ D.X n => f w) (D.toCycles_i m n)).symm
      _ = D.iCycles n (cyclesMap (p l) n z') := by rw [hz', hw]
      _ = (p l).f n ((C l).iCycles n z') :=
        congrArg (fun f : (C l).cycles n ⟶ D.X n => f z') (cyclesMap_i (p l) n)
  refine ⟨l,hil,?_⟩
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]
  change (C l).homologyπ n z' = 0
  rw [← heq, ← ConcreteCategory.comp_apply, toCycles_comp_homologyπ]
  rfl

include hp hi hs in
/-- The native homology of the union is the actual module direct
limit of the stage homologies. -/
def directedHomologyEquiv (n : ℕ) :
    Module.DirectLimit (fun i => ((C i).homology n : Type u))
      (fun i j h => (homologyMap (t i j h) n).hom) ≃ₗ[k] D.homology n := by
  let M := Module.DirectLimit (fun i => ((C i).homology n : Type u))
    (fun i j h => (homologyMap (t i j h) n).hom)
  let q : M →ₗ[k] D.homology n := Module.DirectLimit.lift k I _
    (fun i j h => (homologyMap (t i j h) n).hom)
    (fun i => (homologyMap (p i) n).hom) (fun i j h x => by
      change homologyMap (p j) n (homologyMap (t i j h) n x) = _
      rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, hp])
  have hq (i : I) (x : (C i).homology n) :
      q (Module.DirectLimit.of k I _ _ i x) = homologyMap (p i) n x :=
    Module.DirectLimit.lift_of _ _ _
  refine LinearEquiv.ofBijective q ⟨?_,?_⟩
  · apply (LinearMap.ker_eq_bot.mp ?_)
    rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨i,y,rfl⟩ := Module.DirectLimit.exists_of x
    rw [hq] at hx
    obtain ⟨j,hij,hj⟩ := directedHomology_eventually_zero C D t p hp hi hs n i y hx
    rw [← Module.DirectLimit.of_f (hij := hij), show (homologyMap (t i j hij) n).hom y = 0 from hj, map_zero]
  · intro x
    obtain ⟨i,y,hy⟩ := directedHomology_surj C D p hi hs n x
    refine ⟨Module.DirectLimit.of k I _ _ i y,?_⟩
    exact (hq i y).trans hy

/-- The comparison is given by the canonical map on every stage. -/
@[simp] theorem directedHomologyEquiv_of (n : ℕ) (i : I) (x : (C i).homology n) :
    directedHomologyEquiv C D t p hp hi hs n
      (Module.DirectLimit.of k I (fun j => ((C j).homology n : Type u))
        (fun i j h => (homologyMap (t i j h) n).hom) i x) =
      homologyMap (p i) n x := by
  unfold directedHomologyEquiv
  exact Module.DirectLimit.lift_of
    (fun i => (homologyMap (p i) n).hom) (fun i j h y => by
      change homologyMap (p j) n (homologyMap (t i j h) n y) = _
      rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, hp]) x

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
