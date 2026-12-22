module

public import TruthMines.Core.Geometry.Hodge.HKR.CovectorBaseChange
public import TruthMines.Core.Geometry.Hodge.HKR.KoszulConormal
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic

/-!
# Comparing projective Koszul generators over a local coefficient ring

A known exact Koszul complex controls the relations among its degree-one
generators. Hence any other projective generating module of the same
size over a ring where the ideal lies in the Jacobson radical gives the
same positive exactness.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct TruthMines.Core.Geometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

variable {D V W : Type u} [CommRing D] [AddCommGroup V] [Module D V]
  [AddCommGroup W] [Module D W]

/-- An equivalence of generator modules induces an equivalence in each exterior degree. -/
def exteriorGeneratorEquiv (e : V ≃ₗ[D] W) (n : ℕ) : (⋀[D]^n V) ≃ₗ[D] (⋀[D]^n W) :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap) (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

theorem exact_contract_of_generatorEquiv (e : V ≃ₗ[D] W) (g : W →ₗ[D] D) (n : ℕ)
    (h : Function.Exact (contract g (n + 1)) (contract g n)) :
    Function.Exact (contract (g.comp e.toLinearMap) (n + 1)) (contract (g.comp e.toLinearMap) n) := by
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := exteriorGeneratorEquiv e (n + 2)) (e₂ := exteriorGeneratorEquiv e (n + 1))
    (e₃ := exteriorGeneratorEquiv e n) ?_ ?_).mp h
  · exact LinearMap.ext (fun z => (contract_map e.toLinearMap g (n + 1) z).symm)
  · exact LinearMap.ext (fun z => (contract_map e.toLinearMap g n z).symm)

/-- Once both covectors generate the same ideal lying in the Jacobson
radical, an equivalence of the generator modules in the desired rank
can be chosen to intertwine the covectors themselves. -/
theorem exists_equiv_covectors [Module.Projective D V] [Module.Finite D W]
    (I : Ideal D) (hI : I ≤ (⊥ : Ideal D).jacobson) (f : V →ₗ[D] D) (g : W →ₗ[D] D)
    (hf : LinearMap.range f = I) (hg : LinearMap.range g = I) (e : V ≃ₗ[D] W)
    (hex : Function.Exact (contract g 1) (contract g 0)) :
    ∃ l : V ≃ₗ[D] W, g.comp l.toLinearMap = f := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (covectorIntoIdeal I g hg)
    (covectorIntoIdeal I f hf) (covectorIntoIdeal_surjective I g hg)
  have hcomp : g.comp l = f := LinearMap.ext fun v =>
    congrArg Subtype.val (LinearMap.congr_fun hl v)
  have hker := ker_covector_le_of_exact I g hg.le hex
  have hs : Function.Surjective l := by
    apply LinearMap.surjective_of_surjective_comp_mkQ l I hI
    intro y
    obtain ⟨w, rfl⟩ := (I • (⊤ : Submodule D W)).mkQ_surjective y
    have hw : g w ∈ LinearMap.range f := (hf.trans hg.symm).symm ▸ LinearMap.mem_range_self g w
    obtain ⟨v, hv⟩ := hw
    refine ⟨v, ?_⟩
    change Submodule.Quotient.mk (l v) = Submodule.Quotient.mk w
    rw [Submodule.Quotient.eq]
    apply hker
    rw [LinearMap.mem_ker, map_sub]
    change (g.comp l) v - g w = 0
    rw [hcomp, hv, sub_self]
  exact ⟨LinearEquiv.ofBijective l
    (OrzechProperty.bijective_of_surjective_of_injective e.toLinearMap l e.injective hs), hcomp⟩

/-- Positive exactness for one actual system of generators implies
positive exactness for another projective system of the same rank. -/
theorem exact_contract_of_same_ideal [Module.Projective D V] [Module.Finite D W]
    (I : Ideal D) (hI : I ≤ (⊥ : Ideal D).jacobson) (f : V →ₗ[D] D) (g : W →ₗ[D] D)
    (hf : LinearMap.range f = I) (hg : LinearMap.range g = I) (e : V ≃ₗ[D] W)
    (hex : ∀ n, Function.Exact (contract g (n + 1)) (contract g n)) (n : ℕ) :
    Function.Exact (contract f (n + 1)) (contract f n) := by
  obtain ⟨l, hl⟩ := exists_equiv_covectors I hI f g hf hg e (hex 0)
  rw [← hl]
  exact exact_contract_of_generatorEquiv l g n (hex n)

/-- Flat base change preserves positive exactness of the covector complex. -/
theorem exact_extendCovector {U : Type u} [CommRing U] [Algebra D U] [Module.Flat D U]
    (f : V →ₗ[D] D) (n : ℕ) (h : Function.Exact (contract f (n + 1)) (contract f n)) :
    Function.Exact (contract (extendCovector U f) (n + 1)) (contract (extendCovector U f) n) := by
  have hh : Function.Exact (AlgebraTensorModule.lTensor U U (contract f (n + 1)))
      (AlgebraTensorModule.lTensor U U (contract f n)) :=
    Module.Flat.lTensor_exact U h
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := exteriorBaseChange D U V (n + 2)) (e₂ := exteriorBaseChange D U V (n + 1))
    (e₃ := exteriorBaseChange D U V n) ?_ ?_).mpr hh
  · exact LinearMap.ext (fun z => (exteriorBaseChange_contract U f (n + 1) z).symm)
  · exact LinearMap.ext (fun z => (exteriorBaseChange_contract U f n z).symm)

end TruthMines.Core.Geometry.Hodge.Hochschild
