/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeContinuousLongExact
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NativeDiscreteResolution

/-!
# Acyclicity of the first continuous homogeneous resolution term

The existing first coinduced term has the diagonal action on continuous
functions. For discrete coefficients and compact source, its native
continuous cohomology in positive degrees vanishes by inserting the
evaluation variable as the first vertex of an equivariant tuple.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {k G : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [CompactSpace G]

variable (A : Rep.{0,0,0} k G)

/-- The actual first coinduced term of Mathlib's continuous resolution,
viewed as an algebraic representation with discrete coefficient topology. -/
abbrev nativeCoinducedRep := underlyingRep (resolutionX (discreteTopRep A) 1)

/-- Compactness makes every orbit of this coinduced term locally constant. -/
theorem nativeCoinducedOrbit_locallyConstant
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (a : nativeCoinducedRep A) :
    IsLocallyConstant (fun g : G => (nativeCoinducedRep A).ρ g a) := by
  let T := discreteTopRep A
  letI := resolution_discrete T 1
  change IsLocallyConstant (fun g : G => (resolutionX T 1).ρ g a)
  exact (IsLocallyConstant.iff_continuous _).mpr
    ((resolutionJointAction_continuous T (discreteTopRep_action_continuous A hA) 1).comp
      (continuous_id.prodMk continuous_const))

/-- The existing augmentation by constant functions. -/
abbrev nativeCoinducedUnit : A ⟶ nativeCoinducedRep A :=
  Rep.ofHom (TopRep.d (discreteTopRep A) 0).hom.toIntertwiningMap

@[simp] theorem nativeCoinducedUnit_apply (a : A) (x : G) :
    (nativeCoinducedUnit A).hom a x = a := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Insert the evaluation variable into the homogeneous tuple.
This contracts the continuous cochain complex of the genuine coinduced term
in positive degrees. -/
def nativeCoinducedTupleContract (n : ℕ)
    (c : equivariantTupleSubmodule (nativeCoinducedRep A) G (n+1)) :
    equivariantTupleSubmodule (nativeCoinducedRep A) G n := by
  let T := discreteTopRep A
  letI := resolution_discrete T 1
  have hv : Continuous (fun z : (Fin (n+1) → G) × G => (Fin.cons z.2 z.1 : Fin (n+2) → G)) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_snd
    · exact (continuous_apply j).comp continuous_fst
  let F : C((Fin (n+1) → G) × G, T) :=
    ⟨fun z => c.val (Fin.cons z.2 z.1) z.2,
      continuous_eval.comp ((c.prop.1.continuous.comp hv).prodMk continuous_snd)⟩
  let f := F.curry
  refine ⟨f,(IsLocallyConstant.iff_continuous _).mpr f.continuous,?_⟩
  intro g v
  apply ContinuousMap.ext
  intro x
  change c.val (Fin.cons x (fun i => g • v i)) x =
    A.ρ g (c.val (Fin.cons (g⁻¹*x) v) (g⁻¹*x))
  have hc := congrArg (fun h : C(G,T) => h x) (c.prop.2 g (Fin.cons (g⁻¹*x) v))
  have htuple : (fun i => g • Fin.cons (g⁻¹*x) v i) =
      Fin.cons x (fun i => g • v i) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change g * (g⁻¹*x) = x
      group
    · rfl
  rwa [htuple] at hc

@[simp] theorem nativeCoinducedTupleContract_apply (n : ℕ)
    (c : equivariantTupleSubmodule (nativeCoinducedRep A) G (n+1))
    (v : Fin (n+1) → G) (x : G) :
    (nativeCoinducedTupleContract A n c).val v x = c.val (Fin.cons x v) x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The alternating face identity at the inserted vertex, including the
signs, proves the contraction of every positive-degree cocycle. -/
theorem nativeCoinducedTupleContract_cocycle (n : ℕ)
    (c : equivariantTupleSubmodule (nativeCoinducedRep A) G (n+1))
    (hc : (equivariantTupleComplex (nativeCoinducedRep A) G).d (n+1) (n+2) c = 0) :
    (equivariantTupleComplex (nativeCoinducedRep A) G).d n (n+1)
      (nativeCoinducedTupleContract A n c) = c := by
  apply Subtype.ext
  funext v
  apply ContinuousMap.ext
  intro x
  have hz := congrArg (fun z : equivariantTupleSubmodule (nativeCoinducedRep A) G (n+2) =>
    z.val (Fin.cons x v) x) hc
  rw [equivariantTupleComplex_d_apply] at hz ⊢
  let ev : C(G,discreteTopRep A) →+ A :=
    { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i : Fin (n+3), (-1 : ℤ)^(i:ℕ) •
    c.val ((Fin.cons x v) ∘ i.succAbove)) = 0 at hz
  change ev (∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
    (nativeCoinducedTupleContract A n c).val (v ∘ i.succAbove)) = _
  rw [map_sum] at hz ⊢
  simp only [map_zsmul] at hz ⊢
  have hzero : (Fin.cons x v) ∘ (0 : Fin (n+3)).succAbove = v := by
    funext i
    simp
  have hs (i : Fin (n+2)) : (Fin.cons x v) ∘ i.succ.succAbove =
      Fin.cons x (v ∘ i.succAbove) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [Function.comp_def]
    · simp [Function.comp_def]
  rw [Fin.sum_univ_succ] at hz
  simp only [Fin.val_zero,pow_zero,one_zsmul,hzero,Fin.val_succ,pow_succ,mul_neg_one,
    neg_zsmul,hs,Finset.sum_neg_distrib] at hz
  have h' : ev (c.val v) - ∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
      ev (c.val (Fin.cons x (v ∘ i.succAbove))) = 0 := by
    simpa only [sub_eq_add_neg] using hz
  change ∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
      ev ((nativeCoinducedTupleContract A n c).val (v ∘ i.succAbove)) = ev (c.val v)
  exact (sub_eq_zero.mp h').symm

set_option backward.isDefEq.respectTransparency false in
theorem nativeCoinducedTuple_exact (n : ℕ) :
    ((equivariantTupleComplex (nativeCoinducedRep A) G).sc (n+1)).Exact := by
  let C := equivariantTupleComplex (nativeCoinducedRep A) G
  apply (ShortComplex.exact_iff_of_iso (C.isoSc' (i := n) (j := n+1) (k := n+2)
    (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n+1)))).2
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  change Function.Exact ((equivariantTupleComplex (nativeCoinducedRep A) G).d n (n+1))
    ((equivariantTupleComplex (nativeCoinducedRep A) G).d (n+1) (n+2))
  intro c
  constructor
  · intro hc
    exact ⟨nativeCoinducedTupleContract A n c,nativeCoinducedTupleContract_cocycle A n c hc⟩
  · rintro ⟨b,rfl⟩
    exact congrArg (fun f => f b) ((equivariantTupleComplex (nativeCoinducedRep A) G).d_comp_d n (n+1) (n+2))

/-- The actual native continuous cohomology of the coinduced term in a
positive degree is zero. -/
theorem nativeCoinducedH_succ_subsingleton (n : ℕ) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep (nativeCoinducedRep A))) := by
  have h := (ModuleCat.isZero_iff_subsingleton).1
    (((equivariantTupleComplex (nativeCoinducedRep A) G).sc (n+1)).exact_iff_isZero_homology.1
      (nativeCoinducedTuple_exact A n))
  let e := nativeContinuousTupleCohomologyEquiv (nativeCoinducedRep A) (n+1)
  exact ⟨fun a b => e.injective (h.elim _ _)⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
