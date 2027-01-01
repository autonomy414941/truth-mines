/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeCoinducedAcyclic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteCochainStages
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.InductionCosetDecomposition

/-! For the restriction of the native continuously coinduced module
to a closed subgroup of a profinite group, positive continuous
cohomology vanishes. The cochain-specific approximation to a subgroup
coordinate uses a genuine finite quotient of the ambient group; no
global continuous section of the subgroup quotient is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteTuples
open TruthMines.Core.AlgebraicGeometry.EtaleMotives

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G] (H : Subgroup G)

set_option backward.isDefEq.respectTransparency false

/-- A continuous approximation to the subgroup coordinate,
equivariant modulo any prescribed open normal subgroup of H.
Choose right-coset coordinates only in a finite ambient quotient.
This does not assume a coherent or exactly equivariant global section. -/
theorem exists_continuous_subgroup_coordinate_mod (M : OpenNormalSubgroup H) :
    ∃ s : C(G,H), ∀ (h : H) (x : G),
      (s ((h : G)*x))⁻¹ * (h*s x) ∈ M := by
  obtain ⟨O,hO,hOM⟩ := isOpen_induced_iff.mp M.toOpenSubgroup.isOpen
  have h1 : (1 : G) ∈ O := by
    have hm : (1 : H) ∈ (M : Set H) := M.one_mem
    change (1 : H) ∈ (M.toOpenSubgroup : Set H) at hm
    rw [← hOM] at hm
    exact hm
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  have hsmall (a : H) (ha : (a : G) ∈ U) : a ∈ M := by
    change a ∈ (M.toOpenSubgroup : Set H)
    rw [← hOM]
    exact hU ha
  let Q := G ⧸ U.toSubgroup
  let p := QuotientGroup.mk' U.toSubgroup
  let S : Subgroup Q := H.map p
  have hex (q : Q) : ∃ a : H, p a = (inductionCosetCoordinate S q : Q) := by
    obtain ⟨a,ha,h⟩ := Subgroup.mem_map.mp (inductionCosetCoordinate S q).property
    exact ⟨⟨a,ha⟩,h⟩
  let r : Q → H := fun q => (hex q).choose
  have hr (q : Q) : p (r q) = (inductionCosetCoordinate S q : Q) := (hex q).choose_spec
  let s : C(G,H) := ⟨r ∘ p, continuous_of_discreteTopology.comp QuotientGroup.continuous_mk⟩
  refine ⟨s, fun h x => ?_⟩
  apply hsmall
  have heq : p (s ((h : G)*x)) = p (h*s x : H) := by
    change p (r (p ((h : G)*x))) = p ((h : G)*(r (p x) : G))
    simp only [map_mul, hr]
    let h' : S := ⟨p h, Subgroup.mem_map_of_mem p h.property⟩
    exact congrArg Subtype.val (inductionCosetCoordinate_mul S h' (p x))
  change (s ((h : G)*x) : G)⁻¹ * (h*s x : H) ∈ U.toSubgroup
  exact QuotientGroup.eq.mp heq

section Cohomology

variable {k : Type} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [LocallyCompactSpace G] [CompactSpace H] [LocallyCompactSpace H]
  (A : Rep.{0,0,0} k G)

/-- The actual restriction of the native diagonal coinduced function
representation, along the genuine subgroup inclusion. -/
abbrev restrictedNativeCoinducedRep : Rep.{0} k H :=
  Rep.res H.subtype (nativeCoinducedRep A)

/-- Each locally constant homogeneous tuple admits a primitive by
inserting a cochain-specific continuous subgroup coordinate. The
coordinate is only equivariant modulo a subgroup on which the
given tuple is already constant. -/
theorem restrictedNativeCoinducedTuple_cocycle_boundary (n : ℕ)
    (c : equivariantTupleSubmodule (restrictedNativeCoinducedRep H A) H (n+1))
    (hc : (equivariantTupleComplex (restrictedNativeCoinducedRep H A) H).d (n+1) (n+2) c = 0) :
    ∃ b : equivariantTupleSubmodule (restrictedNativeCoinducedRep H A) H n,
      (equivariantTupleComplex (restrictedNativeCoinducedRep H A) H).d n (n+1) b = c := by
  letI : ZeroDimensionalSpace H := by
    apply ZeroDimensionalSpace.of_isTopologicalBasis _
      (Topology.IsInducing.subtypeVal.isTopologicalBasis (isTopologicalBasis_isClopen (X := G)))
    intro s hs
    obtain ⟨t,ht,rfl⟩ := hs
    exact ht.preimage continuous_subtype_val
  obtain ⟨M,hM⟩ := locallyConstant_tuple_uniform c.val c.prop.1
  obtain ⟨s,hs⟩ := exists_continuous_subgroup_coordinate_mod H M
  let T := discreteTopRep A
  letI := resolution_discrete T 1
  have hv : Continuous (fun z : (Fin (n+1) → H) × G => (Fin.cons (s z.2) z.1 : Fin (n+2) → H)) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact s.continuous.comp continuous_snd
    · exact (continuous_apply j).comp continuous_fst
  let F : C((Fin (n+1) → H) × G, T) :=
    ⟨fun z => c.val (Fin.cons (s z.2) z.1) z.2,
      continuous_eval.comp ((c.prop.1.continuous.comp hv).prodMk continuous_snd)⟩
  let b : equivariantTupleSubmodule (restrictedNativeCoinducedRep H A) H n := by
    let f := F.curry
    refine ⟨f,(IsLocallyConstant.iff_continuous _).mpr f.continuous,?_⟩
    intro h v
    apply ContinuousMap.ext
    intro x
    let y := (h : G)⁻¹*x
    have hy : (h : G)*y = x := by dsimp [y]; group
    have hm := hs h y
    rw [hy] at hm
    let w : Fin (n+2) → H := Fin.cons (s x) (fun i => h • v i)
    let t : Fin (n+2) → H := Fin.cons ((s x)⁻¹ * (h*s y)) (fun _ => 1)
    have ht : ∀ i, t i ∈ M := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hm
      · exact M.one_mem
    have hprod : w*t = Fin.cons (h*s y) (fun i => h • v i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change s x * ((s x)⁻¹ * (h*s y)) = h*s y
        group
      · change (h • v j) * 1 = h • v j
        simp
    have heq := hM w t ht
    rw [hprod] at heq
    change c.val (Fin.cons (s x) (fun i => h • v i)) x =
      A.ρ (h : G) (c.val (Fin.cons (s y) v) y)
    have hc' := congrArg (fun z : C(G,T) => z x) (c.prop.2 h (Fin.cons (s y) v))
    have htuple : (fun i => h • Fin.cons (s y) v i) =
        Fin.cons (h*s y) (fun i => h • v i) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [htuple, heq] at hc'
    exact hc'
  refine ⟨b, ?_⟩
  apply Subtype.ext
  funext v
  apply ContinuousMap.ext
  intro x
  have hz := congrArg (fun z : equivariantTupleSubmodule (restrictedNativeCoinducedRep H A) H (n+2) =>
    z.val (Fin.cons (s x) v) x) hc
  rw [equivariantTupleComplex_d_apply] at hz ⊢
  let ev : C(G,discreteTopRep A) →+ A :=
    { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i : Fin (n+3), (-1 : ℤ)^(i:ℕ) •
    c.val ((Fin.cons (s x) v) ∘ i.succAbove)) = 0 at hz
  change ev (∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
    b.val (v ∘ i.succAbove)) = _
  rw [map_sum] at hz ⊢
  simp only [map_zsmul] at hz ⊢
  have hzero : (Fin.cons (s x) v) ∘ (0 : Fin (n+3)).succAbove = v := by
    funext i
    simp
  have hs' (i : Fin (n+2)) : (Fin.cons (s x) v) ∘ i.succ.succAbove =
      Fin.cons (s x) (v ∘ i.succAbove) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [Function.comp_def]
    · simp [Function.comp_def]
  rw [Fin.sum_univ_succ] at hz
  simp only [Fin.val_zero,pow_zero,one_zsmul,hzero,Fin.val_succ,pow_succ,mul_neg_one,
    neg_zsmul,hs',Finset.sum_neg_distrib] at hz
  have h' : ev (c.val v) - ∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
      ev (c.val (Fin.cons (s x) (v ∘ i.succAbove))) = 0 := by
    simpa only [sub_eq_add_neg] using hz
  change ∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
    ev (c.val (Fin.cons (s x) (v ∘ i.succAbove))) = ev (c.val v)
  exact (sub_eq_zero.mp h').symm

/-- Exactness at every positive degree of the restricted genuine
continuous coinduced tuple complex. -/
theorem restrictedNativeCoinducedTuple_exact (n : ℕ) :
    ((equivariantTupleComplex (restrictedNativeCoinducedRep H A) H).sc (n+1)).Exact := by
  let C := equivariantTupleComplex (restrictedNativeCoinducedRep H A) H
  apply (ShortComplex.exact_iff_of_iso (C.isoSc' (i := n) (j := n+1) (k := n+2)
    (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n+1)))).2
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  change Function.Exact ((equivariantTupleComplex (restrictedNativeCoinducedRep H A) H).d n (n+1))
    ((equivariantTupleComplex (restrictedNativeCoinducedRep H A) H).d (n+1) (n+2))
  intro c
  constructor
  · exact restrictedNativeCoinducedTuple_cocycle_boundary H A n c
  · rintro ⟨b,rfl⟩
    exact congrArg (fun f => f b)
      ((equivariantTupleComplex (restrictedNativeCoinducedRep H A) H).d_comp_d n (n+1) (n+2))

/-- The positive native continuous cohomology groups of coinduction
from the ambient compact group, restricted to a compact subgroup,
vanish in every degree. -/
theorem restrictedNativeCoinducedH_succ_subsingleton (n : ℕ) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep (restrictedNativeCoinducedRep H A))) := by
  have h := (ModuleCat.isZero_iff_subsingleton).1
    (((equivariantTupleComplex (restrictedNativeCoinducedRep H A) H).sc (n+1)).exact_iff_isZero_homology.1
      (restrictedNativeCoinducedTuple_exact H A n))
  let e := nativeContinuousTupleCohomologyEquiv (restrictedNativeCoinducedRep H A) (n+1)
  exact ⟨fun a b => e.injective (h.elim _ _)⟩

end Cohomology

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
