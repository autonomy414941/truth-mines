/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.NativeCoinducedAcyclic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ProfiniteCochainStages
public import Mathlib.RingTheory.Trace.Basic

/-!
# Positive-degree cohomology of semilinear Galois modules

A trace-one element in a finite Galois fixed field gives a contracting
homotopy for a descended continuous homogeneous cocycle. In particular
the additive module of an arbitrary Galois extension is acyclic.
-/

@[expose] public noncomputable section

open CategoryTheory TopRep ContRepresentation HomologicalComplex
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteTuples

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

local notation "AG" => (L ≃ₐ[K] L)

private theorem finiteQuotient_trace_weights (N : OpenNormalSubgroup AG)
    [Fintype (AG ⧸ N.toSubgroup)] :
    ∃ w : (AG ⧸ N.toSubgroup) → L, (∑ q, w q) = 1 ∧
      ∀ g : AG, ∀ q, w (QuotientGroup.mk' N.toSubgroup g * q) = g (w q) := by
  let H : ClosedSubgroup AG := ⟨N.toSubgroup,N.toOpenSubgroup.isClosed⟩
  let E := IntermediateField.fixedField N.toSubgroup
  have hfix : E.fixingSubgroup = N.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hE := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).1 (by
    rw [hfix]
    exact ⟨N.toOpenSubgroup.isOpen',N.isNormal'⟩)
  letI : FiniteDimensional K E := hE.1
  letI : IsGalois K E := hE.2
  letI : H.Normal := N.isNormal'
  letI := AlgEquiv.fintype K E
  let e : AG ⧸ N.toSubgroup ≃* Gal(E/K) := InfiniteGalois.normalAutEquivQuotient H
  obtain ⟨θ,hθ⟩ := Algebra.trace_surjective K E (1 : K)
  let w : AG ⧸ N.toSubgroup → L := fun q => algebraMap E L (e q θ)
  refine ⟨w,?_,?_⟩
  · calc
      ∑ q, w q = ∑ t : Gal(E/K), algebraMap E L (t θ) :=
        Fintype.sum_bijective e e.bijective _ _ (fun _ => rfl)
      _ = algebraMap E L (∑ t : Gal(E/K), t θ) := (map_sum _ _ _).symm
      _ = algebraMap E L (algebraMap K E (Algebra.trace K E θ)) := by
        rw [← trace_eq_sum_automorphisms]
      _ = 1 := by rw [hθ,map_one,map_one]
  · intro g q
    change algebraMap E L ((e (QuotientGroup.mk' N.toSubgroup g * q)) θ) =
      g (algebraMap E L (e q θ))
    rw [map_mul]
    change algebraMap E L (e (QuotientGroup.mk' N.toSubgroup g) (e q θ)) = _
    have he : e (QuotientGroup.mk' N.toSubgroup g) =
        AlgEquiv.restrictNormalHom E g :=
      InfiniteGalois.normalAutEquivQuotient_apply H g
    rw [he]
    exact AlgEquiv.restrictNormal_commutes g E (e q θ)

variable (A : Rep.{0,0,0} ℤ (L ≃ₐ[K] L)) [Module L A.V]
    (hs : ∀ (g : L ≃ₐ[K] L) (x : L) (a : A), A.ρ g (x • a) = g x • A.ρ g a)

set_option backward.isDefEq.respectTransparency false in
include hs in
private theorem semilinearTuple_boundary (n : ℕ)
    (c : equivariantTupleSubmodule A AG (n+1))
    (hc : (equivariantTupleComplex A AG).d (n+1) (n+2) c = 0) :
    ∃ b, (equivariantTupleComplex A AG).d n (n+1) b = c := by
  obtain ⟨N,cbar,hcbar⟩ := locallyConstant_tuple_factors c.val c.prop.1
  let Q := AG ⧸ N.toSubgroup
  letI : Finite Q := openNormalQuotient_finite N
  letI : Fintype Q := Fintype.ofFinite (α := Q)
  let π := QuotientGroup.mk' N.toSubgroup
  let r : Q → AG := fun q => (QuotientGroup.mk'_surjective N.toSubgroup q).choose
  have hr (q : Q) : π (r q) = q := (QuotientGroup.mk'_surjective N.toSubgroup q).choose_spec
  have hd (g : AG) (v : Fin (n+2) → Q) :
      cbar (fun i => π g * v i) = A.ρ g (cbar v) := by
    let u : Fin (n+2) → AG := fun i => r (v i)
    have hu : (fun i => π (u i)) = v := funext fun i => hr (v i)
    have hgu : (fun i => π (g * u i)) = fun i => π g * v i := by
      funext i
      rw [map_mul,hr]
    rw [← hu, hcbar u]
    change cbar (fun i => π g * π (u i)) = _
    rw [← funext (fun i => map_mul π g (u i)), hcbar]
    exact c.prop.2 g u
  obtain ⟨w,hw,hwe⟩ := finiteQuotient_trace_weights N
  let f : (Fin (n+1) → Q) → A := fun v => ∑ q, w q • cbar (Fin.cons q v)
  let bfun : (Fin (n+1) → AG) → A := fun v => f (fun i => π (v i))
  have hLC : IsLocallyConstant bfun :=
    (IsLocallyConstant.of_discrete f).comp_continuous
      (continuous_pi fun i => QuotientGroup.continuous_mk.comp (continuous_apply i))
  have heq (g : AG) (v : Fin (n+1) → Q) :
      f (fun i => π g * v i) = A.ρ g (f v) := by
    change (∑ q, w q • cbar (Fin.cons q (fun i => π g * v i))) =
      A.ρ g (∑ q, w q • cbar (Fin.cons q v))
    rw [map_sum]
    symm
    apply Fintype.sum_bijective (fun q : Q => π g * q) (Group.mulLeft_bijective _)
    intro q
    rw [hs,hwe,← hd]
    congr 2
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have hb (g : AG) (v : Fin (n+1) → AG) : bfun (fun i => g • v i) = A.ρ g (bfun v) := by
    change f (fun i => π (g*v i)) = A.ρ g (f (fun i => π (v i)))
    simp_rw [map_mul]
    exact heq g _
  let b : equivariantTupleSubmodule A AG n := ⟨bfun,hLC,hb⟩
  refine ⟨b,?_⟩
  apply Subtype.ext
  funext v
  rw [equivariantTupleComplex_d_apply]
  have hface (q : Q) :
      (∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
        cbar (Fin.cons q (fun j => π ((v ∘ i.succAbove) j)))) = c.val v := by
    have hz := congrArg (fun z : equivariantTupleSubmodule A AG (n+2) =>
      z.val (Fin.cons (r q) v)) hc
    rw [equivariantTupleComplex_d_apply] at hz
    change (∑ i : Fin (n+3), (-1 : ℤ)^(i:ℕ) •
      c.val ((Fin.cons (r q) v) ∘ i.succAbove)) = 0 at hz
    have hzero : (Fin.cons (r q) v) ∘ (0 : Fin (n+3)).succAbove = v := by
      funext i; simp
    have hsucc (i : Fin (n+2)) : (Fin.cons (r q) v) ∘ i.succ.succAbove =
        Fin.cons (r q) (v ∘ i.succAbove) := by
      funext j
      refine Fin.cases ?_ (fun a => ?_) j <;> simp [Function.comp_def]
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero,pow_zero,one_zsmul,hzero,Fin.val_succ,pow_succ,mul_neg_one,
      neg_zsmul,hsucc,Finset.sum_neg_distrib] at hz
    have hz' : c.val v -
        ∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) • c.val (Fin.cons (r q) (v ∘ i.succAbove)) = 0 := by
      simpa only [sub_eq_add_neg] using hz
    calc
      _ = ∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) • c.val (Fin.cons (r q) (v ∘ i.succAbove)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        rw [← hcbar]
        congr 1
        funext j
        refine Fin.cases ?_ (fun _ => ?_) j
        · exact (hr q).symm
        · rfl
      _ = _ := (sub_eq_zero.mp hz').symm
  change (∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
    ∑ q, w q • cbar (Fin.cons q (fun j => π ((v ∘ i.succAbove) j)))) = c.val v
  calc
    _ = ∑ i : Fin (n+2), ∑ q, (-1 : ℤ)^(i:ℕ) •
      (w q • cbar (Fin.cons q (fun j => π ((v ∘ i.succAbove) j)))) := by
        apply Finset.sum_congr rfl
        intro i hi
        let S : A →+ A :=
          { toFun := fun a => (-1 : ℤ)^(i:ℕ) • a
            map_zero' := zsmul_zero _
            map_add' := by intro a b; exact zsmul_add _ _ _ }
        exact map_sum S _ _
    _ = ∑ q, ∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
      (w q • cbar (Fin.cons q (fun j => π ((v ∘ i.succAbove) j)))) := Finset.sum_comm
    _ = ∑ q, w q • (∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
      cbar (Fin.cons q (fun j => π ((v ∘ i.succAbove) j)))) := by
        apply Finset.sum_congr rfl
        intro q hq
        let S : A →+ A :=
          { toFun := fun a => w q • a
            map_zero' := smul_zero _
            map_add' := by intro a b; exact smul_add _ _ _ }
        rw [show w q • (∑ i : Fin (n+2), (-1 : ℤ)^(i:ℕ) •
          cbar (Fin.cons q (fun j => π ((v ∘ i.succAbove) j)))) =
          ∑ i : Fin (n+2), w q • ((-1 : ℤ)^(i:ℕ) •
          cbar (Fin.cons q (fun j => π ((v ∘ i.succAbove) j)))) from map_sum S _ _]
        apply Finset.sum_congr rfl
        intro i hi
        exact smul_comm _ _ _
    _ = ∑ q, w q • c.val v := by simp_rw [hface]
    _ = c.val v := by
      let S : L →+ A :=
        { toFun := fun a => a • c.val v
          map_zero' := zero_smul _ _
          map_add' := fun a b => add_smul a b _ }
      have he := (map_sum S w Finset.univ).symm
      change (∑ q, w q • c.val v) = (∑ q, w q) • c.val v at he
      rw [he,hw,one_smul]

set_option backward.isDefEq.respectTransparency false in
include hs in
/-- Any semilinear vector space over a Galois extension is acyclic for the
actual native discrete continuous cohomology in positive degrees. -/
theorem semilinearGaloisCohomology_succ_subsingleton (n : ℕ) :
    Subsingleton (continuousCohomology (n+1) (discreteTopRep A)) := by
  let C := equivariantTupleComplex A AG
  have he : (C.sc (n+1)).Exact := by
    apply (ShortComplex.exact_iff_of_iso (C.isoSc' (i := n) (j := n+1) (k := n+2)
      (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ (n+1)))).2
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    change Function.Exact (C.d n (n+1)) (C.d (n+1) (n+2))
    intro c
    constructor
    · exact semilinearTuple_boundary A hs n c
    · rintro ⟨b,rfl⟩
      exact congrArg (fun f => f b) (C.d_comp_d n (n+1) (n+2))
  have h := (ModuleCat.isZero_iff_subsingleton).1
    ((C.sc (n+1)).exact_iff_isZero_homology.1 he)
  let e := nativeContinuousTupleCohomologyEquiv A (n+1)
  exact ⟨fun a b => e.injective (h.elim _ _)⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
