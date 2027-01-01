module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Morphisms
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Pi

/-!
# The dual lattice of a Riemann form and the polarization isogeny

For a Riemann form `E` on a lattice `L` in a finite-dimensional complex
vector space `V`, the dual lattice is
`L̂ = {v ∈ V | E(v, L) ⊆ ℤ}`, Mathlib's `BilinForm.dualSubmodule`.
Positivity of `E` makes it nondegenerate. We prove that `L ⊆ L̂`,
that `L̂` is again a discrete full lattice, that the bidual of `L` is
`L`, that some nonzero integer `d` satisfies `d • L̂ ⊆ L`, and
that a principal marking forces `L̂ = L`. The multiplier proof uses a
Gram determinant as its witness. Finally, the identity of `V`
descends to a surjective analytic map `V ⧸ L → V ⧸ L̂` of the actual
Mathlib quotients with finite kernel: the lattice-level polarization
isogeny. The construction does not identify `V ⧸ L̂` with the
quotient of conjugate-linear functionals, nor with the Picard variety
`Pic⁰`.

References: Birkenhake–Lange, *Complex Abelian Varieties*, Ch. 2, §4 and
Ch. 4, §1 (1st ed.); Andrew Snowden, *Abelian varieties (analytic theory)*,
Lecture 3, "Maps of tori" and "The dual torus."
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped Manifold ContDiff BigOperators Matrix
open Complex

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
variable {L : Submodule ℤ V}

@[expose] public section

/-- The dual lattice of `L` with respect to a Riemann form:
`{v | E(v, L) ⊆ ℤ}`. -/
def RiemannForm.dualLattice (R : RiemannForm L) : Submodule ℤ V :=
  R.bilin.dualSubmodule L

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem RiemannForm.mem_dualLattice {R : RiemannForm L} {x : V} :
    x ∈ R.dualLattice ↔ ∀ y ∈ L, ∃ a : ℤ, (a : ℝ) = R.bilin x y := by
  show x ∈ R.bilin.dualSubmodule L ↔ _
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  rw [Submodule.mem_one]
  exact exists_congr fun a => by simp

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
/-- Positivity of a Riemann form makes it nondegenerate as a real
bilinear form. -/
theorem RiemannForm.bilin_nondegenerate (R : RiemannForm L) :
    R.bilin.Nondegenerate := by
  refine ⟨?_, ?_⟩
  · intro x hx
    by_contra hx0
    exact ne_of_gt (R.positive x hx0) (hx (I • x))
  · intro y hy
    by_contra hy0
    have h := hy (I • y)
    have h2 : R.bilin y (I • y) = 0 := by
      have hn := R.alternating.neg_eq (I • y) y
      rw [h, neg_zero] at hn
      exact hn.symm
    exact ne_of_gt (R.positive y hy0) h2

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem RiemannForm.bilin_flip (R : RiemannForm L) :
    R.bilin.flip = -R.bilin := by
  ext x y
  rw [LinearMap.BilinForm.flip_apply, LinearMap.neg_apply, LinearMap.neg_apply]
  exact (R.alternating.neg_eq x y).symm

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem RiemannForm.dualSubmodule_flip (R : RiemannForm L) (N : Submodule ℤ V) :
    R.bilin.flip.dualSubmodule N = R.bilin.dualSubmodule N := by
  rw [R.bilin_flip]
  ext x
  simp only [LinearMap.BilinForm.mem_dualSubmodule]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  rw [LinearMap.neg_apply, LinearMap.neg_apply]
  exact Submodule.neg_mem_iff _

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
/-- Integrality of a Riemann form says the lattice sits inside its
dual lattice. -/
theorem RiemannForm.le_dualLattice (R : RiemannForm L) :
    L ≤ R.dualLattice := by
  intro x hx
  rw [R.mem_dualLattice]
  exact fun y hy => R.integral ⟨x, hx⟩ ⟨y, hy⟩

end

section Lattice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
variable [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
variable {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsScalarTower ℝ ℂ V] in
private theorem RiemannForm.dualLattice_eq_span_dualBasis (R : RiemannForm L) :
    ∃ (n : ℕ) (e : Module.Basis (Fin n) ℝ V),
      Submodule.span ℤ (Set.range e) = L ∧
      R.dualLattice =
        Submodule.span ℤ (Set.range (R.bilin.dualBasis R.bilin_nondegenerate e)) := by
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  refine ⟨Module.finrank ℤ L, (Module.finBasis ℤ L).ofZLatticeBasis ℝ L,
    (Module.finBasis ℤ L).ofZLatticeBasis_span ℝ, ?_⟩
  have h := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) R.bilin
    R.bilin_nondegenerate ((Module.finBasis ℤ L).ofZLatticeBasis ℝ L)
  rwa [(Module.finBasis ℤ L).ofZLatticeBasis_span ℝ] at h

@[expose] public section

/-- The dual lattice of a polarization is discrete. -/
instance (R : RiemannForm L) : DiscreteTopology R.dualLattice := by
  obtain ⟨n, e, _, h⟩ := R.dualLattice_eq_span_dualBasis
  rw [h]
  infer_instance

/-- The dual lattice of a polarization is a full lattice. -/
instance (R : RiemannForm L) : IsZLattice ℝ R.dualLattice where
  span_top := by
    apply eq_top_iff.mpr
    rw [← IsZLattice.span_top (K := ℝ) (L := L)]
    exact Submodule.span_mono (SetLike.coe_subset_coe.mpr R.le_dualLattice)

omit [IsScalarTower ℝ ℂ V] in
/-- Biduality: taking the dual lattice twice (with respect to the same
Riemann form) returns the original lattice. -/
theorem RiemannForm.dualSubmodule_dualLattice (R : RiemannForm L) :
    R.bilin.dualSubmodule R.dualLattice = L := by
  obtain ⟨n, e, heL, hdual⟩ := R.dualLattice_eq_span_dualBasis
  have hflip : R.bilin.flip.dualSubmodule (Submodule.span ℤ (Set.range e)) =
      R.dualLattice := by
    rw [R.dualSubmodule_flip, heL]
    rfl
  rw [← hflip]
  rw [LinearMap.BilinForm.dualSubmodule_dualSubmodule_flip_of_basis _
    R.bilin_nondegenerate e, heL]

omit [IsScalarTower ℝ ℂ V] in
/-- Some nonzero integer `d` satisfies `d • L̂ ⊆ L`. The proof takes
the Gram determinant for a chosen lattice basis as its witness, using
Cramer's rule for the dual-basis coordinates. -/
theorem RiemannForm.exists_smul_dualLattice_le (R : RiemannForm L) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ v ∈ R.dualLattice, d • v ∈ L := by
  classical
  have hB := R.bilin_nondegenerate
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  set bZ := Module.finBasis ℤ L with hbZ
  set e := bZ.ofZLatticeBasis ℝ L with he_def
  set f := R.bilin.dualBasis hB e with hf_def
  have he : ∀ i, e i = (bZ i : V) := fun i => bZ.ofZLatticeBasis_apply ℝ L i
  have hspan_e : Submodule.span ℤ (Set.range e) = L := bZ.ofZLatticeBasis_span ℝ
  have hdual : R.dualLattice = Submodule.span ℤ (Set.range f) := by
    have h := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) R.bilin hB e
    rwa [hspan_e] at h
  choose A hA using fun i j => R.integral (bZ i) (bZ j)
  set G : Matrix _ _ ℤ := Matrix.of A with hG
  set M : Matrix _ _ ℝ := G.map (Int.castRingHom ℝ) with hM_def
  have hM : ∀ i j, M i j = R.bilin (e i) (e j) := by
    intro i j
    have h1 : M i j = (A i j : ℝ) := rfl
    rw [h1, he i, he j]
    exact hA i j
  have hdetM : M.det ≠ 0 := by
    have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).mp hB
    have hTM : LinearMap.BilinForm.toMatrix e R.bilin = M := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, ← hM i j]
    rwa [hTM] at h
  have hdetG : (G.det : ℝ) = M.det := by
    rw [hM_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hd0 : G.det ≠ 0 := by
    intro h0
    exact hdetM (by rw [← hdetG, h0]; simp)
  refine ⟨G.det, hd0, ?_⟩
  have key : ∀ j, G.det • f j ∈ L := by
    intro j
    set c : Fin (Module.finrank ℤ L) → ℝ := fun i => e.repr (f j) i with hc_def
    have hMc : Mᵀ.mulVec c = Pi.single j 1 := by
      funext k
      have h1 : R.bilin (f j) (e k) = ∑ i, M i k * c i := by
        conv_lhs => rw [← e.sum_repr (f j)]
        rw [map_sum]
        simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hc_def]
        exact Finset.sum_congr rfl fun i _ => by rw [← hM i k, mul_comm]
      rw [LinearMap.BilinForm.apply_dualBasis_left hB e j k] at h1
      have h2 : (Mᵀ.mulVec c) k = ∑ i, M i k * c i := by
        rw [Matrix.mulVec_transpose, Matrix.vecMul_apply_eq_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2, ← h1]
      by_cases hkj : k = j
      · simp [hkj]
      · simp [hkj]
    have hadj : ∀ i, (G.det : ℝ) * c i = (((Matrix.adjugate Gᵀ) i j : ℤ) : ℝ) := by
      have h2 : (Matrix.adjugate Mᵀ).mulVec (Mᵀ.mulVec c) = M.det • c := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hMc, Matrix.mulVec_single_one] at h2
      intro i
      have hi := congrFun h2 i
      rw [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hdetG, ← hi]
      have hMT : Mᵀ = Gᵀ.map (Int.castRingHom ℝ) := by
        rw [hM_def, Matrix.transpose_map]
      rw [hMT, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate,
        RingHom.mapMatrix_apply, Matrix.map_apply]
      rfl
    have h3 : (G.det : ℝ) • f j = ∑ i, ((Matrix.adjugate Gᵀ) i j) • e i := by
      conv_lhs => rw [← e.sum_repr (f j), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, hadj i, Int.cast_smul_eq_zsmul]
    have h4 : G.det • f j = (G.det : ℝ) • f j := (Int.cast_smul_eq_zsmul ℝ _ _).symm
    rw [h4, h3]
    refine sum_mem fun i _ => L.smul_mem _ ?_
    rw [he i]
    exact SetLike.coe_mem (bZ i)
  intro v hv
  rw [hdual] at hv
  refine Submodule.span_induction (p := fun x _ => G.det • x ∈ L) ?_ ?_ ?_ ?_ hv
  · rintro x ⟨j, rfl⟩
    exact key j
  · simp
  · intro x y _ _ hx hy
    rw [smul_add]
    exact add_mem hx hy
  · intro a x _ hx
    have : G.det • a • x = a • G.det • x := by
      rw [smul_smul G.det a, smul_smul a G.det, mul_comm]
    rw [this]
    exact L.smul_mem a hx

omit [IsScalarTower ℝ ℂ V] in
/-- A principally marked Riemann form is unimodular: its dual lattice
equals the original lattice. The dual basis of a principal symplectic
marking is the marking itself, with the two halves exchanged and one
sign. -/
theorem RiemannForm.dualLattice_eq_of_principalMarking {ι : Type*} [Fintype ι]
    [DecidableEq ι] (R : RiemannForm L) (B : PrincipalMarking R ι) :
    R.dualLattice = L := by
  classical
  have hB := R.bilin_nondegenerate
  set e := B.basis.ofZLatticeBasis ℝ L with he_def
  have he : ∀ k, e k = (B.basis k : V) := fun k => B.basis.ofZLatticeBasis_apply ℝ L k
  have hspan_e : Submodule.span ℤ (Set.range e) = L := B.basis.ofZLatticeBasis_span ℝ
  have hdual : R.dualLattice =
      Submodule.span ℤ (Set.range (R.bilin.dualBasis hB e)) := by
    have h := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) R.bilin hB e
    rwa [hspan_e] at h
  have hv : ⇑(R.bilin.dualBasis hB e) =
      Sum.elim (fun i => -(e (.inr i))) (fun i => e (.inl i)) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro k m
    cases k with
    | inl i =>
      cases m with
      | inl j =>
        simp only [Sum.elim_inl]
        rw [he (.inr i), he (.inl j), map_neg, LinearMap.neg_apply,
          R.alternating.neg_eq, B.ab]
        simp [eq_comm]
      | inr j =>
        simp only [Sum.elim_inl]
        rw [he (.inr i), he (.inr j), map_neg, LinearMap.neg_apply, B.bb]
        simp
    | inr i =>
      cases m with
      | inl j =>
        simp only [Sum.elim_inr]
        rw [he (.inl i), he (.inl j), B.aa]
        simp
      | inr j =>
        simp only [Sum.elim_inr]
        rw [he (.inl i), he (.inr j), B.ab]
        simp [eq_comm]
  have hspans : Submodule.span ℤ (Set.range (R.bilin.dualBasis hB e)) =
      Submodule.span ℤ (Set.range e) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨k, rfl⟩
      rw [hv]
      cases k with
      | inl i =>
        simp only [Sum.elim_inl]
        exact neg_mem (Submodule.subset_span (Set.mem_range_self (Sum.inr i)))
      | inr i =>
        simp only [Sum.elim_inr]
        exact Submodule.subset_span (Set.mem_range_self (Sum.inl i))
    · rw [Submodule.span_le]
      rintro x ⟨k, rfl⟩
      cases k with
      | inl i =>
        have h : e (.inl i) = (R.bilin.dualBasis hB e) (.inr i) := by
          have h' := congrFun hv (.inr i)
          simp only [Sum.elim_inr] at h'
          exact h'.symm
        rw [h]
        exact Submodule.subset_span (Set.mem_range_self (Sum.inr i))
      | inr i =>
        have h : e (.inr i) = -((R.bilin.dualBasis hB e) (.inl i)) := by
          have h' := congrFun hv (.inl i)
          simp only [Sum.elim_inl] at h'
          rw [h', neg_neg]
        rw [h]
        exact neg_mem (Submodule.subset_span (Set.mem_range_self (Sum.inl i)))
  rw [hdual, hspans, hspan_e]

omit [IsScalarTower ℝ ℂ V] in
/-- The lattice-level polarization isogeny: the identity of `V`
descends to a surjective analytic map `V ⧸ L → V ⧸ L̂` of the actual
quotients, and its kernel (the image of `L̂` in `V ⧸ L`) is finite. -/
theorem RiemannForm.exists_analytic_isogeny_to_dual (R : RiemannForm L) :
    ∃ f : ComplexTorus L → ComplexTorus R.dualLattice,
      (let _ := torusChartedSpace L; let _ := torusChartedSpace R.dualLattice
        ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω f) ∧
      (∀ x, f (QuotientAddGroup.mk x) = QuotientAddGroup.mk x) ∧
      Function.Surjective f ∧ {t | f t = 0}.Finite := by
  classical
  obtain ⟨f, ⟨hf_an, hf_eq⟩, -⟩ := existsUnique_analytic_torus_affine_map L
    R.dualLattice (ContinuousLinearMap.id ℂ V)
    (fun x hx => R.le_dualLattice hx) 0
  have hf_mk : ∀ x, f (QuotientAddGroup.mk x) = QuotientAddGroup.mk x :=
    fun x => by simpa using hf_eq x
  refine ⟨f, hf_an, hf_mk, ?_, ?_⟩
  · intro t
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact ⟨QuotientAddGroup.mk x, hf_mk x⟩
  · obtain ⟨d, hd, hdL⟩ := R.exists_smul_dualLattice_le
    obtain ⟨n, e, -, hdual⟩ := R.dualLattice_eq_span_dualBasis
    set fb := R.bilin.dualBasis R.bilin_nondegenerate e with hfb
    refine Set.Finite.subset (Finset.finite_toSet
      ((Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) (d.natAbs : ℤ)).image
        fun r => (QuotientAddGroup.mk (∑ j, r j • fb j) : ComplexTorus L))) ?_
    intro t ht
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hx : x ∈ R.dualLattice := by
      have h : (QuotientAddGroup.mk x : ComplexTorus R.dualLattice) = 0 := by
        rw [← hf_mk x]
        exact ht
      exact (QuotientAddGroup.eq_zero_iff x).mp h
    rw [hdual] at hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
    have hdecomp : x - ∑ j, (c j % d) • fb j ∈ L := by
      have hsum : x - ∑ j, (c j % d) • fb j = ∑ j, (c j / d) • (d • fb j) := by
        rw [← hc, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcoef : c j - c j % d = (c j / d) * d := by
          have h := Int.mul_ediv_add_emod (c j) d
          linear_combination -h
        rw [← sub_smul, hcoef, smul_smul]
      rw [hsum]
      refine sum_mem fun j _ => L.smul_mem _ ?_
      exact hdL _ (hdual.symm ▸ Submodule.subset_span (Set.mem_range_self j))
    have hmk : (QuotientAddGroup.mk x : ComplexTorus L) =
        QuotientAddGroup.mk (∑ j, (c j % d) • fb j) := by
      apply QuotientAddGroup.eq.mpr
      show -x + (∑ j, (c j % d) • fb j) ∈ L
      have h := L.neg_mem hdecomp
      rwa [neg_sub, sub_eq_add_neg, add_comm] at h
    rw [hmk]
    refine Finset.mem_image.mpr ⟨fun j => c j % d, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Ico]
    refine ⟨Int.emod_nonneg _ hd, ?_⟩
    have h := Int.emod_lt (c j) hd
    simpa using h

end

end Lattice

end

end TruthMines.Core.AlgebraicGeometry.Hodge
