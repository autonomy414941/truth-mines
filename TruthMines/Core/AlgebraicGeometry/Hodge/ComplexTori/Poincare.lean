module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.Morphisms
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Poincaré complete reducibility for polarized complex tori

The orthogonal complement of a compact complex subtorus of a polarized
one is a compact polarized subtorus. The sum of the two embeddings is a
finite holomorphic covering on the actual product of group quotients.
This is the analytic proof of Ribet–Stein, Theorem 13.3.8.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

@[expose] public section

open Complex
open scoped Manifold ContDiff Matrix Topology
open Set Filter

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
variable {L : Submodule ℤ V}

/-- The intersection of an integer lattice with a complex subspace, on the subspace. -/
def sublattice (L : Submodule ℤ V) (U : Submodule ℂ V) : Submodule ℤ U :=
  ZLattice.comap ℝ L (U.subtype.restrictScalars ℝ)

omit [FiniteDimensional ℝ V] in
/-- Restricting a discrete period lattice to a complex subspace preserves discreteness. -/
theorem sublattice_discrete (L : Submodule ℤ V) [DiscreteTopology L]
    (U : Submodule ℂ V) : DiscreteTopology (sublattice L U) :=
  ZLattice.comap_discreteTopology ℝ L continuous_subtype_val Subtype.val_injective

/-- The orthogonal complement for an integral Riemann form, as a complex subspace. -/
def riemannOrthogonal (R : RiemannForm L) (U : Submodule ℂ V) : Submodule ℂ V where
  carrier := {x | ∀ u ∈ U, R.bilin u x = 0}
  add_mem' := by
    intro x y hx hy u hu
    rw [map_add, hx u hu, hy u hu, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro a x hx u hu
    have hIx : R.bilin u (I • x) = 0 := by
      have h := R.compatible u (I • x)
      rw [smul_smul, I_mul_I, neg_one_smul, map_neg, hx (I • u) (U.smul_mem I hu),
        neg_zero] at h
      exact h.symm
    have ha : a • x = a.re • x + a.im • (I • x) := by
      conv_lhs => rw [← Complex.re_add_im a]
      rw [add_smul, mul_smul]
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    change R.bilin u (a • x) = 0
    simp only [ha, map_add, map_smulₛₗ, RingHom.id_apply, hx u hu, hIx, smul_zero, add_zero]

/-- Positivity implies that a complex subspace and its Riemann-orthogonal are complementary. -/
theorem riemannOrthogonal_isCompl (R : RiemannForm L) (U : Submodule ℂ V) :
    IsCompl U (riemannOrthogonal R U) := by
  apply (Submodule.isCompl_restrictScalars_iff ℝ).1
  change IsCompl (U.restrictScalars ℝ) (R.bilin.orthogonal (U.restrictScalars ℝ))
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint R.alternating.isRefl).2
  refine Submodule.disjoint_def.2 ?_
  intro x hx hox
  by_contra h
  have hz := (LinearMap.BilinForm.mem_orthogonal_iff.1 hox) (I • x) (U.smul_mem I hx)
  exact (ne_of_gt (R.positive x h)) (R.alternating.eq_iff.1 hz)

private theorem det_mul_eq_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (x : ι → ℝ) (b : ι → ℤ)
    (h : M.map (Int.castRingHom ℝ) *ᵥ x = fun i => (b i : ℝ)) (i : ι) :
    (M.det : ℝ) * x i = ((M.adjugate *ᵥ b) i : ℝ) := by
  let f := Int.castRingHom ℝ
  let A := M.map f
  change A *ᵥ x = f ∘ b at h
  change f M.det * x i = f ((M.adjugate *ᵥ b) i)
  rw [f.map_det M, f.map_mulVec]
  change A.det * x i = (f.mapMatrix M.adjugate *ᵥ (f ∘ b)) i
  rw [f.map_adjugate]
  change A.det * x i = (A.adjugate *ᵥ (f ∘ b)) i
  rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  rfl

private theorem matrix_mulVec_basis {ι X : Type*} [Fintype ι] [AddCommGroup X]
    [Module ℝ X] (E : LinearMap.BilinForm ℝ X) (B : Module.Basis ι ℝ X) (c : ι → ℝ) :
    (fun i j => E (B i) (B j) : Matrix ι ι ℝ) *ᵥ c =
      fun i => E (B i) (B.equivFun.symm c) := by
  funext i
  rw [B.equivFun_symm_apply, map_sum]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Clearing the determinant of the integral Gram matrix makes the projection preserve periods. -/
private theorem exists_projection_denominator (R : RiemannForm L) (U : Submodule ℂ V)
    [DiscreteTopology L] [DiscreteTopology (sublattice L U)]
    [IsZLattice ℝ (sublattice L U)] :
    let P := U.projectionOnto (riemannOrthogonal R U) (riemannOrthogonal_isCompl R U)
    ∃ d : ℤ, d ≠ 0 ∧ ∀ l : L, d • P (l : V) ∈ sublattice L U := by
  classical
  dsimp only
  let W := riemannOrthogonal R U
  let hC : IsCompl U W := riemannOrthogonal_isCompl R U
  let P := U.projectionOnto W hC
  let Q := W.projectionOnto U hC.symm
  let K := sublattice L U
  let _ : DiscreteTopology K := ‹DiscreteTopology (sublattice L U)›
  let _ : IsZLattice ℝ K := ‹IsZLattice ℝ (sublattice L U)›
  let _ : FiniteDimensional ℝ U := FiniteDimensional.of_injective
    (U.subtype.restrictScalars ℝ) Subtype.val_injective
  let _ : Module.Free ℤ K := ZLattice.module_free ℝ K
  let _ : Module.Finite ℤ K := ZLattice.module_finite ℝ K
  let ι := Module.Free.ChooseBasisIndex ℤ K
  let e : Module.Basis ι ℤ K := Module.Free.chooseBasis ℤ K
  let _ : Fintype ι := Fintype.ofFinite ι
  let eR : Module.Basis ι ℝ U := e.ofZLatticeBasis ℝ K
  let E : LinearMap.BilinForm ℝ U := R.bilin.restrict (U.restrictScalars ℝ)
  let cL : K → L := fun x => ⟨(x.val : V), x.property⟩
  let G : Matrix ι ι ℝ := fun i j => E (eR i) (eR j)
  let GI : Matrix ι ι ℤ := fun i j => (R.integral (cL (e i)) (cL (e j))).choose
  have hG : GI.map (Int.castRingHom ℝ) = G := by
    ext i j
    change ((GI i j : ℤ) : ℝ) = E (eR i) (eR j)
    rw [show eR i = (e i : U) from e.ofZLatticeBasis_apply ℝ K i,
      show eR j = (e j : U) from e.ofZLatticeBasis_apply ℝ K j]
    change ((R.integral (cL (e i)) (cL (e j))).choose : ℝ) =
      R.bilin ((cL (e i) : L) : V) ((cL (e j) : L) : V)
    exact (R.integral (cL (e i)) (cL (e j))).choose_spec
  have hGinj : Function.Injective G.mulVec := by
    change Function.Injective G.mulVecLin
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    let u := eR.equivFun.symm c
    have hrow : ∀ i, E (eR i) u = 0 := by
      have h := (matrix_mulVec_basis E eR c).symm.trans
        (show G *ᵥ c = 0 from hc)
      exact fun i => congrFun h i
    have hw : (u : V) ∈ W := by
      intro v hv
      change E (⟨v,hv⟩ : U) u = 0
      rw [← eR.sum_repr (⟨v,hv⟩ : U)]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        hrow, smul_zero, Finset.sum_const_zero]
    have hu : u = 0 := Subtype.ext <|
      Submodule.disjoint_def.1 hC.disjoint (u : V) u.property hw
    calc
      c = eR.equivFun u := (eR.equivFun.apply_symm_apply c).symm
      _ = 0 := by rw [hu, map_zero]
  have hd : GI.det ≠ 0 := by
    have hGd : G.det ≠ 0 :=
      ((G.isUnit_iff_isUnit_det).1 (Matrix.mulVec_injective_iff_isUnit.1 hGinj)).ne_zero
    rw [← hG] at hGd
    change ((Int.castRingHom ℝ).mapMatrix GI).det ≠ 0 at hGd
    rw [← (Int.castRingHom ℝ).map_det GI] at hGd
    intro h
    simp [h] at hGd
  refine ⟨GI.det, hd, ?_⟩
  intro l
  change GI.det • P (l : V) ∈ K
  let b : ι → ℤ := fun i => (R.integral (cL (e i)) l).choose
  let x : ι → ℝ := eR.equivFun (P (l : V))
  have hGx : GI.map (Int.castRingHom ℝ) *ᵥ x = fun i => (b i : ℝ) := by
    rw [hG, show G *ᵥ x = fun i => E (eR i) (eR.equivFun.symm x)
      from matrix_mulVec_basis E eR x]
    funext i
    rw [show eR.equivFun.symm x = P (l : V) from eR.equivFun.symm_apply_apply _]
    have hpq : ((P (l : V) : U) : V) + (Q (l : V) : V) = l :=
      Submodule.projection_add_projection_eq_self hC (l : V)
    have hzero : R.bilin ((eR i : U) : V) (Q (l : V) : V) = 0 :=
      (Q (l : V)).property ((eR i : U) : V) (eR i).property
    have he : ((eR i : U) : V) = ((cL (e i) : L) : V) := by
      exact congrArg Subtype.val (e.ofZLatticeBasis_apply ℝ K i)
    change R.bilin ((eR i : U) : V) (P (l : V) : V) = (b i : ℝ)
    calc
      _ = R.bilin ((eR i : U) : V) (((P (l : V) : U) : V) + (Q (l : V) : V)) := by
        rw [map_add, hzero, add_zero]
      _ = (b i : ℝ) := by
        rw [hpq,he]
        exact (R.integral (cL (e i)) l).choose_spec.symm
  have hx (i : ι) : eR.repr (GI.det • P (l : V)) i =
      ((GI.adjugate *ᵥ b) i : ℝ) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact det_mul_eq_int GI x b hGx i
  rw [← eR.sum_repr (GI.det • P (l : V))]
  apply Submodule.sum_mem
  intro i hi
  rw [hx i, Int.cast_smul_eq_zsmul ℝ, show eR i = (e i : U) from e.ofZLatticeBasis_apply ℝ K i]
  exact K.smul_mem _ (e i).property

/-- A Riemann form restricts to the intersection lattice of a complex subspace. -/
def RiemannForm.restrict (R : RiemannForm L) (U : Submodule ℂ V) :
    RiemannForm (sublattice L U) where
  bilin := R.bilin.restrict (U.restrictScalars ℝ)
  alternating := fun u => R.alternating (u : V)
  compatible := fun u v => R.compatible (u : V) (v : V)
  positive := fun u hu => R.positive (u : V) (fun h => hu (Subtype.ext h))
  integral := fun u v => R.integral ⟨_, u.property⟩ ⟨_, v.property⟩

/-- The orthogonal complement to a full-period subspace again has a full period lattice. -/
theorem orthogonal_sublattice_full (R : RiemannForm L) (U : Submodule ℂ V)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology (sublattice L U)]
    [IsZLattice ℝ (sublattice L U)] :
    let _ := sublattice_discrete L (riemannOrthogonal R U)
    IsZLattice ℝ (sublattice L (riemannOrthogonal R U)) := by
  let W := riemannOrthogonal R U
  let hC : IsCompl U W := riemannOrthogonal_isCompl R U
  let K := sublattice L W
  let _ : DiscreteTopology K := sublattice_discrete L W
  let P := U.projectionOnto W hC
  let Q₀ := W.projectionOnto U hC.symm
  let Q := Q₀.restrictScalars ℝ
  obtain ⟨d, hd, hp⟩ := exists_projection_denominator R U
  refine IsZLattice.mk ?_
  have hspan : Submodule.span ℝ (Q '' (L : Set V)) = ⊤ := by
    rw [← Submodule.map_span, IsZLattice.span_top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (Submodule.projectionOnto_surjective hC.symm)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.2
  rintro _ ⟨x, hx, rfl⟩
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hp' : d • (P x : V) ∈ L := hp ⟨x, hx⟩
  have hD : (P x : V) + (Q x : V) = x := Submodule.projection_add_projection_eq_self hC x
  have hq' : d • Q x ∈ K := by
    change d • (Q x : V) ∈ L
    have hs : d • (P x : V) + d • (Q x : V) = d • x := by
      rw [← smul_add, hD]
    rw [show d • (Q x : V) = d • x - d • (P x : V) by
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hs)]
    exact L.sub_mem (L.smul_mem _ hx) hp'
  have hQ : Q x = (d : ℝ)⁻¹ • (d • Q x : W) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, inv_mul_cancel₀ hdR, one_smul]
  rw [hQ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hq')

private def sublatticeInclusion (L : Submodule ℤ V) (W : Submodule ℂ V) :
    ComplexTorus (sublattice L W) →+ ComplexTorus L :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' L.toAddSubgroup).comp W.subtype.toAddMonoidHom)
    (fun _ h => (QuotientAddGroup.eq_zero_iff _).2 h)

omit [FiniteDimensional ℝ V] in
private theorem sublatticeInclusion_injective (L : Submodule ℤ V) (W : Submodule ℂ V) :
    Function.Injective (sublatticeInclusion L W) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).1
  apply (AddSubgroup.eq_bot_iff_forall _).2
  intro x hx
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective x
  apply (QuotientAddGroup.eq_zero_iff _).2
  change (v : V) ∈ L.toAddSubgroup
  change QuotientAddGroup.mk (s := L.toAddSubgroup) (v : V) = 0 at hx
  exact (QuotientAddGroup.eq_zero_iff (v : V)).1 hx

private theorem isLocalHomeomorph_prod_map
    {X₁ X₂ Y₁ Y₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f : X₁ → Y₁} {g : X₂ → Y₂}
    (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  intro x
  obtain ⟨ef, hx, rfl⟩ := hf x.1
  obtain ⟨eg, hy, rfl⟩ := hg x.2
  exact ⟨ef.prod eg, ⟨hx, hy⟩, rfl⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [FiniteDimensional ℝ X]

/-- The analytic statement of Poincaré complete reducibility, on arbitrary
full discrete period lattices and an arbitrary injective analytic group
homomorphism. A solution must exhibit the complementary polarized torus
and the surjective finite holomorphic covering induced by addition. -/
def PoincareCompleteReducibility (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Submodule ℤ X) [DiscreteTopology K] [IsZLattice ℝ K]
    (R : RiemannForm L) (i : ComplexTorus K →+ ComplexTorus L) : Prop :=
  let _ := torusChartedSpace K
  let _ := torusChartedSpace L
  ContMDiff 𝓘(ℂ, X) 𝓘(ℂ, V) ω i → Function.Injective i →
    ∃ A : X →L[ℂ] V, (∀ z, i (QuotientAddGroup.mk z) = QuotientAddGroup.mk (A z)) ∧
      ∃ W : Submodule ℂ V, W = riemannOrthogonal R A.toLinearMap.range ∧
        let M := sublattice L W
        let _ := sublattice_discrete L W
        let _ := torusChartedSpace M
        IsZLattice ℝ M ∧
          ∃ R_M : RiemannForm M, R_M = R.restrict W ∧
            ∃ j : ComplexTorus M →+ ComplexTorus L,
              Topology.IsClosedEmbedding j ∧ ContMDiff 𝓘(ℂ, W) 𝓘(ℂ, V) ω j ∧
              (∀ z : W, j (QuotientAddGroup.mk z) = QuotientAddGroup.mk (z : V)) ∧
              ∃ F : ComplexTorus K × ComplexTorus M →+ ComplexTorus L,
                (∀ z : ComplexTorus K × ComplexTorus M, F z = i z.1 + j z.2) ∧
                ContMDiff (𝓘(ℂ, X).prod 𝓘(ℂ, W)) 𝓘(ℂ, V) ω F ∧
                Function.Surjective F ∧ IsCoveringMap F ∧ Finite F.ker

/-- Poincaré complete reducibility on compact polarized analytic tori. -/
theorem poincare_complete_reducibility
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (K : Submodule ℤ X) [DiscreteTopology K] [IsZLattice ℝ K]
    (R : RiemannForm L) (i : ComplexTorus K →+ ComplexTorus L) :
    PoincareCompleteReducibility L K R i := by
  let _ := torusChartedSpace L
  let _ := torusChartedSpace K
  intro hi hii
  let p := QuotientAddGroup.mk' K.toAddSubgroup
  let r := QuotientAddGroup.mk' L.toAddSubgroup
  obtain ⟨A, ⟨_, hA₀⟩, _⟩ := torus_analytic_affine K L i hi
  have hA (x : X) : i (p x) = r (A x) := by
    change i (QuotientAddGroup.mk x) = QuotientAddGroup.mk (A x)
    simpa only [map_zero, zero_add] using hA₀ x
  have hAM (x : X) : A x ∈ L ↔ x ∈ K := by
    change A x ∈ L.toAddSubgroup ↔ x ∈ K.toAddSubgroup
    rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.eq_zero_iff]
    change r (A x) = 0 ↔ p x = 0
    rw [← hA x, ← i.map_zero, hii.eq_iff]
  have hAi : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hline (z : ℂ) : p (z • x) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 <| (hAM _).1 <| by
        rw [map_smul, show A x = 0 from hx, smul_zero]
        exact L.zero_mem
    have h := (torus_projection_covering K).const_of_comp
      (g := fun z : ℂ => z • x) (continuous_id.smul continuous_const)
      (fun a b => (hline a).trans (hline b).symm) 1 0
    simpa only [one_smul, zero_smul] using h
  let U := A.toLinearMap.range
  let B : X ≃ₗ[ℂ] U := LinearEquiv.ofInjective A.toLinearMap hAi
  let _ : FiniteDimensional ℝ U := FiniteDimensional.of_injective
    (U.subtype.restrictScalars ℝ) Subtype.val_injective
  let Bℝ := (B.restrictScalars ℝ).toContinuousLinearEquiv
  let _ : DiscreteTopology (sublattice L U) := sublattice_discrete L U
  have hKU : ZLattice.comap ℝ K Bℝ.symm.toLinearMap = sublattice L U := by
    ext u
    change Bℝ.symm u ∈ K ↔ (u : V) ∈ L
    have he : A (Bℝ.symm u) = (u : V) :=
      congrArg Subtype.val (Bℝ.apply_symm_apply u)
    rw [← hAM (Bℝ.symm u), he]
  let _ : DiscreteTopology (ZLattice.comap ℝ K Bℝ.symm.toLinearMap) :=
    ZLattice.comap_discreteTopology ℝ K Bℝ.symm.continuous Bℝ.symm.injective
  let _ : IsZLattice ℝ (sublattice L U) := ⟨by
    have hk : IsZLattice ℝ (ZLattice.comap ℝ K Bℝ.symm.toLinearMap) := inferInstance
    have h := hk.span_top
    rw [hKU] at h
    exact h⟩
  let W := riemannOrthogonal R U
  let hC : IsCompl U W := riemannOrthogonal_isCompl R U
  let _ : FiniteDimensional ℝ W := FiniteDimensional.of_injective
    (W.subtype.restrictScalars ℝ) Subtype.val_injective
  let M := sublattice L W
  let _ : DiscreteTopology M := sublattice_discrete L W
  let _ : IsZLattice ℝ M := orthogonal_sublattice_full R U
  let _ := torusChartedSpace M
  let j := sublatticeInclusion L W
  let F := i.coprod j
  let D : (X × W) ≃ₗ[ℂ] V :=
    (B.prodCongr (LinearEquiv.refl ℂ W)).trans (U.prodEquivOfIsCompl W hC)
  let DH := (D.restrictScalars ℝ).toContinuousLinearEquiv.toHomeomorph
  have hD (z : X × W) : D z = A z.1 + (z.2 : V) := rfl
  let s := QuotientAddGroup.mk' M.toAddSubgroup
  let prodq : X × W → ComplexTorus K × ComplexTorus M := Prod.map p s
  have hF (z : X × W) : F (prodq z) = r (D z) := by
    change i (p z.1) + r (z.2 : V) = r (D z)
    rw [hA, hD, map_add]
  have hDanalytic : ContDiff ℂ ω (D : X × W → V) := by
    rw [show (D : X × W → V) = fun z => A z.1 + W.subtypeL z.2 from funext hD]
    exact (A.contDiff.comp contDiff_fst).add (W.subtypeL.contDiff.comp contDiff_snd)
  have hFanalytic : ContMDiff (𝓘(ℂ, X).prod 𝓘(ℂ, W)) 𝓘(ℂ, V) ω F :=
    torus_contMDiff_of_analytic_prod_lift K M L F D hDanalytic hF
  have hFlocal : IsLocalHomeomorph F := by
    have hProd : IsLocalHomeomorph prodq :=
      isLocalHomeomorph_prod_map (torus_projection_covering K).isLocalHomeomorph
        (torus_projection_covering M).isLocalHomeomorph
    have hProdSurj : Function.Surjective prodq :=
      QuotientAddGroup.mk_surjective.prodMap QuotientAddGroup.mk_surjective
    have hcomp : IsLocalHomeomorph (F ∘ prodq) := by
      rw [show F ∘ prodq = r ∘ DH from funext hF]
      exact (torus_projection_covering L).isLocalHomeomorph.comp DH.isLocalHomeomorph
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2
    simpa only [Set.image_univ, hProdSurj.range_eq] using
      hcomp.isLocalHomeomorphOn.of_comp_right
        (s := Set.univ) hProd.isLocalHomeomorphOn
  let _ : CompactSpace (ComplexTorus K) := torus_compact K
  let _ : CompactSpace (ComplexTorus M) := torus_compact M
  let _ : DiscreteTopology K.toAddSubgroup := ‹DiscreteTopology K›
  let _ : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
  let _ : DiscreteTopology M.toAddSubgroup := ‹DiscreteTopology M›
  let _ : IsClosed (K.toAddSubgroup : Set X) := AddSubgroup.isClosed_of_discreteTopology
  let _ : IsClosed (L.toAddSubgroup : Set V) := AddSubgroup.isClosed_of_discreteTopology
  let _ : IsClosed (M.toAddSubgroup : Set W) := AddSubgroup.isClosed_of_discreteTopology
  have hFc : IsCoveringMap F := isLocalHomeomorph_iff_isCoveringMap.1 hFlocal
  have hFin : Finite F.ker := by
    change Finite (F ⁻¹' {0})
    let _ := (hFc 0).discreteTopology_fiber
    let _ : CompactSpace (F ⁻¹' {0}) :=
      isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hFlocal.continuous).isCompact
    exact finite_of_compact_of_discrete
  have hj : ContMDiff 𝓘(ℂ, W) 𝓘(ℂ, V) ω j :=
    torus_contMDiff_of_lift M L j W.subtypeL (fun _ => rfl)
  have hjClosed : Topology.IsClosedEmbedding j :=
    hj.continuous.isClosedEmbedding (sublatticeInclusion_injective L W)
  refine ⟨A, hA, W, rfl, inferInstance, R.restrict W, rfl,
    j, hjClosed, hj, fun _ => rfl, F, fun _ => rfl, hFanalytic, ?_, hFc, hFin⟩
  intro t
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨prodq (D.symm v), ?_⟩
  rw [hF,D.apply_symm_apply]
  rfl

end
end
end TruthMines.Core.AlgebraicGeometry.Hodge
