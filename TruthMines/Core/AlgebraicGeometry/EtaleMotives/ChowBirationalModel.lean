/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperGraphChart

/-! # Chow's birational comparison model over a field

For an arbitrary integral **separated** variety one constructs an integral
proper birational modification admitting common affine neighborhoods of
finite sets. No quasi-projectivity assumption on the variety is needed.
This is the finite-coordinate graph construction in Chow's lemma
(Stacks Project, Lemma 30.18.1), in the (AF) form used for integral
intersection theory.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem generic_factors_through_chart {U : Scheme.{u}} (i : U ⟶ X)
    [IsOpenImmersion i] [Nonempty U] : ∃ e : genericSpec X ⟶ U, e ≫ i = genericMap X := by
  have hg : genericPoint X ∈ i.opensRange := ((genericPoint_spec X).mem_open_set_iff i.opensRange.isOpen).mpr
    ⟨i (Classical.arbitrary U),trivial,Set.mem_range_self _⟩
  have : Subsingleton (genericSpec X) := inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
  have hr : Set.range (genericMap X) ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (genericPoint (genericSpec X)),genericMap_generic]
    exact hg
  exact ⟨IsOpenImmersion.lift i (genericMap X) hr,IsOpenImmersion.lift_fac ..⟩

/-- A finite-type integral separated scheme over any field admits a proper
dominant comparison inducing an isomorphism on function fields and whose
integral source satisfies (AF). A product of genuine projective lines
records the affine generators on a finite chart cover; its graph is
quasi-finite and separated over that product. -/
theorem exists_proper_birational_AF_model [_root_.AlgebraicGeometry.IsNoetherian X]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s] :
    ∃ (G : Scheme.{u}) (_ : IsIntegral G) (_ : _root_.AlgebraicGeometry.IsNoetherian G)
      (p : G ⟶ X) (_ : IsProper p) (_ : IsDominant p),
      Function.Bijective (functionFieldMapOfGeneric p (map_generic_of_dominant p)) ∧
      HasFiniteAffineNeighborhoods G := by
  classical
  let 𝒰 := X.affineCover.finiteSubcover
  have hu (i : 𝒰.I₀) : Nonempty (𝒰.X i) := by
    obtain ⟨z,_⟩ := X.affineCover.covers i.val
    exact ⟨z⟩
  choose e he using (fun i : 𝒰.I₀ ↦ generic_factors_through_chart (𝒰.f i))
  choose I hI c hc hsep using (fun i : 𝒰.I₀ ↦ exists_joint_projective_coordinates (𝒰.f i ≫ s))
  let : ∀ i, Fintype (I i) := hI
  let J := (i : 𝒰.I₀) × I i
  let C (z : J) := e z.1 ≫ c z.1 z.2
  let t₀ (_ : J) := ProjectiveLine.toBase K
  have hb (z : J) : C z ≫ t₀ z = genericMap X ≫ s := by
    change (e z.1 ≫ c z.1 z.2) ≫ ProjectiveLine.toBase K = genericMap X ≫ s
    rw [Category.assoc,hc,← Category.assoc,he]
  have hAF : HasFiniteAffineNeighborhoods (ProjectiveLine.lineScheme K) :=
    finiteAffineNeighborhoods_quasiProjective (ProjectiveLine.grading K) (𝟙 _)
  obtain ⟨P,t,ht,hP,v,hv,H⟩ := finite_proper_coordinates (genericMap X ≫ s) t₀ (fun _ ↦ hAF)
    C hb Finset.univ
  choose π hπ hvπ using fun z : J ↦ H z (Finset.mem_univ z)
  obtain ⟨G,hG,hN,j,hj,a,ha,p,hp,hdom,q,rfl,rfl,hap,haq,hfield⟩ :=
    exists_proper_generic_graph s t v hv
  let p := j ≫ pullback.fst s t
  let q := j ≫ pullback.snd s t
  have hrel : p ≫ s = q ≫ t := by simp [p,q,pullback.condition]
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (j ≫ pullback.snd s t))
  have : IsSeparated q := inferInstanceAs (IsSeparated (j ≫ pullback.snd s t))
  have hloc (i : 𝒰.I₀) : Mono (pullback.fst p (𝒰.f i) ≫ q) := by
    apply restricted_graph_projection_mono s t j a (𝒰.f i) (e i)
      (by simpa [Category.assoc] using hap.trans (he i).symm)
      (c i) (hc i) (hsep i) (fun l ↦ π ⟨i,l⟩) (fun l ↦ hπ ⟨i,l⟩)
    intro l
    simpa only [Category.assoc,C] using (congrArg (· ≫ π ⟨i,l⟩) haq).trans (hvπ ⟨i,l⟩)
  have : LocallyQuasiFinite q := by
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyQuasiFinite) (𝒰.pullback₁ p)).mpr
    intro i
    change LocallyQuasiFinite (pullback.fst p (𝒰.f i) ≫ q)
    infer_instance
  exact ⟨G,hG,hN,p,hp,hdom,hfield,finiteAffineNeighborhoods_of_quasiFinite q hP⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
