module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# The connecting sequence in degree one

Transfer the abstract group-cohomology connecting sequence to Mathlib's native
continuous first cohomology for discrete modules with locally constant orbits.
-/


namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

open CategoryTheory ShortComplex groupCohomology Rep Representation
noncomputable section

universe w

variable {k G : Type w} [CommRing k] [Group G] [TopologicalSpace G]

private abbrev classCoeffMap {A B : Rep.{w,w,w} k G} (f : A ⟶ B) :
    continuousClasses A →ₗ[k] continuousClasses B :=
  mapContinuous (MonoidHom.id G) continuous_id f

private theorem class_preimage_of_injective
    {A B : Rep.{w,w,w} k G} (f : A ⟶ B) (hf : Function.Injective f.hom)
    (hB : ∀ b : B, IsLocallyConstant (fun g : G => B.ρ g b))
    {y : H1 A} (hy : groupCohomology.map (MonoidHom.id G) f 1 y ∈ continuousClasses B) :
    y ∈ continuousClasses A := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (H1π A)).1 inferInstance y
  rw [H1π_comp_map_apply] at hy
  have hl := (cocycle_locallyConstant_iff_class B hB _).mp hy
  have he : IsLocallyConstant (f.hom ∘ (z : G → A)) := hl
  exact (mem_continuousClasses_iff A (H1π A z)).2
    ⟨z,IsLocallyConstant.desc _ f.hom he hf,rfl⟩

private theorem class_exact
    {X : ShortComplex (Rep.{w,w,w} k G)} (hX : X.ShortExact)
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b)) :
    Function.Exact (classCoeffMap X.f) (classCoeffMap X.g) := by
  have hx := (ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₂_exact hX 1)
  change Function.Exact (groupCohomology.map (MonoidHom.id G) X.f 1).hom
    (groupCohomology.map (MonoidHom.id G) X.g 1).hom at hx
  intro z
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := (hx (z : H1 X.X₂)).1 (congrArg Subtype.val hz)
    refine ⟨⟨y,class_preimage_of_injective X.f ((Rep.mono_iff_injective X.f).1 hX.mono_f)
      hB (hy.symm ▸ z.prop)⟩, Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact Subtype.ext ((hx _).2 ⟨(y : H1 X.X₁),rfl⟩)

private def abstractConnecting {X : ShortComplex (Rep.{w,w,w} k G)} (hX : X.ShortExact) :
    X.X₃.ρ.invariants →ₗ[k] H1 X.X₁ :=
  (groupCohomology.δ hX 0 1 rfl).hom.comp (H0Iso X.X₃).inv.hom

private theorem connecting_mem_class
    {X : ShortComplex (Rep.{w,w,w} k G)} (hX : X.ShortExact)
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))
    (a : X.X₃.ρ.invariants) :
    abstractConnecting hX a ∈ continuousClasses X.X₁ := by
  obtain ⟨b,hb⟩ := (Rep.epi_iff_surjective X.g).1 hX.epi_g (a : X.X₃)
  have hfe := (ShortExact.moduleCat_exact_iff_function_exact _).1
    (hX.exact.map (forget₂ (Rep.{w,w,w} k G) (ModuleCat k)))
  change Function.Exact X.f.hom X.g.hom at hfe
  have hgb (g : G) : X.g.hom (X.X₂.ρ g b - b) = 0 := by
    rw [map_sub, Rep.hom_comm_apply, hb, a.prop, sub_self]
  choose d hd using fun g => (hfe _).1 (hgb g)
  have he : X.f.hom ∘ d = d₀₁ X.X₂ b := by
    funext g
    exact hd g
  have hLoc : IsLocallyConstant (X.f.hom ∘ d) := by
    rw [he]
    exact (hB b).sub (IsLocallyConstant.const b)
  change groupCohomology.δ hX 0 1 rfl ((H0Iso X.X₃).inv a) ∈ continuousClasses X.X₁
  rw [δ₀_apply hX a b hb d he]
  exact ⟨_,IsLocallyConstant.desc d X.f.hom hLoc ((Rep.mono_iff_injective X.f).1 hX.mono_f),rfl⟩

private def classConnecting {X : ShortComplex (Rep.{w,w,w} k G)} (hX : X.ShortExact)
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b)) :
    X.X₃.ρ.invariants →ₗ[k] continuousClasses X.X₁ :=
  (abstractConnecting hX).codRestrict _ (connecting_mem_class hX hB)

private theorem classConnecting_exact
    {X : ShortComplex (Rep.{w,w,w} k G)} (hX : X.ShortExact)
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b)) :
    Function.Exact (classConnecting hX hB) (classCoeffMap X.f) := by
  have hx := (ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₁_exact hX (i := 0) (j := 1) rfl)
  change Function.Exact (groupCohomology.δ hX 0 1 rfl)
    (groupCohomology.map (MonoidHom.id G) X.f 1) at hx
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (hx (y : H1 X.X₁)).1 (congrArg Subtype.val hy)
    refine ⟨(H0Iso X.X₃).hom x, Subtype.ext ?_⟩
    change groupCohomology.δ hX 0 1 rfl ((H0Iso X.X₃).inv ((H0Iso X.X₃).hom x)) = _
    have hxx : (H0Iso X.X₃).inv ((H0Iso X.X₃).hom x) = x :=
      congr($((H0Iso X.X₃).hom_inv_id) x)
    rw [hxx]
    exact hx
  · rintro ⟨z,rfl⟩
    exact Subtype.ext ((hx _).2 ⟨(H0Iso X.X₃).inv z,rfl⟩)

private theorem invariantMap_classConnecting_exact
    {X : ShortComplex (Rep.{w,w,w} k G)} (hX : X.ShortExact)
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b)) :
    Function.Exact ((invariantsFunctor k G).map X.g) (classConnecting hX hB) := by
  have hx := (ShortExact.moduleCat_exact_iff_function_exact _).1
    (mapShortComplex₃_exact hX (i := 0) (j := 1) rfl)
  change Function.Exact (groupCohomology.map (MonoidHom.id G) X.g 0)
    (groupCohomology.δ hX 0 1 rfl) at hx
  have he (y : groupCohomology X.X₂ 0) :
      (H0Iso X.X₃).hom (groupCohomology.map (MonoidHom.id G) X.g 0 y) =
        (invariantsFunctor k G).map X.g ((H0Iso X.X₂).hom y) :=
    congr($(map_id_comp_H0Iso_hom X.g) y)
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (hx ((H0Iso X.X₃).inv y)).1 (congrArg Subtype.val hy)
    refine ⟨(H0Iso X.X₂).hom x,?_⟩
    rw [← he,hx]
    exact congr($((H0Iso X.X₃).inv_hom_id) y)
  · rintro ⟨z,rfl⟩
    apply Subtype.ext
    change groupCohomology.δ hX 0 1 rfl
      ((H0Iso X.X₃).inv ((invariantsFunctor k G).map X.g z)) = 0
    let q := (H0Iso X.X₂).inv z
    have hz : (H0Iso X.X₂).hom q = z := by
      exact congr($((H0Iso X.X₂).inv_hom_id) z)
    rw [← hz,← he]
    have hw : (H0Iso X.X₃).inv ((H0Iso X.X₃).hom
        (groupCohomology.map (MonoidHom.id G) X.g 0 q)) =
        groupCohomology.map (MonoidHom.id G) X.g 0 q :=
      congr($((H0Iso X.X₃).hom_inv_id) _)
    rw [hw]
    exact (hx _).2 ⟨q,rfl⟩


end

end TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

open CategoryTheory ShortComplex Rep groupCohomology

universe w

noncomputable section

variable {k G : Type w} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

@[expose] public section

/-- The connecting map from invariants to native continuous H¹, induced by the
degree-zero connecting homomorphism on algebraic cochains. -/
def nativeConnecting {X : ShortComplex (Rep.{w,w,w} k G)} (hX : X.ShortExact)
    (hA : ∀ a : X.X₁, IsLocallyConstant (fun g : G => X.X₁.ρ g a))
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b)) :
    X.X₃.ρ.invariants →ₗ[k] nativeH1 X.X₁ :=
  (discreteH1Comparison X.X₁ hA).symm.toLinearMap.comp
    (((groupCohomology.δ hX 0 1 rfl).hom.comp (H0Iso X.X₃).inv.hom).codRestrict _
      (by exact connecting_mem_class hX hB))

end

omit [TopologicalSpace k] [DiscreteTopology k] in
private theorem exact_transport
    {U V W U' V' W' : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module k U] [Module k V] [Module k W]
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W'] [Module k U'] [Module k V'] [Module k W']
    (eU : U ≃ₗ[k] U') (eV : V ≃ₗ[k] V') (eW : W ≃ₗ[k] W')
    {f : U → V} {g : V → W} {f' : U' → V'} {g' : V' → W'}
    (hf : ∀ a, eV (f a) = f' (eU a)) (hg : ∀ b, eW (g b) = g' (eV b))
    (he : Function.Exact f' g') : Function.Exact f g := by
  intro b
  constructor
  · intro hb
    have hb' : g' (eV b) = 0 := by rw [← hg, hb, map_zero]
    obtain ⟨a,ha⟩ := (he (eV b)).1 hb'
    obtain ⟨u,rfl⟩ := eU.surjective a
    exact ⟨u,eV.injective ((hf u).trans ha)⟩
  · rintro ⟨u,rfl⟩
    apply eW.injective
    rw [map_zero,hg,hf]
    exact (he _).2 ⟨eU u,rfl⟩

@[expose] public section

/-- The first connecting segment of the continuous-cohomology sequence for
discrete representations, as maps of Mathlib's native continuous H¹
objects. -/
theorem nativeConnecting_exact
    {X : ShortComplex (Rep.{w,w,w} k G)} (hX : X.ShortExact)
    (hA : ∀ a : X.X₁, IsLocallyConstant (fun g : G => X.X₁.ρ g a))
    (hB : ∀ b : X.X₂, IsLocallyConstant (fun g : G => X.X₂.ρ g b))
    (hC : ∀ c : X.X₃, IsLocallyConstant (fun g : G => X.X₃.ρ g c)) :
    Function.Exact ((invariantsFunctor k G).map X.g) (nativeConnecting hX hA hB) ∧
    Function.Exact (nativeConnecting hX hA hB) (nativeCoeffMap X.f) ∧
    Function.Exact (nativeCoeffMap X.f) (nativeCoeffMap X.g) := by
  let e₀ := discreteH1Comparison X.X₁ hA
  let e₁ := discreteH1Comparison X.X₂ hB
  let e₂ := discreteH1Comparison X.X₃ hC
  have hd (a) : e₀ (nativeConnecting hX hA hB a) = classConnecting hX hB a := by
    change e₀ (e₀.symm (classConnecting hX hB a)) = _
    exact e₀.apply_symm_apply _
  have hf := discreteH1Comparison_natural X.f hA hB
  have hg := discreteH1Comparison_natural X.g hB hC
  exact ⟨exact_transport (LinearEquiv.refl k _) (LinearEquiv.refl k _) e₀
      (fun _ => rfl) hd (invariantMap_classConnecting_exact hX hB),
    exact_transport (LinearEquiv.refl k _) e₀ e₁ hd hf (classConnecting_exact hX hB),
    exact_transport e₀ e₁ e₂ hf hg (class_exact hX hB)⟩


end

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
