/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.FunctionField
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleFrames
/-! A stalk ideal generates a genuine subsheaf of the structure module. Principal stalk ideals cut out by a regular parameter have true local frames, including on non-affine opens. -/

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {X : Scheme.{u}}

/-- The submodule of sections whose germ at a given point lies in a specified
stalk ideal, with no condition on opens missing that point. -/
def pointIdealSections (x : X) (I : Ideal (X.presheaf.stalk x)) (U : X.Opens) :
    Submodule Γ(X,U) Γ(X,U) where
  carrier := {s | ∀ h : x ∈ U, (X.presheaf.germ U x h) s ∈ I}
  zero_mem' := fun h ↦ by simp
  add_mem' ha hb h := by simpa only [map_add] using I.add_mem (ha h) (hb h)
  smul_mem' r s hs h := by simpa only [smul_eq_mul,map_mul] using I.mul_mem_left ((X.presheaf.germ U x h) r) (hs h)

def pointIdealSubsheaf (x : X) (I : Ideal (X.presheaf.stalk x)) :
    (SheafOfModules.unit X.ringCatSheaf).Submodule where
  obj U := pointIdealSections x I U.unop
  map {U V} f s hs := by
    change Γ(X,U.unop) at s
    intro hx
    change (X.presheaf.germ V.unop x hx) ((X.presheaf.map f) s) ∈ I
    have g := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (X.presheaf.germ_res' f x hx)) s
    exact g.symm ▸ hs (leOfHom f.unop hx)
  isSheaf {U} s h := by
    change Γ(X,U.unop) at s
    intro hx
    obtain ⟨V,i,hi,hv⟩ := h x hx
    have hr : (X.presheaf.germ V x hv) ((X.presheaf.map i.op) s) ∈ I := hi hv
    rwa [X.presheaf.germ_res_apply i x hv s] at hr

def pointIdealModule (x : X) (I : Ideal (X.presheaf.stalk x)) : X.Modules :=
  (pointIdealSubsheaf x I).toSheafOfModules

def idealScaleLinear (x : X) (I : Ideal (X.presheaf.stalk x)) {U : X.Opens}
    (e : Γ(X,U)) (he : e ∈ pointIdealSections x I U) :
    Γ(X,U) →ₗ[Γ(X,U)] pointIdealSections x I U where
  toFun a := ⟨e*a, fun hx ↦ by
    rw [map_mul,mul_comm]
    exact I.mul_mem_left _ (he hx)⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' a b := Subtype.ext (mul_left_comm e a b)

def pointIdealFrameOfGenerator (x : X) (I : Ideal (X.presheaf.stalk x)) {U : X.Opens}
    (e : Γ(X,U)) (he : e ∈ pointIdealSections x I U)
    (h : ∀ (V : X.Opens) (hV : V ≤ U), Function.Bijective
      (idealScaleLinear x I ((X.presheaf.map (homOfLE hV).op) e)
        ((pointIdealSubsheaf x I).map (homOfLE hV).op he))) :
    OpenModuleFrame (pointIdealModule x I) U :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
  PresheafOfModules.isoMk (fun W ↦
    (LinearEquiv.ofBijective _ (h W.unop.left (leOfHom W.unop.hom))).toModuleIso) (by
      intro V W f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      change _ * _ = (X.presheaf.map f.unop.left.op) (_ * _)
      rw [map_mul]
      congr 1
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (X.presheaf.map_comp V.unop.hom.op f.unop.left.op)) e)

/-- Off the chosen point the ideal sheaf is canonically the unit module. -/
def pointIdealFrameAway (x : X) (I : Ideal (X.presheaf.stalk x)) {U : X.Opens} (hx : x ∉ U) :
    OpenModuleFrame (pointIdealModule x I) U :=
  pointIdealFrameOfGenerator x I (1 : Γ(X,U)) (fun ha ↦ False.elim (hx ha)) (by
    intro V hV
    constructor
    · intro a b hab
      have he := congrArg Subtype.val hab
      simpa [idealScaleLinear] using he
    · rintro ⟨a,ha⟩
      refine ⟨a, Subtype.ext ?_⟩
      simp [idealScaleLinear])

section
variable [IsIntegral X] {U : X.Opens}
/-- Division by a regular, nonzero rational section can be checked on
all stalks of an open; no affineness assumption on the open is used. -/
theorem section_divides_of_stalkwise (e a : Γ(X,U))
    (he : ∀ (x : X) (hx : x ∈ U), X.presheaf.germ U x hx e ≠ 0)
    (ha : ∀ (x : X) (hx : x ∈ U), X.presheaf.germ U x hx e ∣ X.presheaf.germ U x hx a) :
    e ∣ a := by
  classical
  have hl (x : U) : ∃ (V : X.Opens) (hx : x.val ∈ V) (i : V ⟶ U) (t : Γ(X,V)),
      X.presheaf.map i.op a = X.presheaf.map i.op e * t := by
    obtain ⟨q,hq⟩ := ha x x.prop
    obtain ⟨V,hV,hx,t,ht⟩ := X.presheaf.exists_le_germ_eq q x.prop
    refine ⟨V,hx,homOfLE hV,t,?_⟩
    apply germ_injective_of_isIntegral X x.val hx
    simpa only [map_mul,TopCat.Presheaf.germ_res_apply,ht] using hq
  choose V hx i t h using hl
  have hcover : U ≤ iSup V := fun x hxu ↦ Opens.mem_iSup.mpr ⟨⟨x,hxu⟩,hx _⟩
  have hh (b : U) (y : X) (hy : y ∈ V b) :
      X.presheaf.germ U y ((i b).le hy) a =
        X.presheaf.germ U y ((i b).le hy) e * X.presheaf.germ _ y hy (t b) := by
    simpa only [map_mul,TopCat.Presheaf.germ_res_apply] using congrArg (X.presheaf.germ _ y hy) (h b)
  have hc : TopCat.Presheaf.IsCompatible X.presheaf V t := by
    intro b c
    apply TopCat.Presheaf.section_ext X.sheaf
    intro y hy
    change X.presheaf.germ _ y hy ((X.presheaf.map (Opens.infLELeft (V b) (V c)).op) (t b)) =
      X.presheaf.germ _ y hy ((X.presheaf.map (Opens.infLERight (V b) (V c)).op) (t c))
    simp only [TopCat.Presheaf.germ_res_apply]
    exact mul_left_cancel₀ (he y ((i b).le hy.1)) ((hh b y hy.1).symm.trans (hh c y hy.2))
  obtain ⟨q,hq,_⟩ := X.sheaf.existsUnique_gluing' V U i hcover t hc
  refine ⟨q,?_⟩
  apply X.sheaf.eq_of_locally_eq' V U i hcover
  intro b
  rw [map_mul,hq b]
  exact h b

end

/-- A principal stalk ideal, generated by a section invertible everywhere
else on the open, gives a genuine local frame of its sheaf of ideals. -/
def pointIdealFrameAt [IsIntegral X] (x : X) (I : Ideal (X.presheaf.stalk x))
    {U : X.Opens} (hx : x ∈ U) (e : Γ(X,U))
    (hI : I = Ideal.span {X.presheaf.germ U x hx e})
    (he : ∀ (y : X) (hy : y ∈ U), X.presheaf.germ U y hy e ≠ 0)
    (hu : ∀ (y : X) (hy : y ∈ U), y ≠ x → IsUnit (X.presheaf.germ U y hy e)) :
    OpenModuleFrame (pointIdealModule x I) U := by
  have hmem : e ∈ pointIdealSections x I U := by
    intro _
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply pointIdealFrameOfGenerator x I e hmem
  intro V hV
  let eV := X.presheaf.map (homOfLE hV).op e
  have hVreg (y : X) (hy : y ∈ V) : X.presheaf.germ _ y hy eV ≠ 0 := by
    simpa only [eV,TopCat.Presheaf.germ_res_apply] using he y (hV hy)
  constructor
  · intro a b hab
    have h : eV*a = eV*b := congrArg Subtype.val hab
    apply TopCat.Presheaf.section_ext X.sheaf
    intro y hy
    change X.presheaf.germ V y hy a = X.presheaf.germ V y hy b
    apply mul_left_cancel₀ (hVreg y hy)
    simpa only [map_mul] using congrArg (X.presheaf.germ V y hy) h
  · rintro ⟨a,ha⟩
    obtain ⟨q,hq⟩ := section_divides_of_stalkwise eV a hVreg (by
      intro y hy
      simp only [eV,TopCat.Presheaf.germ_res_apply]
      by_cases hxy : y = x
      · subst y
        have hz := ha hy
        rw [hI] at hz
        exact Ideal.mem_span_singleton.mp hz
      · exact (hu y (hV hy) hxy).dvd)
    exact ⟨q,Subtype.ext hq.symm⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
