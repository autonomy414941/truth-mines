/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleFrames

/-! # The twisting modules on a projective spectrum

Here a section of O(n) is locally a homogeneous fraction whose numerator
has degree n more than its denominator. These are actual sheaves of modules
over Mathlib's projective spectrum, with no regularity assumption on the ring. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopCat TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

abbrev compl (x : ProjectiveSpectrum.top 𝒜) : Submonoid A := @Ideal.primeCompl A _ x.asHomogeneousIdeal.toIdeal x.isPrime

abbrev fiber (x : ProjectiveSpectrum.top 𝒜) := Localization (compl 𝒜 x)

/-- A single homogeneous representative, of degree shifted by n. -/
def fractional (n : ℕ) : PrelocalPredicate (fiber 𝒜) where
  pred {U} f := ∃ (d : ℕ) (a : 𝒜 (d+n)) (b : 𝒜 d)
    (hb : ∀ x : U, b.val ∈ (compl 𝒜 x.val)),
      ∀ x : U, f x = Localization.mk a.val ⟨b.val,hb x⟩
  res i _ h := by
    obtain ⟨d,a,b,hb,h⟩ := h
    exact ⟨d,a,b,fun x ↦ hb (i x),fun x ↦ h (i x)⟩

abbrev regular (n : ℕ) := (fractional 𝒜 n).sheafify

variable (n : ℕ) (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
abbrev ambient := ∀ x : U.unop, fiber 𝒜 x.val

/-- The action of a degree-zero regular section is pointwise multiplication
in the ordinary localizations underlying the homogeneous stalks. -/
def evaluate : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj U →+* ambient 𝒜 U :=
  RingHom.pi (fun x : U.unop ↦ (algebraMap _ (fiber 𝒜 x.val)).comp
    (openToLocalization 𝒜 U.unop x.val x.prop).hom)

local instance : Module ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj U) (ambient 𝒜 U) :=
  Module.compHom _ (evaluate 𝒜 U)

theorem regular_zero : (regular 𝒜 n).pred (0 : ambient 𝒜 U) := fun x ↦ by
  refine ⟨U.unop,x.prop,𝟙 _,0,⟨0,zero_mem _⟩,⟨1,SetLike.one_mem_graded _⟩,fun y ↦
    (compl 𝒜 y.val).one_mem,?_⟩
  intro y
  change (0 : fiber 𝒜 y.val) = Localization.mk (0 : A) 1
  rw [Localization.mk_one_eq_algebraMap,map_zero]

theorem regular_add {f g : ambient 𝒜 U} (hf : (regular 𝒜 n).pred f)
    (hg : (regular 𝒜 n).pred g) : (regular 𝒜 n).pred (f+g) := fun x ↦ by
  obtain ⟨V,hV,i,d,⟨a,ha⟩,⟨b,hb⟩,ub,ef⟩ := hf x
  obtain ⟨W,hW,j,e,⟨c,hc⟩,⟨t,ht⟩,ut,eg⟩ := hg x
  refine ⟨V ⊓ W,⟨hV,hW⟩,Opens.infLELeft _ _ ≫ i,d+e,
    ⟨b*c+t*a,add_mem (by simpa only [Nat.add_assoc] using SetLike.mul_mem_graded hb hc)
      (by simpa only [add_assoc,add_left_comm,add_comm] using SetLike.mul_mem_graded ht ha)⟩,
    ⟨b*t,SetLike.mul_mem_graded hb ht⟩,fun y ↦
      (compl 𝒜 y.val).mul_mem (ub ⟨y.val,y.prop.1⟩) (ut ⟨y.val,y.prop.2⟩),?_⟩
  intro y
  change f (i ⟨y.val,y.prop.1⟩) + g (j ⟨y.val,y.prop.2⟩) = _
  have e1 := ef ⟨y.val,y.prop.1⟩
  have e2 := eg ⟨y.val,y.prop.2⟩
  dsimp only at e1 e2
  rw [e1,e2,Localization.add_mk]
  rfl

theorem regular_smul (r : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj U) {f : ambient 𝒜 U}
    (hf : (regular 𝒜 n).pred f) : (regular 𝒜 n).pred (r • f) := fun x ↦ by
  obtain ⟨V,hV,i,d,⟨a,ha⟩,⟨b,hb⟩,ub,ef⟩ := r.prop x
  obtain ⟨W,hW,j,e,⟨c,hc⟩,⟨t,ht⟩,ut,eg⟩ := hf x
  refine ⟨V ⊓ W,⟨hV,hW⟩,Opens.infLELeft _ _ ≫ i,d+e,
    ⟨a*c,by simpa only [Nat.add_assoc] using SetLike.mul_mem_graded ha hc⟩,
    ⟨b*t,SetLike.mul_mem_graded hb ht⟩,fun y ↦
      (compl 𝒜 y.val).mul_mem (ub ⟨y.val,y.prop.1⟩) (ut ⟨y.val,y.prop.2⟩),?_⟩
  intro y
  change (r.val (i ⟨y.val,y.prop.1⟩)).val * f (j ⟨y.val,y.prop.2⟩) = _
  have e1 := ef ⟨y.val,y.prop.1⟩
  have e2 := eg ⟨y.val,y.prop.2⟩
  dsimp only at e1 e2
  rw [e1,e2,HomogeneousLocalization.val_mk,Localization.mk_mul]
  rfl

/-- Homogeneous regular fractions on U form a true module over O(U). -/
def sections : Submodule ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj U) (ambient 𝒜 U) where
  carrier := {f | (regular 𝒜 n).pred f}
  zero_mem' := regular_zero 𝒜 n U
  add_mem' := regular_add 𝒜 n U
  smul_mem' := fun r _ hf ↦ regular_smul 𝒜 n U r hf

/-- The presheaf of homogeneous degree n fractions. -/
def presheaf : (Proj 𝒜).PresheafOfModules where
  obj V := ModuleCat.of ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj V) (sections 𝒜 n V)
  map {_V W} f := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars ((Proj 𝒜).ringCatSheaf.obj.map f).hom).obj
      (ModuleCat.of ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj W) (sections 𝒜 n W)))
    { toFun := fun x ↦ ⟨fun y ↦ x.val (f.unop y),(regular 𝒜 n).res f.unop _ x.prop⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The genuine twisting sheaf O(n) on Proj. -/
def moduleSheaf : (Proj 𝒜).Modules where
  val := presheaf 𝒜 n
  isSheaf := (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mpr
    (TopCat.subpresheafToTypes.isSheaf (regular 𝒜 n))

/-- A homogeneous polynomial gives a genuine section of its degree twist. -/
def polynomialSection (a : 𝒜 n) : sections 𝒜 n U := by
  refine ⟨fun x ↦ algebraMap A (fiber 𝒜 x.val) a.val,fun x ↦ ?_⟩
  refine ⟨U.unop,x.prop,𝟙 _,0,⟨a.val,by simp⟩,
    ⟨1,SetLike.one_mem_graded _⟩,fun y ↦ (compl 𝒜 y.val).one_mem,fun y ↦ ?_⟩
  exact (Localization.mk_one_eq_algebraMap a.val).symm

/-- A regular homogeneous fraction of degree zero is exactly an ordinary section
of Mathlib's structure sheaf, not merely pointwise an ordinary fraction. -/
theorem recover_degree_zero (f : sections 𝒜 0 U) :
    ∃ r : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj U,
      ∀ x : U.unop, (r.val x).val = f.val x := by
  classical
  have pt (x : U.unop) : ∃ z : HomogeneousLocalization 𝒜 (compl 𝒜 x.val), z.val = f.val x := by
    obtain ⟨V,hV,i,d,a,b,ub,h⟩ := f.prop x
    refine ⟨HomogeneousLocalization.mk ⟨d,a,b,ub ⟨x.val,hV⟩⟩,?_⟩
    exact (h ⟨x.val,hV⟩).symm
  choose c hc using pt
  refine ⟨⟨c,fun x ↦ ?_⟩,hc⟩
  obtain ⟨V,hV,i,d,a,b,ub,h⟩ := f.prop x
  refine ⟨V,hV,i,d,a,b,ub,fun y ↦ ?_⟩
  apply HomogeneousLocalization.val_injective
  exact (hc (i y)).trans (h y)

variable (a : 𝒜 1)
theorem power_degree : a.val^n ∈ 𝒜 n := by
  simpa using SetLike.pow_mem_graded n a.prop

/-- Division by the n-th power of a nonvanishing degree-one coordinate
turns a section of O(n) into a regular degree-zero fraction on the entire
standard open, not just at a generic point. -/
def divideOn (hU : U.unop ≤ ProjectiveSpectrum.basicOpen 𝒜 a.val)
    (f : sections 𝒜 n U) : sections 𝒜 0 U := by
  let b (x : U.unop) : compl 𝒜 x.val := ⟨a.val^n,(compl 𝒜 x.val).pow_mem (hU x.prop) n⟩
  refine ⟨fun x ↦ f.val x * Localization.mk 1 (b x),fun x ↦ ?_⟩
  obtain ⟨V,hV,i,d,t,q,uq,e⟩ := f.prop x
  refine ⟨V,hV,i,d+n,t,⟨q.val*a.val^n,SetLike.mul_mem_graded q.prop (power_degree 𝒜 n a)⟩,
    fun y ↦ (compl 𝒜 y.val).mul_mem (uq y) (b (i y)).prop,fun y ↦ ?_⟩
  have he := e y
  dsimp only at he
  change f.val (i y) * _ = _
  rw [he,Localization.mk_mul,mul_one]
  rfl

/-- On its standard open, multiplication by the n-th power of a degree-one
coordinate identifies ordinary sections with all sections of the twist. -/
theorem scaleOn_bijective (hU : U.unop ≤ ProjectiveSpectrum.basicOpen 𝒜 a.val) :
    Function.Bijective (fun r : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj U ↦
      r • polynomialSection 𝒜 n U ⟨a.val^n,power_degree 𝒜 n a⟩) := by
  constructor
  · intro r s e
    apply Subtype.ext
    funext x
    apply HomogeneousLocalization.val_injective
    have eq := congrArg (fun q : sections 𝒜 n U ↦ q.val x) e
    change (r.val x).val * algebraMap A _ (a.val^n) = (s.val x).val * algebraMap A _ (a.val^n) at eq
    have hu := IsLocalization.map_units (fiber 𝒜 x.val)
      (⟨a.val^n,(compl 𝒜 x.val).pow_mem (hU x.prop) n⟩ : compl 𝒜 x.val)
    exact hu.mul_right_cancel eq
  · intro f
    obtain ⟨r,hr⟩ := recover_degree_zero 𝒜 U (divideOn 𝒜 n U a hU f)
    refine ⟨r,Subtype.ext (funext fun x ↦ ?_)⟩
    change (r.val x).val * algebraMap A _ (a.val^n) = _
    rw [hr x]
    let b : compl 𝒜 x.val := ⟨a.val^n,(compl 𝒜 x.val).pow_mem (hU x.prop) n⟩
    change (f.val x * Localization.mk 1 b) * algebraMap A _ b.val = f.val x
    rw [mul_assoc,← Localization.mk_one_eq_algebraMap,Localization.mk_mul,one_mul,mul_one,
      Localization.mk_self,mul_one]

/-- The actual sheaf O(n) is trivial on D₊(a) when a has degree one. The
positive generator is aⁿ (not its inverse). -/
def coordinateFrame :
    OpenModuleFrame (moduleSheaf 𝒜 n) (ProjectiveSpectrum.basicOpen 𝒜 a.val) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun W ↦
      let V := op W.unop.left
      let t := polynomialSection 𝒜 n V ⟨a.val^n,power_degree 𝒜 n a⟩
      let L : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj V →ₗ[
          (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj V] sections 𝒜 n V :=
        (LinearMap.id : _ →ₗ[_] _).smulRight t
      (LinearEquiv.ofBijective L (scaleOn_bijective 𝒜 n V a (leOfHom W.unop.hom))).toModuleIso)
      (by intro V W f; rfl)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjTwist
