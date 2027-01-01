module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleTatePullback

/-!
# The integral Kummer root-limit kernel

The inverse limit of the genuine multiplicative group sheaf under
prime-power transition maps has a projection at stage zero. Its kernel
is the actual integral Tate coefficient sheaf already constructed as
the inverse limit of the root kernels.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u}) (l : ℕ)

/-- The true inverse system of multiplicative-group power maps. -/
def gmPowerDiagram : ℕᵒᵖ ⥤ proAb X where
  obj _ := gmProEtaleSheaf X
  map {m n} _ := gmProEtalePower X (l^(m.unop-n.unop))
  map_id n := by simp [gmProEtalePower]
  map_comp {i j k} f g := by
    have hij := leOfHom f.unop
    have hjk := leOfHom g.unop
    rw [gmProEtalePower_comp, ← pow_add]
    have e : i.unop-k.unop = (j.unop-k.unop)+(i.unop-j.unop) := by omega
    rw [e]

/-- Compatible roots of arbitrary units, as the genuine sheaf limit. -/
abbrev gmRootLimit : proAb X := limit (gmPowerDiagram X l)

/-- The map sending a compatible tower to its initial unit. -/
abbrev gmRootProjection : gmRootLimit X l ⟶ gmProEtaleSheaf X :=
  limit.π (gmPowerDiagram X l) (op 0)

theorem gmRootLimit_π_power (n : ℕᵒᵖ) :
    limit.π (gmPowerDiagram X l) n ≫ gmProEtalePower X (l^n.unop) =
      gmRootProjection X l := by
  let h : n ⟶ op 0 := (homOfLE (Nat.zero_le n.unop)).op
  have e := limit.w (gmPowerDiagram X l) h
  change limit.π (gmPowerDiagram X l) n ≫ gmProEtalePower X (l^(n.unop-0)) = _ at e
  simpa only [Nat.sub_zero] using e

/-- Stagewise embeddings of roots into the actual multiplicative group. -/
def finiteMuToGmDiagram : finiteMuDiagram X l ⟶ gmPowerDiagram X l where
  app n := muProEtaleInclusion X (l^n.unop)
  naturality m n h := muProEtaleTransition_inclusion X _ _ _
    (by rw [← pow_add, Nat.add_sub_of_le (leOfHom h.unop)])

/-- The genuine integral Tate sheaf maps into the root limit. -/
def integralTateToGmRoot : integralTateSheaf X l ⟶ gmRootLimit X l :=
  limMap (finiteMuToGmDiagram X l)

@[reassoc (attr := simp)]
theorem integralTateToGmRoot_π (n : ℕᵒᵖ) :
    integralTateToGmRoot X l ≫ limit.π (gmPowerDiagram X l) n =
      limit.π (finiteMuDiagram X l) n ≫ muProEtaleInclusion X (l^n.unop) :=
  limMap_π _ _

instance : Mono (integralTateToGmRoot X l) where
  right_cancellation f g h := by
    apply limit.hom_ext
    intro n
    apply (cancel_mono (muProEtaleInclusion X (l^n.unop))).mp
    have e := congrArg (fun k => k ≫ limit.π (gmPowerDiagram X l) n) h
    simpa only [Category.assoc, integralTateToGmRoot_π] using e

lemma integralTateToGmRoot_condition :
    integralTateToGmRoot X l ≫ gmRootProjection X l = 0 := by
  rw [integralTateToGmRoot_π]
  have h := kernel.condition (gmProEtalePower X (l^(0 : ℕ)))
  change muProEtaleInclusion X (l^0) ≫ gmProEtalePower X (l^0) = 0 at h
  simp only [pow_zero, gmProEtalePower, one_nsmul, Category.comp_id] at h
  change limit.π (finiteMuDiagram X l) (op 0) ≫ muProEtaleInclusion X (l^0) = 0
  rw [h, Limits.comp_zero]

/-- Each genuine root-limit point over the identity has a unique
map into the actual integral Tate sheaf. -/
def integralTateKernelLift {W : proAb X} (g : W ⟶ gmRootLimit X l)
    (h : g ≫ gmRootProjection X l = 0) : W ⟶ integralTateSheaf X l := by
  let k (n : ℕᵒᵖ) : W ⟶ muProEtaleSheaf X (l^n.unop) :=
    kernel.lift _ (g ≫ limit.π (gmPowerDiagram X l) n) (by
      rw [Category.assoc, gmRootLimit_π_power, h])
  refine limit.lift (finiteMuDiagram X l)
    { pt := W, π := { app := k, naturality := ?_ } }
  intro m n f
  change 𝟙 W ≫ k n = k m ≫ (finiteMuDiagram X l).map f
  apply (cancel_mono (muProEtaleInclusion X (l^n.unop))).mp
  rw [Category.id_comp, Category.assoc]
  change k n ≫ muProEtaleInclusion X (l^n.unop) =
    k m ≫ muProEtaleTransition X _ _ _
        (by rw [← pow_add, Nat.add_sub_of_le (leOfHom f.unop)]) ≫
      muProEtaleInclusion X (l^n.unop)
  rw [muProEtaleTransition_inclusion, ← Category.assoc]
  change kernel.lift _ (g ≫ limit.π (gmPowerDiagram X l) n) _ ≫ kernel.ι _ =
    (kernel.lift _ (g ≫ limit.π (gmPowerDiagram X l) m) _ ≫ kernel.ι _) ≫ _
  rw [kernel.lift_ι, kernel.lift_ι, Category.assoc]
  change g ≫ limit.π (gmPowerDiagram X l) n =
    g ≫ limit.π (gmPowerDiagram X l) m ≫ (gmPowerDiagram X l).map f
  rw [limit.w]

@[reassoc]
theorem integralTateKernelLift_π {W : proAb X} (g : W ⟶ gmRootLimit X l)
    (h : g ≫ gmRootProjection X l = 0) (n : ℕᵒᵖ) :
    integralTateKernelLift X l g h ≫ limit.π (finiteMuDiagram X l) n ≫
        muProEtaleInclusion X (l^n.unop) =
      g ≫ limit.π (gmPowerDiagram X l) n := by
  rw [integralTateKernelLift, ←Category.assoc, limit.lift_π]
  exact kernel.lift_ι _ _ _

/-- Unconditional kernel theorem for the actual integral Kummer sequence. -/
def integralTateIsRootKernel :
    IsLimit (KernelFork.ofι (integralTateToGmRoot X l) (integralTateToGmRoot_condition X l)) :=
  KernelFork.IsLimit.ofι' _ _ (fun g h => ⟨integralTateKernelLift X l g h, by
    apply limit.hom_ext
    intro n
    rw [Category.assoc, integralTateToGmRoot_π, integralTateKernelLift_π]⟩)

section SectionLifting

variable (U : X.ProEtᵒᵖ)

/-- Taking sections on an actual pro-étale object and forgetting the
group structure; this functor preserves limits. -/
abbrev gmSectionFunctor : proAb X ⥤ Type (u+1) :=
  sheafToPresheaf _ _ ⋙ (evaluation X.ProEtᵒᵖ Ab.{u+1}).obj U ⋙ forget Ab.{u+1}

variable (a : ℕ → Γ(U.unop.left, ⊤)ˣ)
variable (ha : ∀ m n : ℕ, m ≤ n → a n ^ l^(n-m) = a m)

/-- A compatible sequence of actual units defines a cone of sections. -/
def gmRootUnitCone : Cone (gmPowerDiagram X l ⋙ gmSectionFunctor X U) where
  pt := PUnit
  π :=
    { app := fun n => TypeCat.ofHom (fun _ : PUnit => ULift.up (Additive.ofMul (a n.unop)))
      naturality := by
        intro m n h
        ext x
        change ULift.up (Additive.ofMul (a n.unop)) =
          (gmProEtalePower X (l^(m.unop-n.unop))).hom.app U
            (ULift.up (Additive.ofMul (a m.unop)))
        rw [gmProEtalePower_app]
        apply ULift.ext
        apply Additive.toMul.injective
        exact (ha n.unop m.unop (leOfHom h.unop)).symm }

/-- The true compatible units supply a section of the actual
multiplicative-group inverse limit. -/
def gmRootSectionFromUnits : (gmRootLimit X l).obj.obj U :=
  (isLimitOfPreserves (gmSectionFunctor X U) (limit.isLimit (gmPowerDiagram X l))).lift
    (gmRootUnitCone X l U a ha) PUnit.unit

theorem gmRootSectionFromUnits_π (n : ℕᵒᵖ) :
    (limit.π (gmPowerDiagram X l) n).hom.app U (gmRootSectionFromUnits X l U a ha) =
      ULift.up (Additive.ofMul (a n.unop)) := by
  exact congrArg (fun k : PUnit ⟶ _ => k PUnit.unit)
    ((isLimitOfPreserves (gmSectionFunctor X U) (limit.isLimit (gmPowerDiagram X l))).fac
      (gmRootUnitCone X l U a ha) n)

end SectionLifting

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
