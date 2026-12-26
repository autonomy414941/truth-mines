/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.LocallyConstantCoinduction
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ClosedSubgroupRetract
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteStageCochains
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.OpenCoinduced

/-! Continuous coinduction from arbitrary closed profinite subgroups:
the locally constant vectors in the native algebraic coinduced
representation, with actual evaluation and coefficient maps. -/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteTuples

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) (A : Rep.{u} k H)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The genuine continuous coinduced representation, using the shared
locally constant subrepresentation of Mathlib coinduction. -/
abbrev closedCoinduced : Rep.{u} k G := Rep.of (X := ↥(locallyConstantCoindV H A.ρ)) (locallyConstantCoind H A.ρ)

/-- The native coinduction map restricted to locally constant vectors. -/
abbrev closedCoinducedMap {A B : Rep.{u} k H} (f : A ⟶ B) :
    closedCoinduced H A ⟶ closedCoinduced H B :=
  Rep.ofHom (locallyConstantCoindMap f.hom)

@[simp]
theorem closedCoinducedMap_apply {A B : Rep.{u} k H} (f : A ⟶ B)
    (a : closedCoinduced H A) (x : G) :
    ((closedCoinducedMap H f).hom a).val.val x = f.hom (a.val.val x) := rfl

/-- Coinduction of actual locally constant functions is functorial
on representations and their native intertwining maps. -/
def closedCoinducedFunctor : Rep.{u} k H ⥤ Rep.{u} k G where
  obj := closedCoinduced H
  map := closedCoinducedMap H
  map_id _ := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    rfl

instance closedCoinducedFunctorAdditive : (closedCoinducedFunctor (k := k) H).Additive where
  map_add := by
    intros
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- Evaluation at the identity, the ordinary coinduction counit
restricted to its continuous coefficient subrepresentation. -/
def closedCoinducedEvaluation : Rep.res H.subtype (closedCoinduced H A) ⟶ A :=
  Rep.ofHom ⟨{
    toFun := fun a => a.val.val 1
    map_add' := by intros; rfl
    map_smul' := by intros; rfl },fun h => by
      apply LinearMap.ext
      intro a
      change a.val.val (1*(h : G)) = A.ρ h (a.val.val 1)
      rw [one_mul, ← mul_one (h : G)]
      exact a.val.prop h 1⟩

@[simp] theorem closedCoinducedEvaluation_apply (a : closedCoinduced H A) :
    (closedCoinducedEvaluation H A).hom a = a.val.val 1 := rfl

variable [CompactSpace G] [ZeroDimensionalSpace G]

/-- Compactness and uniform right-local constancy imply locally
constant orbit maps on the actual continuous coinduced module. -/
theorem closedCoinduced_orbit_locallyConstant (a : closedCoinduced H A) :
    IsLocallyConstant (fun g : G => (closedCoinduced H A).ρ g a) := by
  let f : G → A := a.val.val
  obtain ⟨U,hU⟩ := locallyConstant_tuple_uniform
    (fun v : Unit → G => f (v ())) ((show IsLocallyConstant f from a.property).comp_continuous
      (continuous_apply ()))
  have hstable (x t : G) (ht : t ∈ U) : f (x*t) = f x :=
    hU (fun _ => x) (fun _ => t) (fun _ => ht)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hopen : IsOpen {t : G | g⁻¹*t ∈ U} :=
    U.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_id)
  filter_upwards [hopen.mem_nhds (show g⁻¹*g ∈ U by simp)] with t ht
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change f (x*t) = f (x*g)
  have he : x*t = (x*g)*(g⁻¹*t) := by simp [mul_assoc]
  rw [he]
  exact hstable _ _ ht

variable [T2Space G]

/-- Continuous coinduction preserves actual epimorphisms. The exact
continuous subgroup coordinate splits off the subgroup action; lift
the remaining locally constant values and put the action back. -/
theorem closedCoinducedMap_surjective {A B : Rep.{u} k H}
    (hH : IsClosed (H : Set G))
    (horbit : ∀ a : A, IsLocallyConstant (fun h : H => A.ρ h a))
    (f : A ⟶ B) (hf : Function.Surjective f.hom) :
    Function.Surjective (closedCoinducedMap H f).hom := by
  intro a
  obtain ⟨r,hr,_⟩ := exists_closed_subgroup_retract H hH
  let z : G → G := fun x => (r x : G)⁻¹*x
  have hz : Continuous z := (continuous_subtype_val.comp r.continuous).inv.mul continuous_id
  have hzH (h : H) (x : G) : z ((h : G)*x) = z x := by
    dsimp [z]
    rw [hr]
    change ((h : G)*(r x : G))⁻¹*((h : G)*x) = _
    simp [mul_inv_rev,mul_assoc]
  let b₀ : G → A := fun x => Function.surjInv hf (a.val.val (z x))
  have hb₀ : IsLocallyConstant b₀ := (a.property.comp_continuous hz).comp (Function.surjInv hf)
  have hb₀H (h : H) (x : G) : b₀ ((h : G)*x) = b₀ x := by simp [b₀,hzH]
  let b : G → A := fun x => A.ρ (r x) (b₀ x)
  have hb : IsLocallyConstant b := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [hb₀.eventually_eq x, ((horbit (b₀ x)).comp_continuous r.continuous).eventually_eq x]
      with y hy₀ hy₁
    change A.ρ (r y) (b₀ y) = A.ρ (r x) (b₀ x)
    rw [hy₀]
    exact hy₁
  let c : closedCoinduced H A := ⟨⟨b,fun h x => by
    change A.ρ (r ((h : G)*x)) (b₀ ((h : G)*x)) = A.ρ h (A.ρ (r x) (b₀ x))
    rw [hr,hb₀H,map_mul]
    rfl⟩,hb⟩
  refine ⟨c,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change f.hom (A.ρ (r x) (b₀ x)) = a.val.val x
  rw [Rep.hom_comm_apply,show f.hom (b₀ x) = a.val.val (z x) from Function.rightInverse_surjInv hf _]
  rw [← a.val.prop (r x) (z x)]
  simp [z,mul_assoc]

/-- The native short complex after continuous coinduction is exact
for continuous discrete coefficients, now even at infinite index.
The middle coefficient orbit hypothesis suffices. -/
theorem closedCoinducedSequence_shortExact {X : ShortComplex (Rep.{u} k H)}
    (hH : IsClosed (H : Set G)) (hX : X.ShortExact)
    (horbit : ∀ a : X.X₂, IsLocallyConstant (fun h : H => X.X₂.ρ h a)) :
    (X.map (closedCoinducedFunctor H)).ShortExact := by
  let C := X.map (closedCoinducedFunctor H)
  have hf : Function.Injective X.f.hom := (Rep.mono_iff_injective _).1 hX.mono_f
  have he : Function.Exact X.f.hom X.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hX.exact.map (forget₂ (Rep.{u} k H) (ModuleCat.{u} k)))
  refine ShortComplex.ShortExact.mk'
    ((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).reflects_exact_of_faithful C ?_) ?_ ?_
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    change Function.Exact C.f.hom C.g.hom
    intro a
    constructor
    · intro hz
      have hzv (x : G) : X.g.hom (a.val.val x) = 0 :=
        congrArg (fun f : closedCoinduced H X.X₃ => f.val.val x) hz
      choose b hb using fun x => (he _).1 (hzv x)
      have hE (h : H) (x : G) : b ((h : G)*x) = X.X₁.ρ h (b x) := by
        apply hf
        rw [hb,Rep.hom_comm_apply,hb]
        exact a.val.prop h x
      have hLC : IsLocallyConstant b := by
        have heq : b = Function.invFun X.f.hom ∘ a.val.val := by
          funext x
          change b x = Function.invFun X.f.hom (a.val.val x)
          rw [← hb x]
          exact (Function.leftInverse_invFun hf (b x)).symm
        rw [heq]
        exact a.property.comp (Function.invFun X.f.hom)
      let c : closedCoinduced H X.X₁ := ⟨⟨b,hE⟩,hLC⟩
      exact ⟨c,Subtype.ext (Subtype.ext (funext hb))⟩
    · rintro ⟨b,rfl⟩
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact (he _).2 ⟨b.val.val x,rfl⟩
  · apply (Rep.mono_iff_injective _).2
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    funext x
    apply hf
    exact congrArg (fun t : closedCoinduced H X.X₂ => t.val.val x) hab
  · exact (Rep.epi_iff_surjective _).2
      (closedCoinducedMap_surjective H hH horbit X.g
        ((Rep.epi_iff_surjective _).1 hX.epi_g))

/-- At an open subgroup the new continuous coefficient model is the
existing ordinary coinduced module: all its functions are locally
constant for discrete continuous coefficients. -/
def closedCoinducedOpenIso (S : OpenSubgroup G) (A : Rep.{u} k S)
    (horbit : ∀ a : A, IsLocallyConstant (fun s : S => A.ρ s a)) :
    closedCoinduced S.toSubgroup A ≅ openCoinduced S A := by
  let e : closedCoinduced S.toSubgroup A ≃ₗ[k] openCoinduced S A :=
    { toFun := Subtype.val
      invFun := fun a => ⟨a,openCoinduced_eval_locallyConstant S A horbit a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine {
    hom := Rep.ofHom ⟨e.toLinearMap,by intros; apply LinearMap.ext; intro a; rfl⟩
    inv := Rep.ofHom ⟨e.symm.toLinearMap,by intros; apply LinearMap.ext; intro a; rfl⟩
    hom_inv_id := by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro a
      exact e.symm_apply_apply a
    inv_hom_id := by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro a
      exact e.apply_symm_apply a }

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
