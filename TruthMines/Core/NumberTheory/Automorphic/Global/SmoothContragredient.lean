/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.CompactCoinvariants
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.Satake
public import Mathlib.RepresentationTheory.Coinvariants

/-! The smooth contragredient and its compact-open fixed functionals.
The algebraic dual is used, without a Hilbert-continuity or admissibility assumption. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Representation Whittaker Set Filter Topology

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V]

private def fixedInclusion (ρ : Representation ℂ G V) :
    (Representation.trivial ℂ G (invariants ρ)).IntertwiningMap ρ where
  toLinearMap := (invariants ρ).subtype
  isIntertwining' g := by
    ext x
    exact (x.property g).symm

/-- In a smooth complex representation of a compact group, the natural
map from invariants to coinvariants is an isomorphism in arbitrary dimension. -/
def compactFixedCoinvariantsEquiv [CompactSpace G] (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) :
    invariants ρ ≃ₗ[ℂ] Coinvariants ρ :=
  LinearEquiv.ofBijective ((Coinvariants.mk ρ).comp (invariants ρ).subtype) (by
    let τ := Representation.trivial ℂ G (invariants ρ)
    let ι := fixedInclusion ρ
    have hτ : IsSmooth τ := by
      intro x
      change IsOpen {g : G | x = x}
      simp
    have hι : Function.Injective ι := Subtype.val_injective
    have hmap := CompactAveraging.coinvariants_map_injective
      (fun _ : ℕ => (⊤ : Subgroup G)) (fun _ _ _ => le_rfl)
      (fun _ => by simpa using (isCompact_univ : IsCompact (univ : Set G)))
      (fun _ => ⟨0, trivial⟩) hτ hρ ι hι
    constructor
    · intro x y hxy
      have he : Coinvariants.map τ ρ ι (Coinvariants.mk τ x) =
          Coinvariants.map τ ρ ι (Coinvariants.mk τ y) := hxy
      have hz := hmap he
      have hlin (g : G) : (LinearMap.id : invariants ρ →ₗ[ℂ] invariants ρ) ∘ₗ τ g =
          LinearMap.id := rfl
      let L := Coinvariants.lift τ (LinearMap.id : invariants ρ →ₗ[ℂ] invariants ρ) hlin
      exact congrArg L hz
    · intro q
      obtain ⟨v,rfl⟩ := Coinvariants.mk_surjective ρ q
      obtain ⟨z,_,hz,hf⟩ := SmoothAveraging.exists_compact_average ρ hρ (⊤ : Subgroup G)
        (by simpa using (isCompact_univ : IsCompact (univ : Set G))) v
      exact ⟨⟨z,fun g => hf ⟨g,trivial⟩⟩,hz⟩)

/-- The canonical algebraic Reynolds projector, including on smooth vectors in
an infinite-dimensional, nonadmissible representation. -/
def compactSmoothProjection [CompactSpace G] (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) :
    V →ₗ[ℂ] invariants ρ :=
  (compactFixedCoinvariantsEquiv ρ hρ).symm.toLinearMap.comp (Coinvariants.mk ρ)

theorem compactSmoothProjection_fixed [CompactSpace G] (ρ : Representation ℂ G V)
    (hρ : IsSmooth ρ) (v : invariants ρ) : compactSmoothProjection ρ hρ v.val = v :=
  (compactFixedCoinvariantsEquiv ρ hρ).symm_apply_apply v

theorem compactSmoothProjection_translate [CompactSpace G] (ρ : Representation ℂ G V)
    (hρ : IsSmooth ρ) (g : G) (v : V) : compactSmoothProjection ρ hρ (ρ g v) =
      compactSmoothProjection ρ hρ v := by
  exact congrArg (compactFixedCoinvariantsEquiv ρ hρ).symm (Coinvariants.mk_self_apply ρ g v)

/-- Smooth vectors for a not-necessarily-smooth ambient representation. The
neighborhood condition is equivalent to an open stabilizer and uses no
topology on the coefficient module. -/
def smoothVectorSpace (ρ : Representation ℂ G V) : Submodule ℂ V where
  carrier := {x | ∀ᶠ g : G in nhds 1, ρ g x = x}
  zero_mem' := Filter.Eventually.of_forall fun _ => map_zero _
  add_mem' {x y} hx hy := by
    filter_upwards [hx,hy] with g h₁ h₂
    rw [map_add,h₁,h₂]
  smul_mem' c x hx := by
    filter_upwards [hx] with g h
    rw [map_smul,h]

theorem smoothVector_translate (ρ : Representation ℂ G V) (g : G)
    {x : V} (hx : x ∈ smoothVectorSpace ρ) : ρ g x ∈ smoothVectorSpace ρ := by
  have hc : Continuous fun h : G => g⁻¹ * h * g := continuous_const.mul continuous_id |>.mul continuous_const
  have ht : Filter.Tendsto (fun h : G => g⁻¹ * h * g) (nhds 1) (nhds 1) := by
    have ht' : Filter.Tendsto (fun h : G => g⁻¹ * h * g) (nhds 1) (nhds (g⁻¹ * (1:G) * g)) := hc.continuousAt
    rw [show g⁻¹ * (1:G) * g = 1 by group] at ht'
    exact ht'
  have hx' : ∀ᶠ h : G in nhds 1, ρ (g⁻¹ * h * g) x = x := ht.eventually hx
  filter_upwards [hx'] with h hh
  calc
    ρ h (ρ g x) = ρ (h*g) x := by rw [map_mul]; rfl
    _ = ρ (g*(g⁻¹*h*g)) x := by group
    _ = ρ g (ρ (g⁻¹*h*g) x) := by rw [map_mul]; rfl
    _ = ρ g x := congrArg (ρ g) hh

/-- Restrict the actual action to all its smooth vectors. -/
def smoothVectorAction (ρ : Representation ℂ G V) : Representation ℂ G (smoothVectorSpace ρ) where
  toFun g := ((ρ g).comp (smoothVectorSpace ρ).subtype).codRestrict (smoothVectorSpace ρ)
    (fun x => smoothVector_translate ρ g x.property)
  map_one' := by ext x; change ρ 1 x.val = x.val; simp
  map_mul' g h := by ext x; change ρ (g*h) x.val = ρ g (ρ h x.val); rw [map_mul]; rfl

theorem isSmooth_smoothVectorAction (ρ : Representation ℂ G V) : IsSmooth (smoothVectorAction ρ) := by
  intro x
  change IsOpen (((smoothVectorAction ρ).stabilizer x : Subgroup G) : Set G)
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  have h : ∀ᶠ g : G in nhds 1, ρ g x.val = x.val := x.property
  filter_upwards [h] with g hg using Subtype.ext hg

/-- The full smooth contragredient: all algebraic functionals with open stabilizer
under the inverse-transpose action, including possibly unbounded functionals. -/
abbrev smoothContragredient (ρ : Representation ℂ G V) := smoothVectorAction ρ.dual

omit [IsTopologicalGroup G] in
theorem smooth_of_fixed (ρ : Representation ℂ G V) (H : Subgroup G)
    (hopen : IsOpen (H : Set G)) {x : V} (hx : ∀ h : H, ρ h.val x = x) :
    x ∈ smoothVectorSpace ρ := by
  filter_upwards [hopen.mem_nhds H.one_mem] with g hg using hx ⟨g,hg⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem dual_eval_invariant (ρ : Representation ℂ G V) (H : Subgroup G)
    {ell : Module.Dual ℂ V} (hell : ∀ h : H, ρ.dual h.val ell = ell) :
    ∀ h : H, ell ∘ₗ ρ h.val = ell := by
  intro h
  ext x
  have he := LinearMap.congr_fun (hell h⁻¹) x
  simpa only [Representation.dual_apply, Subgroup.coe_inv, inv_inv, Module.Dual.transpose_apply] using he

/-- Any invariant algebraic functional on a smooth compact representation is
determined by its restriction to the fixed vectors. -/
theorem compact_dual_eval_projection [CompactSpace G] (ρ : Representation ℂ G V)
    (hρ : IsSmooth ρ) (ell : Module.Dual ℂ V) (hell : ∀ g : G, ell ∘ₗ ρ g = ell) (x : V) :
    ell (compactSmoothProjection ρ hρ x).val = ell x := by
  let L := Coinvariants.lift ρ ell hell
  have h := congrArg L ((compactFixedCoinvariantsEquiv ρ hρ).apply_symm_apply (Coinvariants.mk ρ x))
  exact h

/-- Compact-open invariants of the genuine smooth contragredient identify with
the **entire algebraic dual** of compact-open invariants; no admissibility or
finite-dimensional fixed spaces are presupposed. -/
def smoothContragredientFixedEquiv (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (H : Subgroup G) (hopen : IsOpen (H : Set G)) (hc : IsCompact (H : Set G)) :
    invariants ((smoothContragredient ρ).comp H.subtype) ≃ₗ[ℂ] Module.Dual ℂ (invariants (ρ.comp H.subtype)) := by
  let : CompactSpace H := isCompact_iff_compactSpace.mp hc
  let σ := ρ.comp H.subtype
  have hσ : IsSmooth σ := fun x => (hρ x).preimage continuous_subtype_val
  let P := compactSmoothProjection σ hσ
  let restrict (f : invariants ((smoothContragredient ρ).comp H.subtype)) :
      Module.Dual ℂ (invariants σ) := f.val.val.comp (invariants σ).subtype
  let extend (f : Module.Dual ℂ (invariants σ)) : Module.Dual ℂ V := f.comp P
  have extfix (f : Module.Dual ℂ (invariants σ)) (u : H) :
      ρ.dual u.val (extend f) = extend f := by
    ext x
    exact congrArg f (compactSmoothProjection_translate σ hσ u⁻¹ x)
  let extSmooth (f : Module.Dual ℂ (invariants σ)) : smoothVectorSpace ρ.dual :=
    ⟨extend f, smooth_of_fixed ρ.dual H hopen (extfix f)⟩
  refine {
    toLinearMap := { toFun := restrict, map_add' := ?_, map_smul' := ?_ }
    invFun := fun f => ⟨extSmooth f, fun u => Subtype.ext (extfix f u)⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro f g; rfl
  · intro c f; rfl
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hfix (u : H) : ρ.dual u.val f.val.val = f.val.val := congrArg Subtype.val (f.property u)
    exact compact_dual_eval_projection σ hσ f.val.val (dual_eval_invariant ρ H hfix) x
  · intro f
    ext x
    exact congrArg f (compactSmoothProjection_fixed σ hσ x)


end TruthMines.Core.NumberTheory.Automorphic.Spherical

