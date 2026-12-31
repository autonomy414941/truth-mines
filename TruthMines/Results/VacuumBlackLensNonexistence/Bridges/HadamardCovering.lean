module

public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.GlobalBijection
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Hadamard Covering Theorem and Curved-to-Weyl Diffeomorphism Bridge

Proves the global Hadamard–Caccioppoli covering theorem directly in Lean 4 without
Beltrami uniformization or algebraic homology degree theory, and bridges it directly
to Track 4's `WeylMap.weyl_vacuum_of_pullback`:

1. **Proper local homeomorphism is a covering map** (`isCoveringMap_of_isProperMap_isLocalHomeomorph`):
   Every proper local homeomorphism `f : X → Y` from a Hausdorff space `X` has finite discrete
   fibers and is an `IsCoveringMap`.
2. **Global Hadamard homeomorphism theorem** (`hadamardHomeomorph`):
   Any proper local homeomorphism `f : X → Y` from a nonempty connected Hausdorff space `X`
   into a simply connected, locally path-connected space `Y` is a global homeomorphism `X ≃ₜ Y`.
3. **Simple connectedness of convex domains and `HalfPlane`** (`simplyConnectedSpace_of_convex`,
   `simplyConnectedSpace_halfPlane`, `locallyPathConnectedSpace_halfPlane`).
4. **Smooth Hadamard diffeomorphism onto `ℍ₊`** (`hadamard_smooth_diffeomorph_halfPlane`):
   Any smooth proper map `F : U → ℍ₊` from a nonempty open connected planar domain `U ⊆ Plane`
   with everywhere nondegenerate Jacobian determinant is a global `C^∞` diffeomorphism onto `ℍ₊`.
5. **Curved-to-Weyl global vacuum bridge** (`curved_weyl_global_diffeo`,
   `curved_weyl_vacuum_of_hadamard`):
   On an arbitrary curved open connected domain `U ⊆ Plane` (no isothermal coordinate assumption),
   a smooth vacuum block metric `(q, G)` with harmonic conjugate `x` (`dx = *_q dy`), nonvanishing
   gradient `|dy|_q² > 0`, and proper map `F = (y, x) : U → ℍ₊` yields a global `C^∞`
   diffeomorphism `U ≃ ℍ₊` and discharges `WeylBlackLens.Weyl.Vacuum`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Matrix Set Topology
open scoped ContDiff Matrix unitInterval
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap

namespace TruthMines.Results.VacuumBlackLensNonexistence.Bridges

noncomputable section

/-! ## 1. Proper local homeomorphisms are covering maps -/

section CoveringOfProper

/-- Separating a finite set of points in a `T2Space` by pairwise disjoint open neighborhoods. -/
private theorem exists_pairwise_disjoint_open_nhds {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [Fintype ι] {x : ι → X} (hx : Function.Injective x) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, x i ∈ V i) ∧ Pairwise (Function.onFun Disjoint V) := by
  classical
  have hsep : ∀ i j : ι, i ≠ j → ∃ U W : Set X, IsOpen U ∧ IsOpen W ∧ x i ∈ U ∧ x j ∈ W ∧
      Disjoint U W := fun i j hij => t2_separation (fun h => hij (hx h))
  let U : ι → ι → Set X := fun i j =>
    if h : i ≠ j then (hsep i j h).choose else Set.univ
  let W : ι → ι → Set X := fun i j =>
    if h : i ≠ j then (hsep i j h).choose_spec.choose else Set.univ
  have hU_open : ∀ i j, IsOpen (U i j) := fun i j => by
    dsimp only [U]; split_ifs with h
    · exact (hsep i j h).choose_spec.choose_spec.1
    · exact isOpen_univ
  have hW_open : ∀ i j, IsOpen (W i j) := fun i j => by
    dsimp only [W]; split_ifs with h
    · exact (hsep i j h).choose_spec.choose_spec.2.1
    · exact isOpen_univ
  have hU_mem : ∀ i j, x i ∈ U i j := fun i j => by
    dsimp only [U]; split_ifs with h
    · exact (hsep i j h).choose_spec.choose_spec.2.2.1
    · trivial
  have hW_mem : ∀ i j, x j ∈ W i j := fun i j => by
    dsimp only [W]; split_ifs with h
    · exact (hsep i j h).choose_spec.choose_spec.2.2.2.1
    · trivial
  have hUW_disj : ∀ i j, i ≠ j → Disjoint (U i j) (W i j) := fun i j h => by
    dsimp only [U, W]
    split_ifs
    exact (hsep i j h).choose_spec.choose_spec.2.2.2.2
  let V : ι → Set X := fun i => (⋂ j : ι, U i j) ∩ (⋂ j : ι, W j i)
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i
    exact (isOpen_iInter_of_finite (hU_open i)).inter (isOpen_iInter_of_finite fun j => hW_open j i)
  · intro i
    exact ⟨Set.mem_iInter.mpr (hU_mem i), Set.mem_iInter.mpr fun j => hW_mem j i⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun z hzi hzj => ?_
    have h1 : z ∈ U i j := Set.mem_iInter.mp hzi.1 j
    have h2 : z ∈ W i j := Set.mem_iInter.mp hzj.2 i
    exact Set.disjoint_left.mp (hUW_disj i j hij) h1 h2

/-- Every proper local homeomorphism `f : X → Y` from a Hausdorff space `X` is a covering map. -/
theorem isCoveringMap_of_isProperMap_isLocalHomeomorph {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {f : X → Y} (hf_prop : IsProperMap f) (hf_loc : IsLocalHomeomorph f) :
    IsCoveringMap f := by
  classical
  intro y
  have hcomp : IsCompact (f ⁻¹' {y}) := hf_prop.isCompact_preimage isCompact_singleton
  have hdisc : DiscreteTopology (f ⁻¹' {y}) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    obtain ⟨e, ha, hfe⟩ := hf_loc a.1
    have hsub : (Subtype.val : f ⁻¹' {y} → X) ⁻¹' e.source = {a} := by
      ext b
      constructor
      · intro hb
        apply Subtype.ext
        have h1 : e b.1 = e a.1 := by
          rw [← hfe]; exact b.2.trans a.2.symm
        exact e.injOn hb ha h1
      · intro hb
        subst hb; exact ha
    rw [← hsub]
    exact e.open_source.preimage continuous_subtype_val
  have hfin_set : (f ⁻¹' {y}).Finite := by
    have hcov : f ⁻¹' {y} ⊆ ⋃ a : f ⁻¹' {y}, (hf_loc a.1).choose.source :=
      fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hf_loc x).choose_spec.1⟩
    obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun a : f ⁻¹' {y} => (hf_loc a.1).choose.source)
      (fun a => (hf_loc a.1).choose.open_source) hcov
    refine (s.finite_toSet.image Subtype.val).subset fun x hx => ?_
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hs hx)
    have heq : x = a.1 := by
      have h1 : (hf_loc a.1).choose x = (hf_loc a.1).choose a.1 := by
        rw [← (hf_loc a.1).choose_spec.2]; exact hx.trans a.2.symm
      exact (hf_loc a.1).choose.injOn hxa (hf_loc a.1).choose_spec.1 h1
    exact ⟨a, ha, heq.symm⟩
  have hfin : Finite (f ⁻¹' {y}) := hfin_set.to_subtype
  let : Fintype (f ⁻¹' {y}) := Fintype.ofFinite _
  obtain ⟨V, hV_open, hV_mem, hV_disj⟩ :=
    exists_pairwise_disjoint_open_nhds (x := (Subtype.val : f ⁻¹' {y} → X)) Subtype.val_injective
  let e₀ : (f ⁻¹' {y}) → OpenPartialHomeomorph X Y := fun a => (hf_loc a.1).choose
  have he₀_mem : ∀ a : f ⁻¹' {y}, a.1 ∈ (e₀ a).source := fun a => (hf_loc a.1).choose_spec.1
  have he₀_eq : ∀ a : f ⁻¹' {y}, f = e₀ a := fun a => (hf_loc a.1).choose_spec.2
  let e : (f ⁻¹' {y}) → OpenPartialHomeomorph X Y := fun a => (e₀ a).restr (V a)
  have he_src : ∀ a, (e a).source = (e₀ a).source ∩ V a := fun a => by
    simp [e, (hV_open a).interior_eq]
  have he_mem : ∀ a, a.1 ∈ (e a).source := fun a => by
    rw [he_src]; exact ⟨he₀_mem a, hV_mem a⟩
  have he_eq : ∀ a x, x ∈ (e a).source → e a x = f x := fun a x _ => (he₀_eq a).symm ▸ rfl
  have he_disj : Pairwise (Function.onFun Disjoint fun a => (e a).source) := by
    intro a b hab
    rw [Function.onFun, he_src, he_src]
    exact (hV_disj hab).mono Set.inter_subset_right Set.inter_subset_right
  let C : Set X := (⋃ a : f ⁻¹' {y}, (e a).source)ᶜ
  have hC_closed : IsClosed C :=
    (isOpen_iUnion fun a => (e a).open_source).isClosed_compl
  have hfC_closed : IsClosed (f '' C) := hf_prop.isClosedMap C hC_closed
  have hy_not_fC : y ∉ f '' C := by
    rintro ⟨x, hxC, hfx⟩
    apply hxC
    exact Set.mem_iUnion.mpr ⟨⟨x, hfx⟩, he_mem ⟨x, hfx⟩⟩
  let U : Set Y := (f '' C)ᶜ ∩ ⋂ a : f ⁻¹' {y}, (e a).target
  have hU_open : IsOpen U :=
    hfC_closed.isOpen_compl.inter (isOpen_iInter_of_finite fun a => (e a).open_target)
  have hy_U : y ∈ U := by
    refine ⟨hy_not_fC, Set.mem_iInter.mpr fun a => ?_⟩
    have hmap := (e a).map_source (he_mem a)
    rwa [he_eq a a.1 (he_mem a), a.2] at hmap
  have hex_sheet : ∀ x : f ⁻¹' U, ∃ a : f ⁻¹' {y}, x.1 ∈ (e a).source := by
    intro x
    have hx_not_C : x.1 ∉ C := fun hxC => x.2.1 ⟨x.1, hxC, rfl⟩
    have hx_uni : x.1 ∈ ⋃ a : f ⁻¹' {y}, (e a).source := by
      simpa [C] using hx_not_C
    exact Set.mem_iUnion.mp hx_uni
  let idx : f ⁻¹' U → f ⁻¹' {y} := fun x => (hex_sheet x).choose
  have hidx_mem : ∀ x : f ⁻¹' U, x.1 ∈ (e (idx x)).source := fun x => (hex_sheet x).choose_spec
  have hidx_unique : ∀ (x : f ⁻¹' U) (a : f ⁻¹' {y}), x.1 ∈ (e a).source → idx x = a := by
    intro x a ha
    by_contra hne
    exact Set.disjoint_left.mp (he_disj hne) (hidx_mem x) ha
  have hinv_src : ∀ (w : U) (a : f ⁻¹' {y}), (e a).symm w.1 ∈ (e a).source := fun w a =>
    (e a).map_target (Set.mem_iInter.mp w.2.2 a)
  have hinv_f : ∀ (w : U) (a : f ⁻¹' {y}), f ((e a).symm w.1) = w.1 := fun w a => by
    rw [← he_eq a _ (hinv_src w a)]
    exact (e a).right_inv (Set.mem_iInter.mp w.2.2 a)
  let H : f ⁻¹' U ≃ₜ U × (f ⁻¹' {y}) :=
    { toFun := fun x => (⟨f x.1, x.2⟩, idx x)
      invFun := fun p => ⟨(e p.2).symm p.1.1, by
        change f ((e p.2).symm p.1.1) ∈ U
        rw [hinv_f p.1 p.2]
        exact p.1.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        change (e (idx x)).symm (f x.1) = x.1
        rw [← he_eq (idx x) x.1 (hidx_mem x)]
        exact (e (idx x)).left_inv (hidx_mem x)
      right_inv := fun p => by
        rcases p with ⟨w, a⟩
        apply Prod.ext
        · apply Subtype.ext
          exact hinv_f w a
        · exact hidx_unique _ a (hinv_src w a)
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (hf_prop.continuous.comp continuous_subtype_val).subtype_mk _
        · rw [continuous_discrete_rng]
          intro a
          have hpre : idx ⁻¹' {a} = (Subtype.val : f ⁻¹' U → X) ⁻¹' (e a).source := by
            ext x
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact ⟨fun h => h ▸ hidx_mem x, fun h => hidx_unique x a h⟩
          rw [hpre]
          exact (e a).open_source.preimage continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        rw [continuous_iff_continuousAt]
        rintro ⟨w, a⟩
        have hopen_slice : IsOpen ((Set.univ : Set U) ×ˢ ({a} : Set (f ⁻¹' {y}))) :=
          isOpen_univ.prod (isOpen_discrete ({a} : Set (f ⁻¹' {y})))
        have hmem_slice : (w, a) ∈ Set.univ ×ˢ ({a} : Set (f ⁻¹' {y})) := ⟨trivial, rfl⟩
        have hcont_at : ContinuousAt (fun p : U × f ⁻¹' {y} => (e a).symm p.1.1) (w, a) := by
          have h1 : ContinuousAt (e a).symm w.1 :=
            (e a).continuousOn_invFun.continuousAt
              ((e a).open_target.mem_nhds (Set.mem_iInter.mp w.2.2 a))
          exact ContinuousAt.comp (f := fun p : U × f ⁻¹' {y} => p.1.1) h1 (continuous_subtype_val.comp continuous_fst).continuousAt
        refine hcont_at.congr ?_
        filter_upwards [hopen_slice.mem_nhds hmem_slice] with p hp
        have hpa : p.2 = a := hp.2
        simp [hpa] }
  exact ⟨hdisc, U, hy_U, hU_open, hU_open.preimage hf_prop.continuous, H, fun _ => rfl⟩

/-! ## 2. Global Hadamard Homeomorphism Theorem -/

/-- **Global Hadamard–Caccioppoli Homeomorphism Theorem**:
any proper local homeomorphism `f : X → Y` from a nonempty connected Hausdorff space `X`
into a simply connected, locally path-connected space `Y` is a global homeomorphism `X ≃ₜ Y`. -/
def hadamardHomeomorph {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {f : X → Y} (hf_prop : IsProperMap f) (hf_loc : IsLocalHomeomorph f) :
    X ≃ₜ Y :=
  let hcov : IsCoveringMap f := isCoveringMap_of_isProperMap_isLocalHomeomorph hf_prop hf_loc
  let x₀ : X := Classical.arbitrary X
  let hlifts := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id Y) (f x₀) x₀ rfl
  let g : C(Y, X) := hlifts.choose
  have hg₀ : g (f x₀) = x₀ := hlifts.choose_spec.1.1
  have hfg : f ∘ g = id := hlifts.choose_spec.1.2
  have hgf : g ∘ f = id := by
    have hcomp : f ∘ (g ∘ f) = f ∘ id := by
      funext x
      change (f ∘ g) (f x) = f x
      rw [hfg]; rfl
    exact hcov.eq_of_comp_eq (g.continuous.comp hf_prop.continuous) continuous_id hcomp x₀ hg₀
  { toFun := f
    invFun := g
    left_inv := fun x => congrFun hgf x
    right_inv := fun y => congrFun hfg y
    continuous_toFun := hf_prop.continuous
    continuous_invFun := g.continuous }

theorem hadamardHomeomorph_apply {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {f : X → Y} (hf_prop : IsProperMap f) (hf_loc : IsLocalHomeomorph f) (x : X) :
    hadamardHomeomorph hf_prop hf_loc x = f x := rfl

theorem hadamard_bijective {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {f : X → Y} (hf_prop : IsProperMap f) (hf_loc : IsLocalHomeomorph f) :
    Function.Bijective f :=
  (hadamardHomeomorph hf_prop hf_loc).bijective

end CoveringOfProper

/-! ## 3. Simple connectedness of convex domains and `HalfPlane` -/

section ConvexSimplyConnected

/-- Every nonempty convex subset of a real normed vector space is simply connected. -/
theorem simplyConnectedSpace_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) :
    SimplyConnectedSpace s := by
  have : PathConnectedSpace s :=
    isPathConnected_iff_pathConnectedSpace.mp (hs.isPathConnected hne)
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨inferInstance, fun {a b} p₁ p₂ => ⟨{
    toFun := fun q => ⟨(1 - (q.1 : ℝ)) • (p₁ q.2).1 + (q.1 : ℝ) • (p₂ q.2).1,
      hs (p₁ q.2).2 (p₂ q.2).2 (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun q : I × I => (1 - (q.1 : ℝ)) • (p₁ q.2).1) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (p₁.continuous.comp continuous_snd))
      have h2 : Continuous (fun q : I × I => (q.1 : ℝ) • (p₂ q.2).1) :=
        (continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (p₂.continuous.comp continuous_snd))
      exact h1.add h2
    map_zero_left := fun t => by
      apply Subtype.ext; simp
    map_one_left := fun t => by
      apply Subtype.ext; simp
    prop' := fun t x hx => by
      rcases hx with rfl | rfl
      · apply Subtype.ext
        change (1 - (t : ℝ)) • (p₁ 0).1 + (t : ℝ) • (p₂ 0).1 = (p₁ 0).1
        rw [p₁.source, p₂.source, ← add_smul]
        simp
      · apply Subtype.ext
        change (1 - (t : ℝ)) • (p₁ 1).1 + (t : ℝ) • (p₂ 1).1 = (p₁ 1).1
        rw [p₁.target, p₂.target, ← add_smul]
        simp }⟩⟩

/-- The open upper half-plane `{p : Plane | 0 < p.1}` is convex. -/
theorem convex_halfPlane : Convex ℝ {p : Plane | 0 < p.1} := by
  intro x hx y hy a b ha hb hab
  change 0 < a * x.1 + b * y.1
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · have h1 : 0 < a * x.1 := mul_pos ha_pos hx
    have h2 : 0 ≤ b * y.1 := mul_nonneg hb (le_of_lt hy)
    linarith

instance instSimplyConnectedSpaceHalfPlane : SimplyConnectedSpace HalfPlane :=
  simplyConnectedSpace_of_convex convex_halfPlane ⟨(1, 0), show (0 : ℝ) < (1, 0).1 from zero_lt_one⟩

instance instLocallyPathConnectedSpaceHalfPlane : LocallyPathConnectedSpace HalfPlane :=
  (isOpen_lt continuous_const continuous_fst).locallyPathConnectedSpace

end ConvexSimplyConnected

/-! ## 4. Smooth Hadamard diffeomorphism onto `ℍ₊` and curved-to-Weyl bridge -/

section SmoothHadamardPlane

/-- Helper: Fréchet derivative of `F : Plane → Plane` equals the `2×2` linear map given by
`weylJacobian (F · .1) (F · .2)`. -/
private theorem hasFDerivAt_plane_of_weylJacobian {F : Plane → Plane} {z : Plane}
    (hF : DifferentiableAt ℝ F z) :
    let J := weylJacobian (fun u => (F u).1) (fun u => (F u).2) z
    ∀ v : Plane, fderiv ℝ F z v = (J 0 0 * v.1 + J 0 1 * v.2, J 1 0 * v.1 + J 1 1 * v.2) := by
  intro J v
  have h1 : DifferentiableAt ℝ (fun u => (F u).1) z := differentiableAt_fst.comp z hF
  have h2 : DifferentiableAt ℝ (fun u => (F u).2) z := differentiableAt_snd.comp z hF
  have hv : v = v.1 • dir 0 + v.2 • dir 1 := by
    ext <;> simp [dir]
  have hcomp1 : (fderiv ℝ F z v).1 = fderiv ℝ (fun u => (F u).1) z v := by
    have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
    exact (congrArg (fun L => L v) h).symm
  have hcomp2 : (fderiv ℝ F z v).2 = fderiv ℝ (fun u => (F u).2) z v := by
    have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
    exact (congrArg (fun L => L v) h).symm
  apply Prod.ext
  · rw [hcomp1]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [J, weylJacobian, partialP, mul_comm]
  · rw [hcomp2]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [J, weylJacobian, partialP, mul_comm]

/-- A smooth map `F : Plane → Plane` with nonvanishing Jacobian determinant at `z` has an
invertible continuous linear derivative `Plane ≃L[ℝ] Plane`. -/
private theorem fderiv_equiv_of_weylJacobian_det_ne_zero {F : Plane → Plane} {z : Plane}
    (hF : DifferentiableAt ℝ F z)
    (hdet : (weylJacobian (fun u => (F u).1) (fun u => (F u).2) z).det ≠ 0) :
    ∃ L : Plane ≃L[ℝ] Plane, (L : Plane →L[ℝ] Plane) = fderiv ℝ F z := by
  let J := weylJacobian (fun u => (F u).1) (fun u => (F u).2) z
  have hdet' : J 0 0 * J 1 1 - J 0 1 * J 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  have hinj : Function.Injective (fderiv ℝ F z) := by
    have hker : ∀ v : Plane, fderiv ℝ F z v = 0 → v = 0 := by
      intro v hv
      have hev := hasFDerivAt_plane_of_weylJacobian hF v
      rw [hv] at hev
      have h0 : J 0 0 * v.1 + J 0 1 * v.2 = 0 := (congrArg Prod.fst hev).symm
      have h1 : J 1 0 * v.1 + J 1 1 * v.2 = 0 := (congrArg Prod.snd hev).symm
      have hv1 : (J 0 0 * J 1 1 - J 0 1 * J 1 0) * v.1 = 0 := by
        linear_combination J 1 1 * h0 - J 0 1 * h1
      have hv2 : (J 0 0 * J 1 1 - J 0 1 * J 1 0) * v.2 = 0 := by
        linear_combination J 0 0 * h1 - J 1 0 * h0
      exact Prod.ext
        ((mul_eq_zero.mp hv1).resolve_left hdet')
        ((mul_eq_zero.mp hv2).resolve_left hdet')
    intro u v huv
    apply sub_eq_zero.mp
    exact hker (u - v) (by rw [map_sub, huv, sub_self])
  have hsurj : Function.Surjective (fderiv ℝ F z).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    rfl⟩

/-- **Smooth Global Hadamard Diffeomorphism Theorem into `ℍ₊`**:
if `U ⊆ Plane` is a nonempty connected open set and `F : Plane → Plane` is smooth (`C^∞`) on `U`,
maps `U` into `{p : Plane | 0 < p.1}`, has everywhere nonvanishing Jacobian determinant on `U`,
and restricts to a proper map `U → HalfPlane`, then `F` is a global `C^∞` diffeomorphism onto
`{p : Plane | 0 < p.1}` with a globally defined smooth inverse `Finv`. -/
theorem hadamard_smooth_diffeomorph_halfPlane
    {U : Set Plane} {F : Plane → Plane}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hF_smooth : ContDiffOn ℝ ∞ F U)
    (hF_maps : MapsTo F U {p : Plane | 0 < p.1})
    (hF_prop : IsProperMap (fun z : U => (⟨F z.1, hF_maps z.2⟩ : HalfPlane)))
    (hF_det : ∀ z ∈ U, (weylJacobian (fun u => (F u).1) (fun u => (F u).2) z).det ≠ 0) :
    ∃ (e : U ≃ₜ HalfPlane) (Finv : Plane → Plane),
      (∀ z : U, (e z).1 = F z.1) ∧
      F '' U = {p : Plane | 0 < p.1} ∧
      ContDiffOn ℝ ∞ Finv {p : Plane | 0 < p.1} ∧
      MapsTo Finv {p : Plane | 0 < p.1} U ∧
      (∀ z ∈ U, Finv (F z) = z) ∧
      (∀ p : Plane, 0 < p.1 → F (Finv p) = p) := by
  let f : U → HalfPlane := fun z => ⟨F z.1, hF_maps z.2⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp hU_conn
  have : Nonempty U := hU_conn.nonempty.to_subtype
  -- Every point z ∈ U has a local C^∞ open partial homeomorphism for F inside U → H_+
  have hloc_plane : ∀ z ∈ U, ∃ φ : OpenPartialHomeomorph Plane Plane,
      z ∈ φ.source ∧ φ.source ⊆ U ∧ φ.target ⊆ {p : Plane | 0 < p.1} ∧
      Set.EqOn F φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
    intro z hz
    have hF_at : ContDiffAt ℝ ∞ F z := hF_smooth.contDiffAt (hU_open.mem_nhds hz)
    have hF_diff : DifferentiableAt ℝ F z := hF_at.differentiableAt (by simp)
    obtain ⟨L, hL⟩ := fderiv_equiv_of_weylJacobian_det_ne_zero hF_diff (hF_det z hz)
    have hderiv : HasFDerivAt F (L : Plane →L[ℝ] Plane) z := by
      rw [hL]; exact hF_diff.hasFDerivAt
    obtain ⟨φ, hφ_eq, hzφ, hsrcU, _, hφ_symm_cd⟩ :=
      TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar.smoothInverseOn
        hU_open hF_smooth hz L hderiv
    have htgtH : φ.target ⊆ {p : Plane | 0 < p.1} := fun y hy => by
      have hsym : φ.symm y ∈ U := hsrcU (φ.map_target hy)
      have hFy : F (φ.symm y) = y := by
        have := φ.right_inv hy
        rwa [hφ_eq] at this
      rw [← hFy]
      exact hF_maps hsym
    refine ⟨φ, hzφ, hsrcU, htgtH, fun x _ => (congrFun hφ_eq x).symm, hφ_symm_cd⟩
  -- Deduce IsLocalHomeomorph f on U → HalfPlane
  have hf_loc : IsLocalHomeomorph f := by
    classical
    refine IsLocalHomeomorph.mk f fun z => ?_
    obtain ⟨φ, hzφ, hsrcU, htgtH, hFeq, _⟩ := hloc_plane z.1 z.2
    let e_sub : OpenPartialHomeomorph U HalfPlane :=
      { toFun := fun u => ⟨if hu : u.1 ∈ φ.source then φ u.1 else F u.1, by
          split_ifs with hu
          · exact htgtH (φ.map_source hu)
          · exact hF_maps u.2⟩
        invFun := fun v => ⟨if hv : v.1 ∈ φ.target then φ.symm v.1 else z.1, by
          split_ifs with hv
          · exact hsrcU (φ.map_target hv)
          · exact z.2⟩
        source := Subtype.val ⁻¹' φ.source
        target := Subtype.val ⁻¹' φ.target
        map_source' := fun u hu => by
          have hu' : u.1 ∈ φ.source := hu
          change (if h : u.1 ∈ φ.source then φ u.1 else F u.1) ∈ φ.target
          simp only [hu', ↓reduceDIte]
          exact φ.map_source hu'
        map_target' := fun v hv => by
          have hv' : v.1 ∈ φ.target := hv
          change (if h : v.1 ∈ φ.target then φ.symm v.1 else z.1) ∈ φ.source
          simp only [hv', ↓reduceDIte]
          exact φ.map_target hv'
        left_inv' := fun u hu => by
          have hu' : u.1 ∈ φ.source := hu
          apply Subtype.ext
          change (if hv : (if h : u.1 ∈ φ.source then φ u.1 else F u.1) ∈ φ.target
            then φ.symm (if h : u.1 ∈ φ.source then φ u.1 else F u.1) else z.1) = u.1
          have h1 : φ u.1 ∈ φ.target := φ.map_source hu'
          simp only [hu', ↓reduceDIte, h1]
          exact φ.left_inv hu'
        right_inv' := fun v hv => by
          have hv' : v.1 ∈ φ.target := hv
          apply Subtype.ext
          change (if hu : (if h : v.1 ∈ φ.target then φ.symm v.1 else z.1) ∈ φ.source
            then φ (if h : v.1 ∈ φ.target then φ.symm v.1 else z.1)
            else F (if h : v.1 ∈ φ.target then φ.symm v.1 else z.1)) = v.1
          have h1 : φ.symm v.1 ∈ φ.source := φ.map_target hv'
          simp only [hv', ↓reduceDIte, h1]
          exact φ.right_inv hv'
        open_source := φ.open_source.preimage continuous_subtype_val
        open_target := φ.open_target.preimage continuous_subtype_val
        continuousOn_toFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine Continuous.subtype_mk ?_ _
          have hcongr : Set.EqOn (fun u : U => if h : u.1 ∈ φ.source then φ u.1 else F u.1)
              (fun u : U => φ u.1) (Subtype.val ⁻¹' φ.source) := fun u hu => by
            have hu' : u.1 ∈ φ.source := hu
            simp only [hu', ↓reduceDIte]
          exact continuousOn_iff_continuous_domRestrict.mp
            ((φ.continuousOn_toFun.comp continuous_subtype_val.continuousOn
              (fun u hu => hu)).congr hcongr)
        continuousOn_invFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine Continuous.subtype_mk ?_ _
          have hcongr : Set.EqOn (fun v : HalfPlane => if h : v.1 ∈ φ.target then φ.symm v.1 else z.1)
              (fun v : HalfPlane => φ.symm v.1) (Subtype.val ⁻¹' φ.target) := fun v hv => by
            have hv' : v.1 ∈ φ.target := hv
            simp only [hv', ↓reduceDIte]
          exact continuousOn_iff_continuous_domRestrict.mp
            ((φ.continuousOn_invFun.comp continuous_subtype_val.continuousOn
              (fun v hv => hv)).congr hcongr) }
    refine ⟨e_sub, hzφ, fun u hu => ?_⟩
    have hu' : u.1 ∈ φ.source := hu
    apply Subtype.ext
    change F u.1 = if h : u.1 ∈ φ.source then φ u.1 else F u.1
    simp only [hu', ↓reduceDIte]
    exact hFeq hu'
  -- Apply global Hadamard homeomorphism theorem
  let e : U ≃ₜ HalfPlane := hadamardHomeomorph hF_prop hf_loc
  have he_apply : ∀ z : U, (e z).1 = F z.1 := fun _ => rfl
  let Finv : Plane → Plane := fun p =>
    if hp : 0 < p.1 then (e.symm ⟨p, hp⟩).1 else (0, 0)
  have hFinv_maps : MapsTo Finv {p : Plane | 0 < p.1} U := fun p hp => by
    have hpos : 0 < p.1 := hp
    simp only [Finv, hpos, ↓reduceDIte]
    exact (e.symm ⟨p, hpos⟩).2
  have hFinv_left : ∀ z ∈ U, Finv (F z) = z := fun z hz => by
    have hpos : 0 < (F z).1 := hF_maps hz
    simp only [Finv, hpos, ↓reduceDIte]
    have h1 : e ⟨z, hz⟩ = ⟨F z, hpos⟩ := rfl
    rw [← h1, e.symm_apply_apply]
  have hFinv_right : ∀ p : Plane, 0 < p.1 → F (Finv p) = p := fun p hp => by
    simp only [Finv, hp, ↓reduceDIte]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
  have hF_img : F '' U = {p : Plane | 0 < p.1} := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hF_maps hz
    · intro hp; exact ⟨Finv p, hFinv_maps hp, hFinv_right p hp⟩
  have hFinv_smooth : ContDiffOn ℝ ∞ Finv {p : Plane | 0 < p.1} := by
    intro p hp
    have hz : Finv p ∈ U := hFinv_maps hp
    obtain ⟨φ, hzφ, hsrcU, htgtH, hFeq, hφ_symm_cd⟩ := hloc_plane (Finv p) hz
    have hp_tgt : p ∈ φ.target := by
      have h1 := φ.map_source hzφ
      rwa [← hFeq hzφ, hFinv_right p hp] at h1
    have hagree : Finv =ᶠ[𝓝 p] φ.symm := by
      filter_upwards [φ.open_target.mem_nhds hp_tgt] with q hq
      have hsym_src : φ.symm q ∈ φ.source := φ.map_target hq
      have hF_sym : F (φ.symm q) = q := by
        rw [hFeq hsym_src, φ.right_inv hq]
      conv_lhs => rw [← hF_sym]
      exact hFinv_left (φ.symm q) (hsrcU hsym_src)
    have hcd_at : ContDiffAt ℝ ∞ φ.symm p :=
      hφ_symm_cd.contDiffAt (φ.open_target.mem_nhds hp_tgt)
    exact (hcd_at.congr_of_eventuallyEq hagree).contDiffWithinAt
  exact ⟨e, Finv, he_apply, hF_img, hFinv_smooth, hFinv_maps, hFinv_left, hFinv_right⟩

/-- **Curved-to-Weyl Global Diffeomorphism & Conformal Pushforward Bridge**:
on ANY open connected curved domain `U ⊆ Plane` (with no isothermal coordinate or Beltrami
uniformization hypothesis), given a smooth positive-definite 2D metric `q`, smooth Lorentzian
3×3 Killing Gram `G` (`det G < 0`), harmonic conjugate `x` of `y = doubledArea G` (`dx = *_q dy`),
nonvanishing gradient `0 < |dy|_q²`, and properness of `F = (y, x) : U → HalfPlane`,
`F` is a global `C^∞` diffeomorphism onto `{p | 0 < p.1}` pushing `(q, G)` forward to a smooth
conformal Weyl metric `A(dy² + dx²) + g_weyl` with `0 < A`. -/
theorem curved_weyl_global_diffeo
    {U : Set Plane} {q : Plane → BaseMat} {G : Plane → Mat} {x : Plane → ℝ}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hq_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hG_det : ∀ z ∈ U, (G z).det < 0)
    (hx_smooth : ContDiffOn ℝ ∞ x U)
    (hconj : ∀ z ∈ U, ∀ a : Fin 2, partialP a x z = hodgeStar q (doubledArea G) z a)
    (hgrad_pos : ∀ z ∈ U, 0 < gradNormSq q (doubledArea G) z)
    (hF_prop : IsProperMap (fun z : U =>
      (⟨(doubledArea G z.1, x z.1), by
        change 0 < 2 * Real.sqrt (-(G z.1).det)
        have hpos : 0 < -(G z.1).det := neg_pos.mpr (hG_det z.1 z.2)
        positivity⟩ : HalfPlane))) :
    let y : Plane → ℝ := doubledArea G
    let F : Plane → Plane := fun z => (y z, x z)
    ∃ (Finv : Plane → Plane) (A : Plane → ℝ),
      ContDiffOn ℝ ∞ F U ∧
      MapsTo F U {p : Plane | 0 < p.1} ∧
      F '' U = {p : Plane | 0 < p.1} ∧
      ContDiffOn ℝ ∞ Finv {p : Plane | 0 < p.1} ∧
      MapsTo Finv {p : Plane | 0 < p.1} U ∧
      (∀ z ∈ U, Finv (F z) = z) ∧
      (∀ p : Plane, 0 < p.1 → F (Finv p) = p) ∧
      ContDiffOn ℝ ∞ A {p : Plane | 0 < p.1} ∧
      (∀ p : Plane, 0 < p.1 → 0 < A p) ∧
      (∀ z ∈ U,
        (weylJacobian y x z)ᵀ * (A (F z) • (1 : BaseMat)) * weylJacobian y x z = q z) := by
  intro y F
  have hy_smooth : ContDiffOn ℝ ∞ y U := by
    intro z hz
    have hdet_cd : ContDiffAt ℝ ∞ (fun w => -(G w).det) z :=
      (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_det
        (fun i j => (hG_smooth i j).contDiffAt (hU_open.mem_nhds hz))).neg
    have hneg_pos : 0 < -(G z).det := neg_pos.mpr (hG_det z hz)
    have hsqrt_cd : ContDiffAt ℝ ∞ (fun w => Real.sqrt (-(G w).det)) z :=
      contDiffAt_sqrt_comp hdet_cd hneg_pos
    exact (contDiffAt_const.mul hsqrt_cd).contDiffWithinAt
  have hF_smooth : ContDiffOn ℝ ∞ F U := hy_smooth.prodMk hx_smooth
  have hF_maps : MapsTo F U {p : Plane | 0 < p.1} := fun z hz => by
    change 0 < 2 * Real.sqrt (-(G z).det)
    have hpos : 0 < -(G z).det := neg_pos.mpr (hG_det z hz)
    positivity
  have hF_det : ∀ z ∈ U, (weylJacobian (fun u => (F u).1) (fun u => (F u).2) z).det ≠ 0 := by
    intro z hz
    have hc := conjugate_conformality (hq_pos z hz) (hconj z hz)
    have hdet_eq : (weylJacobian y x z).det = Real.sqrt (q z).det * gradNormSq q y z := hc.2.2.1
    rw [show (weylJacobian (fun u => (F u).1) (fun u => (F u).2) z) = weylJacobian y x z from rfl,
      hdet_eq]
    exact mul_ne_zero (Real.sqrt_pos.mpr (hq_pos z hz).det_pos).ne' (hgrad_pos z hz).ne'
  obtain ⟨_, Finv, _, hF_img, hFinv_smooth, hFinv_maps, hFinv_left, hFinv_right⟩ :=
    hadamard_smooth_diffeomorph_halfPlane hU_open hU_conn hF_smooth hF_maps hF_prop hF_det
  -- Smoothness of gradNormSq q y on U
  have hgrad_smooth : ContDiffOn ℝ ∞ (gradNormSq q y) U := by
    intro z hz
    have hq_at : ∀ a b, ContDiffAt ℝ ∞ (fun w => q w a b) z := fun a b =>
      (hq_smooth a b).contDiffAt (hU_open.mem_nhds hz)
    have hqdet_at : ContDiffAt ℝ ∞ (fun w => (q w).det) z :=
      TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_det hq_at
    have hqinv_at : ∀ a b, ContDiffAt ℝ ∞ (fun w => (q w)⁻¹ a b) z := by
      intro a b
      have hdet_ne : (q z).det ≠ 0 := (hq_pos z hz).det_ne_zero
      fin_cases a <;> fin_cases b
      · exact ((hq_at 1 1).div hqdet_at hdet_ne).congr_of_eventuallyEq
          (by filter_upwards [hU_open.mem_nhds hz] with w hw; exact (hq_pos w hw).inv_entry_00)
      · exact ((hq_at 0 1).neg.div hqdet_at hdet_ne).congr_of_eventuallyEq
          (by filter_upwards [hU_open.mem_nhds hz] with w hw; exact (hq_pos w hw).inv_entry_01)
      · exact ((hq_at 0 1).neg.div hqdet_at hdet_ne).congr_of_eventuallyEq
          (by filter_upwards [hU_open.mem_nhds hz] with w hw; exact (hq_pos w hw).inv_entry_10)
      · exact ((hq_at 0 0).div hqdet_at hdet_ne).congr_of_eventuallyEq
          (by filter_upwards [hU_open.mem_nhds hz] with w hw; exact (hq_pos w hw).inv_entry_11)
    have hy_at : ContDiffAt ℝ ∞ y z := hy_smooth.contDiffAt (hU_open.mem_nhds hz)
    have hdy_at : ∀ a : Fin 2, ContDiffAt ℝ ∞ (partialP a y) z := fun a => by
      have hf : ContDiffAt ℝ ∞ (fderiv ℝ y) z := hy_at.fderiv_right (m := ∞) (by simp)
      exact hf.clm_apply contDiffAt_const
    have hsum : ContDiffAt ℝ ∞ (fun w => ∑ α : Fin 2, ∑ β : Fin 2,
        (q w)⁻¹ α β * partialP α y w * partialP β y w) z :=
      ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ =>
        ((hqinv_at α β).mul (hdy_at α)).mul (hdy_at β)
    exact hsum.contDiffWithinAt
  let A : Plane → ℝ := fun p => (gradNormSq q y (Finv p))⁻¹
  have hA_pos : ∀ p : Plane, 0 < p.1 → 0 < A p := fun p hp =>
    inv_pos.mpr (hgrad_pos (Finv p) (hFinv_maps hp))
  have hA_smooth : ContDiffOn ℝ ∞ A {p : Plane | 0 < p.1} := by
    intro p hp
    have hH_open : IsOpen {p : Plane | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have hcomp : ContDiffAt ℝ ∞ (fun r => gradNormSq q y (Finv r)) p :=
      (hgrad_smooth.contDiffAt (hU_open.mem_nhds (hFinv_maps hp))).comp p
        (hFinv_smooth.contDiffAt (hH_open.mem_nhds hp))
    exact (hcomp.inv (hgrad_pos (Finv p) (hFinv_maps hp)).ne').contDiffWithinAt
  have hpb : ∀ z ∈ U,
      (weylJacobian y x z)ᵀ * (A (F z) • (1 : BaseMat)) * weylJacobian y x z = q z := by
    intro z hz
    have hc := conjugate_conformality (hq_pos z hz) (hconj z hz)
    have hAz : A (F z) = (gradNormSq q y z)⁻¹ := by
      simp only [A, hFinv_left z hz]
    rw [hAz]
    exact hc.2.2.2 (hgrad_pos z hz).ne'
  exact ⟨Finv, A, hF_smooth, hF_maps, hF_img, hFinv_smooth, hFinv_maps, hFinv_left, hFinv_right,
    hA_smooth, hA_pos, hpb⟩

/-- **Curved-to-Weyl Vacuum Discharge**:
combining `curved_weyl_global_diffeo` with Track 4's `WeylMap.weyl_vacuum_of_pullback` discharges
`w.Vacuum S` directly from a curved vacuum block metric `(q, G)` on ANY open connected domain `U`
without requiring isothermal uniformization or algebraic homology degree theory. -/
theorem curved_weyl_vacuum_of_hadamard
    {w : Weyl} {S : Finset ℝ} {U : Set Plane}
    {q : Plane → BaseMat} {G : Plane → Mat} {x : Plane → ℝ}
    (hchart : w.Chart S)
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hq_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U)
    (hq_pos : ∀ z ∈ U, IsPosDef2 (q z))
    (hG_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hG_det : ∀ z ∈ U, (G z).det < 0)
    (hx_smooth : ContDiffOn ℝ ∞ x U)
    (hconj : ∀ z ∈ U, ∀ a : Fin 2, partialP a x z = hodgeStar q (doubledArea G) z a)
    (hgrad_pos : ∀ z ∈ U, 0 < gradNormSq q (doubledArea G) z)
    (hF_prop : IsProperMap (fun z : U =>
      (⟨(doubledArea G z.1, x z.1), by
        change 0 < 2 * Real.sqrt (-(G z.1).det)
        have hpos : 0 < -(G z.1).det := neg_pos.mpr (hG_det z.1 z.2)
        positivity⟩ : HalfPlane)))
    (hwg_pullback : ∀ z ∈ U, w.g (doubledArea G z, x z) = G z)
    (hric_start : ∀ z ∈ U, ∀ i j : Slot,
      Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (blockMetric q G)))
        z i j = 0) :
    w.Vacuum S := by
  obtain ⟨Finv, A, hF_smooth, hF_maps, hF_img, hFinv_smooth, hFinv_maps, _, hFinv_right,
    hA_smooth, hA_pos, hpb⟩ :=
    curved_weyl_global_diffeo hU_open hU_conn hq_smooth hq_pos hG_smooth hG_det
      hx_smooth hconj hgrad_pos hF_prop
  have hH_open : IsOpen {p : Plane | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hwg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun p => w.g p i j) {p : Plane | 0 < p.1} := by
    intro i j p hp
    have hcomp : ContDiffAt ℝ ∞ (fun r => G (Finv r) i j) p :=
      ((hG_smooth i j).contDiffAt (hU_open.mem_nhds (hFinv_maps hp))).comp p
        (hFinv_smooth.contDiffAt (hH_open.mem_nhds hp))
    have hev : (fun r => w.g r i j) =ᶠ[𝓝 p] (fun r => G (Finv r) i j) := by
      filter_upwards [hH_open.mem_nhds hp] with r hr
      have h1 := hwg_pullback (Finv r) (hFinv_maps hr)
      have h2 : (doubledArea G (Finv r), x (Finv r)) = r := hFinv_right r hr
      rw [h2] at h1
      exact congrFun (congrFun h1 i) j
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  exact weyl_vacuum_of_pullback hchart hU_open hF_smooth hF_maps hF_img.symm.subset
    hq_smooth hq_pos hG_smooth hG_det hA_smooth hA_pos hwg_smooth hpb hwg_pullback hric_start

end SmoothHadamardPlane

end

end TruthMines.Results.VacuumBlackLensNonexistence.Bridges
