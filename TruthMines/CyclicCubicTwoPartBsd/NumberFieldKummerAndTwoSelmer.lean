module

public import TruthMines.CyclicCubicTwoPartBsd.NumberFieldTamagawaAndTorsion
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Descent

/-!
# Number-Field Continuous `1`-Cocycle Kummer Cohomology and `2`-Selmer Height Descent

Develops continuous Galois `2`-Selmer Kummer descent on `WeierstrassCurve K` over an arbitrary
number field `K` (`[Field K] [NumberField K]`) directly on `numberFieldEllipticTopRep W`,
`numberFieldTateShafarevich W`, and `numberFieldShaPrimary W 2` from `Defs.lean`:

1. **Section 1 (`NumberFieldContinuousCohomologyAndQuadraticKummer`)**:
   - Inhomogeneous continuous `1`-cocycles (`ContinuousOneCocycle`, `OneCoboundarySubgroup`),
     `continuousCohomologyOneEquiv`, functorial naturality `continuousCohomologyOneEquiv_map`,
     and abstract Kummer exact sequence `abstractKummerHom` (`ker = m • V^G`,
     `range = ker(H¹(G, V[m]) → H¹(G, V))`, `range(ι_*) = H¹(G, V)[m]`).
   - Characteristic-zero quadratic Kummer isomorphism
     `fieldSquareClassEquivZMod2Cocycle : FieldSquareClass F ≃+ ContinuousOneCocycle (trivialZMod2ContRep F)`
     and naturality under field homomorphisms `f : F →+* L`.
2. **Section 2 (`NumberFieldCubicTwoTorsionKummerAndSelmer`)**:
   - Explicit polynomial `[2]`-surjectivity on `NumberFieldEllipticAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃)`
     over any `[Field K] [NumberField K]` (`e₁, e₂, e₃ : K` pairwise distinct), global/local Kummer
     maps, `cubicNumberFieldTwoSelmer`, exact characterization
     `s ∈ cubicNumberFieldTwoSelmer ↔ numberFieldGlobalTorsionInclCohomologyHom s ∈ numberFieldTateShafarevich`,
     square-class isomorphism `H¹_cont(G_K, W[2](K̄)) ≃+ FieldSquareClass K × FieldSquareClass K`,
     local completion square-class descent `exists_local_completion_point_of_mem_cubicNumberFieldTwoSelmer`,
     and `AddCommGroup.fg_of_descent'` Mordell–Weil rank-zero & `Ш[2^∞] = 0` criterion
     `rank_zero_and_subsingleton_shaPrimary_two_of_torsion_cover`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Topology Polynomial
open WeierstrassCurve WeierstrassCurve.Affine NumberField
open IsDiscreteValuationRing IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open WithZero
open scoped Classical BigOperators Pointwise nonZeroDivisors

namespace TruthMines.CyclicCubicTwoPartBsd

local instance instTopologicalSpaceInt : TopologicalSpace ℤ := ⊥
local instance instDiscreteTopologyInt : DiscreteTopology ℤ := ⟨rfl⟩
local instance instIsTopologicalRingInt : IsTopologicalRing ℤ := DiscreteTopology.topologicalRing

local instance instDiscreteZMod2 : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscreteTopZMod2 : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instIsTopAddGroupZMod2 : IsTopologicalAddGroup (ZMod 2) := by
  have : DiscreteTopology (ZMod 2 × ZMod 2) := inferInstance
  exact { continuous_add := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology }

/-! ## Section 1: Continuous `1`-Cocycles, Abstract Kummer Sequence, and Quadratic Kummer Cohomology -/

section NumberFieldContinuousCohomologyAndQuadraticKummer

/-- Explicit left homology data on `TopModuleCat R` realizing `S.homology` as `ker S.g ⧸ im S.f`. -/
def topModuleShortComplexLeftHomologyData {R : Type*} [Ring R] [TopologicalSpace R]
    (S : ShortComplex (TopModuleCat R)) : S.LeftHomologyData where
  K := TopModuleCat.ker S.g
  H := TopModuleCat.coker ((TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero))
  i := TopModuleCat.kerι S.g
  π := TopModuleCat.cokerπ ((TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero))
  wi := TopModuleCat.kerι_comp S.g
  hi := TopModuleCat.isLimitKer S.g
  wπ := TopModuleCat.comp_cokerπ _
  hπ := TopModuleCat.isColimitCoker _

/-- Open-stabilizer predicate for a continuous `ℤ`-representation `ρ : ContRepresentation ℤ G V`. -/
def HasOpenStabilizers {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) : Prop :=
  ∀ v : V, IsOpen {g : G | ρ g v = v}

/-- Stabilizer subgroup `{g : G | ρ g v = v}` of `v : V` under `ρ`. -/
def repStabilizerSubgroup {G V : Type*} [Group G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) (v : V) : Subgroup G where
  carrier := {g : G | ρ g v = v}
  one_mem' := by change (ρ 1) v = v; rw [map_one]; rfl
  mul_mem' {a b} ha hb := by
    change (ρ (a * b)) v = v
    rw [map_mul]
    change (ρ a) ((ρ b) v) = v
    rw [hb, ha]
  inv_mem' {a} ha := by
    change (ρ a⁻¹) v = v
    have h1 : (ρ (a⁻¹ * a)) v = v := by rw [inv_mul_cancel, map_one]; rfl
    rw [map_mul] at h1
    change (ρ a⁻¹) ((ρ a) v) = v at h1
    rwa [ha] at h1

theorem continuous_orbit_of_hasOpenStabilizers {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ) (v : V) :
    Continuous (fun g : G ↦ ρ g v) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, nhds_discrete V, tendsto_pure]
  have hU_mem : {u : G | ρ u v = v} ∈ 𝓝 (1 : G) :=
    (hρ v).mem_nhds (repStabilizerSubgroup ρ v).one_mem
  have hmul : ContinuousAt (fun g : G ↦ g₀⁻¹ * g) g₀ :=
    (continuous_const.mul continuous_id).continuousAt
  have hnhds : (fun g : G ↦ g₀⁻¹ * g) ⁻¹' {u : G | ρ u v = v} ∈ 𝓝 g₀ := by
    apply hmul.preimage_mem_nhds
    simpa [inv_mul_cancel] using hU_mem
  filter_upwards [hnhds] with g hg
  have hu : ρ (g₀⁻¹ * g) v = v := hg
  calc ρ g v = ρ (g₀ * (g₀⁻¹ * g)) v := by rw [mul_inv_cancel_left]
    _ = ρ g₀ (ρ (g₀⁻¹ * g) v) := by rw [map_mul]; rfl
    _ = ρ g₀ v := by rw [hu]

theorem hasOpenStabilizers_of_res.{u} {G H V : Type u}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} (hρ : HasOpenStabilizers ρ) (φ : H →ₜ* G) :
    HasOpenStabilizers (TopRep.res φ.toMonoidHom (TopRep.of ρ)).ρ :=
  fun v ↦ IsOpen.preimage φ.continuous (hρ v)

/-- Inhomogeneous continuous `1`-cocycles `c : C(G, V)` satisfying `c (g * h) = c g + ρ g (c h)`. -/
def ContinuousOneCocycle {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) : AddSubgroup C(G, V) where
  carrier := {c : C(G, V) | ∀ g h : G, c (g * h) = c g + ρ g (c h)}
  zero_mem' _ _ := by simp
  add_mem' {c₁ c₂} hc₁ hc₂ g h := by
    change c₁ (g * h) + c₂ (g * h) = (c₁ g + c₂ g) + ρ g (c₁ h + c₂ h)
    rw [hc₁ g h, hc₂ g h, map_add]; abel
  neg_mem' {c} hc g h := by
    change -(c (g * h)) = -(c g) + ρ g (-(c h))
    rw [hc g h, map_neg]; abel

@[simp]
theorem oneCocycle_apply_one {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} (c : ContinuousOneCocycle ρ) :
    c.1 1 = 0 := by
  have h := c.2 1 1
  have h1 : (ρ 1) (c.1 1) = c.1 1 := by
    change (ρ.toMonoidHom 1) (c.1 1) = c.1 1
    rw [map_one]; rfl
  rw [mul_one, h1] at h
  exact add_left_cancel (a := c.1 1) (by rw [add_zero]; exact h.symm)

def principalOneCocycleHom {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ) : V →+ ContinuousOneCocycle ρ where
  toFun v :=
    ⟨⟨fun g ↦ ρ g v - v, (continuous_orbit_of_hasOpenStabilizers hρ v).sub continuous_const⟩,
      fun g h ↦ by
        change ρ (g * h) v - v = (ρ g v - v) + ρ g (ρ h v - v)
        rw [map_sub, map_mul]
        change (ρ g) ((ρ h) v) - v = (ρ g v - v) + ((ρ g) ((ρ h) v) - ρ g v)
        abel⟩
  map_zero' := by apply Subtype.ext; ext g; change ρ g 0 - 0 = 0; simp
  map_add' v₁ v₂ := by
    apply Subtype.ext; ext g
    change ρ g (v₁ + v₂) - (v₁ + v₂) = (ρ g v₁ - v₁) + (ρ g v₂ - v₂)
    rw [map_add]; abel

def OneCoboundarySubgroup {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ) : AddSubgroup (ContinuousOneCocycle ρ) :=
  (principalOneCocycleHom hρ).range

theorem topRep_d_one_apply.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) (f : C(G, V)) (g₁ g₂ : G) :
    (((TopRep.of ρ).d 1).hom f g₁) g₂ = f g₂ - f g₁ := by
  let A := TopRep.of ρ
  have hd1 := TopRep.hom_d_succ A 0
  have hd0 : ((A.d 0).hom) = ρ.coind₁ι := by rw [TopRep.d_zero]; rfl
  change (((A.d 1).hom f) g₁) g₂ = f g₂ - f g₁
  rw [hd1, hd0]; rfl

theorem topRep_d_two_apply.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) (F : C(G, C(G, V))) (g₀ g₁ g₂ : G) :
    ((((TopRep.of ρ).d 2).hom F g₀) g₁) g₂ = F g₁ g₂ - (F g₀ g₂ - F g₀ g₁) := by
  let A := TopRep.of ρ
  have hd2 := TopRep.hom_d_succ A 1
  change ((((A.d 2).hom F) g₀) g₁) g₂ = F g₁ g₂ - (F g₀ g₂ - F g₀ g₁)
  rw [hd2]
  change F g₁ g₂ - (((A.d 1).hom (F g₀)) g₁) g₂ = _
  rw [topRep_d_one_apply ρ (F g₀) g₁ g₂]

def toHomogeneousOneCochain.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} (c : ContinuousOneCocycle ρ) :
    ((TopRep.of ρ).homogeneousCochains.X 1) :=
  let F_fun : G → C(G, V) := (fun y : V ↦ c.1 - ContinuousMap.const G y) ∘ c.1
  have hF_cont : Continuous F_fun := continuous_of_discreteTopology.comp c.1.continuous
  ⟨⟨F_fun, hF_cont⟩, by
    intro h
    ext g₁ g₂
    change ρ h (c.1 (h⁻¹ * g₂) - c.1 (h⁻¹ * g₁)) = c.1 g₂ - c.1 g₁
    have hc₂ : c.1 g₂ = c.1 h + ρ h (c.1 (h⁻¹ * g₂)) := by
      have h2 := c.2 h (h⁻¹ * g₂); rwa [mul_inv_cancel_left] at h2
    have hc₁ : c.1 g₁ = c.1 h + ρ h (c.1 (h⁻¹ * g₁)) := by
      have h1 := c.2 h (h⁻¹ * g₁); rwa [mul_inv_cancel_left] at h1
    rw [map_sub]
    have e₂ : ρ h (c.1 (h⁻¹ * g₂)) = c.1 g₂ - c.1 h := eq_sub_of_add_eq' hc₂.symm
    have e₁ : ρ h (c.1 (h⁻¹ * g₁)) = c.1 g₁ - c.1 h := eq_sub_of_add_eq' hc₁.symm
    rw [e₂, e₁]; abel⟩

theorem toHomogeneousOneCochain_mem_ker.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V} (c : ContinuousOneCocycle ρ) :
    toHomogeneousOneCochain c ∈
      LinearMap.ker (((TopRep.of ρ).homogeneousCochains.sc 1).g.hom.toLinearMap) := by
  let A := TopRep.of ρ
  let K := A.homogeneousCochains
  have hdFrom : (K.sc 1).g = K.d 1 2 ≫ (K.xNextIso (by rfl : (ComplexShape.up ℕ).Rel 1 2)).inv :=
    K.dFrom_eq (by rfl : (ComplexShape.up ℕ).Rel 1 2)
  change ((K.sc 1).g.hom) (toHomogeneousOneCochain c) = 0
  rw [hdFrom]
  suffices hd0 : (K.d 1 2).hom (toHomogeneousOneCochain c) = 0 by
    change ((K.xNextIso (by rfl : (ComplexShape.up ℕ).Rel 1 2)).inv.hom)
      (((K.d 1 2).hom) (toHomogeneousOneCochain c)) = 0
    rw [hd0, map_zero]
  apply Subtype.ext
  rw [TopRep.homogeneousCochains.d_apply A 1 (toHomogeneousOneCochain c)]
  ext g₀ g₁ g₂
  rw [topRep_d_two_apply]
  change (c.1 g₂ - c.1 g₁) - ((c.1 g₂ - c.1 g₀) - (c.1 g₁ - c.1 g₀)) = 0
  abel

def toHomogeneousCyclesHom.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) :
    ContinuousOneCocycle ρ →+
      (topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)).K where
  toFun c := ⟨toHomogeneousOneCochain c, toHomogeneousOneCochain_mem_ker c⟩
  map_zero' := by apply Subtype.ext; apply Subtype.ext; ext g₁ g₂; change (0 : V) - 0 = 0; simp
  map_add' c₁ c₂ := by
    apply Subtype.ext; apply Subtype.ext; ext g₁ g₂
    change (c₁.1 g₂ + c₂.1 g₂) - (c₁.1 g₁ + c₂.1 g₁) =
      (c₁.1 g₂ - c₁.1 g₁) + (c₂.1 g₂ - c₂.1 g₁)
    abel

def fromHomogeneousCyclesHom.{u} {G V : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (ρ : ContRepresentation ℤ G V) :
    (topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)).K →+
      ContinuousOneCocycle ρ where
  toFun z :=
    ⟨z.1.1 1, by
      let A := TopRep.of ρ
      let K := A.homogeneousCochains
      let r12 : (ComplexShape.up ℕ).Rel 1 2 := rfl
      let x : K.X 1 := z.1
      have hz0 : ((K.sc 1).g.hom) x = 0 := z.2
      have hdFrom : ∀ w : K.X 1,
          ((K.sc 1).g.hom) w = ((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) w :=
        fun w ↦ congrArg (fun φ ↦ TopModuleCat.Hom.hom φ w) (K.dFrom_eq r12)
      have hz_d : (K.d 1 2).hom x = 0 := by
        rw [hdFrom x] at hz0
        have hinj : ((K.xNextIso r12).hom.hom) (((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) x) = 0 := by
          rw [hz0]; exact map_zero ((K.xNextIso r12).hom.hom)
        have hcomp :
            ((K.xNextIso r12).hom.hom) (((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) x) =
            ((K.d 1 2).hom) x := by
          change ((K.d 1 2 ≫ (K.xNextIso r12).inv ≫ (K.xNextIso r12).hom).hom) x = _
          rw [Iso.inv_hom_id, Category.comp_id]
        exact hcomp.symm.trans hinj
      have hd_val : ((A.d 2).hom) x.1 = 0 := by
        have h1 := congrArg Subtype.val hz_d
        rwa [TopRep.homogeneousCochains.d_apply A 1 x] at h1
      intro g h
      have hcoc := congrArg (fun Φ : C(G, C(G, C(G, V))) ↦ ((Φ 1) g) (g * h)) hd_val
      dsimp at hcoc
      rw [topRep_d_two_apply] at hcoc
      have hinv : ρ g (x.1 1 h) = x.1 g (g * h) := by
        have hi := x.2 g
        have hpt := congrArg (fun F : C(G, C(G, V)) ↦ (F g) (g * h)) hi
        change ρ g (x.1 (g⁻¹ * g) (g⁻¹ * (g * h))) = x.1 g (g * h) at hpt
        rwa [inv_mul_cancel, inv_mul_cancel_left] at hpt
      rw [← hinv] at hcoc
      exact eq_of_sub_eq_zero (by
        have : x.1 1 (g * h) - (x.1 1 g + ρ g (x.1 1 h)) =
            -((ρ g (x.1 1 h)) - (x.1 1 (g * h) - x.1 1 g)) := by abel
        rw [this, hcoc, neg_zero])⟩
  map_zero' := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl

theorem fromHomogeneous_toHomogeneous.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V} (c : ContinuousOneCocycle ρ) :
    fromHomogeneousCyclesHom ρ (toHomogeneousCyclesHom ρ c) = c := by
  apply Subtype.ext; ext g
  change c.1 g - c.1 1 = c.1 g
  rw [oneCocycle_apply_one, sub_zero]

theorem toHomogeneous_fromHomogeneous.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (z : (topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)).K) :
    toHomogeneousCyclesHom ρ (fromHomogeneousCyclesHom ρ z) = z := by
  let A := TopRep.of ρ
  let K := A.homogeneousCochains
  let r12 : (ComplexShape.up ℕ).Rel 1 2 := rfl
  let x : K.X 1 := z.1
  have hz0 : ((K.sc 1).g.hom) x = 0 := z.2
  have hdFrom : ∀ w : K.X 1,
      ((K.sc 1).g.hom) w = ((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) w :=
    fun w ↦ congrArg (fun φ ↦ TopModuleCat.Hom.hom φ w) (K.dFrom_eq r12)
  have hz_d : (K.d 1 2).hom x = 0 := by
    rw [hdFrom x] at hz0
    have hinj : ((K.xNextIso r12).hom.hom) (((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) x) = 0 := by
      rw [hz0]; exact map_zero ((K.xNextIso r12).hom.hom)
    have hcomp :
        ((K.xNextIso r12).hom.hom) (((K.d 1 2 ≫ (K.xNextIso r12).inv).hom) x) =
        ((K.d 1 2).hom) x := by
      change ((K.d 1 2 ≫ (K.xNextIso r12).inv ≫ (K.xNextIso r12).hom).hom) x = _
      rw [Iso.inv_hom_id, Category.comp_id]
    exact hcomp.symm.trans hinj
  have hd_val : ((A.d 2).hom) x.1 = 0 := by
    have h1 := congrArg Subtype.val hz_d
    rwa [TopRep.homogeneousCochains.d_apply A 1 x] at h1
  apply Subtype.ext; apply Subtype.ext; ext g₁ g₂
  have hcoc := congrArg (fun Φ : C(G, C(G, C(G, V))) ↦ ((Φ 1) g₁) g₂) hd_val
  dsimp at hcoc
  rw [topRep_d_two_apply] at hcoc
  change x.1 1 g₂ - x.1 1 g₁ = x.1 g₁ g₂
  exact (sub_eq_zero.mp hcoc).symm

theorem mem_coboundary_iff_mem_range_f'.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ)
    (z : (topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)).K) :
    fromHomogeneousCyclesHom ρ z ∈ OneCoboundarySubgroup hρ ↔
      z ∈ LinearMap.range
        ((TopModuleCat.isLimitKer ((TopRep.of ρ).homogeneousCochains.sc 1).g).lift
          (KernelFork.ofι ((TopRep.of ρ).homogeneousCochains.sc 1).f
            ((TopRep.of ρ).homogeneousCochains.sc 1).zero)).hom.toLinearMap := by
  let A := TopRep.of ρ
  let K := A.homogeneousCochains
  let S := K.sc 1
  let r01 : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let f' := (TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero)
  have hf'_ι : ∀ y, ((f' ≫ TopModuleCat.kerι S.g).hom) y = (S.f.hom) y :=
    fun y ↦ congrArg (fun φ ↦ TopModuleCat.Hom.hom φ y)
      ((TopModuleCat.isLimitKer S.g).fac (KernelFork.ofι S.f S.zero) WalkingParallelPair.zero)
  have hdTo : ∀ y, (S.f.hom) y = (((K.xPrevIso r01).hom ≫ K.d 0 1).hom) y :=
    fun y ↦ congrArg (fun φ ↦ TopModuleCat.Hom.hom φ y) (K.dTo_eq r01)
  constructor
  · rintro ⟨v, hv⟩
    let f₀ : K.X 0 :=
      ⟨⟨fun g ↦ ρ g v, continuous_orbit_of_hasOpenStabilizers hρ v⟩, by
        intro h; ext g
        change (ρ h) ((ρ (h⁻¹ * g)) v) = (ρ g) v
        have hm : ρ (h * (h⁻¹ * g)) = ρ h * ρ (h⁻¹ * g) :=
          map_mul ρ.toMonoidHom h (h⁻¹ * g)
        have hm_v := congrArg (fun L : V →L[ℤ] V ↦ L v) hm
        rw [mul_inv_cancel_left] at hm_v
        exact hm_v.symm⟩
    let y₀ := (K.xPrevIso r01).inv.hom f₀
    refine ⟨y₀, ?_⟩
    apply Subtype.ext
    have hval : (f'.hom y₀).1 = (K.d 0 1).hom f₀ := by
      have h1 : (f'.hom y₀).1 = ((f' ≫ TopModuleCat.kerι S.g).hom) y₀ := rfl
      rw [h1, hf'_ι y₀, hdTo y₀]
      change (((K.xPrevIso r01).inv ≫ (K.xPrevIso r01).hom ≫ K.d 0 1).hom) f₀ = _
      rw [Iso.inv_hom_id_assoc]
    change (f'.hom y₀).1 = z.1
    rw [hval]
    have hz_eq := (toHomogeneous_fromHomogeneous z).symm
    have h1 := congrArg (fun w ↦ w.1.1) hz_eq
    apply Subtype.ext
    rw [TopRep.homogeneousCochains.d_apply A 0 f₀, h1]
    ext g₁ g₂
    rw [topRep_d_one_apply]
    have hv₁ : (fromHomogeneousCyclesHom ρ z).1 g₁ = ρ g₁ v - v :=
      (congrArg (fun c : ContinuousOneCocycle ρ ↦ c.1 g₁) hv).symm
    have hv₂ : (fromHomogeneousCyclesHom ρ z).1 g₂ = ρ g₂ v - v :=
      (congrArg (fun c : ContinuousOneCocycle ρ ↦ c.1 g₂) hv).symm
    change ρ g₂ v - ρ g₁ v = (fromHomogeneousCyclesHom ρ z).1 g₂ - (fromHomogeneousCyclesHom ρ z).1 g₁
    rw [hv₁, hv₂]; abel
  · rintro ⟨x₀, hx₀⟩
    let f₀ : K.X 0 := (K.xPrevIso r01).hom.hom x₀
    refine ⟨f₀.1 1, ?_⟩
    apply Subtype.ext; ext g
    have hf₀_orb : f₀.1 g = ρ g (f₀.1 1) := by
      have hi := f₀.2 g
      have hpt := congrArg (fun φ : C(G, V) ↦ φ g) hi
      change ρ g (f₀.1 (g⁻¹ * g)) = f₀.1 g at hpt
      rw [inv_mul_cancel] at hpt
      exact hpt.symm
    have hz_val : z.1 = (K.d 0 1).hom f₀ := by
      have h1 : z.1 = (f'.hom x₀).1 := congrArg Subtype.val hx₀.symm
      rw [h1]
      have h2 : (f'.hom x₀).1 = ((f' ≫ TopModuleCat.kerι S.g).hom) x₀ := rfl
      rw [h2, hf'_ι x₀, hdTo x₀]; rfl
    have hpt := congrArg (fun F : K.X 1 ↦ F.1 1 g) hz_val
    have hd_pt : ((K.d 0 1).hom f₀).1 1 g = f₀.1 g - f₀.1 1 := by
      rw [TopRep.homogeneousCochains.d_apply A 0 f₀, topRep_d_one_apply]
    change ρ g (f₀.1 1) - f₀.1 1 = z.1.1 1 g
    rw [hpt, hd_pt, hf₀_orb]

/-- Canonical equivalence `continuousCohomology 1 (TopRep.of ρ) ≃+ ContinuousOneCocycle ρ ⧸ OneCoboundarySubgroup hρ`. -/
def continuousCohomologyOneEquiv.{u} {G V : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [IsTopologicalAddGroup V] {ρ : ContRepresentation ℤ G V}
    (hρ : HasOpenStabilizers ρ) :
    (continuousCohomology 1 (TopRep.of ρ)) ≃+
      (ContinuousOneCocycle ρ ⧸ OneCoboundarySubgroup hρ) :=
  let S := (TopRep.of ρ).homogeneousCochains.sc 1
  let D := topModuleShortComplexLeftHomologyData S
  let f' := (TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero)
  let hIso : continuousCohomology 1 (TopRep.of ρ) ≃+ D.H :=
    { toFun := D.homologyIso.hom.hom
      invFun := D.homologyIso.inv.hom
      left_inv := fun x ↦ by
        change (D.homologyIso.hom ≫ D.homologyIso.inv).hom x = x
        rw [D.homologyIso.hom_inv_id]; rfl
      right_inv := fun y ↦ by
        change (D.homologyIso.inv ≫ D.homologyIso.hom).hom y = y
        rw [D.homologyIso.inv_hom_id]; rfl
      map_add' := fun x y ↦ map_add D.homologyIso.hom.hom x y }
  let qInv : (ContinuousOneCocycle ρ ⧸ OneCoboundarySubgroup hρ) →+ D.H :=
    QuotientAddGroup.lift (OneCoboundarySubgroup hρ)
      (D.π.hom.toLinearMap.toAddMonoidHom.comp (toHomogeneousCyclesHom ρ))
      (by
        intro c hc
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
        have hmem : toHomogeneousCyclesHom ρ c ∈ LinearMap.range f'.hom.toLinearMap := by
          apply (mem_coboundary_iff_mem_range_f' hρ (toHomogeneousCyclesHom ρ c)).mp
          rwa [fromHomogeneous_toHomogeneous]
        obtain ⟨x₀, hx₀⟩ := hmem
        change (TopModuleCat.cokerπ f').hom (toHomogeneousCyclesHom ρ c) = 0
        rw [← hx₀]
        change ((f' ≫ TopModuleCat.cokerπ f').hom) x₀ = 0
        rw [TopModuleCat.comp_cokerπ]; rfl)
  have hqInv_bij : Function.Bijective qInv := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro q hq0
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [QuotientAddGroup.eq_zero_iff]
      have hπ0 : (TopModuleCat.cokerπ f').hom (toHomogeneousCyclesHom ρ c) = 0 := hq0
      have hmem : toHomogeneousCyclesHom ρ c ∈ LinearMap.range f'.hom.toLinearMap :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range f'.hom.toLinearMap)).mp hπ0
      have hcob := (mem_coboundary_iff_mem_range_f' hρ (toHomogeneousCyclesHom ρ c)).mpr hmem
      rwa [fromHomogeneous_toHomogeneous] at hcob
    · intro y
      obtain ⟨z, rfl⟩ := TopModuleCat.cokerπ_surjective f' y
      let z' : D.K := z
      refine ⟨QuotientAddGroup.mk (fromHomogeneousCyclesHom ρ z'), ?_⟩
      exact congrArg D.π.hom (toHomogeneous_fromHomogeneous z')
  hIso.trans (AddEquiv.ofBijective qInv hqInv_bij).symm

def mapContinuousOneCocycleHom.{u} {G H V W' : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W'] [TopologicalSpace W'] [IsTopologicalAddGroup W']
    {ρ : ContRepresentation ℤ G V} {σ : ContRepresentation ℤ H W'}
    (φ : H →ₜ* G) (f : TopRep.res φ.toMonoidHom (TopRep.of ρ) ⟶ TopRep.of σ) :
    ContinuousOneCocycle ρ →+ ContinuousOneCocycle σ where
  toFun c :=
    ⟨⟨fun h ↦ f.hom (c.1 (φ h)), f.hom.cont.comp (c.1.continuous.comp φ.continuous)⟩, by
      intro h₁ h₂
      change f.hom (c.1 (φ (h₁ * h₂))) =
        f.hom (c.1 (φ h₁)) + σ h₁ (f.hom (c.1 (φ h₂)))
      rw [map_mul φ, c.2 (φ h₁) (φ h₂), map_add]
      congr 1
      exact congrArg (fun L : V →L[ℤ] W' ↦ L (c.1 (φ h₂))) (f.hom.isIntertwining' h₁)⟩
  map_zero' := by apply Subtype.ext; ext h; exact map_zero f.hom
  map_add' c₁ c₂ := by apply Subtype.ext; ext h; exact map_add f.hom _ _

def mapOneCocycleQuotientHom.{u} {G H V W' : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup W'] [TopologicalSpace W'] [DiscreteTopology W'] [IsTopologicalAddGroup W']
    {ρ : ContRepresentation ℤ G V} {σ : ContRepresentation ℤ H W'}
    (hρ : HasOpenStabilizers ρ) (hσ : HasOpenStabilizers σ)
    (φ : H →ₜ* G) (f : TopRep.res φ.toMonoidHom (TopRep.of ρ) ⟶ TopRep.of σ) :
    (ContinuousOneCocycle ρ ⧸ OneCoboundarySubgroup hρ) →+
      (ContinuousOneCocycle σ ⧸ OneCoboundarySubgroup hσ) :=
  QuotientAddGroup.map (OneCoboundarySubgroup hρ) (OneCoboundarySubgroup hσ)
    (mapContinuousOneCocycleHom φ f)
    (by
      rintro _ ⟨v, rfl⟩
      refine ⟨f.hom v, ?_⟩
      apply Subtype.ext; ext h
      change σ h (f.hom v) - f.hom v = f.hom (ρ (φ h) v - v)
      rw [map_sub]
      congr 1
      exact (congrArg (fun L : V →L[ℤ] W' ↦ L v) (f.hom.isIntertwining' h)).symm)

theorem continuousCohomologyOneEquiv_symm_mk.{u} {G V : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} (hρ : HasOpenStabilizers ρ)
    (c : ContinuousOneCocycle ρ) :
    (continuousCohomologyOneEquiv hρ).symm (QuotientAddGroup.mk c) =
      let D := topModuleShortComplexLeftHomologyData ((TopRep.of ρ).homogeneousCochains.sc 1)
      D.homologyIso.inv.hom (D.π.hom (toHomogeneousCyclesHom ρ c)) :=
  rfl

theorem continuousCohomologyOneEquiv_map.{u} {G H V W' : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup W'] [TopologicalSpace W'] [DiscreteTopology W'] [IsTopologicalAddGroup W']
    {ρ : ContRepresentation ℤ G V} {σ : ContRepresentation ℤ H W'}
    (hρ : HasOpenStabilizers ρ) (hσ : HasOpenStabilizers σ)
    (φ : H →ₜ* G) (f : TopRep.res φ.toMonoidHom (TopRep.of ρ) ⟶ TopRep.of σ)
    (x : continuousCohomology 1 (TopRep.of ρ)) :
    continuousCohomologyOneEquiv hσ ((ContinuousCohomology.map φ f 1).hom x) =
      mapOneCocycleQuotientHom hρ hσ φ f (continuousCohomologyOneEquiv hρ x) := by
  obtain ⟨q, rfl⟩ := (continuousCohomologyOneEquiv hρ).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  apply (continuousCohomologyOneEquiv hσ).symm.injective
  rw [AddEquiv.symm_apply_apply]
  change (ContinuousCohomology.map φ f 1).hom
      ((continuousCohomologyOneEquiv hρ).symm (QuotientAddGroup.mk c)) =
    (continuousCohomologyOneEquiv hσ).symm
      (QuotientAddGroup.mk (mapContinuousOneCocycleHom φ f c))
  rw [continuousCohomologyOneEquiv_symm_mk hρ c,
    continuousCohomologyOneEquiv_symm_mk hσ (mapContinuousOneCocycleHom φ f c)]
  let X := TopRep.of ρ
  let Y := TopRep.of σ
  let S₁ := X.homogeneousCochains.sc 1
  let S₂ := Y.homogeneousCochains.sc 1
  let D₁ := topModuleShortComplexLeftHomologyData S₁
  let D₂ := topModuleShortComplexLeftHomologyData S₂
  let m_sc : S₁.homology ⟶ S₂.homology := ContinuousCohomology.map φ f 1
  have hlhs_step :
      (ContinuousCohomology.map φ f 1).hom
          (D₁.homologyIso.inv.hom (D₁.π.hom (toHomogeneousCyclesHom ρ c))) =
        ((D₁.π ≫ D₁.homologyIso.inv ≫ m_sc).hom) (toHomogeneousCyclesHom ρ c) := rfl
  have hrhs_step :
      D₂.homologyIso.inv.hom
          (D₂.π.hom (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c))) =
        ((D₂.π ≫ D₂.homologyIso.inv).hom)
          (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c)) := rfl
  rw [hlhs_step, hrhs_step, D₁.π_comp_homologyIso_inv_assoc, D₂.π_comp_homologyIso_inv]
  have hπ_map :
      ((D₁.cyclesIso.inv ≫ S₁.homologyπ ≫ m_sc).hom) (toHomogeneousCyclesHom ρ c) =
        (S₂.homologyπ.hom)
          (((D₁.cyclesIso.inv ≫ ContinuousCohomology.cocyclesMap φ f 1).hom)
            (toHomogeneousCyclesHom ρ c)) :=
    congrArg
      (fun u : ContinuousCohomology.cocycles X 1 ⟶ continuousCohomology 1 Y ↦
        TopModuleCat.Hom.hom u ((D₁.cyclesIso.inv.hom) (toHomogeneousCyclesHom ρ c)))
      (ContinuousCohomology.π_map φ f 1)
  rw [hπ_map]
  suffices hcyc :
      (D₁.cyclesIso.inv ≫ ContinuousCohomology.cocyclesMap φ f 1).hom
          (toHomogeneousCyclesHom ρ c) =
        D₂.cyclesIso.inv.hom
          (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c)) by
    change (S₂.homologyπ.hom)
        (((D₁.cyclesIso.inv ≫ ContinuousCohomology.cocyclesMap φ f 1).hom)
          (toHomogeneousCyclesHom ρ c)) =
      (S₂.homologyπ.hom)
        (D₂.cyclesIso.inv.hom
          (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c)))
    rw [hcyc]
  have hinj : Function.Injective S₂.iCycles.hom := by
    have hEq : S₂.iCycles = D₂.cyclesIso.hom ≫ D₂.i := (D₂.cyclesIso_hom_comp_i).symm
    intro a b hab
    have h1 : (D₂.cyclesIso.hom ≫ D₂.i).hom a = (D₂.cyclesIso.hom ≫ D₂.i).hom b := by
      rwa [← hEq]
    have h2 : D₂.cyclesIso.hom.hom a = D₂.cyclesIso.hom.hom b := Subtype.ext h1
    have h3 := congrArg D₂.cyclesIso.inv.hom h2
    simpa [show ∀ u, D₂.cyclesIso.inv.hom (D₂.cyclesIso.hom.hom u) = u from fun u ↦ by
      change (D₂.cyclesIso.hom ≫ D₂.cyclesIso.inv).hom u = u
      rw [D₂.cyclesIso.hom_inv_id]; rfl] using h3
  apply hinj
  have hrhs : S₂.iCycles.hom
      (D₂.cyclesIso.inv.hom
        (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c))) =
      (toHomogeneousOneCochain (mapContinuousOneCocycleHom φ f c)) := by
    change (D₂.cyclesIso.inv ≫ S₂.iCycles).hom
        (toHomogeneousCyclesHom σ (mapContinuousOneCocycleHom φ f c)) = _
    rw [D₂.cyclesIso_inv_comp_iCycles]; rfl
  have hlhs : S₂.iCycles.hom
      (((D₁.cyclesIso.inv ≫ ContinuousCohomology.cocyclesMap φ f 1).hom)
        (toHomogeneousCyclesHom ρ c)) =
      (((ContinuousCohomology.cochainsMap φ f).f 1).hom) (toHomogeneousOneCochain c) := by
    have hcm : ContinuousCohomology.cocyclesMap φ f 1 ≫ S₂.iCycles =
        S₁.iCycles ≫ (ContinuousCohomology.cochainsMap φ f).f 1 :=
      ShortComplex.cyclesMap_i ((HomologicalComplex.shortComplexFunctor _ _ 1).map
        (ContinuousCohomology.cochainsMap φ f))
    have hcm_pt := congrArg
      (fun u : ContinuousCohomology.cocycles X 1 ⟶ Y.homogeneousCochains.X 1 ↦
        TopModuleCat.Hom.hom u ((D₁.cyclesIso.inv.hom) (toHomogeneousCyclesHom ρ c))) hcm
    refine hcm_pt.trans ?_
    change ((D₁.cyclesIso.inv ≫ S₁.iCycles) ≫ (ContinuousCohomology.cochainsMap φ f).f 1).hom
        (toHomogeneousCyclesHom ρ c) = _
    rw [D₁.cyclesIso_inv_comp_iCycles]; rfl
  rw [hlhs, hrhs]
  apply Subtype.ext
  rw [ContinuousCohomology.cochainsMap_f_hom φ f 1, ContinuousCohomology.resolutionMap_succ,
    ContinuousCohomology.resolutionMap_succ, ContinuousCohomology.resolutionMap_zero]
  ext h₁ h₂
  exact map_sub f.hom _ _

/-- The `m`-torsion subgroup `{x : G | m • x = 0}` of an additive commutative group `G`. -/
def nsmulTorsionSubgroup (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := {x : G | m • x = 0}
  zero_mem' := smul_zero m
  add_mem' := fun {a b} ha hb ↦ by show m • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha ↦ by show m • (-a) = 0; rw [smul_neg, ha, neg_zero]

/-- The subgroup `m • G = {y : G | ∃ x : G, m • x = y}` of `m`-multiples in `G`. -/
def nsmulImageSubgroup (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := Set.range (fun x : G ↦ m • x)
  zero_mem' := ⟨0, smul_zero m⟩
  add_mem' := by
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    refine ⟨x₁ + x₂, ?_⟩
    dsimp only
    rw [← natCast_zsmul, zsmul_add, natCast_zsmul, natCast_zsmul]
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨-x, ?_⟩
    dsimp only
    rw [← natCast_zsmul, zsmul_neg, natCast_zsmul]

theorem continuous_into_discrete_of_injective_comp {X A B : Type*}
    [TopologicalSpace X] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    {j : A → B} (hj : Function.Injective j) {f : X → A}
    (hf : Continuous (j ∘ f)) : Continuous f := by
  rw [continuous_def]
  intro S _
  have hpre : f ⁻¹' S = (j ∘ f) ⁻¹' (j '' S) := by
    rw [Set.preimage_comp, Set.preimage_image_eq S hj]
  rw [hpre]
  exact hf.isOpen_preimage _ (isOpen_discrete _)

def abstractKummerCocycleOfDiv.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (y : V) (hy : ∀ g : G, m • (ρ g y - y) = 0) :
    ContinuousOneCocycle ρ_m := by
  let fn : G → V_m := fun g ↦ Classical.choose ((hι_range (ρ g y - y)).mpr (hy g))
  have hfn : ∀ g : G, ι_rep.hom (fn g) = ρ g y - y :=
    fun g ↦ Classical.choose_spec ((hι_range (ρ g y - y)).mpr (hy g))
  have hcont_comp : Continuous ((ι_rep.hom : V_m → V) ∘ fn) := by
    have hEq : ((ι_rep.hom : V_m → V) ∘ fn) = fun g : G ↦ ρ g y - y := by ext g; exact hfn g
    rw [hEq]
    exact (continuous_orbit_of_hasOpenStabilizers hρ y).sub continuous_const
  have hcont : Continuous fn := continuous_into_discrete_of_injective_comp hι_inj hcont_comp
  refine ⟨⟨fn, hcont⟩, ?_⟩
  intro g₁ g₂
  apply hι_inj
  change ι_rep.hom (fn (g₁ * g₂)) = ι_rep.hom (fn g₁ + ρ_m g₁ (fn g₂))
  have hcomm : ι_rep.hom (ρ_m g₁ (fn g₂)) = ρ g₁ (ι_rep.hom (fn g₂)) :=
    congrArg (fun L : V_m →L[ℤ] V ↦ L (fn g₂)) (ι_rep.hom.isIntertwining' g₁)
  rw [map_add, hcomm, hfn (g₁ * g₂), hfn g₁, hfn g₂]
  have hmul : ρ (g₁ * g₂) y = ρ g₁ (ρ g₂ y) := by rw [map_mul]; rfl
  rw [hmul, map_sub]; abel

theorem abstractKummerCocycleOfDiv_spec.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (y : V) (hy : ∀ g : G, m • (ρ g y - y) = 0) (g : G) :
    ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y hy).1 g) = ρ g y - y :=
  Classical.choose_spec ((hι_range (ρ g y - y)).mpr (hy g))

theorem nsmul_orbit_sub_eq_zero_of_invariant.{u} {G V : Type u}
    [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {ρ : ContRepresentation ℤ G V} {m : ℕ}
    (x : ρ.invariants) {y : V} (hy : m • y = x.1) (g : G) :
    m • (ρ g y - y) = 0 := by
  have hgy : m • (ρ g y) = ρ g (m • y) := (map_nsmul (ρ g) m y).symm
  rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hgy, hy, x.2 g, sub_self]

theorem abstractKummerCocycleOfDiv_eq_mod_coboundary.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (x : ρ.invariants) {y₁ y₂ : V} (hy₁ : m • y₁ = x.1) (hy₂ : m • y₂ = x.1) :
    (QuotientAddGroup.mk
        (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₁
          (nsmul_orbit_sub_eq_zero_of_invariant x hy₁)) :
        ContinuousOneCocycle ρ_m ⧸ OneCoboundarySubgroup hρ_m) =
      QuotientAddGroup.mk
        (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₂
          (nsmul_orbit_sub_eq_zero_of_invariant x hy₂)) := by
  rw [QuotientAddGroup.eq]
  have hdiff0 : m • (y₂ - y₁) = 0 := by
    rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hy₂, hy₁, sub_self]
  obtain ⟨t, ht⟩ := (hι_range (y₂ - y₁)).mpr hdiff0
  refine ⟨t, ?_⟩
  apply Subtype.ext; ext g
  apply hι_inj
  have hcomm : ι_rep.hom (ρ_m g t) = ρ g (ι_rep.hom t) :=
    congrArg (fun L : V_m →L[ℤ] V ↦ L t) (ι_rep.hom.isIntertwining' g)
  change ι_rep.hom (ρ_m g t - t) =
    ι_rep.hom (-((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₁ _).1 g) +
      (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₂ _).1 g)
  rw [map_sub, hcomm, ht, map_add, map_neg,
    abstractKummerCocycleOfDiv_spec, abstractKummerCocycleOfDiv_spec, map_sub]
  abel

def abstractKummerHom.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v) :
    ρ.invariants →+ continuousCohomology 1 (TopRep.of ρ_m) :=
  (continuousCohomologyOneEquiv hρ_m).symm.toAddMonoidHom.comp
    { toFun := fun x ↦
        QuotientAddGroup.mk
          (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range
            (Classical.choose (hdiv x.1))
            (nsmul_orbit_sub_eq_zero_of_invariant x (Classical.choose_spec (hdiv x.1))))
      map_zero' := by
        have h0 : m • (0 : V) = ((0 : ρ.invariants) : V) := smul_zero m
        rw [abstractKummerCocycleOfDiv_eq_mod_coboundary hρ hρ_m ι_rep hι_inj hι_range 0
          (Classical.choose_spec (hdiv (0 : ρ.invariants).1)) h0]
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨0, ?_⟩
        apply Subtype.ext; ext g
        apply hι_inj
        change ι_rep.hom (ρ_m g 0 - 0) =
          ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range 0 _).1 g)
        rw [abstractKummerCocycleOfDiv_spec, map_zero, map_zero, sub_self, sub_self, map_zero]
      map_add' := fun x₁ x₂ ↦ by
        let y₁ := Classical.choose (hdiv x₁.1)
        have hy₁ : m • y₁ = x₁.1 := Classical.choose_spec (hdiv x₁.1)
        let y₂ := Classical.choose (hdiv x₂.1)
        have hy₂ : m • y₂ = x₂.1 := Classical.choose_spec (hdiv x₂.1)
        have hy12 : m • (y₁ + y₂) = (x₁ + x₂).1 := by
          change m • (y₁ + y₂) = x₁.1 + x₂.1
          rw [← natCast_zsmul, zsmul_add, natCast_zsmul, natCast_zsmul, hy₁, hy₂]
        rw [abstractKummerCocycleOfDiv_eq_mod_coboundary hρ hρ_m ι_rep hι_inj hι_range (x₁ + x₂)
          (Classical.choose_spec (hdiv (x₁ + x₂).1)) hy12]
        rw [← QuotientAddGroup.mk_add]
        congr 1
        apply Subtype.ext; ext g
        apply hι_inj
        change ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range (y₁ + y₂) _).1 g) =
          ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₁ _).1 g +
            (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y₂ _).1 g)
        rw [map_add, abstractKummerCocycleOfDiv_spec, abstractKummerCocycleOfDiv_spec,
          abstractKummerCocycleOfDiv_spec, map_add]
        abel }

theorem abstractKummerHom_apply_of_nsmul.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (x : ρ.invariants) {y : V} (hy : m • y = x.1) :
    continuousCohomologyOneEquiv hρ_m
        (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x) =
      QuotientAddGroup.mk
        (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y
          (nsmul_orbit_sub_eq_zero_of_invariant x hy)) := by
  dsimp [abstractKummerHom]
  rw [AddEquiv.apply_symm_apply]
  exact abstractKummerCocycleOfDiv_eq_mod_coboundary hρ hρ_m ι_rep hι_inj hι_range x
    (Classical.choose_spec (hdiv x.1)) hy

theorem abstractKummerHom_eq_zero_iff.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (x : ρ.invariants) :
    abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x = 0 ↔
      x ∈ nsmulImageSubgroup ρ.invariants m := by
  constructor
  · intro hx0
    let y := Classical.choose (hdiv x.1)
    have hy : m • y = x.1 := Classical.choose_spec (hdiv x.1)
    have hq0 :
        QuotientAddGroup.mk
          (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y
            (nsmul_orbit_sub_eq_zero_of_invariant x hy)) =
          (0 : ContinuousOneCocycle ρ_m ⧸ OneCoboundarySubgroup hρ_m) := by
      rw [← abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv x hy, hx0,
        map_zero]
    rw [QuotientAddGroup.eq_zero_iff] at hq0
    obtain ⟨t, ht⟩ := hq0
    have ht_tors : m • (ι_rep.hom t) = 0 := (hι_range (ι_rep.hom t)).mp ⟨t, rfl⟩
    have hz_inv : y - ι_rep.hom t ∈ ρ.invariants := by
      intro g
      have hg := congrArg (fun c : ContinuousOneCocycle ρ_m ↦ ι_rep.hom (c.1 g)) ht
      dsimp [principalOneCocycleHom] at hg
      have hcomm : ι_rep.hom (ρ_m g t) = ρ g (ι_rep.hom t) :=
        congrArg (fun L : V_m →L[ℤ] V ↦ L t) (ι_rep.hom.isIntertwining' g)
      rw [map_sub, hcomm, abstractKummerCocycleOfDiv_spec] at hg
      change ρ g (y - ι_rep.hom t) = y - ι_rep.hom t
      rw [map_sub]
      have hsub0 : (ρ g y - ρ g (ι_rep.hom t)) - (y - ι_rep.hom t) =
          (ρ g y - y) - (ρ g (ι_rep.hom t) - ι_rep.hom t) := by abel
      exact sub_eq_zero.mp (by rw [hsub0, ← hg, sub_self])
    refine ⟨⟨y - ι_rep.hom t, hz_inv⟩, Subtype.ext ?_⟩
    change m • (y - ι_rep.hom t) = x.1
    rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hy, ht_tors, sub_zero]
  · rintro ⟨z, rfl⟩
    have hz : m • z.1 = ((m • z : ρ.invariants) : V) := rfl
    apply (continuousCohomologyOneEquiv hρ_m).injective
    rw [map_zero, abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv (m • z) hz,
      QuotientAddGroup.eq_zero_iff]
    refine ⟨0, ?_⟩
    apply Subtype.ext; ext g
    apply hι_inj
    change ι_rep.hom (ρ_m g 0 - 0) =
      ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range z.1 _).1 g)
    rw [abstractKummerCocycleOfDiv_spec, z.2 g, sub_self, map_zero, sub_self, map_zero]

theorem mem_range_abstractKummerHom_iff.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (s : continuousCohomology 1 (TopRep.of ρ_m)) :
    let idG := ContinuousMonoidHom.id G
    let ι_res : TopRep.res idG.toMonoidHom (TopRep.of ρ_m) ⟶ TopRep.of ρ := ι_rep
    s ∈ Set.range (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv) ↔
      (ContinuousCohomology.map idG ι_res 1).hom s = 0 := by
  intro idG ι_res
  constructor
  · rintro ⟨x, rfl⟩
    let y := Classical.choose (hdiv x.1)
    have hy : m • y = x.1 := Classical.choose_spec (hdiv x.1)
    apply (continuousCohomologyOneEquiv hρ).injective
    rw [map_zero]
    have hnat := continuousCohomologyOneEquiv_map hρ_m hρ idG ι_res
      (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x)
    change continuousCohomologyOneEquiv hρ ((ContinuousCohomology.map idG ι_res 1).hom _) = 0
    rw [hnat, abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv x hy]
    change QuotientAddGroup.mk
        (mapContinuousOneCocycleHom idG ι_res
          (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y _)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨y, ?_⟩
    apply Subtype.ext; ext g
    change ρ g y - y = ι_rep.hom ((abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y _).1 g)
    exact (abstractKummerCocycleOfDiv_spec hρ ι_rep hι_inj hι_range y _ g).symm
  · intro hs0
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (continuousCohomologyOneEquiv hρ_m s)
    have hnat := continuousCohomologyOneEquiv_map hρ_m hρ idG ι_res s
    have h0 : mapOneCocycleQuotientHom hρ_m hρ idG ι_res
        (continuousCohomologyOneEquiv hρ_m s) = 0 := by rw [← hnat, hs0, map_zero]
    rw [← hc] at h0
    change QuotientAddGroup.mk (mapContinuousOneCocycleHom idG ι_res c) = 0 at h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    obtain ⟨y, hy⟩ := h0
    have hcy : ∀ g : G, ι_rep.hom (c.1 g) = ρ g y - y :=
      fun g ↦ (congrArg (fun u : ContinuousOneCocycle ρ ↦ u.1 g) hy).symm
    have hmy_inv : m • y ∈ ρ.invariants := by
      intro g
      have hct : m • ι_rep.hom (c.1 g) = 0 := (hι_range (ι_rep.hom (c.1 g))).mp ⟨c.1 g, rfl⟩
      rw [hcy g, ← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul,
        ← map_nsmul (ρ g) m y] at hct
      exact sub_eq_zero.mp hct
    let x : ρ.invariants := ⟨m • y, hmy_inv⟩
    refine ⟨x, ?_⟩
    apply (continuousCohomologyOneEquiv hρ_m).injective
    rw [abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv x
      (show m • y = x.1 from rfl), ← hc]
    congr 1
    apply Subtype.ext; ext g
    apply hι_inj
    rw [abstractKummerCocycleOfDiv_spec, hcy g]

theorem mem_range_torsionInclCohomology_iff.{u} {G V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (u : continuousCohomology 1 (TopRep.of ρ)) :
    let idG := ContinuousMonoidHom.id G
    let ι_res : TopRep.res idG.toMonoidHom (TopRep.of ρ_m) ⟶ TopRep.of ρ := ι_rep
    u ∈ Set.range (ContinuousCohomology.map idG ι_res 1).hom ↔
      m • u = 0 := by
  intro idG ι_res
  constructor
  · rintro ⟨s, rfl⟩
    have hms0 : m • s = 0 := by
      obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (continuousCohomologyOneEquiv hρ_m s)
      apply (continuousCohomologyOneEquiv hρ_m).injective
      rw [map_nsmul, map_zero, ← hc, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      refine ⟨0, ?_⟩
      apply Subtype.ext; ext g
      apply hι_inj
      change ι_rep.hom (ρ_m g 0 - 0) = ι_rep.hom (m • (c.1 g))
      rw [map_zero, sub_self, map_zero, map_nsmul]
      exact ((hι_range (ι_rep.hom (c.1 g))).mp ⟨c.1 g, rfl⟩).symm
    change m • ((ContinuousCohomology.map idG ι_res 1).hom.toAddMonoidHom s) = 0
    rw [← map_nsmul, hms0, map_zero]
  · intro hmu0
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (continuousCohomologyOneEquiv hρ u)
    have hmc0 : QuotientAddGroup.mk (m • c) =
        (0 : ContinuousOneCocycle ρ ⧸ OneCoboundarySubgroup hρ) := by
      rw [QuotientAddGroup.mk_nsmul, hc, ← map_nsmul, hmu0, map_zero]
    rw [QuotientAddGroup.eq_zero_iff] at hmc0
    obtain ⟨v₀, hv₀⟩ := hmc0
    obtain ⟨y, hy⟩ := hdiv v₀
    dsimp only at hy
    have hc'_tors : ∀ g : G, m • (c.1 g - (ρ g y - y)) = 0 := by
      intro g
      have hg := congrArg (fun w : ContinuousOneCocycle ρ ↦ w.1 g) hv₀
      change ρ g v₀ - v₀ = m • c.1 g at hg
      have hgy : m • (ρ g y - y) = ρ g v₀ - v₀ := by
        rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul,
          ← map_nsmul (ρ g) m y, hy]
      rw [← natCast_zsmul, zsmul_sub, natCast_zsmul, natCast_zsmul, hgy, hg, sub_self]
    let fn : G → V_m := fun g ↦ Classical.choose ((hι_range (c.1 g - (ρ g y - y))).mpr (hc'_tors g))
    have hfn : ∀ g : G, ι_rep.hom (fn g) = c.1 g - (ρ g y - y) :=
      fun g ↦ Classical.choose_spec ((hι_range (c.1 g - (ρ g y - y))).mpr (hc'_tors g))
    have hcont : Continuous fn := by
      refine continuous_into_discrete_of_injective_comp hι_inj ?_
      have hEq : ((ι_rep.hom : V_m → V) ∘ fn) = fun g : G ↦ c.1 g - (ρ g y - y) := by ext g; exact hfn g
      rw [hEq]
      exact c.1.continuous.sub ((continuous_orbit_of_hasOpenStabilizers hρ y).sub continuous_const)
    let c_m : ContinuousOneCocycle ρ_m :=
      ⟨⟨fn, hcont⟩, by
        intro g₁ g₂
        apply hι_inj
        have hcomm : ι_rep.hom (ρ_m g₁ (fn g₂)) = ρ g₁ (ι_rep.hom (fn g₂)) :=
          congrArg (fun L : V_m →L[ℤ] V ↦ L (fn g₂)) (ι_rep.hom.isIntertwining' g₁)
        change ι_rep.hom (fn (g₁ * g₂)) = ι_rep.hom (fn g₁ + ρ_m g₁ (fn g₂))
        rw [map_add, hcomm, hfn (g₁ * g₂), hfn g₁, hfn g₂, c.2 g₁ g₂]
        have hmul : ρ (g₁ * g₂) y = ρ g₁ (ρ g₂ y) := by rw [map_mul]; rfl
        rw [hmul, map_sub, map_sub]; abel⟩
    let s : continuousCohomology 1 (TopRep.of ρ_m) :=
      (continuousCohomologyOneEquiv hρ_m).symm (QuotientAddGroup.mk c_m)
    refine ⟨s, ?_⟩
    apply (continuousCohomologyOneEquiv hρ).injective
    have hnat := continuousCohomologyOneEquiv_map hρ_m hρ idG ι_res s
    change continuousCohomologyOneEquiv hρ ((ContinuousCohomology.map idG ι_res 1).hom s) =
      continuousCohomologyOneEquiv hρ u
    rw [hnat, ← hc]
    dsimp [s]
    rw [AddEquiv.apply_symm_apply]
    change QuotientAddGroup.mk (mapContinuousOneCocycleHom idG ι_res c_m) = QuotientAddGroup.mk c
    rw [QuotientAddGroup.eq]
    refine ⟨y, ?_⟩
    apply Subtype.ext; ext g
    change ρ g y - y = -(ι_rep.hom (fn g)) + c.1 g
    rw [hfn g]; abel

theorem abstractKummerHom_res.{u} {G H V V_m : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V] [IsTopologicalAddGroup V]
    [AddCommGroup V_m] [TopologicalSpace V_m] [DiscreteTopology V_m] [IsTopologicalAddGroup V_m]
    {ρ : ContRepresentation ℤ G V} {ρ_m : ContRepresentation ℤ G V_m}
    (hρ : HasOpenStabilizers ρ) (hρ_m : HasOpenStabilizers ρ_m)
    (ι_rep : TopRep.of ρ_m ⟶ TopRep.of ρ)
    (hι_inj : Function.Injective ι_rep.hom)
    {m : ℕ} (hι_range : ∀ v : V, (∃ t : V_m, ι_rep.hom t = v) ↔ m • v = 0)
    (hdiv : Function.Surjective fun v : V ↦ m • v)
    (φ : H →ₜ* G) (x : ρ.invariants) :
    let ρ_H := (TopRep.res φ.toMonoidHom (TopRep.of ρ)).ρ
    let ρ_mH := (TopRep.res φ.toMonoidHom (TopRep.of ρ_m)).ρ
    let ι_H : TopRep.of ρ_mH ⟶ TopRep.of ρ_H :=
      (TopRep.resFunctor φ.toMonoidHom).map ι_rep
    let x_H : ρ_H.invariants := ⟨x.1, fun h ↦ x.2 (φ h)⟩
    (ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom (TopRep.of ρ_m))) 1).hom
        (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x) =
      abstractKummerHom (hasOpenStabilizers_of_res hρ φ) (hasOpenStabilizers_of_res hρ_m φ)
        ι_H hι_inj hι_range hdiv x_H := by
  intro ρ_H ρ_mH ι_H x_H
  let hρ_H := hasOpenStabilizers_of_res hρ φ
  let hρ_mH := hasOpenStabilizers_of_res hρ_m φ
  let y := Classical.choose (hdiv x.1)
  have hy : m • y = x.1 := Classical.choose_spec (hdiv x.1)
  have hy_H : m • y = x_H.1 := hy
  apply (continuousCohomologyOneEquiv hρ_mH).injective
  have hnat := continuousCohomologyOneEquiv_map hρ_m hρ_mH φ
    (𝟙 (TopRep.res φ.toMonoidHom (TopRep.of ρ_m)))
    (abstractKummerHom hρ hρ_m ι_rep hι_inj hι_range hdiv x)
  change continuousCohomologyOneEquiv hρ_mH
      ((ContinuousCohomology.map φ (𝟙 (TopRep.res φ.toMonoidHom (TopRep.of ρ_m))) 1).hom _) = _
  rw [hnat, abstractKummerHom_apply_of_nsmul hρ hρ_m ι_rep hι_inj hι_range hdiv x hy,
    abstractKummerHom_apply_of_nsmul hρ_H hρ_mH ι_H hι_inj hι_range hdiv x_H hy_H]
  refine congrArg QuotientAddGroup.mk ?_
  apply Subtype.ext; ext h
  apply hι_inj
  have hlhs :
      ι_rep.hom
        ((mapContinuousOneCocycleHom φ (𝟙 (TopRep.res φ.toMonoidHom (TopRep.of ρ_m)))
          (abstractKummerCocycleOfDiv hρ ι_rep hι_inj hι_range y
            (nsmul_orbit_sub_eq_zero_of_invariant x hy))).1 h) =
      ρ (φ h) y - y :=
    abstractKummerCocycleOfDiv_spec hρ ι_rep hι_inj hι_range y
      (nsmul_orbit_sub_eq_zero_of_invariant x hy) (φ h)
  have hrhs :
      ι_rep.hom
        ((abstractKummerCocycleOfDiv hρ_H ι_H hι_inj hι_range y
          (nsmul_orbit_sub_eq_zero_of_invariant x_H hy_H)).1 h) =
      ρ (φ h) y - y :=
    abstractKummerCocycleOfDiv_spec hρ_H ι_H hι_inj hι_range y
      (nsmul_orbit_sub_eq_zero_of_invariant x_H hy_H) h
  exact hlhs.trans hrhs.symm

theorem isOpen_galois_fix_singleton {F : Type*} [Field F] (x : AlgebraicClosure F) :
    IsOpen {σ : Field.absoluteGaloisGroup F | σ.toAlgHom x = x} := by
  let S : Subgroup Gal(AlgebraicClosure F / F) :=
    { carrier := {σ : Gal(AlgebraicClosure F / F) | σ x = x}
      one_mem' := rfl
      mul_mem' := fun {σ τ} hσ hτ ↦ by change σ (τ x) = x; rw [hτ, hσ]
      inv_mem' := fun {σ} hσ ↦ by
        change σ.symm x = x
        exact (AlgEquiv.symm_apply_eq σ).mpr hσ.symm }
  let E := IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))
  have hx_int : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have _ : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hx_int
  have hnhds : (S : Set Gal(AlgebraicClosure F / F)) ∈ 𝓝 (1 : Gal(AlgebraicClosure F / F)) := by
    rw [krullTopology_mem_nhds_one_iff F (AlgebraicClosure F)]
    refine ⟨E, inferInstance, ?_⟩
    intro σ hσ
    exact hσ ⟨x, IntermediateField.subset_adjoin F ({x} : Set (AlgebraicClosure F)) rfl⟩
  exact Subgroup.isOpen_of_mem_nhds S hnhds

theorem mem_range_algebraMap_of_galois_fixed {F : Type*} [Field F] [CharZero F]
    (x : AlgebraicClosure F)
    (hx : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom x = x) :
    ∃ q : F, algebraMap F (AlgebraicClosure F) q = x := by
  let E₀ := IntermediateField.adjoin F ({x} : Set (AlgebraicClosure F))
  have _ : FiniteDimensional F E₀ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let L := IntermediateField.normalClosure F E₀ (AlgebraicClosure F)
  have _ : FiniteDimensional F L := normalClosure.is_finiteDimensional F E₀ (AlgebraicClosure F)
  have _ : Normal F L := normalClosure.normal F E₀ (AlgebraicClosure F)
  have _ : IsGalois F L := IsGalois.mk
  have hxE₀ : x ∈ E₀ := IntermediateField.subset_adjoin F ({x} : Set (AlgebraicClosure F)) rfl
  have hxL : x ∈ L := IntermediateField.le_normalClosure E₀ hxE₀
  have hmem_fix : (⟨x, hxL⟩ : L) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L / F)) := by
    intro ⟨τ, _⟩
    let σ : Gal(AlgebraicClosure F / F) := τ.liftNormal (AlgebraicClosure F)
    have hlift : σ (algebraMap L (AlgebraicClosure F) ⟨x, hxL⟩) =
        algebraMap L (AlgebraicClosure F) (τ ⟨x, hxL⟩) :=
      AlgEquiv.liftNormal_commutes τ (AlgebraicClosure F) ⟨x, hxL⟩
    apply Subtype.ext
    change algebraMap L (AlgebraicClosure F) (τ ⟨x, hxL⟩) = x
    rw [← hlift]
    exact hx σ
  rw [IsGalois.fixedField_top] at hmem_fix
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem_fix
  exact ⟨q, congrArg Subtype.val hq⟩

theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

def algClosureMapOfRingHom {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI : Algebra K L := f.toAlgebra
  haveI : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  (@IsAlgClosed.lift (AlgebraicClosure L) _ _ K _ _ (AlgebraicClosure K) _ _ _ _ _ _ _).toRingHom

theorem algClosureMapOfRingHom_comm_algebraMap {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (a : K) :
    algClosureMapOfRingHom f (algebraMap K (AlgebraicClosure K) a) =
      algebraMap L (AlgebraicClosure L) (f a) := by
  let _ : Algebra K L := f.toAlgebra
  have _ : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  let liftHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  exact liftHom.commutes a

theorem algClosureMapOfRingHom_comm_galois {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    algClosureMapOfRingHom f ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) =
      σ.toAlgHom (algClosureMapOfRingHom f x) := by
  let _ : Algebra K L := f.toAlgebra
  have _ : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  let liftHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := liftHom.toRingHom.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun a ↦ (liftHom.commutes a).symm)
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) (AlgebraicClosure K) x

/-- Subgroup `(Fˣ)²` of squares in `Fˣ`. -/
def squareSubgroup (F : Type*) [Field F] : Subgroup Fˣ where
  carrier := {u : Fˣ | ∃ v : Fˣ, v ^ 2 = u}
  one_mem' := ⟨1, one_pow 2⟩
  mul_mem' := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ⟨v₁ * v₂, by rw [mul_pow, hv₁, hv₂]⟩
  inv_mem' := fun ⟨v, hv⟩ ↦ ⟨v⁻¹, by rw [inv_pow, hv]⟩

/-- Additive square-class group `Fˣ ⧸ (Fˣ)²`. -/
@[ext]
structure FieldSquareClass (F : Type*) [Field F] where
  toQuot : Fˣ ⧸ squareSubgroup F

instance instZeroFieldSquareClass (F : Type*) [Field F] : Zero (FieldSquareClass F) := ⟨⟨1⟩⟩
instance instAddFieldSquareClass (F : Type*) [Field F] : Add (FieldSquareClass F) :=
  ⟨fun x y ↦ ⟨x.toQuot * y.toQuot⟩⟩
instance instNegFieldSquareClass (F : Type*) [Field F] : Neg (FieldSquareClass F) :=
  ⟨fun x ↦ ⟨x.toQuot⁻¹⟩⟩
instance instSubFieldSquareClass (F : Type*) [Field F] : Sub (FieldSquareClass F) :=
  ⟨fun x y ↦ ⟨x.toQuot / y.toQuot⟩⟩

@[simp] theorem FieldSquareClass.toQuot_zero (F : Type*) [Field F] :
    (0 : FieldSquareClass F).toQuot = 1 := rfl
@[simp] theorem FieldSquareClass.toQuot_add {F : Type*} [Field F] (x y : FieldSquareClass F) :
    (x + y).toQuot = x.toQuot * y.toQuot := rfl
@[simp] theorem FieldSquareClass.toQuot_neg {F : Type*} [Field F] (x : FieldSquareClass F) :
    (-x).toQuot = x.toQuot⁻¹ := rfl
@[simp] theorem FieldSquareClass.toQuot_sub {F : Type*} [Field F] (x y : FieldSquareClass F) :
    (x - y).toQuot = x.toQuot / y.toQuot := rfl

instance instAddCommGroupFieldSquareClass (F : Type*) [Field F] :
    AddCommGroup (FieldSquareClass F) where
  nsmul n x := ⟨x.toQuot ^ n⟩
  zsmul n x := ⟨x.toQuot ^ n⟩
  add_assoc x y z := FieldSquareClass.ext (mul_assoc x.toQuot y.toQuot z.toQuot)
  zero_add x := FieldSquareClass.ext (one_mul x.toQuot)
  add_zero x := FieldSquareClass.ext (mul_one x.toQuot)
  nsmul_zero x := FieldSquareClass.ext (pow_zero x.toQuot)
  nsmul_succ n x := FieldSquareClass.ext (pow_succ x.toQuot n)
  sub_eq_add_neg x y := FieldSquareClass.ext (div_eq_mul_inv x.toQuot y.toQuot)
  zsmul_zero' x := FieldSquareClass.ext (zpow_zero x.toQuot)
  zsmul_succ' n x := FieldSquareClass.ext (by
    show x.toQuot ^ ((n.succ : ℕ) : ℤ) = x.toQuot ^ (n : ℤ) * x.toQuot
    rw [Nat.cast_succ, zpow_add_one])
  zsmul_neg' n x := FieldSquareClass.ext (zpow_negSucc x.toQuot n)
  neg_add_cancel x := FieldSquareClass.ext (inv_mul_cancel x.toQuot)
  add_comm x y := FieldSquareClass.ext (mul_comm x.toQuot y.toQuot)

def fieldSquareClassOf (F : Type*) [Field F] {a : F} (ha : a ≠ 0) :
    FieldSquareClass F :=
  ⟨QuotientGroup.mk (Units.mk0 a ha)⟩

@[simp] theorem fieldSquareClassOf_toQuot (F : Type*) [Field F] {a : F} (ha : a ≠ 0) :
    (fieldSquareClassOf F ha).toQuot = QuotientGroup.mk (Units.mk0 a ha) := rfl

theorem fieldSquareClassOf_one (F : Type*) [Field F] :
    fieldSquareClassOf F (one_ne_zero : (1 : F) ≠ 0) = 0 := by
  apply FieldSquareClass.ext
  simp [Units.mk0_one]

theorem fieldSquareClassOf_eq_zero_iff {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    fieldSquareClassOf F ha = 0 ↔ ∃ r : F, r ^ 2 = a := by
  rw [FieldSquareClass.ext_iff, fieldSquareClassOf_toQuot, FieldSquareClass.toQuot_zero,
    QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v.1, by simpa [Units.ext_iff] using hv⟩
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 ↦ ha (by rw [← hr, h0, zero_pow two_ne_zero])
    exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hr)⟩

theorem fieldSquareClassOf_mul {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    fieldSquareClassOf F (mul_ne_zero ha hb) =
      fieldSquareClassOf F ha + fieldSquareClassOf F hb := by
  apply FieldSquareClass.ext
  change QuotientGroup.mk (Units.mk0 (a * b) _) =
    QuotientGroup.mk (Units.mk0 a ha) * QuotientGroup.mk (Units.mk0 b hb)
  rw [← QuotientGroup.mk_mul]
  congr 1; ext; rfl

theorem fieldSquareClassOf_eq_iff {F : Type*} [Field F] {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    fieldSquareClassOf F ha = fieldSquareClassOf F hb ↔ ∃ r : F, r ≠ 0 ∧ a = b * r ^ 2 := by
  rw [FieldSquareClass.ext_iff, fieldSquareClassOf_toQuot, fieldSquareClassOf_toQuot,
    QuotientGroup.eq]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v.1⁻¹, inv_ne_zero v.ne_zero, ?_⟩
    have hv_val : (v.1) ^ 2 = a⁻¹ * b := by simpa [Units.ext_iff] using hv
    have hv_ne : v.1 ≠ 0 := v.ne_zero
    have hb_eq : b = a * v.1 ^ 2 := by
      calc b = a * (a⁻¹ * b) := by field_simp
        _ = a * v.1 ^ 2 := by rw [hv_val]
    rw [hb_eq]; field_simp
  · rintro ⟨r, hr0, hab⟩
    refine ⟨(Units.mk0 r hr0)⁻¹, Units.ext ?_⟩
    change (r⁻¹) ^ 2 = a⁻¹ * b
    rw [hab]; field_simp

theorem two_nsmul_fieldSquareClass {F : Type*} [Field F] (x : FieldSquareClass F) :
    (2 : ℕ) • x = 0 := by
  rw [two_nsmul]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toQuot
  apply FieldSquareClass.ext
  rw [FieldSquareClass.toQuot_add, FieldSquareClass.toQuot_zero, ← hu, ← sq,
    ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨u, rfl⟩

def mapFieldSquareClassHom {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    FieldSquareClass K →+ FieldSquareClass L :=
  let qMap : (Kˣ ⧸ squareSubgroup K) →* (Lˣ ⧸ squareSubgroup L) :=
    QuotientGroup.map (squareSubgroup K) (squareSubgroup L) (Units.map f.toMonoidHom)
      (by
        rintro _ ⟨v, rfl⟩
        exact ⟨Units.map f.toMonoidHom v, (map_pow (Units.map f.toMonoidHom) v 2).symm⟩)
  { toFun := fun x ↦ ⟨qMap x.toQuot⟩
    map_zero' := FieldSquareClass.ext (by simp)
    map_add' := fun x y ↦ FieldSquareClass.ext (by simp [map_mul]) }

theorem mapFieldSquareClassHom_of {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {a : K} (ha : a ≠ 0) :
    mapFieldSquareClassHom f (fieldSquareClassOf K ha) =
      fieldSquareClassOf L (show f a ≠ 0 from fun h ↦ ha ((map_eq_zero f).mp h)) := by
  apply FieldSquareClass.ext
  change QuotientGroup.mk (Units.map f.toMonoidHom (Units.mk0 a ha)) =
    QuotientGroup.mk (Units.mk0 (f a) _)
  congr 1; ext; rfl

def trivialZMod2ContRep (F : Type*) [Field F] :
    ContRepresentation ℤ (Field.absoluteGaloisGroup F) (ZMod 2) where
  toMonoidHom :=
    { toFun := fun _ ↦ ContinuousLinearMap.id ℤ (ZMod 2)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

def kummerZMod2CocycleOfRoot {F : Type*} [Field F] [CharZero F]
    (s : AlgebraicClosure F) (hs_ne : s ≠ 0)
    (hsq_fix : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom (s ^ 2) = s ^ 2) :
    ContinuousOneCocycle (trivialZMod2ContRep F) := by
  let fn : Field.absoluteGaloisGroup F → ZMod 2 :=
    fun σ ↦ if σ.toAlgHom s = s then 0 else 1
  have hneg_ne : -s ≠ s := by
    intro h
    have h2 : (2 : AlgebraicClosure F) * s = 0 := by linear_combination -h
    exact (mul_ne_zero two_ne_zero hs_ne) h2
  have hdich : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom s = s ∨ σ.toAlgHom s = -s := by
    intro σ
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hsq_fix σ]
  have hcont : Continuous fn := by
    rw [continuous_discrete_rng]
    intro z
    have hfix_open : IsOpen {σ : Field.absoluteGaloisGroup F | σ.toAlgHom s = s} :=
      isOpen_galois_fix_singleton s
    let S_sub : Subgroup (Field.absoluteGaloisGroup F) :=
      { carrier := {σ : Field.absoluteGaloisGroup F | σ.toAlgHom s = s}
        one_mem' := rfl
        mul_mem' := fun {σ τ} hσ hτ ↦ by change σ.toAlgHom (τ.toAlgHom s) = s; rw [hτ, hσ]
        inv_mem' := fun {σ} hσ ↦ by
          change (σ⁻¹).toAlgHom s = s
          have h1 : σ.toAlgHom ((σ⁻¹).toAlgHom s) = s := by
            change (σ * σ⁻¹).toAlgHom s = s; rw [mul_inv_cancel]; rfl
          exact σ.injective (h1.trans hσ.symm) }
    have hfix_closed : IsClosed {σ : Field.absoluteGaloisGroup F | σ.toAlgHom s = s} :=
      S_sub.isClosed_of_isOpen hfix_open
    rcases zmod2_eq_zero_or_one z with rfl | rfl
    · have hpre0 : fn ⁻¹' {(0 : ZMod 2)} = {σ | σ.toAlgHom s = s} := by ext σ; simp [fn]
      rw [hpre0]; exact hfix_open
    · have hpre1 : fn ⁻¹' {(1 : ZMod 2)} = {σ | σ.toAlgHom s = s}ᶜ := by ext σ; simp [fn]
      rw [hpre1]; exact hfix_closed.isOpen_compl
  refine ⟨⟨fn, hcont⟩, ?_⟩
  intro σ τ
  change fn (σ * τ) = fn σ + fn τ
  have hmul : (σ * τ).toAlgHom s = σ.toAlgHom (τ.toAlgHom s) := rfl
  rcases hdich σ with hσ | hσ <;> rcases hdich τ with hτ | hτ
  · have hστ : (σ * τ).toAlgHom s = s := by rw [hmul, hτ, hσ]
    simp [fn, hσ, hτ, hστ]
  · have hστ : (σ * τ).toAlgHom s = -s := by rw [hmul, hτ, map_neg, hσ]
    simp [fn, hσ, hτ, hστ, hneg_ne]
  · have hστ : (σ * τ).toAlgHom s = -s := by rw [hmul, hτ, hσ]
    simp [fn, hσ, hτ, hστ, hneg_ne]
  · have hστ : (σ * τ).toAlgHom s = s := by rw [hmul, hτ, map_neg, hσ, neg_neg]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [fn, hσ, hτ, hστ, hneg_ne, h11]

theorem kummerZMod2CocycleOfRoot_apply {F : Type*} [Field F] [CharZero F]
    (s : AlgebraicClosure F) (hs_ne : s ≠ 0)
    (hsq_fix : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom (s ^ 2) = s ^ 2)
    (σ : Field.absoluteGaloisGroup F) :
    (kummerZMod2CocycleOfRoot s hs_ne hsq_fix).1 σ =
      if σ.toAlgHom s = s then 0 else 1 :=
  rfl

theorem kummerZMod2CocycleOfRoot_apply_sign {F : Type*} [Field F] [CharZero F]
    (s : AlgebraicClosure F) (hs_ne : s ≠ 0)
    (hsq_fix : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom (s ^ 2) = s ^ 2)
    (σ : Field.absoluteGaloisGroup F) :
    σ.toAlgHom s =
      (-1 : AlgebraicClosure F) ^ ((kummerZMod2CocycleOfRoot s hs_ne hsq_fix).1 σ).val * s := by
  have hneg_ne : -s ≠ s := by
    intro h
    have h2 : (2 : AlgebraicClosure F) * s = 0 := by linear_combination -h
    exact (mul_ne_zero two_ne_zero hs_ne) h2
  have hdich : σ.toAlgHom s = s ∨ σ.toAlgHom s = -s := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hsq_fix σ]
  rw [kummerZMod2CocycleOfRoot_apply]
  rcases hdich with hσ | hσ
  · simp [hσ, ZMod.val_zero]
  · have hv1 : (1 : ZMod 2).val = 1 := rfl
    rw [hσ]; simp [hneg_ne, hv1]

def chosenUnitSqrt {F : Type*} [Field F] (u : Fˣ) : AlgebraicClosure F :=
  Classical.choose (IsAlgClosed.isSquare (algebraMap F (AlgebraicClosure F) u.1))

theorem chosenUnitSqrt_sq {F : Type*} [Field F] (u : Fˣ) :
    (chosenUnitSqrt u) ^ 2 = algebraMap F (AlgebraicClosure F) u.1 := by
  have h := Classical.choose_spec (IsAlgClosed.isSquare (algebraMap F (AlgebraicClosure F) u.1))
  rw [sq]; exact h.symm

theorem chosenUnitSqrt_ne_zero {F : Type*} [Field F] (u : Fˣ) :
    chosenUnitSqrt u ≠ 0 := by
  intro h0
  have hsq := chosenUnitSqrt_sq u
  rw [h0, zero_pow two_ne_zero] at hsq
  exact u.ne_zero ((map_eq_zero (algebraMap F (AlgebraicClosure F))).mp hsq.symm)

theorem chosenUnitSqrt_sq_fixed {F : Type*} [Field F] (u : Fˣ)
    (σ : Field.absoluteGaloisGroup F) :
    σ.toAlgHom ((chosenUnitSqrt u) ^ 2) = (chosenUnitSqrt u) ^ 2 := by
  rw [chosenUnitSqrt_sq u]; exact σ.commutes u.1

def unitsToZMod2CocycleMulHom (F : Type*) [Field F] [CharZero F] :
    Fˣ →* Multiplicative (ContinuousOneCocycle (trivialZMod2ContRep F)) where
  toFun u := Multiplicative.ofAdd
    (kummerZMod2CocycleOfRoot (chosenUnitSqrt u) (chosenUnitSqrt_ne_zero u)
      (chosenUnitSqrt_sq_fixed u))
  map_one' := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ContinuousOneCocycle _)
    congr 1
    apply Subtype.ext; ext σ
    rw [kummerZMod2CocycleOfRoot_apply]
    have hsq1 : (chosenUnitSqrt (1 : Fˣ)) ^ 2 = (1 : AlgebraicClosure F) ^ 2 := by
      rw [chosenUnitSqrt_sq 1, Units.val_one, map_one, one_pow]
    have hfix1 : σ.toAlgHom (chosenUnitSqrt (1 : Fˣ)) = chosenUnitSqrt (1 : Fˣ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with h1 | hn1
      · rw [h1, map_one]
      · rw [hn1, map_neg, map_one]
    simp [hfix1]
  map_mul' u v := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1
    apply Subtype.ext; ext σ
    let cu := (kummerZMod2CocycleOfRoot (chosenUnitSqrt u) (chosenUnitSqrt_ne_zero u)
      (chosenUnitSqrt_sq_fixed u)).1 σ
    let cv := (kummerZMod2CocycleOfRoot (chosenUnitSqrt v) (chosenUnitSqrt_ne_zero v)
      (chosenUnitSqrt_sq_fixed v)).1 σ
    let cuv := (kummerZMod2CocycleOfRoot (chosenUnitSqrt (u * v))
      (chosenUnitSqrt_ne_zero (u * v)) (chosenUnitSqrt_sq_fixed (u * v))).1 σ
    change cuv = cu + cv
    have hprod_sq : (chosenUnitSqrt (u * v)) ^ 2 = (chosenUnitSqrt u * chosenUnitSqrt v) ^ 2 := by
      rw [mul_pow, chosenUnitSqrt_sq (u * v), chosenUnitSqrt_sq u, chosenUnitSqrt_sq v,
        Units.val_mul, map_mul]
    have hu_s := kummerZMod2CocycleOfRoot_apply_sign (chosenUnitSqrt u)
      (chosenUnitSqrt_ne_zero u) (chosenUnitSqrt_sq_fixed u) σ
    have hv_s := kummerZMod2CocycleOfRoot_apply_sign (chosenUnitSqrt v)
      (chosenUnitSqrt_ne_zero v) (chosenUnitSqrt_sq_fixed v) σ
    have huv_s := kummerZMod2CocycleOfRoot_apply_sign (chosenUnitSqrt (u * v))
      (chosenUnitSqrt_ne_zero (u * v)) (chosenUnitSqrt_sq_fixed (u * v)) σ
    have hσ_uv : σ.toAlgHom (chosenUnitSqrt (u * v)) =
        ((-1 : AlgebraicClosure F) ^ cu.val * (-1 : AlgebraicClosure F) ^ cv.val) *
          chosenUnitSqrt (u * v) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hpos | hneg
      · rw [hpos, map_mul, hu_s, hv_s]; ring
      · rw [hneg, map_neg, map_mul, hu_s, hv_s]; ring
    have hsign_eq : (-1 : AlgebraicClosure F) ^ cuv.val =
        (-1 : AlgebraicClosure F) ^ cu.val * (-1 : AlgebraicClosure F) ^ cv.val := by
      apply mul_right_cancel₀ (chosenUnitSqrt_ne_zero (u * v))
      rw [← huv_s, hσ_uv]
    have hone_ne_neg : (1 : AlgebraicClosure F) ≠ -1 := fun h ↦
      two_ne_zero (by linear_combination h : (2 : AlgebraicClosure F) = 0)
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_eq_zero_or_one cu with hcu | hcu <;>
      rcases zmod2_eq_zero_or_one cv with hcv | hcv <;>
      rcases zmod2_eq_zero_or_one cuv with hcuv | hcuv <;>
      rw [hcu, hcv, hcuv] at hsign_eq ⊢
    · rfl
    · exfalso; simp only [hv0, hv1, pow_zero, pow_one, one_mul] at hsign_eq
      exact hone_ne_neg hsign_eq.symm
    · exfalso; simp only [hv0, hv1, pow_zero, pow_one, one_mul] at hsign_eq
      exact hone_ne_neg hsign_eq
    · rfl
    · exfalso; simp only [hv0, hv1, pow_zero, pow_one, mul_one] at hsign_eq
      exact hone_ne_neg hsign_eq
    · rfl
    · rfl
    · exfalso; simp only [hv1, pow_one, neg_mul, one_mul, neg_neg] at hsign_eq
      exact hone_ne_neg hsign_eq.symm

theorem unitsToZMod2CocycleMulHom_eq_of_sq {F : Type*} [Field F] [CharZero F]
    (u : Fˣ) (s : AlgebraicClosure F) (hs : s ^ 2 = algebraMap F (AlgebraicClosure F) u.1) :
    Multiplicative.toAdd (unitsToZMod2CocycleMulHom F u) =
      kummerZMod2CocycleOfRoot s
        (fun h0 ↦ u.ne_zero ((map_eq_zero (algebraMap F (AlgebraicClosure F))).mp
          (by rw [← hs, h0, zero_pow two_ne_zero])))
        (fun σ ↦ by rw [hs]; exact σ.commutes u.1) := by
  have hrs_sq : (chosenUnitSqrt u) ^ 2 = s ^ 2 := (chosenUnitSqrt_sq u).trans hs.symm
  apply Subtype.ext; ext σ
  change (kummerZMod2CocycleOfRoot (chosenUnitSqrt u)
      (chosenUnitSqrt_ne_zero u) (chosenUnitSqrt_sq_fixed u)).1 σ =
    (kummerZMod2CocycleOfRoot s _ _).1 σ
  rw [kummerZMod2CocycleOfRoot_apply, kummerZMod2CocycleOfRoot_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrs_sq with hpos | hneg
  · rw [hpos]
  · rw [hneg, map_neg, neg_inj]

theorem unitsToZMod2CocycleMulHom_eq_one_iff {F : Type*} [Field F] [CharZero F] (u : Fˣ) :
    unitsToZMod2CocycleMulHom F u = 1 ↔ u ∈ squareSubgroup F := by
  change Multiplicative.toAdd (unitsToZMod2CocycleMulHom F u) = 0 ↔ u ∈ squareSubgroup F
  let r := chosenUnitSqrt u
  have hr_sq : r ^ 2 = algebraMap F (AlgebraicClosure F) u.1 := chosenUnitSqrt_sq u
  rw [unitsToZMod2CocycleMulHom_eq_of_sq u r hr_sq]
  constructor
  · intro h0
    have hfix : ∀ σ : Field.absoluteGaloisGroup F, σ.toAlgHom r = r := by
      intro σ
      have hσ0 : (if σ.toAlgHom r = r then (0 : ZMod 2) else 1) = 0 :=
        congrArg (fun c : ContinuousOneCocycle (trivialZMod2ContRep F) ↦ c.1 σ) h0
      by_contra hne; simp [hne] at hσ0
    obtain ⟨q, hq⟩ := mem_range_algebraMap_of_galois_fixed r hfix
    have hq_sq : q ^ 2 = u.1 :=
      (algebraMap F (AlgebraicClosure F)).injective (by rw [map_pow, hq, hr_sq])
    have hq_ne : q ≠ 0 := fun hq0 ↦ u.ne_zero (by rw [← hq_sq, hq0, zero_pow two_ne_zero])
    exact ⟨Units.mk0 q hq_ne, Units.ext (by simpa using hq_sq)⟩
  · rintro ⟨v, rfl⟩
    have hv_sq : (algebraMap F (AlgebraicClosure F) v.1) ^ 2 =
        algebraMap F (AlgebraicClosure F) ((v ^ 2 : Fˣ).1) := by
      rw [Units.val_pow_eq_pow_val, map_pow]
    rw [← unitsToZMod2CocycleMulHom_eq_of_sq (v ^ 2) r hr_sq,
      unitsToZMod2CocycleMulHom_eq_of_sq (v ^ 2) (algebraMap F (AlgebraicClosure F) v.1) hv_sq]
    apply Subtype.ext; ext σ
    rw [kummerZMod2CocycleOfRoot_apply]
    simp

theorem exists_sq_generator_of_finrank_two {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] (hfin : Module.finrank K L = 2) :
    ∃ (d : K) (_ : d ≠ 0) (β : L),
      β ^ 2 = algebraMap K L d ∧
      (∀ y : L, ∃ a b : K, y = algebraMap K L a + algebraMap K L b * β) := by
  have _ : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hnot_surj : ¬ Function.Surjective (algebraMap K L) := by
    intro hsurj
    let e : K ≃ₗ[K] L := LinearEquiv.ofBijective (Algebra.linearMap K L)
      ⟨(algebraMap K L).injective, hsurj⟩
    have h1 : Module.finrank K L = 1 := by rw [← e.finrank_eq, Module.finrank_self]
    omega
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨α, hα_not⟩ := hnot_surj
  have hspan_of_not_mem : ∀ (γ : L), (∀ k : K, algebraMap K L k ≠ γ) →
      ∀ y : L, ∃ a b : K, y = algebraMap K L a + algebraMap K L b * γ := by
    intro γ hγ y
    let vec : Fin 3 → L := ![1, γ, y]
    have hnot_li : ¬ LinearIndependent K vec := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, hfin] at hle; omega
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    obtain ⟨c, hc_sum, i₀, hi₀⟩ := hnot_li
    have hsum3 : c 0 • (1 : L) + c 1 • γ + c 2 • y = 0 := by
      simpa [Fin.sum_univ_three, vec, add_assoc] using hc_sum
    have hsum_alg : algebraMap K L (c 0) + algebraMap K L (c 1) * γ +
        algebraMap K L (c 2) * y = 0 := by simpa [Algebra.smul_def] using hsum3
    have hc2_ne : c 2 ≠ 0 := by
      intro hc2
      rw [hc2, map_zero, zero_mul, add_zero] at hsum_alg
      by_cases hc1 : c 1 = 0
      · rw [hc1, map_zero, zero_mul, add_zero] at hsum_alg
        have hc0 : c 0 = 0 := (map_eq_zero (algebraMap K L)).mp hsum_alg
        fin_cases i₀
        · exact hi₀ hc0
        · exact hi₀ hc1
        · exact hi₀ hc2
      · have hγ_eq : algebraMap K L (-(c 0 / c 1)) = γ := by
          have hc1_alg : algebraMap K L (c 1) ≠ 0 :=
            fun h ↦ hc1 ((map_eq_zero (algebraMap K L)).mp h)
          rw [map_neg, map_div₀]
          apply mul_left_cancel₀ hc1_alg
          calc algebraMap K L (c 1) * -(algebraMap K L (c 0) / algebraMap K L (c 1))
              = -algebraMap K L (c 0) := by field_simp
            _ = algebraMap K L (c 1) * γ := by linear_combination -hsum_alg
        exact hγ (-(c 0 / c 1)) hγ_eq
    refine ⟨-(c 0 / c 2), -(c 1 / c 2), ?_⟩
    have hc2_alg : algebraMap K L (c 2) ≠ 0 :=
      fun h ↦ hc2_ne ((map_eq_zero (algebraMap K L)).mp h)
    rw [map_neg, map_neg, map_div₀, map_div₀]
    apply mul_left_cancel₀ hc2_alg
    calc algebraMap K L (c 2) * y
        = -(algebraMap K L (c 0) + algebraMap K L (c 1) * γ) := by linear_combination hsum_alg
      _ = algebraMap K L (c 2) *
            (-(algebraMap K L (c 0) / algebraMap K L (c 2)) +
              -(algebraMap K L (c 1) / algebraMap K L (c 2)) * γ) := by field_simp; ring
  obtain ⟨p, q, hpq⟩ := hspan_of_not_mem α hα_not (α ^ 2)
  let β : L := α - algebraMap K L (q / 2)
  have hβ_not : ∀ k : K, algebraMap K L k ≠ β := by
    intro k hk
    apply hα_not (k + q / 2)
    rw [map_add, hk]; dsimp [β]; ring
  let d : K := p + (q / 2) ^ 2
  have hβ_sq : β ^ 2 = algebraMap K L d := by
    dsimp [β, d]
    have h2 : (2 : L) ≠ 0 := two_ne_zero
    rw [map_add, map_pow, map_div₀, map_ofNat]
    calc (α - algebraMap K L q / 2) ^ 2
        = α ^ 2 - algebraMap K L q * α + (algebraMap K L q / 2) ^ 2 := by field_simp; ring
      _ = algebraMap K L p + (algebraMap K L q / 2) ^ 2 := by rw [hpq]; ring
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    rw [hd0, map_zero] at hβ_sq
    exact hβ_not 0 (by rw [map_zero, sq_eq_zero_iff.mp hβ_sq])
  exact ⟨d, hd_ne, β, hβ_sq, hspan_of_not_mem β hβ_not⟩

theorem unitsToZMod2CocycleMulHom_surjective (F : Type*) [Field F] [CharZero F] :
    Function.Surjective (unitsToZMod2CocycleMulHom F) := by
  intro c_mul
  set c : ContinuousOneCocycle (trivialZMod2ContRep F) := Multiplicative.toAdd c_mul
  have hc_hom : ∀ σ τ : Field.absoluteGaloisGroup F, c.1 (σ * τ) = c.1 σ + c.1 τ := c.2
  have hc_one : c.1 (1 : Field.absoluteGaloisGroup F) = 0 := oneCocycle_apply_one c
  by_cases hzero : c = 0
  · refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [map_one, ← show c = Multiplicative.toAdd c_mul from rfl, hzero]; rfl
  · have hex_ne : ∃ σ₀ : Field.absoluteGaloisGroup F, c.1 σ₀ ≠ 0 := by
      by_contra hall; push Not at hall; apply hzero; apply Subtype.ext; ext σ; exact hall σ
    obtain ⟨σ₀, hσ₀_ne⟩ := hex_ne
    have hσ₀_eq1 : c.1 σ₀ = 1 := (zmod2_eq_zero_or_one (c.1 σ₀)).resolve_left hσ₀_ne
    let U : Subgroup Gal(AlgebraicClosure F / F) :=
      { carrier := {σ : Gal(AlgebraicClosure F / F) | c.1 σ = 0}
        one_mem' := hc_one
        mul_mem' := fun {σ τ} hσ hτ ↦ by
          let σ' : Field.absoluteGaloisGroup F := σ
          let τ' : Field.absoluteGaloisGroup F := τ
          have h := hc_hom σ' τ'
          rw [show c.1 σ' = 0 from hσ, show c.1 τ' = 0 from hτ, add_zero] at h
          exact h
        inv_mem' := fun {σ} hσ ↦ by
          let σ' : Field.absoluteGaloisGroup F := σ
          have h := hc_hom σ' σ'⁻¹
          rw [mul_inv_cancel, hc_one, show c.1 σ' = 0 from hσ, zero_add] at h
          exact h.symm }
    have hU_open : IsOpen (U : Set Gal(AlgebraicClosure F / F)) := by
      have hpre : (U : Set Gal(AlgebraicClosure F / F)) = c.1 ⁻¹' {(0 : ZMod 2)} := rfl
      rw [hpre]; exact (isOpen_discrete {(0 : ZMod 2)}).preimage c.1.continuous
    have hU_nhds : (U : Set Gal(AlgebraicClosure F / F)) ∈ 𝓝 (1 : Gal(AlgebraicClosure F / F)) :=
      hU_open.mem_nhds U.one_mem
    rw [krullTopology_mem_nhds_one_iff F (AlgebraicClosure F)] at hU_nhds
    obtain ⟨E₀, _, hE₀_sub⟩ := hU_nhds
    let M := IntermediateField.normalClosure F E₀ (AlgebraicClosure F)
    have _ : FiniteDimensional F M := normalClosure.is_finiteDimensional F E₀ (AlgebraicClosure F)
    have _ : Normal F M := normalClosure.normal F E₀ (AlgebraicClosure F)
    have _ : IsGalois F M := IsGalois.mk
    have hM_sub : (M.fixingSubgroup : Set Gal(AlgebraicClosure F / F)) ⊆ (U : Set _) :=
      fun σ hσ ↦ hE₀_sub (fun y ↦ hσ ⟨y.1, IntermediateField.le_normalClosure E₀ y.2⟩)
    let resM : Gal(AlgebraicClosure F / F) →* Gal(M / F) := AlgEquiv.restrictNormalHom M
    have hresM_surj : Function.Surjective resM :=
      AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)
    have hker_sub : resM.ker ≤ U := by
      intro σ hσ; apply hM_sub; intro y
      have hy := AlgEquiv.restrictNormal_commutes σ M y
      change (resM σ y).1 = σ y.1 at hy
      have hres1 : resM σ = 1 := hσ
      rw [hres1] at hy; exact hy.symm
    let H : Subgroup Gal(M / F) := U.map resM
    have hmem_H_iff : ∀ σ : Gal(AlgebraicClosure F / F), resM σ ∈ H ↔ c.1 σ = 0 := by
      intro σ
      constructor
      · rintro ⟨σ', hσ'_U, hEq⟩
        have hker : σ'⁻¹ * σ ∈ resM.ker := by
          change resM (σ'⁻¹ * σ) = 1; rw [map_mul, map_inv, hEq, inv_mul_cancel]
        have hmem : σ' * (σ'⁻¹ * σ) ∈ U := U.mul_mem hσ'_U (hker_sub hker)
        rw [mul_inv_cancel_left] at hmem
        exact hmem
      · exact fun hσ0 ↦ ⟨σ, hσ0, rfl⟩
    have hH_index : H.index = 2 := by
      let τ₀ : Gal(M / F) := resM σ₀
      have hτ₀_not : τ₀ ∉ H := by rw [hmem_H_iff σ₀, hσ₀_eq1]; exact one_ne_zero
      let f_coset : Bool → Gal(M / F) ⧸ H
        | false => QuotientGroup.mk 1
        | true => QuotientGroup.mk τ₀
      have hbij : Function.Bijective f_coset := by
        refine ⟨?_, ?_⟩
        · intro b₁ b₂ hb
          cases b₁ <;> cases b₂
          · rfl
          · exfalso
            have h1 : (1 : Gal(M / F))⁻¹ * τ₀ ∈ H := QuotientGroup.eq.mp hb
            exact hτ₀_not (by simpa using h1)
          · exfalso
            have h1 : (1 : Gal(M / F))⁻¹ * τ₀ ∈ H := QuotientGroup.eq.mp hb.symm
            exact hτ₀_not (by simpa using h1)
          · rfl
        · intro q
          obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
          obtain ⟨σ, rfl⟩ := hresM_surj τ
          by_cases hσ0 : c.1 σ = 0
          · refine ⟨false, ?_⟩
            dsimp [f_coset]; rw [QuotientGroup.eq, inv_one, one_mul]
            exact (hmem_H_iff σ).mpr hσ0
          · refine ⟨true, ?_⟩
            dsimp [f_coset]
            let σ' : Field.absoluteGaloisGroup F := σ
            have hσ1 : c.1 σ' = 1 := (zmod2_eq_zero_or_one (c.1 σ')).resolve_left hσ0
            rw [QuotientGroup.eq]
            let σ₀_gal : Gal(AlgebraicClosure F / F) := σ₀
            change (resM σ₀_gal)⁻¹ * resM σ ∈ H
            rw [← map_inv, ← map_mul, hmem_H_iff (σ₀_gal⁻¹ * σ)]
            have hinv1 : c.1 σ₀⁻¹ = 1 := by
              have h := hc_hom σ₀ σ₀⁻¹
              rw [mul_inv_cancel, hc_one, hσ₀_eq1] at h
              rcases zmod2_eq_zero_or_one (c.1 σ₀⁻¹) with h0' | h1'
              · rw [h0'] at h; simp at h
              · exact h1'
            change c.1 (σ₀⁻¹ * σ') = 0
            rw [hc_hom, hinv1, hσ1]; decide
      unfold Subgroup.index
      rw [← Nat.card_congr (Equiv.ofBijective f_coset hbij)]; simp
    let L : IntermediateField F M := IntermediateField.fixedField H
    have hfin_LM : Module.finrank L M = Nat.card H := IntermediateField.finrank_fixedField_eq_card H
    have hfin_FM : Module.finrank F M = Nat.card Gal(M / F) := (IsGalois.card_aut_eq_finrank F M).symm
    have hcard_H_pos : 0 < Nat.card H := Nat.card_pos
    have hfin_FL : Module.finrank F L = 2 := by
      have hmul := Module.finrank_mul_finrank F L M
      have hind := Subgroup.index_mul_card H
      rw [hfin_LM, hfin_FM, ← hind, hH_index] at hmul
      exact Nat.mul_right_cancel hcard_H_pos hmul
    have hfix_L : L.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
    obtain ⟨d, hd_ne, β, hβ_sq, hβ_span⟩ := exists_sq_generator_of_finrank_two hfin_FL
    let b : AlgebraicClosure F := algebraMap L (AlgebraicClosure F) β
    have hb_sq : b ^ 2 = algebraMap F (AlgebraicClosure F) (Units.mk0 d hd_ne).1 := by
      change (algebraMap L (AlgebraicClosure F) β) ^ 2 = algebraMap F (AlgebraicClosure F) d
      rw [← map_pow, hβ_sq, ← IsScalarTower.algebraMap_apply F L (AlgebraicClosure F)]
    refine ⟨Units.mk0 d hd_ne, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [unitsToZMod2CocycleMulHom_eq_of_sq (Units.mk0 d hd_ne) b hb_sq]
    apply Subtype.ext; ext σ
    rw [kummerZMod2CocycleOfRoot_apply]
    have hb_fix_iff : σ.toAlgHom b = b ↔ c.1 σ = 0 := by
      rw [← hmem_H_iff σ, ← hfix_L]
      have hcomm : σ.toAlgHom b = ((resM σ) β.1 : AlgebraicClosure F) :=
        (AlgEquiv.restrictNormal_commutes σ M β.1).symm
      rw [hcomm]
      constructor
      · intro hEq
        have hβ_eq : (resM σ) β.1 = β.1 := Subtype.ext hEq
        intro y
        obtain ⟨k₁, k₂, hy⟩ := hβ_span y
        have hy_val : y.1 = algebraMap F M k₁ + algebraMap F M k₂ * β.1 := congrArg Subtype.val hy
        change (resM σ) y.1 = y.1
        rw [hy_val, map_add, map_mul, (resM σ).commutes k₁, (resM σ).commutes k₂, hβ_eq]
      · exact fun hmem ↦ congrArg Subtype.val (hmem β)
    change (if σ.toAlgHom b = b then (0 : ZMod 2) else 1) = c.1 σ
    by_cases hσ0 : c.1 σ = 0
    · rw [hσ0]; simp [hb_fix_iff.mpr hσ0]
    · have hσ1 : c.1 σ = 1 := (zmod2_eq_zero_or_one (c.1 σ)).resolve_left hσ0
      rw [hσ1]; simp [mt hb_fix_iff.mp hσ0]

/-- Canonical quadratic Kummer isomorphism `FieldSquareClass F ≃+ ContinuousOneCocycle (trivialZMod2ContRep F)`
over any characteristic-`0` field `F`. -/
def fieldSquareClassEquivZMod2Cocycle (F : Type*) [Field F] [CharZero F] :
    FieldSquareClass F ≃+ ContinuousOneCocycle (trivialZMod2ContRep F) := by
  let liftMul :
      (Fˣ ⧸ squareSubgroup F) →* Multiplicative (ContinuousOneCocycle (trivialZMod2ContRep F)) :=
    QuotientGroup.lift (squareSubgroup F) (unitsToZMod2CocycleMulHom F)
      (fun u hu ↦ (unitsToZMod2CocycleMulHom_eq_one_iff u).mpr hu)
  let hom : FieldSquareClass F →+ ContinuousOneCocycle (trivialZMod2ContRep F) :=
    { toFun := fun x ↦ Multiplicative.toAdd (liftMul x.toQuot)
      map_zero' := by rw [FieldSquareClass.toQuot_zero, map_one]; rfl
      map_add' := fun x y ↦ by rw [FieldSquareClass.toQuot_add, map_mul]; rfl }
  refine AddEquiv.ofBijective hom ⟨?_, ?_⟩
  · intro x₁ x₂ h12
    rw [← sub_eq_zero] at h12 ⊢
    rw [← map_sub] at h12
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (x₁ - x₂).toQuot
    have hu1 : unitsToZMod2CocycleMulHom F u = 1 := by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (liftMul (QuotientGroup.mk u)) = 0
      rw [hu]; exact h12
    apply FieldSquareClass.ext
    rw [FieldSquareClass.toQuot_zero, ← hu, QuotientGroup.eq_one_iff]
    exact (unitsToZMod2CocycleMulHom_eq_one_iff u).mp hu1
  · intro c
    obtain ⟨u, hu⟩ := unitsToZMod2CocycleMulHom_surjective F (Multiplicative.ofAdd c)
    refine ⟨⟨QuotientGroup.mk u⟩, ?_⟩
    change Multiplicative.toAdd (unitsToZMod2CocycleMulHom F u) = c
    rw [hu]; rfl

theorem fieldSquareClassEquivZMod2Cocycle_of_sq {F : Type*} [Field F] [CharZero F]
    {a : F} (ha : a ≠ 0) (s : AlgebraicClosure F)
    (hs : s ^ 2 = algebraMap F (AlgebraicClosure F) a) :
    fieldSquareClassEquivZMod2Cocycle F (fieldSquareClassOf F ha) =
      kummerZMod2CocycleOfRoot s
        (fun h0 ↦ ha ((map_eq_zero (algebraMap F (AlgebraicClosure F))).mp
          (by rw [← hs, h0, zero_pow two_ne_zero])))
        (fun σ ↦ by rw [hs]; exact σ.commutes a) :=
  unitsToZMod2CocycleMulHom_eq_of_sq (Units.mk0 a ha) s hs

theorem fieldSquareClassEquivZMod2Cocycle_naturality {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] (f : K →+* L) (x : FieldSquareClass K)
    (σ : Field.absoluteGaloisGroup L) :
    (fieldSquareClassEquivZMod2Cocycle L (mapFieldSquareClassHom f x)).1 σ =
      (fieldSquareClassEquivZMod2Cocycle K x).1 (Field.absoluteGaloisGroup.map f σ) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toQuot
  have hx : x = ⟨QuotientGroup.mk u⟩ := FieldSquareClass.ext hu.symm
  rw [hx]
  let r := chosenUnitSqrt u
  have hr_sq : r ^ 2 = algebraMap K (AlgebraicClosure K) u.1 := chosenUnitSqrt_sq u
  let r_L : AlgebraicClosure L := algClosureMapOfRingHom f r
  have hr_L_sq : r_L ^ 2 = algebraMap L (AlgebraicClosure L) (Units.map f.toMonoidHom u).1 := by
    dsimp [r_L]
    rw [← map_pow, hr_sq, algClosureMapOfRingHom_comm_algebraMap f u.1]
  change (Multiplicative.toAdd (unitsToZMod2CocycleMulHom L (Units.map f.toMonoidHom u))).1 σ =
    (Multiplicative.toAdd (unitsToZMod2CocycleMulHom K u)).1 (Field.absoluteGaloisGroup.map f σ)
  rw [unitsToZMod2CocycleMulHom_eq_of_sq (Units.map f.toMonoidHom u) r_L hr_L_sq,
    unitsToZMod2CocycleMulHom_eq_of_sq u r hr_sq,
    kummerZMod2CocycleOfRoot_apply, kummerZMod2CocycleOfRoot_apply]
  have hiff : σ.toAlgHom r_L = r_L ↔ (Field.absoluteGaloisGroup.map f σ).toAlgHom r = r := by
    dsimp [r_L]
    rw [← algClosureMapOfRingHom_comm_galois f σ r]
    exact (algClosureMapOfRingHom f).injective.eq_iff
  by_cases h : (Field.absoluteGaloisGroup.map f σ).toAlgHom r = r
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

end NumberFieldContinuousCohomologyAndQuadraticKummer

/-! ## Section 2: Number-Field Complete-`2`-Torsion Kummer `2`-Selmer Descent and Height Rank-Zero Criterion -/

section NumberFieldCubicTwoTorsionKummerAndSelmer

instance instCharZeroNumberFieldCompletion {K : Type} [Field K] [NumberField K]
    (pl : NumberFieldPlace K) : CharZero (numberFieldCompletion K pl) :=
  charZero_of_injective_algebraMap (algebraMap K (numberFieldCompletion K pl)).injective

theorem cubicTwoTorsionCurve_Δ {R : Type*} [CommRing R] (e₁ e₂ e₃ : R) :
    (cubicTwoTorsionCurve e₁ e₂ e₃).Δ =
      16 * (e₁ - e₂) ^ 2 * (e₂ - e₃) ^ 2 * (e₃ - e₁) ^ 2 := by
  simp only [cubicTwoTorsionCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem cubicTwoTorsionCurve_baseChange_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (e₁ e₂ e₃ : R) :
    (cubicTwoTorsionCurve e₁ e₂ e₃).baseChange S =
      cubicTwoTorsionCurve (algebraMap R S e₁) (algebraMap R S e₂) (algebraMap R S e₃) := by
  ext <;> simp [cubicTwoTorsionCurve, WeierstrassCurve.baseChange]

theorem cubicTwoTorsionCurve_isElliptic_field {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : F} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (cubicTwoTorsionCurve e₁ e₂ e₃).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, cubicTwoTorsionCurve_Δ]
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = (2 : F) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 (sub_ne_zero.mpr h₁₂)))
      (pow_ne_zero 2 (sub_ne_zero.mpr h₂₃)))
    (pow_ne_zero 2 (sub_ne_zero.mpr h₃₁))

theorem cubicTwoTorsionCurve_baseChange_isElliptic_field {K F : Type*} [Field K] [Field F]
    [Algebra K F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).baseChange F).IsElliptic := by
  rw [cubicTwoTorsionCurve_baseChange_eq]
  exact cubicTwoTorsionCurve_isElliptic_field h2
    (fun h ↦ h₁₂ ((algebraMap K F).injective h))
    (fun h ↦ h₂₃ ((algebraMap K F).injective h))
    (fun h ↦ h₃₁ ((algebraMap K F).injective h))

theorem cubicTwoTorsionCurve_equation_iff_alg {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e₁ e₂ e₃ : K) (x y : F) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Equation x y ↔
      y ^ 2 =
        (x - algebraMap K F e₁) * (x - algebraMap K F e₂) * (x - algebraMap K F e₃) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
    WeierstrassCurve.Affine.baseChange_a₃, WeierstrassCurve.Affine.baseChange_a₄,
    WeierstrassCurve.Affine.baseChange_a₆, cubicTwoTorsionCurve,
    map_zero, map_neg, map_add, map_mul]
  constructor <;> intro h <;> linear_combination h

theorem cubicTwoTorsionCurve_nonsingular_iff_alg {K F : Type*} [Field K] [Field F] [Algebra K F]
    (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) (x y : F) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x y ↔
      y ^ 2 =
        (x - algebraMap K F e₁) * (x - algebraMap K F e₂) * (x - algebraMap K F e₃) := by
  have _ : ((cubicTwoTorsionCurve e₁ e₂ e₃).baseChange F).IsElliptic :=
    cubicTwoTorsionCurve_baseChange_isElliptic_field h2 h₁₂ h₂₃ h₃₁
  have hEq : (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F =
      ((cubicTwoTorsionCurve e₁ e₂ e₃).baseChange F).toAffine := rfl
  rw [hEq, ← WeierstrassCurve.Affine.equation_iff_nonsingular, ← hEq,
    cubicTwoTorsionCurve_equation_iff_alg]

theorem cubicTwoTorsionCurve_negY_alg {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e₁ e₂ e₃ : K) (x y : F) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).negY x y = -y := by
  unfold WeierstrassCurve.Affine.negY
  simp [cubicTwoTorsionCurve]

theorem cubicTwoTorsionCurve_neg_some_alg {K F : Type*} [Field K] [Field F] [DecidableEq F]
    [Algebra K F] {e₁ e₂ e₃ : K} {x y : F}
    (h : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x y)
    (h' : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x (-y)) :
    -Point.some x y h = Point.some x (-y) h' := by
  rw [Point.neg_some]
  congr 1
  exact cubicTwoTorsionCurve_negY_alg e₁ e₂ e₃ x y

def cubicTorsionPt₁ {K F : Type*} [Field K] [Field F] [Algebra K F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point :=
  Point.some (algebraMap K F e₁) 0
    ((cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ _ _).mpr (by ring))

def cubicTorsionPt₂ {K F : Type*} [Field K] [Field F] [Algebra K F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point :=
  Point.some (algebraMap K F e₂) 0
    ((cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ _ _).mpr (by ring))

def cubicTorsionPt₃ {K F : Type*} [Field K] [Field F] [Algebra K F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point :=
  Point.some (algebraMap K F e₃) 0
    ((cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ _ _).mpr (by ring))

theorem two_nsmul_cubicTorsion_zero {K F : Type*} [Field K] [Field F] [DecidableEq F] [Algebra K F]
    {e₁ e₂ e₃ : K} {x : F}
    (h : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x 0) :
    (2 : ℕ) • Point.some x 0 h = 0 := by
  have hneg : -Point.some x 0 h = Point.some x 0 h := by
    rw [Point.neg_some, Point.some.injEq]
    exact ⟨rfl, by rw [cubicTwoTorsionCurve_negY_alg, neg_zero]⟩
  rw [two_nsmul]
  nth_rw 2 [← hneg]
  exact add_neg_cancel _

theorem cubicTorsionPt₂_add_cubicTorsionPt₁ {K F : Type*} [Field K] [Field F] [DecidableEq F]
    [Algebra K F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    cubicTorsionPt₂ (F := F) h2 h₁₂ h₂₃ h₃₁ + cubicTorsionPt₁ (F := F) h2 h₁₂ h₂₃ h₃₁ =
      cubicTorsionPt₃ (F := F) h2 h₁₂ h₂₃ h₃₁ := by
  dsimp [cubicTorsionPt₁, cubicTorsionPt₂, cubicTorsionPt₃]
  have hx_ne : algebraMap K F e₂ ≠ algebraMap K F e₁ :=
    fun h ↦ h₁₂ ((algebraMap K F).injective h).symm
  rw [Point.add_of_X_ne hx_ne]
  have hslope : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
      (algebraMap K F e₂) (algebraMap K F e₁) 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]; simp
  have haddX : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
      (algebraMap K F e₂) (algebraMap K F e₁)
      (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
        (algebraMap K F e₂) (algebraMap K F e₁) 0 0) =
      algebraMap K F e₃ := by
    rw [hslope]
    unfold WeierstrassCurve.Affine.addX
    simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
      cubicTwoTorsionCurve, map_zero, map_neg, map_add]
    ring
  rw [Point.some.injEq]
  refine ⟨haddX, ?_⟩
  unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
  rw [haddX, hslope]
  simp [cubicTwoTorsionCurve]

theorem two_nsmul_eq_zero_iff_cubic {K F : Type*} [Field K] [Field F] [DecidableEq F]
    [Algebra K F] (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) :
    (2 : ℕ) • P = 0 ↔
      P = 0 ∨ P = cubicTorsionPt₁ h2 h₁₂ h₂₃ h₃₁ ∨
        P = cubicTorsionPt₂ h2 h₁₂ h₂₃ h₃₁ ∨ P = cubicTorsionPt₃ h2 h₁₂ h₂₃ h₃₁ := by
  constructor
  · intro h2P
    rcases P with _ | ⟨x, y, h⟩
    · exact Or.inl rfl
    · have heq_neg : Point.some x y h = -Point.some x y h := by
        rw [two_nsmul] at h2P
        exact eq_neg_of_add_eq_zero_left h2P
      rw [Point.neg_some] at heq_neg
      have hy_neg : y = -y := by
        have h2' := (Point.some.inj heq_neg).2
        rwa [cubicTwoTorsionCurve_negY_alg] at h2'
      have hy0 : y = 0 := by
        have h2y : (2 : F) * y = 0 := by linear_combination hy_neg
        exact (mul_eq_zero.mp h2y).resolve_left h2
      subst hy0
      have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁ x 0).mp h
      have hprod :
          ((x - algebraMap K F e₁) * (x - algebraMap K F e₂)) * (x - algebraMap K F e₃) = 0 := by
        linear_combination -heq
      rcases mul_eq_zero.mp hprod with h12_0 | h3_0
      · rcases mul_eq_zero.mp h12_0 with h1_0 | h2_0
        · have hx1 : x = algebraMap K F e₁ := sub_eq_zero.mp h1_0
          subst hx1; exact Or.inr (Or.inl rfl)
        · have hx2 : x = algebraMap K F e₂ := sub_eq_zero.mp h2_0
          subst hx2; exact Or.inr (Or.inr (Or.inl rfl))
      · have hx3 : x = algebraMap K F e₃ := sub_eq_zero.mp h3_0
        subst hx3; exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact nsmul_zero 2
    · exact two_nsmul_cubicTorsion_zero _
    · exact two_nsmul_cubicTorsion_zero _
    · exact two_nsmul_cubicTorsion_zero _

def cubicZMod2ToPoint {K F : Type*} [Field K] [Field F] [DecidableEq F] [Algebra K F]
    (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (ZMod 2 × ZMod 2) →+ ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point where
  toFun c :=
    c.1.val • cubicTorsionPt₂ (F := F) h2 h₁₂ h₂₃ h₃₁ +
      c.2.val • cubicTorsionPt₁ (F := F) h2 h₁₂ h₂₃ h₃₁
  map_zero' := by simp [ZMod.val_zero]
  map_add' c d := by
    have hT₁ : (2 : ℕ) • cubicTorsionPt₁ (F := F) h2 h₁₂ h₂₃ h₃₁ = 0 :=
      two_nsmul_cubicTorsion_zero _
    have hT₂ : (2 : ℕ) • cubicTorsionPt₂ (F := F) h2 h₁₂ h₂₃ h₃₁ = 0 :=
      two_nsmul_cubicTorsion_zero _
    have hzmod_smul : ∀ {P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point},
        (2 : ℕ) • P = 0 → ∀ a b : ZMod 2, (a + b).val • P = a.val • P + b.val • P := by
      intro P h2P a b
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl
      · simp [hv0]
      · simp [hv0, hv1]
      · simp [hv0, hv1]
      · rw [h11, hv0, hv1, zero_nsmul, one_nsmul, ← two_nsmul, h2P]
    dsimp
    rw [hzmod_smul hT₂ c.1 d.1, hzmod_smul hT₁ c.2 d.2]
    abel

theorem cubicZMod2ToPoint_00 {K F : Type*} [Field K] [Field F] [DecidableEq F] [Algebra K F]
    (h2 : (2 : F) ≠ 0) {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    cubicZMod2ToPoint (F := F) h2 h₁₂ h₂₃ h₃₁ (0, 0) = 0 := map_zero _

theorem cubicZMod2ToPoint_01 {K F : Type*} [Field K] [Field F] [DecidableEq F] [Algebra K F]
    (h2 : (2 : F) ≠ 0) {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    cubicZMod2ToPoint (F := F) h2 h₁₂ h₂₃ h₃₁ (0, 1) = cubicTorsionPt₁ h2 h₁₂ h₂₃ h₃₁ := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  dsimp [cubicZMod2ToPoint]; rw [hv0, hv1, zero_nsmul, one_nsmul, zero_add]

theorem cubicZMod2ToPoint_10 {K F : Type*} [Field K] [Field F] [DecidableEq F] [Algebra K F]
    (h2 : (2 : F) ≠ 0) {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    cubicZMod2ToPoint (F := F) h2 h₁₂ h₂₃ h₃₁ (1, 0) = cubicTorsionPt₂ h2 h₁₂ h₂₃ h₃₁ := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  dsimp [cubicZMod2ToPoint]; rw [hv0, hv1, zero_nsmul, one_nsmul, add_zero]

theorem cubicZMod2ToPoint_11 {K F : Type*} [Field K] [Field F] [DecidableEq F] [Algebra K F]
    (h2 : (2 : F) ≠ 0) {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    cubicZMod2ToPoint (F := F) h2 h₁₂ h₂₃ h₃₁ (1, 1) = cubicTorsionPt₃ h2 h₁₂ h₂₃ h₃₁ := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  dsimp [cubicZMod2ToPoint]; rw [hv1, one_nsmul, one_nsmul]
  exact cubicTorsionPt₂_add_cubicTorsionPt₁ h2 h₁₂ h₂₃ h₃₁

theorem two_nsmul_zmod2_pair (c : ZMod 2 × ZMod 2) : (2 : ℕ) • c = 0 := by
  revert c; decide

def cubicHalvingX {F : Type*} [Field F] (x s₁ s₂ s₃ : F) : F :=
  x + s₁ * s₂ + s₂ * s₃ + s₃ * s₁

def cubicHalvingY {F : Type*} [Field F] (s₁ s₂ s₃ : F) : F :=
  (s₁ + s₂) * (s₂ + s₃) * (s₃ + s₁)

theorem cubicHalvingY_ne_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x s₁ s₂ s₃ : F}
    (hs₁ : s₁ ^ 2 = x - algebraMap K F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap K F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap K F e₃) :
    cubicHalvingY s₁ s₂ s₃ ≠ 0 := by
  have h12_ne : s₁ + s₂ ≠ 0 := fun h0 ↦ by
    have hs1_neg : s₁ = -s₂ := eq_neg_of_add_eq_zero_left h0
    have hsq : s₁ ^ 2 = s₂ ^ 2 := by rw [hs1_neg, neg_sq]
    rw [hs₁, hs₂] at hsq
    exact h₁₂ ((algebraMap K F).injective (by linear_combination -hsq))
  have h23_ne : s₂ + s₃ ≠ 0 := fun h0 ↦ by
    have hs2_neg : s₂ = -s₃ := eq_neg_of_add_eq_zero_left h0
    have hsq : s₂ ^ 2 = s₃ ^ 2 := by rw [hs2_neg, neg_sq]
    rw [hs₂, hs₃] at hsq
    exact h₂₃ ((algebraMap K F).injective (by linear_combination -hsq))
  have h31_ne : s₃ + s₁ ≠ 0 := fun h0 ↦ by
    have hs3_neg : s₃ = -s₁ := eq_neg_of_add_eq_zero_left h0
    have hsq : s₃ ^ 2 = s₁ ^ 2 := by rw [hs3_neg, neg_sq]
    rw [hs₃, hs₁] at hsq
    exact h₃₁ ((algebraMap K F).injective (by linear_combination -hsq))
  exact mul_ne_zero (mul_ne_zero h12_ne h23_ne) h31_ne

theorem cubicHalving_nonsingular {K F : Type*} [Field K] [Field F] [Algebra K F]
    (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x s₁ s₂ s₃ : F}
    (hs₁ : s₁ ^ 2 = x - algebraMap K F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap K F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap K F e₃) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular
      (cubicHalvingX x s₁ s₂ s₃) (cubicHalvingY s₁ s₂ s₃) := by
  rw [cubicTwoTorsionCurve_nonsingular_iff_alg h2 h₁₂ h₂₃ h₃₁]
  have he1 : algebraMap K F e₁ = x - s₁ ^ 2 := by linear_combination hs₁
  have he2 : algebraMap K F e₂ = x - s₂ ^ 2 := by linear_combination hs₂
  have he3 : algebraMap K F e₃ = x - s₃ ^ 2 := by linear_combination hs₃
  rw [he1, he2, he3]
  unfold cubicHalvingX cubicHalvingY
  ring

def cubicHalvingPt {K F : Type*} [Field K] [Field F] [Algebra K F]
    (h2 : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x s₁ s₂ s₃ : F}
    (hs₁ : s₁ ^ 2 = x - algebraMap K F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap K F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap K F e₃) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point :=
  Point.some (cubicHalvingX x s₁ s₂ s₃) (cubicHalvingY s₁ s₂ s₃)
    (cubicHalving_nonsingular h2 h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃)

/-- Universal polynomial halving duplication law `2 • cubicHalvingPt = (x, y)` over any `K`-algebra
field `F` with `(2 : F) ≠ 0`. -/
theorem two_nsmul_cubicHalvingPt {K F : Type*} [Field K] [Field F] [DecidableEq F] [Algebra K F]
    (h2_ne : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x y s₁ s₂ s₃ : F}
    (hxy : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x y)
    (hs₁ : s₁ ^ 2 = x - algebraMap K F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap K F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap K F e₃)
    (hy : s₁ * s₂ * s₃ = y) :
    (2 : ℕ) • cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ = Point.some x y hxy := by
  dsimp [cubicHalvingPt]
  set u := cubicHalvingX x s₁ s₂ s₃
  set v := cubicHalvingY s₁ s₂ s₃
  have hv_ne : v ≠ 0 := cubicHalvingY_ne_zero h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃
  have hy_ne_negY :
      v ≠ ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).negY u v := by
    rw [cubicTwoTorsionCurve_negY_alg]
    intro h
    have h2v : (2 : F) * v = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2v).elim h2_ne hv_ne
  rw [two_nsmul, Point.add_of_Y_ne (hy := hy_ne_negY), Point.some.injEq]
  have hslope :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope u u v v =
        (3 * u ^ 2 + 2 * algebraMap K F (-(e₁ + e₂ + e₃)) * u +
          algebraMap K F (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) / (2 * v) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_negY, cubicTwoTorsionCurve_negY_alg]
    simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
      WeierstrassCurve.Affine.baseChange_a₄, cubicTwoTorsionCurve,
      map_zero, map_add, map_mul, map_neg]
    congr 1 <;> ring
  have he1 : algebraMap K F e₁ = x - s₁ ^ 2 := by linear_combination hs₁
  have he2 : algebraMap K F e₂ = x - s₂ ^ 2 := by linear_combination hs₂
  have he3 : algebraMap K F e₃ = x - s₃ ^ 2 := by linear_combination hs₃
  have ha2_eq : algebraMap K F (-(e₁ + e₂ + e₃)) =
      -((x - s₁ ^ 2) + (x - s₂ ^ 2) + (x - s₃ ^ 2)) := by
    rw [map_neg, map_add, map_add, he1, he2, he3]
  have ha4_eq : algebraMap K F (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) =
      (x - s₁ ^ 2) * (x - s₂ ^ 2) + (x - s₂ ^ 2) * (x - s₃ ^ 2) +
        (x - s₃ ^ 2) * (x - s₁ ^ 2) := by
    rw [map_add, map_add, map_mul, map_mul, map_mul, he1, he2, he3]
  have haddX :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX u u
        (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope u u v v) = x := by
    rw [hslope]
    unfold WeierstrassCurve.Affine.addX
    simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
      cubicTwoTorsionCurve, map_zero, zero_mul, add_zero]
    rw [ha2_eq, ha4_eq]
    have hv_def : v = (s₁ + s₂) * (s₂ + s₃) * (s₃ + s₁) := rfl
    have hu_def : u = x + s₁ * s₂ + s₂ * s₃ + s₃ * s₁ := rfl
    field_simp [hv_ne, h2_ne]
    rw [hv_def, hu_def]
    ring
  refine ⟨haddX, ?_⟩
  change ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addY u u v
      (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope u u v v) = y
  unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
  rw [haddX, hslope]
  simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃,
    cubicTwoTorsionCurve, map_zero, zero_mul, sub_zero]
  rw [ha2_eq, ha4_eq, ← hy]
  field_simp [hv_ne, h2_ne]
  dsimp only [u, v, cubicHalvingX, cubicHalvingY]
  ring

theorem cubicHalvingPt_sign_sub {K F : Type*} [Field K] [Field F] [DecidableEq F] [Algebra K F]
    (h2_ne : (2 : F) ≠ 0)
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x y s₁ s₂ s₃ : F}
    (hxy : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x y)
    (hs₁ : s₁ ^ 2 = x - algebraMap K F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap K F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap K F e₃)
    (hy : s₁ * s₂ * s₃ = y)
    (c₁ c₂ : ZMod 2) :
    let ε₁ : F := (-1 : F) ^ c₁.val
    let ε₂ : F := (-1 : F) ^ c₂.val
    let ε₃ : F := ε₁ * ε₂
    have ht₁ : (ε₁ * s₁) ^ 2 = x - algebraMap K F e₁ := by
      dsimp [ε₁]; rw [mul_pow, ← pow_mul, mul_comm c₁.val 2, pow_mul, neg_one_sq, one_pow, one_mul, hs₁]
    have ht₂ : (ε₂ * s₂) ^ 2 = x - algebraMap K F e₂ := by
      dsimp [ε₂]; rw [mul_pow, ← pow_mul, mul_comm c₂.val 2, pow_mul, neg_one_sq, one_pow, one_mul, hs₂]
    have ht₃ : (ε₃ * s₃) ^ 2 = x - algebraMap K F e₃ := by
      dsimp [ε₃, ε₁, ε₂]
      have hε1 : ((-1 : F) ^ c₁.val) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm c₁.val 2, pow_mul, neg_one_sq, one_pow]
      have hε2 : ((-1 : F) ^ c₂.val) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm c₂.val 2, pow_mul, neg_one_sq, one_pow]
      calc (((-1 : F) ^ c₁.val * (-1 : F) ^ c₂.val) * s₃) ^ 2
          = ((-1 : F) ^ c₁.val) ^ 2 * ((-1 : F) ^ c₂.val) ^ 2 * s₃ ^ 2 := by ring
        _ = x - algebraMap K F e₃ := by rw [hε1, hε2, one_mul, one_mul, hs₃]
    cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ - cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ =
      cubicZMod2ToPoint (F := F) h2_ne h₁₂ h₂₃ h₃₁ (c₁, c₂) := by
  intro ε₁ ε₂ ε₃ ht₁ ht₂ ht₃
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have he1 : algebraMap K F e₁ = x - s₁ ^ 2 := by linear_combination hs₁
  have he2 : algebraMap K F e₂ = x - s₂ ^ 2 := by linear_combination hs₂
  have he3 : algebraMap K F e₃ = x - s₃ ^ 2 := by linear_combination hs₃
  have ha2_eq : algebraMap K F (-(e₁ + e₂ + e₃)) =
      -((x - s₁ ^ 2) + (x - s₂ ^ 2) + (x - s₃ ^ 2)) := by
    rw [map_neg, map_add, map_add, he1, he2, he3]
  have hv_ne : cubicHalvingY s₁ s₂ s₃ ≠ 0 := cubicHalvingY_ne_zero h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃
  have h12_ne : s₁ + s₂ ≠ 0 := fun h ↦ hv_ne (by unfold cubicHalvingY; rw [h]; ring)
  have h23_ne : s₂ + s₃ ≠ 0 := fun h ↦ hv_ne (by unfold cubicHalvingY; rw [h]; ring)
  have h31_ne : s₃ + s₁ ≠ 0 := fun h ↦ hv_ne (by unfold cubicHalvingY; rw [h]; ring)
  have hns_negQ : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular
      (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) := by
    rw [cubicTwoTorsionCurve_nonsingular_iff_alg h2_ne h₁₂ h₂₃ h₃₁, neg_sq]
    exact (cubicTwoTorsionCurve_nonsingular_iff_alg h2_ne h₁₂ h₂₃ h₃₁ _ _).mp
      (cubicHalving_nonsingular h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃)
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
  · have hEq : cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ =
        cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ := by
      dsimp [cubicHalvingPt, ε₁, ε₂, ε₃]
      rw [Point.some.injEq]
      simp [hv0, cubicHalvingX, cubicHalvingY]
    rw [hEq, sub_self, cubicZMod2ToPoint_00]
  · have hneg_Q : -cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ =
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ :=
      cubicTwoTorsionCurve_neg_some_alg _ hns_negQ
    rw [cubicZMod2ToPoint_01]
    by_cases hs₁0 : s₁ = 0
    · have hQ_neg : cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ =
          -cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ := by
        rw [hneg_Q]; dsimp [cubicHalvingPt]; rw [Point.some.injEq]; dsimp [ε₁, ε₂, ε₃]
        simp only [hv0, hv1, pow_zero, pow_one, one_mul, neg_one_mul, cubicHalvingX,
          cubicHalvingY, hs₁0]
        constructor <;> ring
      rw [hQ_neg, sub_eq_add_neg, ← neg_add, ← two_nsmul,
        two_nsmul_cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hs₃ hy, Point.neg_some]
      dsimp [cubicTorsionPt₁]; rw [Point.some.injEq]
      have hx1 : x = algebraMap K F e₁ := by rw [he1, hs₁0]; ring
      have hy0 : y = 0 := by rw [← hy, hs₁0]; ring
      refine ⟨hx1, ?_⟩
      simp [cubicTwoTorsionCurve, hy0]
    · rw [sub_eq_add_neg, hneg_Q]
      change Point.some (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
          (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃)) _ +
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ = _
      have hu_diff :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) - cubicHalvingX x s₁ s₂ s₃ =
            -(2 * s₁ * (s₂ + s₃)) := by
        dsimp [ε₁, ε₂, ε₃, cubicHalvingX]; rw [hv0, hv1, pow_zero, pow_one]; ring
      have hu_ne :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) ≠ cubicHalvingX x s₁ s₂ s₃ := fun hEq ↦
        mul_ne_zero (mul_ne_zero h2_ne hs₁0) h23_ne
          (neg_eq_zero.mp (by rw [← hu_diff, hEq, sub_self]))
      rw [Point.add_of_X_ne hu_ne,
        show cubicTorsionPt₁ h2_ne h₁₂ h₂₃ h₃₁ = Point.some _ _ _ from rfl, Point.some.injEq]
      have hslope_eq :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (-cubicHalvingY s₁ s₂ s₃) = -(s₂ + s₃) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hu_ne, hu_diff]
        dsimp [ε₁, ε₂, ε₃, cubicHalvingY]; rw [hv0, hv1, pow_zero, pow_one]
        field_simp [h2_ne, hs₁0, h23_ne]; ring
      have haddX :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
              (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (cubicHalvingX x s₁ s₂ s₃)
              (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (-cubicHalvingY s₁ s₂ s₃)) = algebraMap K F e₁ := by
        rw [hslope_eq]; unfold WeierstrassCurve.Affine.addX
        simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
          cubicTwoTorsionCurve, map_zero, zero_mul, add_zero]
        rw [ha2_eq, he1]; dsimp [ε₁, ε₂, ε₃, cubicHalvingX]; rw [hv0, hv1, pow_zero, pow_one]; ring
      refine ⟨haddX, ?_⟩
      unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
      rw [haddX, hslope_eq, he1]
      simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃,
        cubicTwoTorsionCurve, map_zero, zero_mul, sub_zero]
      dsimp [ε₁, ε₂, ε₃, cubicHalvingX, cubicHalvingY]; rw [hv0, hv1, pow_zero, pow_one]; ring
  · have hneg_Q : -cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ =
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ :=
      cubicTwoTorsionCurve_neg_some_alg _ hns_negQ
    rw [cubicZMod2ToPoint_10]
    by_cases hs₂0 : s₂ = 0
    · have hQ_neg : cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ =
          -cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ := by
        rw [hneg_Q]; dsimp [cubicHalvingPt]; rw [Point.some.injEq]; dsimp [ε₁, ε₂, ε₃]
        simp only [hv0, hv1, pow_zero, pow_one, one_mul, neg_one_mul, cubicHalvingX,
          cubicHalvingY, hs₂0]
        constructor <;> ring
      rw [hQ_neg, sub_eq_add_neg, ← neg_add, ← two_nsmul,
        two_nsmul_cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hs₃ hy, Point.neg_some]
      dsimp [cubicTorsionPt₂]; rw [Point.some.injEq]
      have hx2 : x = algebraMap K F e₂ := by rw [he2, hs₂0]; ring
      have hy0 : y = 0 := by rw [← hy, hs₂0]; ring
      refine ⟨hx2, ?_⟩
      simp [cubicTwoTorsionCurve, hy0]
    · rw [sub_eq_add_neg, hneg_Q]
      change Point.some (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
          (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃)) _ +
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ = _
      have hu_diff :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) - cubicHalvingX x s₁ s₂ s₃ =
            -(2 * s₂ * (s₃ + s₁)) := by
        dsimp [ε₁, ε₂, ε₃, cubicHalvingX]; rw [hv0, hv1, pow_zero, pow_one]; ring
      have hu_ne :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) ≠ cubicHalvingX x s₁ s₂ s₃ := fun hEq ↦
        mul_ne_zero (mul_ne_zero h2_ne hs₂0) h31_ne
          (neg_eq_zero.mp (by rw [← hu_diff, hEq, sub_self]))
      rw [Point.add_of_X_ne hu_ne,
        show cubicTorsionPt₂ h2_ne h₁₂ h₂₃ h₃₁ = Point.some _ _ _ from rfl, Point.some.injEq]
      have hslope_eq :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (-cubicHalvingY s₁ s₂ s₃) = -(s₃ + s₁) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hu_ne, hu_diff]
        dsimp [ε₁, ε₂, ε₃, cubicHalvingY]; rw [hv0, hv1, pow_zero, pow_one]
        field_simp [h2_ne, hs₂0, h31_ne]; ring
      have haddX :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
              (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (cubicHalvingX x s₁ s₂ s₃)
              (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (-cubicHalvingY s₁ s₂ s₃)) = algebraMap K F e₂ := by
        rw [hslope_eq]; unfold WeierstrassCurve.Affine.addX
        simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
          cubicTwoTorsionCurve, map_zero, zero_mul, add_zero]
        rw [ha2_eq, he2]; dsimp [ε₁, ε₂, ε₃, cubicHalvingX]; rw [hv0, hv1, pow_zero, pow_one]; ring
      refine ⟨haddX, ?_⟩
      unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
      rw [haddX, hslope_eq, he2]
      simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃,
        cubicTwoTorsionCurve, map_zero, zero_mul, sub_zero]
      dsimp [ε₁, ε₂, ε₃, cubicHalvingX, cubicHalvingY]; rw [hv0, hv1, pow_zero, pow_one]; ring
  · have hneg_Q : -cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ =
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ :=
      cubicTwoTorsionCurve_neg_some_alg _ hns_negQ
    rw [cubicZMod2ToPoint_11]
    by_cases hs₃0 : s₃ = 0
    · have hQ_neg : cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ =
          -cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ := by
        rw [hneg_Q]; dsimp [cubicHalvingPt]; rw [Point.some.injEq]; dsimp [ε₁, ε₂, ε₃]
        simp only [hv1, pow_one, neg_mul, one_mul, neg_neg, cubicHalvingX,
          cubicHalvingY, hs₃0]
        constructor <;> ring
      rw [hQ_neg, sub_eq_add_neg, ← neg_add, ← two_nsmul,
        two_nsmul_cubicHalvingPt h2_ne h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hs₃ hy, Point.neg_some]
      dsimp [cubicTorsionPt₃]; rw [Point.some.injEq]
      have hx3 : x = algebraMap K F e₃ := by rw [he3, hs₃0]; ring
      have hy0 : y = 0 := by rw [← hy, hs₃0]; ring
      refine ⟨hx3, ?_⟩
      simp [cubicTwoTorsionCurve, hy0]
    · rw [sub_eq_add_neg, hneg_Q]
      change Point.some (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
          (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃)) _ +
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ = _
      have hu_diff :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) - cubicHalvingX x s₁ s₂ s₃ =
            -(2 * s₃ * (s₁ + s₂)) := by
        dsimp [ε₁, ε₂, ε₃, cubicHalvingX]; rw [hv1, pow_one]; ring
      have hu_ne :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) ≠ cubicHalvingX x s₁ s₂ s₃ := fun hEq ↦
        mul_ne_zero (mul_ne_zero h2_ne hs₃0) h12_ne
          (neg_eq_zero.mp (by rw [← hu_diff, hEq, sub_self]))
      rw [Point.add_of_X_ne hu_ne,
        show cubicTorsionPt₃ h2_ne h₁₂ h₂₃ h₃₁ = Point.some _ _ _ from rfl, Point.some.injEq]
      have hslope_eq :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (-cubicHalvingY s₁ s₂ s₃) = -(s₁ + s₂) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hu_ne, hu_diff]
        dsimp [ε₁, ε₂, ε₃, cubicHalvingY]; rw [hv1, pow_one]
        field_simp [h2_ne, hs₃0, h12_ne]; ring
      have haddX :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
              (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (cubicHalvingX x s₁ s₂ s₃)
              (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (-cubicHalvingY s₁ s₂ s₃)) = algebraMap K F e₃ := by
        rw [hslope_eq]; unfold WeierstrassCurve.Affine.addX
        simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
          cubicTwoTorsionCurve, map_zero, zero_mul, add_zero]
        rw [ha2_eq, he3]; dsimp [ε₁, ε₂, ε₃, cubicHalvingX]; rw [hv1, pow_one]; ring
      refine ⟨haddX, ?_⟩
      unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
      rw [haddX, hslope_eq, he3]
      simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃,
        cubicTwoTorsionCurve, map_zero, zero_mul, sub_zero]
      dsimp [ε₁, ε₂, ε₃, cubicHalvingX, cubicHalvingY]; rw [hv1, pow_one]; ring

/-- Direct 15-line algebraic surjectivity of `[2]` on `NumberFieldEllipticAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃)`
over any characteristic-`0` field `K`. -/
theorem nsmul_two_surjective_cubicAlgPoints {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    Function.Surjective
      (fun P : NumberFieldEllipticAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃) ↦ (2 : ℕ) • P) := by
  intro P
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨0, nsmul_zero 2⟩
  · obtain ⟨s₁, hs₁_mul⟩ := IsAlgClosed.isSquare (x - algebraMap K (AlgebraicClosure K) e₁)
    obtain ⟨s₂, hs₂_mul⟩ := IsAlgClosed.isSquare (x - algebraMap K (AlgebraicClosure K) e₂)
    obtain ⟨t₃, ht₃_mul⟩ := IsAlgClosed.isSquare (x - algebraMap K (AlgebraicClosure K) e₃)
    have hs₁ : s₁ ^ 2 = x - algebraMap K (AlgebraicClosure K) e₁ := by rw [sq]; exact hs₁_mul.symm
    have hs₂ : s₂ ^ 2 = x - algebraMap K (AlgebraicClosure K) e₂ := by rw [sq]; exact hs₂_mul.symm
    have ht₃ : t₃ ^ 2 = x - algebraMap K (AlgebraicClosure K) e₃ := by rw [sq]; exact ht₃_mul.symm
    have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg (two_ne_zero (α := AlgebraicClosure K))
      h₁₂ h₂₃ h₃₁ x y).mp hxy
    have hprod_sq : (s₁ * s₂ * t₃) ^ 2 = y ^ 2 := by
      rw [mul_pow, mul_pow, hs₁, hs₂, ht₃, heq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hpos | hneg
    · exact ⟨cubicHalvingPt two_ne_zero h₁₂ h₂₃ h₃₁ hs₁ hs₂ ht₃,
        two_nsmul_cubicHalvingPt two_ne_zero h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ ht₃ hpos⟩
    · have hm_t₃ : (-t₃) ^ 2 = x - algebraMap K (AlgebraicClosure K) e₃ := by rw [neg_sq]; exact ht₃
      have hm_prod : s₁ * s₂ * (-t₃) = y := by linear_combination -hneg
      exact ⟨cubicHalvingPt two_ne_zero h₁₂ h₂₃ h₃₁ hs₁ hs₂ hm_t₃,
        two_nsmul_cubicHalvingPt two_ne_zero h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hm_t₃ hm_prod⟩

theorem hasOpenStabilizers_numberFieldEllipticContRep {K : Type} [Field K]
    (W : WeierstrassCurve K) :
    HasOpenStabilizers (numberFieldEllipticContRep W) := by
  intro P
  rcases P with _ | ⟨x, y, h⟩
  · change IsOpen {σ : Field.absoluteGaloisGroup K | numberFieldEllipticContRep W σ 0 = 0}
    have huniv : {σ : Field.absoluteGaloisGroup K | numberFieldEllipticContRep W σ 0 = 0} =
        Set.univ := by ext σ; simp
    rw [huniv]; exact isOpen_univ
  · change IsOpen {σ : Field.absoluteGaloisGroup K |
      numberFieldEllipticContRep W σ (Point.some x y h) = Point.some x y h}
    have hinter :
        {σ : Field.absoluteGaloisGroup K |
          numberFieldEllipticContRep W σ (Point.some x y h) = Point.some x y h} =
        {σ : Field.absoluteGaloisGroup K | σ.toAlgHom x = x} ∩
          {σ : Field.absoluteGaloisGroup K | σ.toAlgHom y = y} := by
      ext σ
      change Point.map σ.toAlgHom (Point.some x y h) = Point.some x y h ↔ _
      rw [Point.map_some, Point.some.injEq]
      rfl
    rw [hinter]
    exact (isOpen_galois_fix_singleton x).inter (isOpen_galois_fix_singleton y)

def fieldBaseChangePointEquiv {K : Type*} [Field K] (W : WeierstrassCurve K) :
    W.toAffine.Point ≃+ (W.toAffine.baseChange K).Point := by
  have hEq : W.toAffine = W.toAffine.baseChange K := by ext <;> simp
  exact hEq ▸ AddEquiv.refl _

def numberFieldEllipticAlgInvariantsEquiv {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve K) :
    W.toAffine.Point ≃+ (numberFieldEllipticContRep W).invariants := by
  let ι : K →ₐ[K] AlgebraicClosure K := Algebra.ofId K (AlgebraicClosure K)
  have hmem : ∀ P : (W.toAffine.baseChange K).Point,
      Point.map (W' := W.toAffine) ι P ∈ (numberFieldEllipticContRep W).invariants := by
    intro P σ
    let τ : Gal(AlgebraicClosure K / K) := σ
    change Point.map (W' := W.toAffine) τ.toAlgHom (Point.map (W' := W.toAffine) ι P) =
      Point.map (W' := W.toAffine) ι P
    rcases P with _ | ⟨x, y, _⟩
    · rfl
    · rw [Point.map_some, Point.map_some, Point.some.injEq]
      exact ⟨τ.commutes x, τ.commutes y⟩
  let toInv : (W.toAffine.baseChange K).Point →+ (numberFieldEllipticContRep W).invariants :=
    { toFun := fun P ↦ ⟨Point.map (W' := W.toAffine) ι P, hmem P⟩
      map_zero' := Subtype.ext (map_zero (Point.map (W' := W.toAffine) ι))
      map_add' := fun P Q ↦ Subtype.ext (map_add (Point.map (W' := W.toAffine) ι) P Q) }
  refine (fieldBaseChangePointEquiv W).trans (AddEquiv.ofBijective toInv ⟨?_, ?_⟩)
  · intro P Q hPQ
    exact Point.map_injective ι (congrArg Subtype.val hPQ)
  · rintro ⟨P, hP⟩
    rcases P with _ | ⟨x, y, h⟩
    · exact ⟨0, Subtype.ext (map_zero (Point.map (W' := W.toAffine) ι))⟩
    · have hx_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom x = x := fun σ ↦ by
        have hσ : Point.map σ.toAlgHom (Point.some x y h) = Point.some x y h := hP σ
        rw [Point.map_some, Point.some.injEq] at hσ; exact hσ.1
      have hy_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom y = y := fun σ ↦ by
        have hσ : Point.map σ.toAlgHom (Point.some x y h) = Point.some x y h := hP σ
        rw [Point.map_some, Point.some.injEq] at hσ; exact hσ.2
      obtain ⟨qx, hqx⟩ := mem_range_algebraMap_of_galois_fixed x hx_fix
      obtain ⟨qy, hqy⟩ := mem_range_algebraMap_of_galois_fixed y hy_fix
      have hns_q : (W.toAffine.baseChange K).Nonsingular qx qy := by
        refine (W.toAffine.baseChange_nonsingular ι.injective qx qy).mp ?_
        change (W.toAffine.baseChange (AlgebraicClosure K)).Nonsingular (ι qx) (ι qy)
        rwa [show ι qx = x from hqx, show ι qy = y from hqy]
      refine ⟨Point.some qx qy hns_q, Subtype.ext ?_⟩
      change Point.map (W' := W.toAffine) ι (Point.some qx qy hns_q) = Point.some x y h
      rw [Point.map_some, Point.some.injEq]
      exact ⟨hqx, hqy⟩

/-- Discrete `m`-torsion carrier `W[m](K̄) ≤ NumberFieldEllipticAlgPoints W`. -/
def NumberFieldTorsionAlgPoints {K : Type} [Field K] (W : WeierstrassCurve K) (m : ℕ) : Type :=
  nsmulTorsionSubgroup (NumberFieldEllipticAlgPoints W) m

instance instAddCommGroupNumberFieldTorsionAlgPoints {K : Type} [Field K]
    (W : WeierstrassCurve K) (m : ℕ) :
    AddCommGroup (NumberFieldTorsionAlgPoints W m) := by
  dsimp [NumberFieldTorsionAlgPoints]; infer_instance

instance instTopSpaceNumberFieldTorsionAlgPoints {K : Type} [Field K]
    (W : WeierstrassCurve K) (m : ℕ) :
    TopologicalSpace (NumberFieldTorsionAlgPoints W m) := ⊥

instance instDiscreteNumberFieldTorsionAlgPoints {K : Type} [Field K]
    (W : WeierstrassCurve K) (m : ℕ) :
    DiscreteTopology (NumberFieldTorsionAlgPoints W m) := ⟨rfl⟩

instance instIsTopAddGroupNumberFieldTorsionAlgPoints {K : Type} [Field K]
    (W : WeierstrassCurve K) (m : ℕ) :
    IsTopologicalAddGroup (NumberFieldTorsionAlgPoints W m) := by
  have : DiscreteTopology (NumberFieldTorsionAlgPoints W m × NumberFieldTorsionAlgPoints W m) :=
    inferInstance
  exact { continuous_add := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology }

def numberFieldTorsionGaloisCLM {K : Type} [Field K] (W : WeierstrassCurve K) (m : ℕ)
    (σ : Field.absoluteGaloisGroup K) :
    NumberFieldTorsionAlgPoints W m →L[ℤ] NumberFieldTorsionAlgPoints W m where
  toLinearMap :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun P ↦
          ⟨numberFieldEllipticContRep W σ P.1, by
            show m • numberFieldEllipticContRep W σ P.1 = 0
            have hP2 : m • P.1 = 0 := P.2
            rw [← map_nsmul, hP2, map_zero]⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1) }
  cont := continuous_of_discreteTopology

def numberFieldTorsionContRep {K : Type} [Field K] (W : WeierstrassCurve K) (m : ℕ) :
    ContRepresentation ℤ (Field.absoluteGaloisGroup K) (NumberFieldTorsionAlgPoints W m) where
  toMonoidHom :=
    { toFun := numberFieldTorsionGaloisCLM W m
      map_one' := by
        ext P; apply Subtype.ext
        change numberFieldEllipticContRep W 1 P.1 = P.1
        rw [map_one]; rfl
      map_mul' := fun σ τ ↦ by
        ext P; apply Subtype.ext
        change numberFieldEllipticContRep W (σ * τ) P.1 =
          numberFieldEllipticContRep W σ (numberFieldEllipticContRep W τ P.1)
        rw [map_mul]; rfl }

abbrev numberFieldTorsionTopRep {K : Type} [Field K] (W : WeierstrassCurve K) (m : ℕ) :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  TopRep.of (numberFieldTorsionContRep W m)

theorem hasOpenStabilizers_numberFieldTorsionContRep {K : Type} [Field K]
    (W : WeierstrassCurve K) (m : ℕ) :
    HasOpenStabilizers (numberFieldTorsionContRep W m) := by
  intro P
  have hEq : (repStabilizerSubgroup (numberFieldTorsionContRep W m) P :
      Set (Field.absoluteGaloisGroup K)) =
      (repStabilizerSubgroup (numberFieldEllipticContRep W) P.1 :
        Set (Field.absoluteGaloisGroup K)) := by
    ext σ; exact Subtype.ext_iff
  change IsOpen (repStabilizerSubgroup (numberFieldTorsionContRep W m) P :
    Set (Field.absoluteGaloisGroup K))
  rw [hEq]
  exact hasOpenStabilizers_numberFieldEllipticContRep W P.1

def numberFieldTorsionInclTopRep {K : Type} [Field K] (W : WeierstrassCurve K) (m : ℕ) :
    numberFieldTorsionTopRep W m ⟶ numberFieldEllipticTopRep W :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := (nsmulTorsionSubgroup (NumberFieldEllipticAlgPoints W) m).subtype.toIntLinearMap
          cont := continuous_of_discreteTopology }
      isIntertwining' := fun _ ↦ by ext _; rfl }

theorem numberFieldTorsionInclTopRep_inj {K : Type} [Field K] (W : WeierstrassCurve K) (m : ℕ) :
    Function.Injective (numberFieldTorsionInclTopRep W m).hom :=
  fun _ _ h ↦ Subtype.ext h

theorem numberFieldTorsionInclTopRep_range_iff {K : Type} [Field K] (W : WeierstrassCurve K)
    (m : ℕ) (v : NumberFieldEllipticAlgPoints W) :
    (∃ t : NumberFieldTorsionAlgPoints W m, (numberFieldTorsionInclTopRep W m).hom t = v) ↔
      m • v = 0 :=
  ⟨fun ⟨t, ht⟩ ↦ ht ▸ t.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩

/-- Global `2`-Kummer connecting homomorphism `W(K) →+ H¹_cont(G_K, W[2](K̄))` on
`W = cubicTwoTorsionCurve e₁ e₂ e₃`. -/
def cubicGlobalTwoKummerHom {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point →+
      continuousCohomology 1 (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2) :=
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  (abstractKummerHom
    (hasOpenStabilizers_numberFieldEllipticContRep W)
    (hasOpenStabilizers_numberFieldTorsionContRep W 2)
    (numberFieldTorsionInclTopRep W 2)
    (numberFieldTorsionInclTopRep_inj W 2)
    (numberFieldTorsionInclTopRep_range_iff W 2)
    (nsmul_two_surjective_cubicAlgPoints h₁₂ h₂₃ h₃₁)).comp
    (numberFieldEllipticAlgInvariantsEquiv W).toAddMonoidHom

def numberFieldGlobalTorsionInclCohomologyHom {K : Type} [Field K]
    (W : WeierstrassCurve K) (m : ℕ) :
    continuousCohomology 1 (numberFieldTorsionTopRep W m) →+
      continuousCohomology 1 (numberFieldEllipticTopRep W) :=
  let idK := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let ι_res : TopRep.res idK.toMonoidHom (numberFieldTorsionTopRep W m) ⟶
      numberFieldEllipticTopRep W := numberFieldTorsionInclTopRep W m
  (ContinuousCohomology.map idK ι_res 1).hom.toAddMonoidHom

def numberFieldResTorsionCohomologyHom {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (m : ℕ) (pl : NumberFieldPlace K) :
    continuousCohomology 1 (numberFieldTorsionTopRep W m) →+
      continuousCohomology 1
        (TopRep.res
          (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
          (numberFieldTorsionTopRep W m)) :=
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))
  (ContinuousCohomology.map φ_v
    (𝟙 (TopRep.res φ_v.toMonoidHom (numberFieldTorsionTopRep W m))) 1).hom.toAddMonoidHom

def numberFieldResEllipticCohomologyHom {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (pl : NumberFieldPlace K) :
    continuousCohomology 1 (numberFieldEllipticTopRep W) →+
      continuousCohomology 1
        (TopRep.res
          (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
          (numberFieldEllipticTopRep W)) :=
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))
  (ContinuousCohomology.map φ_v
    (𝟙 (TopRep.res φ_v.toMonoidHom (numberFieldEllipticTopRep W))) 1).hom.toAddMonoidHom

def numberFieldLocalTorsionInclCohomologyHom {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (m : ℕ) (pl : NumberFieldPlace K) :
    continuousCohomology 1
      (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
        (numberFieldTorsionTopRep W m)) →+
    continuousCohomology 1
      (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
        (numberFieldEllipticTopRep W)) :=
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))
  let idV := ContinuousMonoidHom.id (Field.absoluteGaloisGroup (numberFieldCompletion K pl))
  let ι_loc :
      TopRep.res idV.toMonoidHom
        (TopRep.res φ_v.toMonoidHom (numberFieldTorsionTopRep W m)) ⟶
      TopRep.res φ_v.toMonoidHom (numberFieldEllipticTopRep W) :=
    (TopRep.resFunctor φ_v.toMonoidHom).map (numberFieldTorsionInclTopRep W m)
  (ContinuousCohomology.map idV ι_loc 1).hom.toAddMonoidHom

def cubicLocalTwoKummerHom {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (pl : NumberFieldPlace K) :
    (TopRep.res
      (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
      (numberFieldEllipticTopRep (cubicTwoTorsionCurve e₁ e₂ e₃))).ρ.invariants →+
    continuousCohomology 1
      (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
        (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)) :=
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))
  abstractKummerHom
    (hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldEllipticContRep W) φ_v)
    (hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldTorsionContRep W 2) φ_v)
    ((TopRep.resFunctor φ_v.toMonoidHom).map (numberFieldTorsionInclTopRep W 2))
    (numberFieldTorsionInclTopRep_inj W 2)
    (numberFieldTorsionInclTopRep_range_iff W 2)
    (nsmul_two_surjective_cubicAlgPoints h₁₂ h₂₃ h₃₁)

theorem cubicGlobalTwoKummerHom_eq_zero_iff {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (P : (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point) :
    cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ P = 0 ↔
      P ∈ nsmulImageSubgroup (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point 2 := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  dsimp [cubicGlobalTwoKummerHom]
  rw [abstractKummerHom_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    dsimp only at hz
    refine ⟨(numberFieldEllipticAlgInvariantsEquiv W).symm z, ?_⟩
    dsimp only
    apply (numberFieldEllipticAlgInvariantsEquiv W).injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, hz]
  · rintro ⟨Q, rfl⟩
    exact ⟨numberFieldEllipticAlgInvariantsEquiv W Q,
      (map_nsmul (numberFieldEllipticAlgInvariantsEquiv W) 2 Q).symm⟩

theorem mem_range_cubicGlobalTwoKummerHom_iff {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (s : continuousCohomology 1 (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)) :
    s ∈ Set.range (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁) ↔
      numberFieldGlobalTorsionInclCohomologyHom (cubicTwoTorsionCurve e₁ e₂ e₃) 2 s = 0 := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  have hrange :
      Set.range (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁) =
        Set.range (abstractKummerHom
          (hasOpenStabilizers_numberFieldEllipticContRep W)
          (hasOpenStabilizers_numberFieldTorsionContRep W 2)
          (numberFieldTorsionInclTopRep W 2)
          (numberFieldTorsionInclTopRep_inj W 2)
          (numberFieldTorsionInclTopRep_range_iff W 2)
          (nsmul_two_surjective_cubicAlgPoints h₁₂ h₂₃ h₃₁)) := by
    ext t
    simp only [cubicGlobalTwoKummerHom, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom,
      Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨P, hP⟩ ↦ ⟨numberFieldEllipticAlgInvariantsEquiv W P, hP⟩,
      fun ⟨x, hx⟩ ↦ ⟨(numberFieldEllipticAlgInvariantsEquiv W).symm x, by
        change abstractKummerHom _ _ _ _ _ _
          (numberFieldEllipticAlgInvariantsEquiv W
            ((numberFieldEllipticAlgInvariantsEquiv W).symm x)) = t
        rw [AddEquiv.apply_symm_apply]
        exact hx⟩⟩
  rw [hrange]
  exact mem_range_abstractKummerHom_iff _ _ _ _ _ _ s

theorem mem_range_cubicGlobalTorsionInclCohomologyHom_iff {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (u : continuousCohomology 1 (numberFieldEllipticTopRep (cubicTwoTorsionCurve e₁ e₂ e₃))) :
    u ∈ Set.range (numberFieldGlobalTorsionInclCohomologyHom (cubicTwoTorsionCurve e₁ e₂ e₃) 2) ↔
      (2 : ℕ) • u = 0 :=
  mem_range_torsionInclCohomology_iff
    (hasOpenStabilizers_numberFieldEllipticContRep _)
    (hasOpenStabilizers_numberFieldTorsionContRep _ 2)
    (numberFieldTorsionInclTopRep _ 2)
    (numberFieldTorsionInclTopRep_inj _ 2)
    (numberFieldTorsionInclTopRep_range_iff _ 2)
    (nsmul_two_surjective_cubicAlgPoints h₁₂ h₂₃ h₃₁) u

theorem mem_range_cubicLocalTwoKummerHom_iff {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (pl : NumberFieldPlace K)
    (s_v : continuousCohomology 1
      (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
        (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2))) :
    s_v ∈ Set.range (cubicLocalTwoKummerHom h₁₂ h₂₃ h₃₁ pl) ↔
      numberFieldLocalTorsionInclCohomologyHom (cubicTwoTorsionCurve e₁ e₂ e₃) 2 pl s_v = 0 := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))
  exact mem_range_abstractKummerHom_iff
    (hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldEllipticContRep W) φ_v)
    (hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldTorsionContRep W 2) φ_v)
    ((TopRep.resFunctor φ_v.toMonoidHom).map (numberFieldTorsionInclTopRep W 2))
    (numberFieldTorsionInclTopRep_inj W 2)
    (numberFieldTorsionInclTopRep_range_iff W 2)
    (nsmul_two_surjective_cubicAlgPoints h₁₂ h₂₃ h₃₁) s_v

theorem numberFieldLocalTorsionIncl_comp_res {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (m : ℕ) (pl : NumberFieldPlace K)
    (s : continuousCohomology 1 (numberFieldTorsionTopRep W m)) :
    numberFieldLocalTorsionInclCohomologyHom W m pl
        (numberFieldResTorsionCohomologyHom W m pl s) =
      numberFieldResEllipticCohomologyHom W pl
        (numberFieldGlobalTorsionInclCohomologyHom W m s) := by
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))
  let idK := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let idV := ContinuousMonoidHom.id (Field.absoluteGaloisGroup (numberFieldCompletion K pl))
  let ι_res : TopRep.res idK.toMonoidHom (numberFieldTorsionTopRep W m) ⟶
      numberFieldEllipticTopRep W := numberFieldTorsionInclTopRep W m
  let ι_loc :
      TopRep.res idV.toMonoidHom
        (TopRep.res φ_v.toMonoidHom (numberFieldTorsionTopRep W m)) ⟶
      TopRep.res φ_v.toMonoidHom (numberFieldEllipticTopRep W) :=
    (TopRep.resFunctor φ_v.toMonoidHom).map (numberFieldTorsionInclTopRep W m)
  have h1 := (ContinuousCohomology.map_comp φ_v idV
    (X := numberFieldTorsionTopRep W m)
    (Y := TopRep.res φ_v.toMonoidHom (numberFieldTorsionTopRep W m))
    (Z := TopRep.res φ_v.toMonoidHom (numberFieldEllipticTopRep W))
    (𝟙 _) ι_loc 1).symm
  have h2 := ContinuousCohomology.map_comp idK φ_v
    (X := numberFieldTorsionTopRep W m)
    (Y := numberFieldEllipticTopRep W)
    (Z := TopRep.res φ_v.toMonoidHom (numberFieldEllipticTopRep W))
    ι_res (𝟙 _) 1
  let lhsMor :
      TopRep.res φ_v.toMonoidHom (numberFieldTorsionTopRep W m) ⟶
        TopRep.res φ_v.toMonoidHom (numberFieldEllipticTopRep W) :=
    ((TopRep.resFunctor idV.toMonoidHom).map
        (𝟙 (TopRep.res φ_v.toMonoidHom (numberFieldTorsionTopRep W m)))) ≫ ι_loc
  let rhsMor :
      TopRep.res φ_v.toMonoidHom (numberFieldTorsionTopRep W m) ⟶
        TopRep.res φ_v.toMonoidHom (numberFieldEllipticTopRep W) :=
    ((TopRep.resFunctor φ_v.toMonoidHom).map ι_res) ≫
      𝟙 (TopRep.res φ_v.toMonoidHom (numberFieldEllipticTopRep W))
  have hmor : lhsMor = rhsMor := by ext P; rfl
  have heq_mor :
      ContinuousCohomology.map φ_v lhsMor 1 = ContinuousCohomology.map φ_v rhsMor 1 :=
    congrArg (fun k ↦ ContinuousCohomology.map φ_v k 1) hmor
  exact congrArg (fun g ↦ TopModuleCat.Hom.hom g s) (h1.trans (heq_mor.trans h2))

/-- **The Global `2`-Selmer Group `Sel₂(W/K)`** for `W = cubicTwoTorsionCurve e₁ e₂ e₃`. -/
def cubicNumberFieldTwoSelmer {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    AddSubgroup (continuousCohomology 1
      (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)) where
  carrier := {s | ∀ pl : NumberFieldPlace K,
    numberFieldResTorsionCohomologyHom (cubicTwoTorsionCurve e₁ e₂ e₃) 2 pl s ∈
      Set.range (cubicLocalTwoKummerHom h₁₂ h₂₃ h₃₁ pl)}
  zero_mem' _ := ⟨0, by rw [map_zero, map_zero]⟩
  add_mem' {s₁ s₂} hs₁ hs₂ pl := by
    obtain ⟨x₁, hx₁⟩ := hs₁ pl
    obtain ⟨x₂, hx₂⟩ := hs₂ pl
    exact ⟨x₁ + x₂, by rw [map_add, map_add, hx₁, hx₂]⟩
  neg_mem' {s} hs pl := by
    obtain ⟨x, hx⟩ := hs pl
    exact ⟨-x, by rw [map_neg, map_neg, hx]⟩

theorem mem_cubicNumberFieldTwoSelmer_iff_mem_tateShafarevich {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (s : continuousCohomology 1 (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)) :
    s ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ ↔
      numberFieldGlobalTorsionInclCohomologyHom (cubicTwoTorsionCurve e₁ e₂ e₃) 2 s ∈
        numberFieldTateShafarevich (cubicTwoTorsionCurve e₁ e₂ e₃) := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  change (∀ pl : NumberFieldPlace K,
      numberFieldResTorsionCohomologyHom W 2 pl s ∈
        Set.range (cubicLocalTwoKummerHom h₁₂ h₂₃ h₃₁ pl)) ↔
    numberFieldGlobalTorsionInclCohomologyHom W 2 s ∈
      ContinuousCohomology.tateShafarevich (numberFieldCompletion K) (numberFieldEllipticTopRep W) 1
  rw [ContinuousCohomology.mem_tateShafarevich]
  refine forall_congr' fun pl ↦ ?_
  rw [mem_range_cubicLocalTwoKummerHom_iff h₁₂ h₂₃ h₃₁ pl, numberFieldLocalTorsionIncl_comp_res]
  rfl

theorem cubicGlobalTwoKummerHom_mem_twoSelmer {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (P : (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point) :
    cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ P ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ := by
  rw [mem_cubicNumberFieldTwoSelmer_iff_mem_tateShafarevich]
  have h0 : numberFieldGlobalTorsionInclCohomologyHom (cubicTwoTorsionCurve e₁ e₂ e₃) 2
      (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ P) = 0 :=
    (mem_range_cubicGlobalTwoKummerHom_iff h₁₂ h₂₃ h₃₁ _).mp ⟨P, rfl⟩
  rw [h0]
  exact (numberFieldTateShafarevich _).zero_mem

/-- Canonical equivalence `(ZMod 2 × ZMod 2) ≃+ W[2](K̄)` for `W = cubicTwoTorsionCurve e₁ e₂ e₃`. -/
def cubicTwoTorsionZMod2Equiv {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (ZMod 2 × ZMod 2) ≃+ NumberFieldTorsionAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃) 2 := by
  have h2 : (2 : AlgebraicClosure K) ≠ 0 := two_ne_zero
  let φ : (ZMod 2 × ZMod 2) →+ NumberFieldTorsionAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃) 2 :=
    { toFun := fun c ↦
        ⟨cubicZMod2ToPoint (F := AlgebraicClosure K) h2 h₁₂ h₂₃ h₃₁ c, by
          show (2 : ℕ) • cubicZMod2ToPoint (F := AlgebraicClosure K) h2 h₁₂ h₂₃ h₃₁ c = 0
          rw [← map_nsmul, two_nsmul_zmod2_pair c, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c d ↦ Subtype.ext (map_add _ c d) }
  have hφ00 : (φ (0, 0)).1 = 0 := cubicZMod2ToPoint_00 h2 h₁₂ h₂₃ h₃₁
  have hφ01 : (φ (0, 1)).1 = cubicTorsionPt₁ h2 h₁₂ h₂₃ h₃₁ := cubicZMod2ToPoint_01 h2 h₁₂ h₂₃ h₃₁
  have hφ10 : (φ (1, 0)).1 = cubicTorsionPt₂ h2 h₁₂ h₂₃ h₃₁ := cubicZMod2ToPoint_10 h2 h₁₂ h₂₃ h₃₁
  have hφ11 : (φ (1, 1)).1 = cubicTorsionPt₃ h2 h₁₂ h₂₃ h₃₁ := cubicZMod2ToPoint_11 h2 h₁₂ h₂₃ h₃₁
  have h01_ne : (0 : NumberFieldEllipticAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃)) ≠
      cubicTorsionPt₁ h2 h₁₂ h₂₃ h₃₁ := by rintro ⟨⟩
  have h02_ne : (0 : NumberFieldEllipticAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃)) ≠
      cubicTorsionPt₂ h2 h₁₂ h₂₃ h₃₁ := by rintro ⟨⟩
  have h03_ne : (0 : NumberFieldEllipticAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃)) ≠
      cubicTorsionPt₃ h2 h₁₂ h₂₃ h₃₁ := by rintro ⟨⟩
  have h12_ne : (cubicTorsionPt₁ h2 h₁₂ h₂₃ h₃₁ :
      NumberFieldEllipticAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃)) ≠
      cubicTorsionPt₂ h2 h₁₂ h₂₃ h₃₁ :=
    fun h ↦ h₁₂ ((algebraMap K (AlgebraicClosure K)).injective (Point.some.inj h).1)
  have h23_ne : (cubicTorsionPt₂ h2 h₁₂ h₂₃ h₃₁ :
      NumberFieldEllipticAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃)) ≠
      cubicTorsionPt₃ h2 h₁₂ h₂₃ h₃₁ :=
    fun h ↦ h₂₃ ((algebraMap K (AlgebraicClosure K)).injective (Point.some.inj h).1)
  have h31_ne : (cubicTorsionPt₃ h2 h₁₂ h₂₃ h₃₁ :
      NumberFieldEllipticAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃)) ≠
      cubicTorsionPt₁ h2 h₁₂ h₂₃ h₃₁ :=
    fun h ↦ h₃₁ ((algebraMap K (AlgebraicClosure K)).injective (Point.some.inj h).1)
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    have hval : (φ (a₁, b₁)).1 = (φ (a₂, b₂)).1 := congrArg Subtype.val hab
    rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
    · rfl
    · exfalso; rw [hφ00, hφ01] at hval; exact h01_ne hval
    · exfalso; rw [hφ00, hφ10] at hval; exact h02_ne hval
    · exfalso; rw [hφ00, hφ11] at hval; exact h03_ne hval
    · exfalso; rw [hφ01, hφ00] at hval; exact h01_ne hval.symm
    · rfl
    · exfalso; rw [hφ01, hφ10] at hval; exact h12_ne hval
    · exfalso; rw [hφ01, hφ11] at hval; exact h31_ne hval.symm
    · exfalso; rw [hφ10, hφ00] at hval; exact h02_ne hval.symm
    · exfalso; rw [hφ10, hφ01] at hval; exact h12_ne hval.symm
    · rfl
    · exfalso; rw [hφ10, hφ11] at hval; exact h23_ne hval
    · exfalso; rw [hφ11, hφ00] at hval; exact h03_ne hval.symm
    · exfalso; rw [hφ11, hφ01] at hval; exact h31_ne hval
    · exfalso; rw [hφ11, hφ10] at hval; exact h23_ne hval.symm
    · rfl
  · rintro ⟨P, hP⟩
    rcases (two_nsmul_eq_zero_iff_cubic (F := AlgebraicClosure K) h2 h₁₂ h₂₃ h₃₁ P).mp hP with
      rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), Subtype.ext hφ00⟩
    · exact ⟨(0, 1), Subtype.ext hφ01⟩
    · exact ⟨(1, 0), Subtype.ext hφ10⟩
    · exact ⟨(1, 1), Subtype.ext hφ11⟩

theorem numberFieldTorsionContRep_two_trivial {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (σ : Field.absoluteGaloisGroup K)
    (t : NumberFieldTorsionAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃) 2) :
    numberFieldTorsionContRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2 σ t = t := by
  apply Subtype.ext
  change Point.map (W' := (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine) σ.toAlgHom t.1 = t.1
  rcases (two_nsmul_eq_zero_iff_cubic (F := AlgebraicClosure K) two_ne_zero h₁₂ h₂₃ h₃₁ t.1).mp t.2
    with h0 | h1 | h2 | h3
  · rw [h0]; rfl
  · rw [h1]; dsimp [cubicTorsionPt₁]; rw [Point.map_some, Point.some.injEq]
    exact ⟨σ.commutes e₁, map_zero σ.toAlgHom⟩
  · rw [h2]; dsimp [cubicTorsionPt₂]; rw [Point.map_some, Point.some.injEq]
    exact ⟨σ.commutes e₂, map_zero σ.toAlgHom⟩
  · rw [h3]; dsimp [cubicTorsionPt₃]; rw [Point.map_some, Point.some.injEq]
    exact ⟨σ.commutes e₃, map_zero σ.toAlgHom⟩

def cubicTorsionCocycleSplitEquiv {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (L : Type) [Field L]
    (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K) :
    ContinuousOneCocycle
      (TopRep.res φ.toMonoidHom
        (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)).ρ ≃+
      (ContinuousOneCocycle (trivialZMod2ContRep L) ×
        ContinuousOneCocycle (trivialZMod2ContRep L)) := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let ρ_L := (TopRep.res φ.toMonoidHom (numberFieldTorsionTopRep W 2)).ρ
  have htriv : ∀ (σ : Field.absoluteGaloisGroup L) (t : NumberFieldTorsionAlgPoints W 2),
      ρ_L σ t = t :=
    fun σ t ↦ numberFieldTorsionContRep_two_trivial h₁₂ h₂₃ h₃₁ (φ σ) t
  let eT := cubicTwoTorsionZMod2Equiv h₁₂ h₂₃ h₃₁
  exact
    { toFun := fun c ↦
        (⟨⟨fun σ ↦ (eT.symm (c.1 σ)).1,
            continuous_fst.comp (continuous_of_discreteTopology.comp c.1.continuous)⟩,
          fun σ τ ↦ by
            have hc := c.2 σ τ
            change c.1 (σ * τ) = c.1 σ + ρ_L σ (c.1 τ) at hc
            rw [htriv σ (c.1 τ)] at hc
            change (eT.symm (c.1 (σ * τ))).1 = (eT.symm (c.1 σ)).1 + (eT.symm (c.1 τ)).1
            rw [hc, map_add]; rfl⟩,
         ⟨⟨fun σ ↦ (eT.symm (c.1 σ)).2,
            continuous_snd.comp (continuous_of_discreteTopology.comp c.1.continuous)⟩,
          fun σ τ ↦ by
            have hc := c.2 σ τ
            change c.1 (σ * τ) = c.1 σ + ρ_L σ (c.1 τ) at hc
            rw [htriv σ (c.1 τ)] at hc
            change (eT.symm (c.1 (σ * τ))).2 = (eT.symm (c.1 σ)).2 + (eT.symm (c.1 τ)).2
            rw [hc, map_add]; rfl⟩)
      invFun := fun p ↦
        ⟨⟨fun σ ↦ eT (p.1.1 σ, p.2.1 σ),
          continuous_of_discreteTopology.comp (p.1.1.continuous.prodMk p.2.1.continuous)⟩,
         fun σ τ ↦ by
          change eT (p.1.1 (σ * τ), p.2.1 (σ * τ)) =
            eT (p.1.1 σ, p.2.1 σ) + ρ_L σ (eT (p.1.1 τ, p.2.1 τ))
          rw [htriv σ]
          have hpair : (p.1.1 (σ * τ), p.2.1 (σ * τ)) =
              (p.1.1 σ, p.2.1 σ) + (p.1.1 τ, p.2.1 τ) := Prod.ext (p.1.2 σ τ) (p.2.2 σ τ)
          rw [hpair, map_add]⟩
      left_inv := fun c ↦ by
        apply Subtype.ext; ext σ
        change eT ((eT.symm (c.1 σ)).1, (eT.symm (c.1 σ)).2) = c.1 σ; simp
      right_inv := fun p ↦ by
        apply Prod.ext
        · apply Subtype.ext; ext σ
          change (eT.symm (eT (p.1.1 σ, p.2.1 σ))).1 = p.1.1 σ; simp
        · apply Subtype.ext; ext σ
          change (eT.symm (eT (p.1.1 σ, p.2.1 σ))).2 = p.2.1 σ; simp
      map_add' := fun c₁ c₂ ↦ by
        apply Prod.ext
        · apply Subtype.ext; ext σ
          change (eT.symm (c₁.1 σ + c₂.1 σ)).1 =
            (eT.symm (c₁.1 σ)).1 + (eT.symm (c₂.1 σ)).1
          rw [map_add]; rfl
        · apply Subtype.ext; ext σ
          change (eT.symm (c₁.1 σ + c₂.1 σ)).2 =
            (eT.symm (c₁.1 σ)).2 + (eT.symm (c₂.1 σ)).2
          rw [map_add]; rfl }

def cubicTorsionCocycleQuotEquiv {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (L : Type) [Field L]
    (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K) :
    (ContinuousOneCocycle
        (TopRep.res φ.toMonoidHom
          (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)).ρ ⧸
      OneCoboundarySubgroup
        (hasOpenStabilizers_of_res
          (hasOpenStabilizers_numberFieldTorsionContRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2) φ)) ≃+
    ContinuousOneCocycle
      (TopRep.res φ.toMonoidHom
        (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)).ρ := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let ρ_L := (TopRep.res φ.toMonoidHom (numberFieldTorsionTopRep W 2)).ρ
  let hρ_L : HasOpenStabilizers ρ_L :=
    hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldTorsionContRep W 2) φ
  have hcob_bot : OneCoboundarySubgroup hρ_L = ⊥ := by
    rw [eq_bot_iff]
    rintro c ⟨t, rfl⟩
    change _ = (0 : ContinuousOneCocycle ρ_L)
    apply Subtype.ext; ext σ
    change numberFieldTorsionContRep W 2 (φ σ) t - t = 0
    rw [numberFieldTorsionContRep_two_trivial h₁₂ h₂₃ h₃₁ (φ σ) t, sub_self]
  let liftHom := QuotientAddGroup.lift (OneCoboundarySubgroup hρ_L)
    (AddMonoidHom.id (ContinuousOneCocycle ρ_L))
    (fun c hc ↦ by rw [hcob_bot] at hc; exact hc)
  exact
    { toFun := liftHom
      invFun := QuotientAddGroup.mk' (OneCoboundarySubgroup hρ_L)
      left_inv := fun q ↦ by obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q; rfl
      right_inv := fun _ ↦ rfl
      map_add' := map_add liftHom }

def cubicResCohomologyEquiv {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (L : Type) [Field L] [CharZero L]
    (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K) :
    continuousCohomology 1
      (TopRep.res φ.toMonoidHom
        (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)) ≃+
      (FieldSquareClass L × FieldSquareClass L) :=
  let hρ_L := hasOpenStabilizers_of_res
    (hasOpenStabilizers_numberFieldTorsionContRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2) φ
  (continuousCohomologyOneEquiv hρ_L).trans
    ((cubicTorsionCocycleQuotEquiv h₁₂ h₂₃ h₃₁ L φ).trans
      ((cubicTorsionCocycleSplitEquiv h₁₂ h₂₃ h₃₁ L φ).trans
        ((fieldSquareClassEquivZMod2Cocycle L).symm.prodCongr
          (fieldSquareClassEquivZMod2Cocycle L).symm)))

theorem cubicResCohomologyEquiv_of_cocycle {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (L : Type) [Field L] [CharZero L]
    (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K)
    (s : continuousCohomology 1
      (TopRep.res φ.toMonoidHom (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)))
    (c : ContinuousOneCocycle
      (TopRep.res φ.toMonoidHom (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)).ρ)
    (hc : continuousCohomologyOneEquiv
            (hasOpenStabilizers_of_res
              (hasOpenStabilizers_numberFieldTorsionContRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2) φ)
            s = QuotientAddGroup.mk c) :
    cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ L φ s =
      ((fieldSquareClassEquivZMod2Cocycle L).symm
        (cubicTorsionCocycleSplitEquiv h₁₂ h₂₃ h₃₁ L φ c).1,
       (fieldSquareClassEquivZMod2Cocycle L).symm
        (cubicTorsionCocycleSplitEquiv h₁₂ h₂₃ h₃₁ L φ c).2) := by
  dsimp [cubicResCohomologyEquiv]
  rw [hc]
  rfl

/-- Global `H¹_cont(G_K, W[2](K̄)) ≃+ FieldSquareClass K × FieldSquareClass K`. -/
def cubicGlobalCohomologyEquiv {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    continuousCohomology 1
      (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2) ≃+
      (FieldSquareClass K × FieldSquareClass K) :=
  cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ K (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))

/-- Local `H¹_cont(G_{K_pl}, W[2](K̄)) ≃+ FieldSquareClass K_pl × FieldSquareClass K_pl`. -/
def cubicLocalCohomologyEquiv {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (pl : NumberFieldPlace K) :
    continuousCohomology 1
      (TopRep.res
        (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
        (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)) ≃+
      (FieldSquareClass (numberFieldCompletion K pl) ×
        FieldSquareClass (numberFieldCompletion K pl)) :=
  cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ (numberFieldCompletion K pl)
    (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl)))

theorem cubicLocalCohomologyEquiv_res {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (pl : NumberFieldPlace K)
    (s : continuousCohomology 1 (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)) :
    cubicLocalCohomologyEquiv h₁₂ h₂₃ h₃₁ pl
        (numberFieldResTorsionCohomologyHom (cubicTwoTorsionCurve e₁ e₂ e₃) 2 pl s) =
      (mapFieldSquareClassHom (algebraMap K (numberFieldCompletion K pl))
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1,
       mapFieldSquareClassHom (algebraMap K (numberFieldCompletion K pl))
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).2) := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let idK := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))
  let hρ_K := hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldTorsionContRep W 2) idK
  let hρ_v := hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldTorsionContRep W 2) φ_v
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (continuousCohomologyOneEquiv hρ_K s)
  have hK_eq := cubicResCohomologyEquiv_of_cocycle h₁₂ h₂₃ h₃₁ K idK s c hc.symm
  have hnat := continuousCohomologyOneEquiv_map
    (hasOpenStabilizers_numberFieldTorsionContRep W 2) hρ_v φ_v
    (𝟙 (TopRep.res φ_v.toMonoidHom (numberFieldTorsionTopRep W 2))) s
  let c_v := mapContinuousOneCocycleHom φ_v
    (𝟙 (TopRep.res φ_v.toMonoidHom (numberFieldTorsionTopRep W 2))) c
  have hv_coc : continuousCohomologyOneEquiv hρ_v
      (numberFieldResTorsionCohomologyHom W 2 pl s) = QuotientAddGroup.mk c_v := by
    refine hnat.trans ?_
    have hc' : continuousCohomologyOneEquiv (hasOpenStabilizers_numberFieldTorsionContRep W 2) s =
        QuotientAddGroup.mk c := hc.symm
    rw [hc']; rfl
  have hv_eq := cubicResCohomologyEquiv_of_cocycle h₁₂ h₂₃ h₃₁ (numberFieldCompletion K pl) φ_v
    (numberFieldResTorsionCohomologyHom W 2 pl s) c_v hv_coc
  change cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ (numberFieldCompletion K pl) φ_v
      (numberFieldResTorsionCohomologyHom W 2 pl s) = _
  rw [hv_eq]
  change _ =
    (mapFieldSquareClassHom (algebraMap K (numberFieldCompletion K pl))
      (cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ K idK s).1,
     mapFieldSquareClassHom (algebraMap K (numberFieldCompletion K pl))
      (cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ K idK s).2)
  rw [hK_eq]
  apply Prod.ext
  · apply (fieldSquareClassEquivZMod2Cocycle (numberFieldCompletion K pl)).injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext; ext σ
    rw [fieldSquareClassEquivZMod2Cocycle_naturality
      (algebraMap K (numberFieldCompletion K pl)) _ σ, AddEquiv.apply_symm_apply]
    rfl
  · apply (fieldSquareClassEquivZMod2Cocycle (numberFieldCompletion K pl)).injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext; ext σ
    rw [fieldSquareClassEquivZMod2Cocycle_naturality
      (algebraMap K (numberFieldCompletion K pl)) _ σ, AddEquiv.apply_symm_apply]
    rfl

/-- Classical `2`-descent square-class pair `δ_L(P) ∈ FieldSquareClass L × FieldSquareClass L`
on `(cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange L` over any `K`-algebra field `L`. -/
def cubicClassicalKummer {K : Type*} [Field K] {e₁ e₂ e₃ : K}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (L : Type*) [Field L] [Algebra K L]
    (P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange L).Point) :
    FieldSquareClass L × FieldSquareClass L :=
  match P with
  | 0 => (0, 0)
  | Point.some x _ _ =>
    if hx1 : x = algebraMap K L e₁ then
      have h12L : algebraMap K L (e₁ - e₂) ≠ 0 :=
        fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero (algebraMap K L)).mp h))
      have h13L : algebraMap K L (e₁ - e₃) ≠ 0 :=
        fun h ↦ h₃₁ (sub_eq_zero.mp ((map_eq_zero (algebraMap K L)).mp h)).symm
      (fieldSquareClassOf L (mul_ne_zero h12L h13L), fieldSquareClassOf L h12L)
    else if hx2 : x = algebraMap K L e₂ then
      have h21L : algebraMap K L (e₂ - e₁) ≠ 0 :=
        fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero (algebraMap K L)).mp h)).symm
      have h23L : algebraMap K L (e₂ - e₃) ≠ 0 :=
        fun h ↦ h₂₃ (sub_eq_zero.mp ((map_eq_zero (algebraMap K L)).mp h))
      (fieldSquareClassOf L h21L, fieldSquareClassOf L (mul_ne_zero h21L h23L))
    else
      (fieldSquareClassOf L (sub_ne_zero.mpr hx1), fieldSquareClassOf L (sub_ne_zero.mpr hx2))

def PointCoordsMatch {K : Type} [Field K] {W : WeierstrassCurve K} {L : Type*} [Field L]
    [Algebra K L] (ι : AlgebraicClosure K →+* AlgebraicClosure L)
    (P_L : (W.toAffine.baseChange L).Point)
    (P_alg : NumberFieldEllipticAlgPoints W) : Prop :=
  (P_L = 0 ∧ P_alg = 0) ∨
    ∃ (x_L y_L : L) (h_L : (W.toAffine.baseChange L).Nonsingular x_L y_L)
      (x_alg y_alg : AlgebraicClosure K)
      (h_alg : (W.toAffine.baseChange (AlgebraicClosure K)).Nonsingular x_alg y_alg),
      P_L = Point.some x_L y_L h_L ∧
      P_alg = Point.some x_alg y_alg h_alg ∧
      ι x_alg = algebraMap L (AlgebraicClosure L) x_L ∧
      ι y_alg = algebraMap L (AlgebraicClosure L) y_L

theorem cubicResCohomologyEquiv_abstractKummer {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (L : Type) [Field L] [CharZero L] [Algebra K L]
    (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup K)
    (ι : AlgebraicClosure K →+* AlgebraicClosure L)
    (hι_K : ∀ k : K,
      ι (algebraMap K (AlgebraicClosure K) k) =
        algebraMap L (AlgebraicClosure L) (algebraMap K L k))
    (hι_gal : ∀ (σ : Field.absoluteGaloisGroup L) (z : AlgebraicClosure K),
      ι ((φ σ).toAlgHom z) = σ.toAlgHom (ι z))
    (P_L : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange L).Point)
    (P_alg : (TopRep.res φ.toMonoidHom
              (numberFieldEllipticTopRep (cubicTwoTorsionCurve e₁ e₂ e₃))).ρ.invariants)
    (hP_match : PointCoordsMatch ι P_L P_alg.1) :
    let W := cubicTwoTorsionCurve e₁ e₂ e₃
    cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ L φ
      (abstractKummerHom
        (hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldEllipticContRep W) φ)
        (hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldTorsionContRep W 2) φ)
        ((TopRep.resFunctor φ.toMonoidHom).map (numberFieldTorsionInclTopRep W 2))
        (numberFieldTorsionInclTopRep_inj W 2)
        (numberFieldTorsionInclTopRep_range_iff W 2)
        (nsmul_two_surjective_cubicAlgPoints h₁₂ h₂₃ h₃₁)
        P_alg) =
      cubicClassicalKummer h₁₂ h₂₃ h₃₁ L P_L := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let hρ_L := hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldEllipticContRep W) φ
  let hρ_2L := hasOpenStabilizers_of_res (hasOpenStabilizers_numberFieldTorsionContRep W 2) φ
  let ι_2L :
      TopRep.of (TopRep.res φ.toMonoidHom (numberFieldTorsionTopRep W 2)).ρ ⟶
        TopRep.of (TopRep.res φ.toMonoidHom (numberFieldEllipticTopRep W)).ρ :=
    (TopRep.resFunctor φ.toMonoidHom).map (numberFieldTorsionInclTopRep W 2)
  set kumHom := abstractKummerHom hρ_L hρ_2L ι_2L
    (numberFieldTorsionInclTopRep_inj W 2) (numberFieldTorsionInclTopRep_range_iff W 2)
    (nsmul_two_surjective_cubicAlgPoints h₁₂ h₂₃ h₃₁)
  change cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ L φ (kumHom P_alg) =
    cubicClassicalKummer h₁₂ h₂₃ h₃₁ L P_L
  rcases hP_match with ⟨rfl, hPa0⟩ |
    ⟨x_L, y_L, h_L, x_alg, y_alg, h_alg, rfl, hPa, hx_ι, hy_ι⟩
  · have hP0 : P_alg = 0 := Subtype.ext hPa0
    rw [hP0, map_zero, map_zero]; rfl
  · suffices hex : ∃ (a₁ a₂ : L) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
        (w₁ w₂ s₁ s₂ s₃ : AlgebraicClosure K)
        (hs₁ : s₁ ^ 2 = x_alg - algebraMap K (AlgebraicClosure K) e₁)
        (hs₂ : s₂ ^ 2 = x_alg - algebraMap K (AlgebraicClosure K) e₂)
        (hs₃ : s₃ ^ 2 = x_alg - algebraMap K (AlgebraicClosure K) e₃)
        (hy_prod : s₁ * s₂ * s₃ = y_alg),
        cubicClassicalKummer h₁₂ h₂₃ h₃₁ L (Point.some x_L y_L h_L) =
          (fieldSquareClassOf L ha₁, fieldSquareClassOf L ha₂) ∧
        (ι w₁) ^ 2 = algebraMap L (AlgebraicClosure L) a₁ ∧
        (ι w₂) ^ 2 = algebraMap L (AlgebraicClosure L) a₂ ∧
        (∀ (σ : Field.absoluteGaloisGroup L) (ε₁ ε₂ : AlgebraicClosure K),
          (φ σ).toAlgHom w₁ = ε₁ * w₁ →
          (φ σ).toAlgHom w₂ = ε₂ * w₂ →
          ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 →
          (φ σ).toAlgHom s₁ = ε₁ * s₁ ∧
          (φ σ).toAlgHom s₂ = ε₂ * s₂ ∧
          (φ σ).toAlgHom s₃ = (ε₁ * ε₂) * s₃) by
      obtain ⟨a₁, a₂, ha₁, ha₂, w₁, w₂, s₁, s₂, s₃, hs₁, hs₂, hs₃, hy_prod,
        hkum_eq, hw₁_sq, hw₂_sq, hgal_s⟩ := hex
      let Q : NumberFieldEllipticAlgPoints W :=
        cubicHalvingPt two_ne_zero h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃
      have h2Q : (2 : ℕ) • Q = P_alg.1 := by
        rw [hPa]
        exact two_nsmul_cubicHalvingPt two_ne_zero h₁₂ h₂₃ h₃₁ h_alg hs₁ hs₂ hs₃ hy_prod
      let c_kum := abstractKummerCocycleOfDiv hρ_L ι_2L (numberFieldTorsionInclTopRep_inj W 2)
        (numberFieldTorsionInclTopRep_range_iff W 2) Q
        (nsmul_orbit_sub_eq_zero_of_invariant P_alg h2Q)
      have hcoc := abstractKummerHom_apply_of_nsmul hρ_L hρ_2L ι_2L
        (numberFieldTorsionInclTopRep_inj W 2) (numberFieldTorsionInclTopRep_range_iff W 2)
        (nsmul_two_surjective_cubicAlgPoints h₁₂ h₂₃ h₃₁) P_alg h2Q
      rw [cubicResCohomologyEquiv_of_cocycle h₁₂ h₂₃ h₃₁ L φ (kumHom P_alg) c_kum hcoc, hkum_eq]
      have hw₁L_ne : ι w₁ ≠ 0 := fun h0 ↦ ha₁
        ((map_eq_zero (algebraMap L (AlgebraicClosure L))).mp
          (by rw [← hw₁_sq, h0, zero_pow two_ne_zero]))
      have hw₂L_ne : ι w₂ ≠ 0 := fun h0 ↦ ha₂
        ((map_eq_zero (algebraMap L (AlgebraicClosure L))).mp
          (by rw [← hw₂_sq, h0, zero_pow two_ne_zero]))
      have hw₁L_fix : ∀ σ : Field.absoluteGaloisGroup L, σ.toAlgHom ((ι w₁) ^ 2) = (ι w₁) ^ 2 :=
        fun σ ↦ by rw [hw₁_sq]; exact σ.commutes a₁
      have hw₂L_fix : ∀ σ : Field.absoluteGaloisGroup L, σ.toAlgHom ((ι w₂) ^ 2) = (ι w₂) ^ 2 :=
        fun σ ↦ by rw [hw₂_sq]; exact σ.commutes a₂
      let z₁ := kummerZMod2CocycleOfRoot (ι w₁) hw₁L_ne hw₁L_fix
      let z₂ := kummerZMod2CocycleOfRoot (ι w₂) hw₂L_ne hw₂L_fix
      have hsplit_eq : ∀ σ : Field.absoluteGaloisGroup L,
          c_kum.1 σ = cubicTwoTorsionZMod2Equiv h₁₂ h₂₃ h₃₁ (z₁.1 σ, z₂.1 σ) := by
        intro σ
        apply Subtype.ext
        have hspec : (c_kum.1 σ).1 =
            (TopRep.res φ.toMonoidHom (numberFieldEllipticTopRep W)).ρ σ Q - Q :=
          abstractKummerCocycleOfDiv_spec hρ_L ι_2L (numberFieldTorsionInclTopRep_inj W 2)
            (numberFieldTorsionInclTopRep_range_iff W 2) Q
            (nsmul_orbit_sub_eq_zero_of_invariant P_alg h2Q) σ
        rw [hspec]
        change (TopRep.res φ.toMonoidHom (numberFieldEllipticTopRep W)).ρ σ Q - Q =
          cubicZMod2ToPoint (F := AlgebraicClosure K) two_ne_zero h₁₂ h₂₃ h₃₁ (z₁.1 σ, z₂.1 σ)
        have hsign₁_L := kummerZMod2CocycleOfRoot_apply_sign (ι w₁) hw₁L_ne hw₁L_fix σ
        have hsign₂_L := kummerZMod2CocycleOfRoot_apply_sign (ι w₂) hw₂L_ne hw₂L_fix σ
        let c₁_val := (z₁.1 σ).val
        let c₂_val := (z₂.1 σ).val
        have hw₁_gal : (φ σ).toAlgHom w₁ = (-1 : AlgebraicClosure K) ^ c₁_val * w₁ := by
          apply ι.injective; rw [hι_gal, map_mul, map_pow, map_neg, map_one]; exact hsign₁_L
        have hw₂_gal : (φ σ).toAlgHom w₂ = (-1 : AlgebraicClosure K) ^ c₂_val * w₂ := by
          apply ι.injective; rw [hι_gal, map_mul, map_pow, map_neg, map_one]; exact hsign₂_L
        have hε₁_sq : ((-1 : AlgebraicClosure K) ^ c₁_val) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm c₁_val 2, pow_mul, neg_one_sq, one_pow]
        have hε₂_sq : ((-1 : AlgebraicClosure K) ^ c₂_val) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm c₂_val 2, pow_mul, neg_one_sq, one_pow]
        obtain ⟨hs₁_gal, hs₂_gal, hs₃_gal⟩ :=
          hgal_s σ ((-1) ^ c₁_val) ((-1) ^ c₂_val) hw₁_gal hw₂_gal hε₁_sq hε₂_sq
        have hx_gal : (φ σ).toAlgHom x_alg = x_alg := by
          have hinv := P_alg.2 σ
          change Point.map (φ σ).toAlgHom P_alg.1 = P_alg.1 at hinv
          rw [hPa, Point.map_some, Point.some.injEq] at hinv
          exact hinv.1
        have hmap_Q :
            (TopRep.res φ.toMonoidHom (numberFieldEllipticTopRep W)).ρ σ Q =
              Point.some
                (cubicHalvingX x_alg ((-1) ^ c₁_val * s₁) ((-1) ^ c₂_val * s₂)
                  (((-1) ^ c₁_val * (-1) ^ c₂_val) * s₃))
                (cubicHalvingY ((-1) ^ c₁_val * s₁) ((-1) ^ c₂_val * s₂)
                  (((-1) ^ c₁_val * (-1) ^ c₂_val) * s₃))
                (cubicHalving_nonsingular two_ne_zero h₁₂ h₂₃ h₃₁
                  (by rw [mul_pow, hε₁_sq, one_mul, hs₁])
                  (by rw [mul_pow, hε₂_sq, one_mul, hs₂])
                  (by rw [mul_pow, mul_pow, hε₁_sq, hε₂_sq, one_mul, one_mul, hs₃])) := by
          change Point.map (φ σ).toAlgHom (cubicHalvingPt two_ne_zero h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃) = _
          dsimp [cubicHalvingPt]; rw [Point.map_some, Point.some.injEq]
          dsimp [cubicHalvingX, cubicHalvingY]
          simp only [map_add, map_mul, hx_gal, hs₁_gal, hs₂_gal, hs₃_gal, and_self]
        rw [hmap_Q]
        exact cubicHalvingPt_sign_sub two_ne_zero h₁₂ h₂₃ h₃₁ h_alg hs₁ hs₂ hs₃ hy_prod
          (z₁.1 σ) (z₂.1 σ)
      apply Prod.ext
      · apply (fieldSquareClassEquivZMod2Cocycle L).injective
        rw [AddEquiv.apply_symm_apply, fieldSquareClassEquivZMod2Cocycle_of_sq ha₁ (ι w₁) hw₁_sq]
        apply Subtype.ext; ext σ
        change ((cubicTwoTorsionZMod2Equiv h₁₂ h₂₃ h₃₁).symm (c_kum.1 σ)).1 = z₁.1 σ
        rw [hsplit_eq σ, AddEquiv.symm_apply_apply]
      · apply (fieldSquareClassEquivZMod2Cocycle L).injective
        rw [AddEquiv.apply_symm_apply, fieldSquareClassEquivZMod2Cocycle_of_sq ha₂ (ι w₂) hw₂_sq]
        apply Subtype.ext; ext σ
        change ((cubicTwoTorsionZMod2Equiv h₁₂ h₂₃ h₃₁).symm (c_kum.1 σ)).2 = z₂.1 σ
        rw [hsplit_eq σ, AddEquiv.symm_apply_apply]
    by_cases hx1 : x_L = algebraMap K L e₁
    · have hx_alg1 : x_alg = algebraMap K (AlgebraicClosure K) e₁ :=
        ι.injective (by rw [hx_ι, hx1, hι_K])
      have hy_alg0 : y_alg = 0 := by
        have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg (two_ne_zero (α := AlgebraicClosure K))
          h₁₂ h₂₃ h₃₁ x_alg y_alg).mp h_alg
        rw [hx_alg1, sub_self, zero_mul, zero_mul] at heq
        exact sq_eq_zero_iff.mp heq
      have h12L : algebraMap K L (e₁ - e₂) ≠ 0 :=
        fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero (algebraMap K L)).mp h))
      have h13L : algebraMap K L (e₁ - e₃) ≠ 0 :=
        fun h ↦ h₃₁ (sub_eq_zero.mp ((map_eq_zero (algebraMap K L)).mp h)).symm
      obtain ⟨r₂, hr₂⟩ := IsAlgClosed.isSquare (algebraMap K (AlgebraicClosure K) (e₁ - e₂))
      obtain ⟨r₃, hr₃⟩ := IsAlgClosed.isSquare (algebraMap K (AlgebraicClosure K) (e₁ - e₃))
      have hr₂_sq : r₂ ^ 2 = algebraMap K (AlgebraicClosure K) (e₁ - e₂) := by rw [sq]; exact hr₂.symm
      have hr₃_sq : r₃ ^ 2 = algebraMap K (AlgebraicClosure K) (e₁ - e₃) := by rw [sq]; exact hr₃.symm
      have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ h₁₂ (sub_eq_zero.mp
        ((map_eq_zero (algebraMap K (AlgebraicClosure K))).mp
          (by rw [← hr₂_sq, h0, zero_pow two_ne_zero])))
      refine ⟨algebraMap K L (e₁ - e₂) * algebraMap K L (e₁ - e₃),
        algebraMap K L (e₁ - e₂), mul_ne_zero h12L h13L, h12L,
        r₂ * r₃, r₂, 0, r₂, r₃,
        by rw [hx_alg1, sub_self, zero_pow two_ne_zero],
        by rw [hx_alg1, ← map_sub, hr₂_sq],
        by rw [hx_alg1, ← map_sub, hr₃_sq],
        by rw [zero_mul, zero_mul, hy_alg0],
        ?_, ?_, ?_, ?_⟩
      · dsimp only [cubicClassicalKummer]; split_ifs; rfl
      · rw [map_mul, mul_pow, ← map_pow, ← map_pow, hr₂_sq, hr₃_sq, hι_K, hι_K, map_mul]
      · rw [← map_pow, hr₂_sq, hι_K]
      · intro σ ε₁ ε₂ hw₁ hw₂ _ hε₂_sq
        refine ⟨by rw [map_zero, mul_zero], hw₂, ?_⟩
        rw [map_mul, hw₂] at hw₁
        apply mul_left_cancel₀ hr₂_ne
        calc r₂ * (φ σ).toAlgHom r₃
            = ε₂ * (ε₂ * r₂ * (φ σ).toAlgHom r₃) := by
                rw [← mul_assoc, ← mul_assoc, ← sq, hε₂_sq, one_mul]
          _ = ε₂ * (ε₁ * (r₂ * r₃)) := by rw [hw₁]
          _ = r₂ * ((ε₁ * ε₂) * r₃) := by ring
    · by_cases hx2 : x_L = algebraMap K L e₂
      · have hx_alg2 : x_alg = algebraMap K (AlgebraicClosure K) e₂ :=
          ι.injective (by rw [hx_ι, hx2, hι_K])
        have hy_alg0 : y_alg = 0 := by
          have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg
            (two_ne_zero (α := AlgebraicClosure K)) h₁₂ h₂₃ h₃₁ x_alg y_alg).mp h_alg
          rw [hx_alg2, sub_self, mul_zero, zero_mul] at heq
          exact sq_eq_zero_iff.mp heq
        have h21L : algebraMap K L (e₂ - e₁) ≠ 0 :=
          fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero (algebraMap K L)).mp h)).symm
        have h23L : algebraMap K L (e₂ - e₃) ≠ 0 :=
          fun h ↦ h₂₃ (sub_eq_zero.mp ((map_eq_zero (algebraMap K L)).mp h))
        obtain ⟨r₁, hr₁⟩ := IsAlgClosed.isSquare (algebraMap K (AlgebraicClosure K) (e₂ - e₁))
        obtain ⟨r₃, hr₃⟩ := IsAlgClosed.isSquare (algebraMap K (AlgebraicClosure K) (e₂ - e₃))
        have hr₁_sq : r₁ ^ 2 = algebraMap K (AlgebraicClosure K) (e₂ - e₁) := by rw [sq]; exact hr₁.symm
        have hr₃_sq : r₃ ^ 2 = algebraMap K (AlgebraicClosure K) (e₂ - e₃) := by rw [sq]; exact hr₃.symm
        have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ h₁₂ (sub_eq_zero.mp
          ((map_eq_zero (algebraMap K (AlgebraicClosure K))).mp
            (by rw [← hr₁_sq, h0, zero_pow two_ne_zero]))).symm
        refine ⟨algebraMap K L (e₂ - e₁),
          algebraMap K L (e₂ - e₁) * algebraMap K L (e₂ - e₃),
          h21L, mul_ne_zero h21L h23L,
          r₁, r₁ * r₃, r₁, 0, r₃,
          by rw [hx_alg2, ← map_sub, hr₁_sq],
          by rw [hx_alg2, sub_self, zero_pow two_ne_zero],
          by rw [hx_alg2, ← map_sub, hr₃_sq],
          by rw [mul_zero, zero_mul, hy_alg0],
          ?_, ?_, ?_, ?_⟩
        · dsimp only [cubicClassicalKummer]; split_ifs; rfl
        · rw [← map_pow, hr₁_sq, hι_K]
        · rw [map_mul, mul_pow, ← map_pow, ← map_pow, hr₁_sq, hr₃_sq, hι_K, hι_K, map_mul]
        · intro σ ε₁ ε₂ hw₁ hw₂ hε₁_sq _
          refine ⟨hw₁, by rw [map_zero, mul_zero], ?_⟩
          rw [map_mul, hw₁] at hw₂
          apply mul_left_cancel₀ hr₁_ne
          calc r₁ * (φ σ).toAlgHom r₃
              = ε₁ * (ε₁ * r₁ * (φ σ).toAlgHom r₃) := by
                  rw [← mul_assoc, ← mul_assoc, ← sq, hε₁_sq, one_mul]
            _ = ε₁ * (ε₂ * (r₁ * r₃)) := by rw [hw₂]
            _ = r₁ * ((ε₁ * ε₂) * r₃) := by ring
      · have ha₁ : x_L - algebraMap K L e₁ ≠ 0 := sub_ne_zero.mpr hx1
        have ha₂ : x_L - algebraMap K L e₂ ≠ 0 := sub_ne_zero.mpr hx2
        obtain ⟨s₁, hs₁_mul⟩ := IsAlgClosed.isSquare (x_alg - algebraMap K (AlgebraicClosure K) e₁)
        obtain ⟨s₂, hs₂_mul⟩ := IsAlgClosed.isSquare (x_alg - algebraMap K (AlgebraicClosure K) e₂)
        have hs₁ : s₁ ^ 2 = x_alg - algebraMap K (AlgebraicClosure K) e₁ := by rw [sq]; exact hs₁_mul.symm
        have hs₂ : s₂ ^ 2 = x_alg - algebraMap K (AlgebraicClosure K) e₂ := by rw [sq]; exact hs₂_mul.symm
        have hs₁_ne : s₁ ≠ 0 := fun h0 ↦ by
          have hsub0 : x_alg - algebraMap K (AlgebraicClosure K) e₁ = 0 := by
            rw [← hs₁, h0, zero_pow two_ne_zero]
          have hι0 := congrArg ι hsub0
          rw [map_sub, map_zero, hx_ι, hι_K, ← map_sub] at hι0
          exact ha₁ ((map_eq_zero (algebraMap L (AlgebraicClosure L))).mp hι0)
        have hs₂_ne : s₂ ≠ 0 := fun h0 ↦ by
          have hsub0 : x_alg - algebraMap K (AlgebraicClosure K) e₂ = 0 := by
            rw [← hs₂, h0, zero_pow two_ne_zero]
          have hι0 := congrArg ι hsub0
          rw [map_sub, map_zero, hx_ι, hι_K, ← map_sub] at hι0
          exact ha₂ ((map_eq_zero (algebraMap L (AlgebraicClosure L))).mp hι0)
        let s₃ : AlgebraicClosure K := y_alg / (s₁ * s₂)
        have heq_alg := (cubicTwoTorsionCurve_nonsingular_iff_alg
          (two_ne_zero (α := AlgebraicClosure K)) h₁₂ h₂₃ h₃₁ x_alg y_alg).mp h_alg
        have hs₃ : s₃ ^ 2 = x_alg - algebraMap K (AlgebraicClosure K) e₃ := by
          dsimp [s₃]
          rw [div_pow, mul_pow, heq_alg, hs₁, hs₂]
          have hd1 : x_alg - algebraMap K (AlgebraicClosure K) e₁ ≠ 0 := by
            rw [← hs₁]; exact pow_ne_zero 2 hs₁_ne
          have hd2 : x_alg - algebraMap K (AlgebraicClosure K) e₂ ≠ 0 := by
            rw [← hs₂]; exact pow_ne_zero 2 hs₂_ne
          field_simp [hd1, hd2]
        have hy_prod : s₁ * s₂ * s₃ = y_alg := by dsimp [s₃]; field_simp [hs₁_ne, hs₂_ne]
        refine ⟨x_L - algebraMap K L e₁, x_L - algebraMap K L e₂, ha₁, ha₂,
          s₁, s₂, s₁, s₂, s₃, hs₁, hs₂, hs₃, hy_prod, ?_, ?_, ?_, ?_⟩
        · dsimp only [cubicClassicalKummer]; split_ifs; rfl
        · rw [← map_pow, hs₁, map_sub, hx_ι, hι_K, map_sub]
        · rw [← map_pow, hs₂, map_sub, hx_ι, hι_K, map_sub]
        · intro σ ε₁ ε₂ hw₁ hw₂ hε₁_sq hε₂_sq
          refine ⟨hw₁, hw₂, ?_⟩
          have hy_gal : (φ σ).toAlgHom y_alg = y_alg := by
            have hinv := P_alg.2 σ
            change Point.map (φ σ).toAlgHom P_alg.1 = P_alg.1 at hinv
            rw [hPa, Point.map_some, Point.some.injEq] at hinv
            exact hinv.2
          dsimp [s₃]
          rw [map_div₀, map_mul, hy_gal, hw₁, hw₂]
          have hε₁_ne : ε₁ ≠ 0 := fun h0 ↦ by
            rw [h0, zero_pow two_ne_zero] at hε₁_sq; exact zero_ne_one hε₁_sq
          have hε₂_ne : ε₂ ≠ 0 := fun h0 ↦ by
            rw [h0, zero_pow two_ne_zero] at hε₂_sq; exact zero_ne_one hε₂_sq
          apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hε₁_ne hε₂_ne)
            (mul_ne_zero hs₁_ne hs₂_ne))
          calc (ε₁ * ε₂ * (s₁ * s₂)) * (y_alg / (ε₁ * s₁ * (ε₂ * s₂)))
              = y_alg := by field_simp
            _ = (ε₁ ^ 2 * ε₂ ^ 2) * ((s₁ * s₂) * (y_alg / (s₁ * s₂))) := by
                rw [hε₁_sq, hε₂_sq]; field_simp
            _ = (ε₁ * ε₂ * (s₁ * s₂)) * ((ε₁ * ε₂) * (y_alg / (s₁ * s₂))) := by ring

theorem cubicGlobalCohomologyEquiv_globalKummerHom {K : Type} [Field K] [CharZero K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (P : (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point) :
    cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁
        (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ P) =
      cubicClassicalKummer h₁₂ h₂₃ h₃₁ K
        (fieldBaseChangePointEquiv (cubicTwoTorsionCurve e₁ e₂ e₃) P) := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let P_K := fieldBaseChangePointEquiv W P
  let P_alg := numberFieldEllipticAlgInvariantsEquiv W P
  have hmatch : PointCoordsMatch (RingHom.id (AlgebraicClosure K)) P_K P_alg.1 := by
    have hEq : P_alg.1 = Point.map (W' := W.toAffine) (Algebra.ofId K (AlgebraicClosure K)) P_K :=
      rfl
    rcases hPK : P_K with _ | ⟨x_K, y_K, h_K⟩
    · exact Or.inl ⟨rfl, by rw [hEq, hPK]; rfl⟩
    · refine Or.inr ⟨x_K, y_K, h_K,
        algebraMap K (AlgebraicClosure K) x_K,
        algebraMap K (AlgebraicClosure K) y_K,
        (W.toAffine.baseChange_nonsingular (Algebra.ofId K (AlgebraicClosure K)).injective
          x_K y_K).mpr h_K,
        rfl, ?_, rfl, rfl⟩
      rw [hEq, hPK, Point.map_some]; rfl
  exact cubicResCohomologyEquiv_abstractKummer h₁₂ h₂₃ h₃₁ K
    (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
    (RingHom.id (AlgebraicClosure K))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) P_K P_alg hmatch

theorem exists_numberFieldCompletion_point_coords_match {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (pl : NumberFieldPlace K)
    (P_alg : (TopRep.res
      (Field.absoluteGaloisGroup.map (algebraMap K (numberFieldCompletion K pl))).toMonoidHom
      (numberFieldEllipticTopRep W)).ρ.invariants) :
    ∃ P_v : (W.toAffine.baseChange (numberFieldCompletion K pl)).Point,
      PointCoordsMatch (algClosureMapOfRingHom (algebraMap K (numberFieldCompletion K pl)))
        P_v P_alg.1 := by
  let f_v := algebraMap K (numberFieldCompletion K pl)
  let ι_v := algClosureMapOfRingHom f_v
  rcases hPa : P_alg.1 with _ | ⟨x_alg, y_alg, h_alg⟩
  · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · have hx_fix : ∀ σ : Field.absoluteGaloisGroup (numberFieldCompletion K pl),
        σ.toAlgHom (ι_v x_alg) = ι_v x_alg := fun σ ↦ by
      rw [← algClosureMapOfRingHom_comm_galois f_v σ x_alg]
      have hinv := P_alg.2 σ
      change Point.map (Field.absoluteGaloisGroup.map f_v σ).toAlgHom P_alg.1 = P_alg.1 at hinv
      rw [hPa, Point.map_some, Point.some.injEq] at hinv
      rw [hinv.1]
    have hy_fix : ∀ σ : Field.absoluteGaloisGroup (numberFieldCompletion K pl),
        σ.toAlgHom (ι_v y_alg) = ι_v y_alg := fun σ ↦ by
      rw [← algClosureMapOfRingHom_comm_galois f_v σ y_alg]
      have hinv := P_alg.2 σ
      change Point.map (Field.absoluteGaloisGroup.map f_v σ).toAlgHom P_alg.1 = P_alg.1 at hinv
      rw [hPa, Point.map_some, Point.some.injEq] at hinv
      rw [hinv.2]
    obtain ⟨x_v, hx_v⟩ := mem_range_algebraMap_of_galois_fixed (ι_v x_alg) hx_fix
    obtain ⟨y_v, hy_v⟩ := mem_range_algebraMap_of_galois_fixed (ι_v y_alg) hy_fix
    have hns_v : (W.toAffine.baseChange (numberFieldCompletion K pl)).Nonsingular x_v y_v := by
      let _ : Algebra K (AlgebraicClosure (numberFieldCompletion K pl)) :=
        ((algebraMap (numberFieldCompletion K pl)
          (AlgebraicClosure (numberFieldCompletion K pl))).comp f_v).toAlgebra
      let ι_alg : AlgebraicClosure K →ₐ[K] AlgebraicClosure (numberFieldCompletion K pl) :=
        { ι_v with commutes' := fun k ↦ algClosureMapOfRingHom_comm_algebraMap f_v k }
      let j_alg : numberFieldCompletion K pl →ₐ[K]
          AlgebraicClosure (numberFieldCompletion K pl) :=
        { algebraMap (numberFieldCompletion K pl)
            (AlgebraicClosure (numberFieldCompletion K pl)) with commutes' := fun _ ↦ rfl }
      have hns_algv :
          (W.toAffine.baseChange (AlgebraicClosure (numberFieldCompletion K pl))).Nonsingular
            (ι_v x_alg) (ι_v y_alg) :=
        (W.toAffine.baseChange_nonsingular ι_alg.injective x_alg y_alg).mpr h_alg
      rw [← hx_v, ← hy_v] at hns_algv
      exact (W.toAffine.baseChange_nonsingular j_alg.injective x_v y_v).mp hns_algv
    exact ⟨Point.some x_v y_v hns_v,
      Or.inr ⟨x_v, y_v, hns_v, x_alg, y_alg, h_alg, rfl, rfl, hx_v.symm, hy_v.symm⟩⟩

/-- **Local `2`-Selmer Square-Class Descent Over Any Number Field `K`**:
For every `s ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁` and every place `pl : NumberFieldPlace K`,
there exists a `K_pl`-rational point `P_v` matching the localized global square-class pair. -/
theorem exists_local_completion_point_of_mem_cubicNumberFieldTwoSelmer
    {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (s : continuousCohomology 1 (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2))
    (hs : s ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁)
    (pl : NumberFieldPlace K) :
    ∃ P_v : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange
        (numberFieldCompletion K pl)).Point,
      (mapFieldSquareClassHom (algebraMap K (numberFieldCompletion K pl))
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1,
       mapFieldSquareClassHom (algebraMap K (numberFieldCompletion K pl))
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).2) =
        cubicClassicalKummer h₁₂ h₂₃ h₃₁ (numberFieldCompletion K pl) P_v := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  obtain ⟨P_alg, hP_alg⟩ := hs pl
  obtain ⟨P_v, hmatch⟩ := exists_numberFieldCompletion_point_coords_match W pl P_alg
  refine ⟨P_v, ?_⟩
  rw [← cubicLocalCohomologyEquiv_res h₁₂ h₂₃ h₃₁ pl s, ← hP_alg]
  let f_v := algebraMap K (numberFieldCompletion K pl)
  exact cubicResCohomologyEquiv_abstractKummer h₁₂ h₂₃ h₃₁ (numberFieldCompletion K pl)
    (Field.absoluteGaloisGroup.map f_v)
    (algClosureMapOfRingHom f_v)
    (algClosureMapOfRingHom_comm_algebraMap f_v)
    (algClosureMapOfRingHom_comm_galois f_v)
    P_v P_alg hmatch

/-- Curve-equality equivalence on `numberFieldShaPrimary W p` and torsion points. -/
def numberFieldShaPrimaryEquivOfEq {K : Type} [Field K] [NumberField K]
    {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂) (p : ℕ) :
    numberFieldShaPrimary W₁ p ≃+ numberFieldShaPrimary W₂ p := by
  subst h; exact AddEquiv.refl _

/-- **Number-Field Height Descent Rank-Zero & `Ш[2^∞] = 0` Theorem**:
If `W = cubicTwoTorsionCurve e₁ e₂ e₃` over a number field `K` has a finite list `F_tors` of
torsion points in `W(K)` whose Kummer images cover `cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁`, then
`(∀ P : W.toAffine.Point, IsOfFinAddOrder P)` and `Subsingleton (numberFieldShaPrimary W 2)`. -/
theorem rank_zero_and_subsingleton_shaPrimary_two_of_torsion_cover
    {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (F_tors : Finset (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point)
    (hF_tors : ∀ T ∈ F_tors, IsOfFinAddOrder T)
    (hcover : ∀ s : continuousCohomology 1
        (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2),
      s ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ →
      ∃ T ∈ F_tors, cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T = s) :
    (∀ P : (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point, IsOfFinAddOrder P) ∧
    Subsingleton (numberFieldShaPrimary (cubicTwoTorsionCurve e₁ e₂ e₃) 2) := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  have _ : W.IsElliptic := cubicTwoTorsionCurve_isElliptic_field two_ne_zero h₁₂ h₂₃ h₃₁
  have _ : W.toAffine.IsElliptic := by change W.IsElliptic; infer_instance
  refine ⟨?_, ?_⟩
  · -- Step 1: `W(K) ⧸ 2 • W(K)` is finite (covered by `F_tors`), so `AddCommGroup.fg_of_descent'`
    -- proves `AddGroup.FG W.toAffine.Point`!
    let H₂ := (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range
    have hdiv_tors : ∀ P : W.toAffine.Point,
        ∃ T ∈ F_tors, ∃ Q : W.toAffine.Point, P = T + (2 : ℕ) • Q := by
      intro P
      obtain ⟨T, hTF, hkum⟩ := hcover (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ P)
        (cubicGlobalTwoKummerHom_mem_twoSelmer h₁₂ h₂₃ h₃₁ P)
      have hdiff0 : cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ (P - T) = 0 := by
        rw [map_sub, hkum, sub_self]
      obtain ⟨Q, hQ⟩ := (cubicGlobalTwoKummerHom_eq_zero_iff h₁₂ h₂₃ h₃₁ (P - T)).mp hdiff0
      exact ⟨T, hTF, Q, by dsimp only at hQ; rw [← sub_eq_iff_eq_add', hQ]⟩
    have hfin_quot : Finite (W.toAffine.Point ⧸ H₂) := by
      let g : F_tors → (W.toAffine.Point ⧸ H₂) := fun T ↦ QuotientAddGroup.mk T.1
      have hsurj : Function.Surjective g := by
        intro q
        obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective q
        obtain ⟨T, hTF, Q, hPQ⟩ := hdiv_tors P
        refine ⟨⟨T, hTF⟩, ?_⟩
        dsimp [g]
        rw [QuotientAddGroup.eq, neg_add_eq_sub]
        refine ⟨Q, ?_⟩
        change (2 : ℕ) • Q = P - T
        rw [hPQ]; abel
      exact Finite.of_surjective g hsurj
    have hH₂_finIdx : H₂.FiniteIndex := ⟨Nat.card_ne_zero.mpr ⟨inferInstance, hfin_quot⟩⟩
    obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law W.toAffine
    have hnonneg : ∀ P : W.toAffine.Point, 0 ≤ P.naiveHeight :=
      fun P ↦ P.naiveHeight_eq_logHeight ▸ Height.logHeight_nonneg P.xRep
    have hFG : AddGroup.FG W.toAffine.Point :=
      AddCommGroup.fg_of_descent' hH₂_finIdx hnonneg hC
    -- Step 2: By `AddCommGroup.equiv_free_prod_directSum_zmod`, `W(K) ≃+ (Fin r → ℤ) × T_fin`;
    -- `2`-divisibility modulo torsion forces `r = 0`, so every point in `W(K)` is torsion!
    obtain ⟨r, ι, hfin_ι, p_f, hp_f, e_exp, ⟨iso⟩⟩ :=
      @AddCommGroup.equiv_free_prod_directSum_zmod W.toAffine.Point _ hFG
    let _ : Fintype ι := hfin_ι
    let T_fin := DirectSum ι fun i ↦ ZMod (p_f i ^ e_exp i)
    have _ : ∀ i : ι, NeZero (p_f i ^ e_exp i) :=
      fun i ↦ ⟨pow_ne_zero (e_exp i) (hp_f i).ne_zero⟩
    have _ : Finite T_fin :=
      Finite.of_equiv (∀ i : ι, ZMod (p_f i ^ e_exp i)) DFinsupp.equivFunOnFintype.symm
    let iso' : W.toAffine.Point ≃+ (Fin r → ℤ) × T_fin :=
      iso.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv.prodCongr
        (AddEquiv.refl T_fin))
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
      let i₀ : Fin r := ⟨0, hr_pos⟩
      let P₀ : W.toAffine.Point := iso'.symm (Pi.single i₀ 1, 0)
      obtain ⟨T, hTF, Q, hP₀⟩ := hdiv_tors P₀
      have hT_fst0 : (iso' T).1 = 0 := by
        obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hF_tors T hTF)
        ext j
        have hj := congrFun (congrArg Prod.fst (show iso' (n • T) = 0 by rw [hn0, map_zero])) j
        rw [map_nsmul] at hj
        change n • ((iso' T).1 j) = 0 at hj
        rw [nsmul_eq_mul] at hj
        exact (mul_eq_zero.mp hj).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne')
      have h1_even : (1 : ℤ) = 2 * ((iso' Q).1 i₀) := by
        have hfst := congrFun (congrArg Prod.fst (congrArg iso' hP₀)) i₀
        rw [iso'.apply_symm_apply, map_add, map_nsmul] at hfst
        change (Pi.single i₀ (1 : ℤ) : Fin r → ℤ) i₀ =
          (iso' T).1 i₀ + (2 : ℕ) • ((iso' Q).1 i₀) at hfst
        rw [Pi.single_eq_same, hT_fst0, Pi.zero_apply, zero_add, nsmul_eq_mul] at hfst
        exact hfst
      omega
    subst hr0
    have _ : Finite W.toAffine.Point :=
      Finite.of_equiv ((Fin 0 → ℤ) × T_fin) iso'.symm.toEquiv
    exact fun P ↦ isOfFinAddOrder_of_finite P
  · -- Step 3: `Ш(W/K)[2] = 0 ⟹ Ш(W/K)[2^∞] = 0` (`Subsingleton`)!
    have hsha2_zero : ∀ z : numberFieldTateShafarevich W, (2 : ℕ) • z = 0 → z = 0 := by
      intro z hz2
      have hz2_val : (2 : ℕ) • z.1 = 0 := congrArg Subtype.val hz2
      obtain ⟨s, hs⟩ :=
        (mem_range_cubicGlobalTorsionInclCohomologyHom_iff h₁₂ h₂₃ h₃₁ z.1).mpr hz2_val
      have hs_sel : s ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ := by
        rw [mem_cubicNumberFieldTwoSelmer_iff_mem_tateShafarevich, hs]
        exact z.2
      obtain ⟨T, _, rfl⟩ := hcover s hs_sel
      have h0 : numberFieldGlobalTorsionInclCohomologyHom W 2
          (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T) = 0 :=
        (mem_range_cubicGlobalTwoKummerHom_iff h₁₂ h₂₃ h₃₁ _).mp ⟨T, rfl⟩
      exact Subtype.ext (hs.symm.trans h0)
    have hind : ∀ (k : ℕ) (z : numberFieldTateShafarevich W), (2 ^ k) • z = 0 → z = 0 := by
      intro k
      induction k with
      | zero => intro z hz; simpa using hz
      | succ k ih =>
        intro z hz
        rw [pow_succ', mul_nsmul'] at hz
        exact ih z (hsha2_zero ((2 ^ k) • z) hz)
    refine ⟨fun x₁ x₂ ↦ Subtype.ext ?_⟩
    rcases x₁ with ⟨z₁, k₁, hk₁⟩
    rcases x₂ with ⟨z₂, k₂, hk₂⟩
    exact (hind k₁ z₁ hk₁).trans (hind k₂ z₂ hk₂).symm

end NumberFieldCubicTwoTorsionKummerAndSelmer

end TruthMines.CyclicCubicTwoPartBsd

end
