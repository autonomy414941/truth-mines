module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.BochnerCharts
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold.CircleCocycle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbit Space Topology, Regular Manifold Locus, and Asymptotic End Strip

Builds the foundational point-set and differential topology of the `U(1)²` orbit spaces
`BAll S = S.slice / T²`, `BInt S = S.SliceInt / T²`, and `BReg S = sliceIntReg S / T²`:

1. Generic compact-`T²` quotient topology (`TorusActionSpec`): `IsOpenMap`, `IsClosedMap`,
   `T2Space`, `SecondCountableTopology`, and path-connected fibers.
2. Universal puncture-connectedness lemma (`isConnected_of_dense_puncture`) and punctured
   Euclidean disk connectedness helpers.
3. Concrete orbit spaces `BAll S`, `BInt S`, `BRegSet S`, `BReg S`, `inclIntToAll : BInt S → BAll S`
   (`IsOpenEmbedding` with complement `qAll '' horizon`), and connectedness of `sliceIntReg S` and
   `BReg S`.
4. Free regular locus `BFreeSet S ⊆ BRegSet S`, discreteness of exceptional orbits (`m > 1`),
   connectedness of `BFreeSet S`, and smooth `C^∞` `OpenPartialHomeomorph` charts and transitions
   on `BFreeSet S` induced by `RegularSliceChart` (`m = 1`).
5. Closed embedded asymptotic end half-strip `endStripSlice S R` in `BAll S` and `BInt S`
   (using `g(Φ₁, Φ₁) ≥ p² / 2` coercivity for closedness and `S.endChartInv` for an explicit
   smooth inverse), together with the global glued `stripMonopoleOnBAll` / `stripMonopoleOnBInt`
   maps.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold

open Filter Matrix Set Topology
open scoped ContDiff Manifold Real
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## Section 1: Generic Compact-`T²` Quotient Topology -/

section TorusQuotientTopology

/-- A continuous `2π`-periodic `ℝ × ℝ` action (`T²`-action) on a topological space `X`. -/
structure TorusActionSpec (X : Type*) [TopologicalSpace X] where
  act : ℝ → ℝ → X → X
  act_cont : Continuous (fun p : (ℝ × ℝ) × X => act p.1.1 p.1.2 p.2)
  act_zero : ∀ x, act 0 0 x = x
  act_add : ∀ a₁ a₂ b₁ b₂ x, act (a₁ + b₁) (a₂ + b₂) x = act a₁ a₂ (act b₁ b₂ x)
  act_per₁ : ∀ θ₁ θ₂ x, act (θ₁ + 2 * Real.pi) θ₂ x = act θ₁ θ₂ x
  act_per₂ : ∀ θ₁ θ₂ x, act θ₁ (θ₂ + 2 * Real.pi) x = act θ₁ θ₂ x

namespace TorusActionSpec

variable {X : Type*} [TopologicalSpace X] (A : TorusActionSpec X)

def homeo (θ₁ θ₂ : ℝ) : X ≃ₜ X where
  toFun := A.act θ₁ θ₂
  invFun := A.act (-θ₁) (-θ₂)
  left_inv x := by rw [← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]
  right_inv x := by rw [← A.act_add, add_neg_cancel, add_neg_cancel, A.act_zero]
  continuous_toFun := A.act_cont.comp ((continuous_const (y := (θ₁, θ₂))).prodMk continuous_id)
  continuous_invFun := A.act_cont.comp ((continuous_const (y := (-θ₁, -θ₂))).prodMk continuous_id)

def setoid : Setoid X where
  r x y := ∃ θ₁ θ₂ : ℝ, A.act θ₁ θ₂ x = y
  iseqv :=
    { refl := fun x => ⟨0, 0, A.act_zero x⟩
      symm := fun ⟨θ₁, θ₂, h⟩ => ⟨-θ₁, -θ₂, by
        rw [← h, ← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]⟩
      trans := fun ⟨a₁, a₂, ha⟩ ⟨b₁, b₂, hb⟩ => ⟨b₁ + a₁, b₂ + a₂, by
        rw [A.act_add, ha, hb]⟩ }

abbrev Quot : Type _ := Quotient A.setoid

def proj : X → A.Quot := Quotient.mk A.setoid

theorem continuous_proj : Continuous A.proj := continuous_quot_mk

theorem proj_surj : Function.Surjective A.proj := Quotient.mk_surjective

theorem proj_act (θ₁ θ₂ : ℝ) (x : X) : A.proj (A.act θ₁ θ₂ x) = A.proj x :=
  Quotient.sound ⟨-θ₁, -θ₂, by rw [← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]⟩

theorem proj_eq_iff (x y : X) : A.proj x = A.proj y ↔ ∃ θ₁ θ₂ : ℝ, A.act θ₁ θ₂ x = y :=
  Quotient.eq (r := A.setoid)

theorem act_period_z (m n : ℤ) (θ₁ θ₂ : ℝ) (x : X) :
    A.act (θ₁ + m * (2 * Real.pi)) (θ₂ + n * (2 * Real.pi)) x = A.act θ₁ θ₂ x :=
  periodic_z_action A.act A.act_per₁ A.act_per₂ m n θ₁ θ₂ x

/-- The fundamental compact period square `[0, 2π] × [0, 2π]`. -/
def fundSquare : Set (ℝ × ℝ) := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)

theorem isCompact_fundSquare : IsCompact fundSquare :=
  isCompact_Icc.prod isCompact_Icc

theorem exists_mem_fundSquare (θ₁ θ₂ : ℝ) (x : X) :
    ∃ t ∈ fundSquare, A.act t.1 t.2 x = A.act θ₁ θ₂ x := by
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let k₁ : ℤ := Int.floor (θ₁ / (2 * Real.pi))
  let k₂ : ℤ := Int.floor (θ₂ / (2 * Real.pi))
  let t₁ : ℝ := θ₁ - k₁ * (2 * Real.pi)
  let t₂ : ℝ := θ₂ - k₂ * (2 * Real.pi)
  refine ⟨(t₁, t₂), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have hle : (k₁ : ℝ) ≤ θ₁ / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hle
    dsimp only [t₁]; linarith
  · have hlt : θ₁ / (2 * Real.pi) < (k₁ : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hlt
    dsimp only [t₁]; linarith
  · have hle : (k₂ : ℝ) ≤ θ₂ / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hle
    dsimp only [t₂]; linarith
  · have hlt : θ₂ / (2 * Real.pi) < (k₂ : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hlt
    dsimp only [t₂]; linarith
  · have h1 : θ₁ = t₁ + k₁ * (2 * Real.pi) := by dsimp only [t₁]; ring
    have h2 : θ₂ = t₂ + k₂ * (2 * Real.pi) := by dsimp only [t₂]; ring
    rw [h1, h2]; exact (A.act_period_z k₁ k₂ t₁ t₂ x).symm

/-- Orbit saturation of a subset `U ⊆ X`. -/
def sat (U : Set X) : Set X := A.proj ⁻¹' (A.proj '' U)

theorem mem_sat_iff {U : Set X} {x : X} :
    x ∈ A.sat U ↔ ∃ θ₁ θ₂ : ℝ, A.act θ₁ θ₂ x ∈ U := by
  constructor
  · rintro ⟨u, hu, heq⟩
    obtain ⟨θ₁, θ₂, h⟩ := (A.proj_eq_iff u x).mp heq
    exact ⟨-θ₁, -θ₂, by rw [← h, ← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]; exact hu⟩
  · rintro ⟨θ₁, θ₂, hu⟩
    exact ⟨A.act θ₁ θ₂ x, hu, A.proj_act θ₁ θ₂ x⟩

theorem subset_sat (U : Set X) : U ⊆ A.sat U :=
  fun x hx => A.mem_sat_iff.mpr ⟨0, 0, by rw [A.act_zero]; exact hx⟩

theorem sat_eq_iUnion (U : Set X) : A.sat U = ⋃ p : ℝ × ℝ, A.homeo p.1 p.2 '' U := by
  ext x
  simp only [A.mem_sat_iff, mem_iUnion, mem_image]
  constructor
  · rintro ⟨θ₁, θ₂, hx⟩
    refine ⟨(-θ₁, -θ₂), A.act θ₁ θ₂ x, hx, ?_⟩
    change A.act (-θ₁) (-θ₂) (A.act θ₁ θ₂ x) = x
    rw [← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]
  · rintro ⟨p, u, hu, h⟩
    change A.act p.1 p.2 u = x at h
    exact ⟨-p.1, -p.2, by rw [← h, ← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]; exact hu⟩

theorem isOpen_sat {U : Set X} (hU : IsOpen U) : IsOpen (A.sat U) := by
  rw [A.sat_eq_iUnion]
  exact isOpen_iUnion fun p => (A.homeo p.1 p.2).isOpenMap U hU

theorem isOpenMap_proj : IsOpenMap A.proj := by
  intro U hU
  rw [isOpen_coinduced]
  exact A.isOpen_sat hU

theorem isClosed_sat {F : Set X} (hF : IsClosed F) : IsClosed (A.sat F) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hloc : ∀ t ∈ fundSquare, ∃ (Ut : Set (ℝ × ℝ)) (Vt : Set X),
      IsOpen Ut ∧ t ∈ Ut ∧ IsOpen Vt ∧ x ∈ Vt ∧
      ∀ s ∈ Ut, ∀ y ∈ Vt, A.act s.1 s.2 y ∉ F := by
    intro t _
    have hnotF : A.act t.1 t.2 x ∈ Fᶜ := fun h => hx (A.mem_sat_iff.mpr ⟨t.1, t.2, h⟩)
    have hpre_open : IsOpen ((fun p : (ℝ × ℝ) × X => A.act p.1.1 p.1.2 p.2) ⁻¹' Fᶜ) :=
      hF.isOpen_compl.preimage A.act_cont
    obtain ⟨Ut, Vt, hUto, hVto, htU, hxV, hsub⟩ :=
      isOpen_prod_iff.mp hpre_open t x hnotF
    exact ⟨Ut, Vt, hUto, htU, hVto, hxV, fun s hs y hy => hsub (Set.mk_mem_prod hs hy)⟩
  choose Ut Vt hUto htU hVto hxV hsub using hloc
  let Ufun : fundSquare → Set (ℝ × ℝ) := fun t => Ut t.1 t.2
  have hcov : fundSquare ⊆ ⋃ t : fundSquare, Ufun t := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, htU t ht⟩
  obtain ⟨Sfin, hSfin⟩ := isCompact_fundSquare.elim_finite_subcover Ufun (fun t => hUto t.1 t.2) hcov
  let V : Set X := ⋂ t ∈ Sfin, Vt t.1 t.2
  refine ⟨V, ?_, isOpen_biInter_finset fun t _ => hVto t.1 t.2, mem_iInter₂.mpr fun t _ => hxV t.1 t.2⟩
  intro y hy hysat
  obtain ⟨θ₁, θ₂, hyF⟩ := A.mem_sat_iff.mp hysat
  obtain ⟨s, hs_sq, hs_eq⟩ := A.exists_mem_fundSquare θ₁ θ₂ y
  have hs_cov := hSfin hs_sq
  simp only [mem_iUnion] at hs_cov
  obtain ⟨t, htS, hst⟩ := hs_cov
  have hyVt : y ∈ Vt t.1 t.2 := mem_iInter₂.mp hy t htS
  exact hsub t.1 t.2 s hst y hyVt (hs_eq.symm ▸ hyF)

theorem isClosedMap_proj : IsClosedMap A.proj := by
  intro F hF
  rw [isClosed_coinduced]
  exact A.isClosed_sat hF

theorem isCompact_orbit (x : X) : IsCompact (A.sat {x}) := by
  have heq : A.sat {x} = (fun t : ℝ × ℝ => A.act t.1 t.2 x) '' fundSquare := by
    ext y
    simp only [A.mem_sat_iff, mem_singleton_iff, mem_image]
    constructor
    · rintro ⟨θ₁, θ₂, hy⟩
      obtain ⟨t, ht, hteq⟩ := A.exists_mem_fundSquare (-θ₁) (-θ₂) x
      refine ⟨t, ht, ?_⟩
      rw [hteq, ← hy, ← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]
    · rintro ⟨t, _, rfl⟩
      exact ⟨-t.1, -t.2, by rw [← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]⟩
  rw [heq]
  exact isCompact_fundSquare.image (A.act_cont.comp (continuous_id.prodMk continuous_const))

theorem t2Space_quot [T2Space X] : T2Space A.Quot := by
  constructor
  intro b₁ b₂ hne
  induction b₁ using Quotient.ind with
  | _ x₁ =>
    induction b₂ using Quotient.ind with
    | _ x₂ =>
      have hdisj_orb : Disjoint (A.sat {x₁}) (A.sat {x₂}) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        obtain ⟨a₁, a₂, ha⟩ := A.mem_sat_iff.mp hz1
        obtain ⟨c₁, c₂, hc⟩ := A.mem_sat_iff.mp hz2
        simp only [mem_singleton_iff] at ha hc
        apply hne
        change A.proj x₁ = A.proj x₂
        rw [← ha, ← hc, A.proj_act, A.proj_act]
      have hsep_pt : ∀ a ∈ A.sat {x₁}, ∃ U V : Set X,
          IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ A.sat {x₂} ⊆ V ∧ Disjoint U V := by
        intro a ha
        have hloc : ∀ b ∈ A.sat {x₂}, ∃ U V : Set X,
            IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V := fun b hb =>
          t2_separation fun hab => Set.disjoint_left.mp hdisj_orb ha (hab ▸ hb)
        choose Ub Vb hUo hVo haU hbV hdj using hloc
        let Vfun : A.sat {x₂} → Set X := fun b => Vb b.1 b.2
        have hcov : A.sat {x₂} ⊆ ⋃ b : A.sat {x₂}, Vfun b := fun b hb =>
          mem_iUnion.mpr ⟨⟨b, hb⟩, hbV b hb⟩
        obtain ⟨Sfin, hSfin⟩ := (A.isCompact_orbit x₂).elim_finite_subcover Vfun
          (fun b => hVo b.1 b.2) hcov
        refine ⟨⋂ b ∈ Sfin, Ub b.1 b.2, ⋃ b ∈ Sfin, Vb b.1 b.2,
          isOpen_biInter_finset fun b _ => hUo b.1 b.2,
          isOpen_biUnion fun b _ => hVo b.1 b.2,
          mem_iInter₂.mpr fun b _ => haU b.1 b.2,
          by simpa [Vfun] using hSfin, ?_⟩
        rw [Set.disjoint_left]
        intro z hzU hzV
        obtain ⟨b, hbS, hzVb⟩ := mem_iUnion₂.mp hzV
        exact Set.disjoint_left.mp (hdj b.1 b.2) (mem_iInter₂.mp hzU b hbS) hzVb
      choose Ua Va hUao hVao haUa hO2Va hdjA using hsep_pt
      let Ufun : A.sat {x₁} → Set X := fun a => Ua a.1 a.2
      have hcov1 : A.sat {x₁} ⊆ ⋃ a : A.sat {x₁}, Ufun a := fun a ha =>
        mem_iUnion.mpr ⟨⟨a, ha⟩, haUa a ha⟩
      obtain ⟨Tfin, hTfin⟩ := (A.isCompact_orbit x₁).elim_finite_subcover Ufun
        (fun a => hUao a.1 a.2) hcov1
      let U₁ : Set X := ⋃ a ∈ Tfin, Ua a.1 a.2
      let U₂ : Set X := ⋂ a ∈ Tfin, Va a.1 a.2
      have hU1o : IsOpen U₁ := isOpen_biUnion fun a _ => hUao a.1 a.2
      have hU2o : IsOpen U₂ := isOpen_biInter_finset fun a _ => hVao a.1 a.2
      have hO1_sub : A.sat {x₁} ⊆ U₁ := by simpa [U₁, Ufun] using hTfin
      have hO2_sub : A.sat {x₂} ⊆ U₂ := fun z hz => mem_iInter₂.mpr fun a _ => hO2Va a.1 a.2 hz
      have hU12_disj : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        obtain ⟨a, haT, hza⟩ := mem_iUnion₂.mp hz1
        exact Set.disjoint_left.mp (hdjA a.1 a.2) hza (mem_iInter₂.mp hz2 a haT)
      let V₁ : Set X := (A.sat U₁ᶜ)ᶜ
      let V₂ : Set X := (A.sat U₂ᶜ)ᶜ
      have hV1o : IsOpen V₁ := (A.isClosed_sat hU1o.isClosed_compl).isOpen_compl
      have hV2o : IsOpen V₂ := (A.isClosed_sat hU2o.isClosed_compl).isOpen_compl
      have hx1_V1 : x₁ ∈ V₁ := by
        intro h
        obtain ⟨θ₁, θ₂, hnot⟩ := A.mem_sat_iff.mp h
        apply hnot
        exact hO1_sub (A.mem_sat_iff.mpr ⟨-θ₁, -θ₂, by
          rw [← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]; rfl⟩)
      have hx2_V2 : x₂ ∈ V₂ := by
        intro h
        obtain ⟨θ₁, θ₂, hnot⟩ := A.mem_sat_iff.mp h
        apply hnot
        exact hO2_sub (A.mem_sat_iff.mpr ⟨-θ₁, -θ₂, by
          rw [← A.act_add, neg_add_cancel, neg_add_cancel, A.act_zero]; rfl⟩)
      refine ⟨A.proj '' V₁, A.proj '' V₂, A.isOpenMap_proj V₁ hV1o, A.isOpenMap_proj V₂ hV2o,
        ⟨x₁, hx1_V1, rfl⟩, ⟨x₂, hx2_V2, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
      obtain ⟨θ₁, θ₂, hy⟩ := (A.proj_eq_iff y₂ y₁).mp heq
      have hy1_U1 : y₁ ∈ U₁ := by
        by_contra hnot; exact hy₁ (A.subset_sat U₁ᶜ hnot)
      have hy1_U2 : y₁ ∈ U₂ := by
        by_contra hnot
        apply hy₂
        exact A.mem_sat_iff.mpr ⟨θ₁, θ₂, hy ▸ hnot⟩
      exact Set.disjoint_left.mp hU12_disj hy1_U1 hy1_U2

theorem secondCountable_quot [SecondCountableTopology X] : SecondCountableTopology A.Quot := by
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
  refine ⟨⟨(fun U => A.proj '' U) '' B, hB_count.image _, ?_⟩⟩
  refine TopologicalSpace.IsTopologicalBasis.eq_generateFrom
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_)
  · rintro _ ⟨U, hU, rfl⟩
    exact A.isOpenMap_proj U (hB_basis.isOpen hU)
  · intro b W hb hWo
    induction b using Quotient.ind with
    | _ x =>
      have hx : x ∈ A.proj ⁻¹' W := hb
      obtain ⟨U, hUB, hxU, hUW⟩ := hB_basis.mem_nhds_iff.mp ((hWo.preimage A.continuous_proj).mem_nhds hx)
      exact ⟨A.proj '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, Set.image_subset_iff.mpr hUW⟩

theorem connectedSpace_quot [ConnectedSpace X] : ConnectedSpace A.Quot :=
  A.proj_surj.connectedSpace A.continuous_proj

theorem isPathConnected_fiber (b : A.Quot) : IsPathConnected (A.proj ⁻¹' {b}) := by
  induction b using Quotient.ind with
  | _ x =>
    refine ⟨x, rfl, ?_⟩
    intro y hy
    obtain ⟨θ₁, θ₂, hxy⟩ := (A.proj_eq_iff y x).mp hy
    refine ⟨{
      toFun := fun t => A.act (-(t : ℝ) * θ₁) (-(t : ℝ) * θ₂) x
      continuous_toFun := A.act_cont.comp
        (((continuous_subtype_val.neg.mul continuous_const).prodMk
          (continuous_subtype_val.neg.mul continuous_const)).prodMk continuous_const)
      source' := by simp [A.act_zero]
      target' := by
        change A.act (-(1 : ℝ) * θ₁) (-(1 : ℝ) * θ₂) x = y
        rw [neg_mul, one_mul, neg_mul, one_mul, ← hxy, ← A.act_add, neg_add_cancel,
          neg_add_cancel, A.act_zero] }, ?_⟩
    intro t
    exact A.proj_act _ _ x

end TorusActionSpec

end TorusQuotientTopology

/-! ## Section 2: Universal Puncture-Connectedness and Punctured Disks -/

section PunctureConnectedness

/-- If `X` is connected, `U ⊆ X` is open, nonempty, and dense, and every point `x : X` admits an
open neighborhood `W` whose intersection `W ∩ U` is preconnected and nonempty, then `IsConnected U`. -/
theorem isConnected_of_dense_puncture {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {U : Set X} (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hU_dense : Dense U)
    (hloc : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ U) ∧ (W ∩ U).Nonempty) :
    IsConnected U := by
  refine ⟨hU_ne, ?_⟩
  intro A B hAo hBo hUsub hAU hBU
  by_contra hdisj_empty
  have hdisj : U ∩ (A ∩ B) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj_empty
  let OA : Set X := ⋃ (W : Set X) (_ : IsOpen W ∧ (W ∩ U).Nonempty ∧ W ∩ U ⊆ A), W
  let OB : Set X := ⋃ (W : Set X) (_ : IsOpen W ∧ (W ∩ U).Nonempty ∧ W ∩ U ⊆ B), W
  have hOA_open : IsOpen OA := isOpen_biUnion fun _ h => h.1
  have hOB_open : IsOpen OB := isOpen_biUnion fun _ h => h.1
  have hOA_sub : OA ∩ U ⊆ A := by
    intro y ⟨hyOA, hyU⟩
    obtain ⟨W, hW, hyW⟩ := mem_iUnion₂.mp hyOA
    exact hW.2.2 ⟨hyW, hyU⟩
  have hOB_sub : OB ∩ U ⊆ B := by
    intro y ⟨hyOB, hyU⟩
    obtain ⟨W, hW, hyW⟩ := mem_iUnion₂.mp hyOB
    exact hW.2.2 ⟨hyW, hyU⟩
  have hcov : (Set.univ : Set X) ⊆ OA ∪ OB := by
    intro x _
    obtain ⟨W, hWo, hxW, hWU_pc, hWU_ne⟩ := hloc x
    have hWU_sub : W ∩ U ⊆ A ∪ B := fun y hy => hUsub hy.2
    have hWU_disj : (W ∩ U) ∩ (A ∩ B) = ∅ := by
      ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hWU hyA hyB
      have : y ∈ U ∩ (A ∩ B) := ⟨hWU.2, hyA, hyB⟩
      rw [hdisj] at this; exact this
    by_cases hA : ((W ∩ U) ∩ A).Nonempty
    · by_cases hB : ((W ∩ U) ∩ B).Nonempty
      · exfalso
        have := hWU_pc A B hAo hBo hWU_sub hA hB
        rw [hWU_disj] at this; exact this.ne_empty rfl
      · left
        have hsubA : W ∩ U ⊆ A := fun y hy =>
          (hWU_sub hy).resolve_right fun hyB => hB ⟨y, hy, hyB⟩
        exact mem_iUnion₂.mpr ⟨W, ⟨hWo, hWU_ne, hsubA⟩, hxW⟩
    · right
      have hsubB : W ∩ U ⊆ B := fun y hy =>
        (hWU_sub hy).resolve_left fun hyA => hA ⟨y, hy, hyA⟩
      exact mem_iUnion₂.mpr ⟨W, ⟨hWo, hWU_ne, hsubB⟩, hxW⟩
  have hOA_ne : (Set.univ ∩ OA).Nonempty := by
    obtain ⟨y, hyU, hyA⟩ := hAU
    refine ⟨y, trivial, mem_iUnion₂.mpr ⟨U ∩ A, ⟨hU_open.inter hAo, ⟨y, ⟨hyU, hyA⟩, hyU⟩,
      fun z hz => hz.1.2⟩, ⟨hyU, hyA⟩⟩⟩
  have hOB_ne : (Set.univ ∩ OB).Nonempty := by
    obtain ⟨y, hyU, hyB⟩ := hBU
    refine ⟨y, trivial, mem_iUnion₂.mpr ⟨U ∩ B, ⟨hU_open.inter hBo, ⟨y, ⟨hyU, hyB⟩, hyU⟩,
      fun z hz => hz.1.2⟩, ⟨hyU, hyB⟩⟩⟩
  obtain ⟨z, _, hzOA, hzOB⟩ := isPreconnected_univ OA OB hOA_open hOB_open hcov hOA_ne hOB_ne
  obtain ⟨u, ⟨huOA, huOB⟩, huU⟩ :=
    hU_dense.inter_open_nonempty (OA ∩ OB) (hOA_open.inter hOB_open) ⟨z, hzOA, hzOB⟩
  have : u ∈ U ∩ (A ∩ B) := ⟨huU, hOA_sub ⟨huOA, huU⟩, hOB_sub ⟨huOB, huU⟩⟩
  rw [hdisj] at this; exact this

/-- The open Euclidean disk `{w : Plane | w.1 ^ 2 + w.2 ^ 2 < r ^ 2}` is connected for `0 < r`. -/
theorem isConnected_planeDisk {r : ℝ} (hr : 0 < r) :
    IsConnected {w : Plane | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} := by
  have hconv : Convex ℝ {w : Plane | w.1 ^ 2 + w.2 ^ 2 < r ^ 2} := by
    intro x hx y hy a b ha hb hab
    change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 < r ^ 2
    have hcs : (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 ≤
        a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) := by
      have h1 : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) -
          ((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2) =
          a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    have hlt : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) < r ^ 2 := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; simpa using hy
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * (x.1 ^ 2 + x.2 ^ 2) < a * r ^ 2 := mul_lt_mul_of_pos_left hx hap
        have h2 : b * (y.1 ^ 2 + y.2 ^ 2) ≤ b * r ^ 2 := mul_le_mul_of_nonneg_left hy.le hb
        nlinarith
    exact lt_of_le_of_lt hcs hlt
  exact hconv.isConnected ⟨(0, 0), by simp [sq_pos_of_pos hr]⟩

/-- Polar parametrization proves `{w : Plane | w ≠ (0, 0) ∧ w.1 ^ 2 + w.2 ^ 2 < r ^ 2}` is
connected for `0 < r`. -/
theorem isConnected_puncturedPlaneDisk {r : ℝ} (hr : 0 < r) :
    IsConnected {w : Plane | w ≠ (0, 0) ∧ w.1 ^ 2 + w.2 ^ 2 < r ^ 2} := by
  let pol : ℝ × ℝ → Plane := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  have hpol_cont : Continuous pol :=
    (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
  have hdom_conn : IsConnected (Set.Ioo (0 : ℝ) r ×ˢ (Set.univ : Set ℝ)) :=
    (isConnected_Ioo hr).prod isConnected_univ
  have himg : pol '' (Set.Ioo (0 : ℝ) r ×ˢ (Set.univ : Set ℝ)) =
      {w : Plane | w ≠ (0, 0) ∧ w.1 ^ 2 + w.2 ^ 2 < r ^ 2} := by
    ext w
    simp only [mem_image, mem_prod, mem_Ioo, mem_univ, and_true, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ0, hρr⟩, rfl⟩
      have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      refine ⟨fun h => ?_, ?_⟩
      · have h1 : ρ * Real.cos θ = 0 := congrArg Prod.fst h
        have h2 : ρ * Real.sin θ = 0 := congrArg Prod.snd h
        nlinarith [sq_pos_of_pos hρ0]
      · rw [hsq]; nlinarith
    · rintro ⟨hw_ne, hw_sq⟩
      let ρ : ℝ := ‖planeToC w‖
      have hρ_pos : 0 < ρ := planeToC_norm_pos hw_ne
      have hρ_lt : ρ < r := by
        have hsq : ρ ^ 2 < r ^ 2 := by dsimp only [ρ]; rw [planeToC_norm_sq]; exact hw_sq
        nlinarith
      let θ : ℝ := Complex.arg (planeToC w)
      refine ⟨(ρ, θ), ⟨hρ_pos, hρ_lt⟩, ?_⟩
      have hexp := Complex.norm_mul_exp_arg_mul_I (planeToC w)
      have hre := congrArg Complex.re hexp
      have him := congrArg Complex.im hexp
      simp only [planeToC_re, planeToC_im, Complex.mul_re, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
      exact Prod.ext hre him
  rw [← himg]
  exact hdom_conn.image pol hpol_cont.continuousOn

/-- The doubly-punctured 4D Euclidean ball
`{w : Coord4 | ∑ i, w i ^ 2 < r ^ 2 ∧ (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0)}`
is connected for `0 < r`. -/
theorem isConnected_cornerRegBall {r : ℝ} (hr : 0 < r) :
    IsConnected {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < r ^ 2 ∧
      (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0)} := by
  let Q : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2}
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    have h1 : 0 < a * x.1 + b * y.1 := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; simpa using hy.1
      · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0), hx.1, hy.1]
    have h2 : 0 < a * x.2 + b * y.2 := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; simpa using hy.2.1
      · nlinarith [lt_of_le_of_ne ha (Ne.symm ha0), hx.2.1, hy.2.1]
    have hcs : (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 ≤
        a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) := by
      have hid : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) -
          ((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2) =
          a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    have hlt : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) < r ^ 2 := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; simpa using hy.2.2
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hlt1 := mul_lt_mul_of_pos_left hx.2.2 hap
        have hle2 := mul_le_mul_of_nonneg_left hy.2.2.le hb
        nlinarith
    exact ⟨h1, h2, lt_of_le_of_lt hcs hlt⟩
  have hQ_conn : IsConnected Q :=
    hQ_conv.isConnected ⟨(r / 2, r / 2), ⟨by positivity, by positivity, by nlinarith⟩⟩
  let dom : Set ((ℝ × ℝ) × (ℝ × ℝ)) := Q ×ˢ (Set.univ : Set (ℝ × ℝ))
  have hdom_conn : IsConnected dom := hQ_conn.prod isConnected_univ
  let pol4 : (ℝ × ℝ) × (ℝ × ℝ) → Coord4 := fun p =>
    ![p.1.1 * Real.cos p.2.1, p.1.1 * Real.sin p.2.1,
      p.1.2 * Real.cos p.2.2, p.1.2 * Real.sin p.2.2]
  have hpol4_cont : Continuous pol4 := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact (continuous_fst.comp continuous_fst).mul (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
    · exact (continuous_fst.comp continuous_fst).mul (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
    · exact (continuous_snd.comp continuous_fst).mul (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))
    · exact (continuous_snd.comp continuous_fst).mul (Real.continuous_sin.comp (continuous_snd.comp continuous_snd))
  have himg : pol4 '' dom = {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < r ^ 2 ∧
      (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0)} := by
    ext w
    simp only [mem_image, dom, mem_prod, mem_univ, and_true, Q, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨r₁, r₂⟩, ⟨θ₁, θ₂⟩⟩, ⟨hr1, hr2, hsq⟩, rfl⟩
      have hs1 : (r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 = r₁ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ₁]
      have hs2 : (r₂ * Real.cos θ₂) ^ 2 + (r₂ * Real.sin θ₂) ^ 2 = r₂ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ₂]
      refine ⟨?_, ?_, ?_⟩
      · simp only [Fin.sum_univ_four, pol4, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linarith
      · by_contra h; push Not at h
        have h1 : r₁ * Real.cos θ₁ = 0 := h.1
        have h2 : r₁ * Real.sin θ₁ = 0 := h.2
        nlinarith [sq_pos_of_pos hr1]
      · by_contra h; push Not at h
        have h1 : r₂ * Real.cos θ₂ = 0 := h.1
        have h2 : r₂ * Real.sin θ₂ = 0 := h.2
        nlinarith [sq_pos_of_pos hr2]
    · rintro ⟨hsum, hne1, hne2⟩
      let wL : Plane := (w 0, w 1)
      let wR : Plane := (w 2, w 3)
      have hwL_ne : wL ≠ (0, 0) := fun h => by
        rcases hne1 with h0 | h1
        · exact h0 (congrArg Prod.fst h)
        · exact h1 (congrArg Prod.snd h)
      have hwR_ne : wR ≠ (0, 0) := fun h => by
        rcases hne2 with h2 | h3
        · exact h2 (congrArg Prod.fst h)
        · exact h3 (congrArg Prod.snd h)
      let r₁ : ℝ := ‖planeToC wL‖
      let r₂ : ℝ := ‖planeToC wR‖
      have hr1 : 0 < r₁ := planeToC_norm_pos hwL_ne
      have hr2 : 0 < r₂ := planeToC_norm_pos hwR_ne
      have hsq : r₁ ^ 2 + r₂ ^ 2 < r ^ 2 := by
        dsimp only [r₁, r₂]; rw [planeToC_norm_sq, planeToC_norm_sq]
        simp only [Fin.sum_univ_four] at hsum; dsimp only [wL, wR]; linarith
      let θ₁ : ℝ := Complex.arg (planeToC wL)
      let θ₂ : ℝ := Complex.arg (planeToC wR)
      refine ⟨((r₁, r₂), (θ₁, θ₂)), ⟨hr1, hr2, hsq⟩, ?_⟩
      have hexp1 := Complex.norm_mul_exp_arg_mul_I (planeToC wL)
      have hexp2 := Complex.norm_mul_exp_arg_mul_I (planeToC wR)
      have hre1 := congrArg Complex.re hexp1
      have him1 := congrArg Complex.im hexp1
      have hre2 := congrArg Complex.re hexp2
      have him2 := congrArg Complex.im hexp2
      simp only [planeToC_re, planeToC_im, Complex.mul_re, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre1 him1 hre2 him2
      ext i; fin_cases i
      · exact hre1
      · exact him1
      · exact hre2
      · exact him2
  rw [← himg]
  exact hdom_conn.image pol4 hpol4_cont.continuousOn

end PunctureConnectedness

/-! ## Section 3: Concrete Orbit Spaces `BAll S`, `BInt S`, `BRegSet S`, and `BReg S` -/

section ConcreteOrbitSpaces

/-- The `T²`-action on the full partial Cauchy slice `S.slice`. -/
def sliceAllAction (S : SmoothVacuumBlackHoleExterior) : TorusActionSpec S.slice where
  act θ₁ θ₂ p := ⟨S.axialFlow θ₁ θ₂ p.1, S.slice_axial θ₁ θ₂ p.1 p.2⟩
  act_cont := Continuous.subtype_mk
    (S.axial_smooth.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  act_zero p := Subtype.ext (S.axial_zero p.1)
  act_add a₁ a₂ b₁ b₂ p := Subtype.ext (S.axial_add a₁ a₂ b₁ b₂ p.1)
  act_per₁ θ₁ θ₂ p := Subtype.ext (S.axial_period₁ θ₁ θ₂ p.1)
  act_per₂ θ₁ θ₂ p := Subtype.ext (S.axial_period₂ θ₁ θ₂ p.1)

/-- The `T²`-action on the interior slice manifold `S.SliceInt`. -/
def sliceIntAction (S : SmoothVacuumBlackHoleExterior) : TorusActionSpec S.SliceInt where
  act := axialSlice S
  act_cont := (axialSlice_smooth S).continuous
  act_zero := axialSlice_zero S
  act_add := axialSlice_add S
  act_per₁ := axialSlice_period₁ S
  act_per₂ := axialSlice_period₂ S

/-- Full orbit space `BAll S = S.slice / T²` (including both axes and the horizon boundary). -/
abbrev BAll (S : SmoothVacuumBlackHoleExterior) : Type := (sliceAllAction S).Quot

/-- Interior orbit space `BInt S = S.SliceInt / T²` (including interior axes and corners, excluding horizon). -/
abbrev BInt (S : SmoothVacuumBlackHoleExterior) : Type := (sliceIntAction S).Quot

def qAll (S : SmoothVacuumBlackHoleExterior) : S.slice → BAll S := (sliceAllAction S).proj
def qInt (S : SmoothVacuumBlackHoleExterior) : S.SliceInt → BInt S := (sliceIntAction S).proj

instance instT2BAll (S : SmoothVacuumBlackHoleExterior) : T2Space (BAll S) :=
  (sliceAllAction S).t2Space_quot

instance instSecondCountBAll (S : SmoothVacuumBlackHoleExterior) : SecondCountableTopology (BAll S) :=
  (sliceAllAction S).secondCountable_quot

instance instConnectedBAll (S : SmoothVacuumBlackHoleExterior) : ConnectedSpace (BAll S) := by
  have : ConnectedSpace S.slice := isConnected_iff_connectedSpace.mp S.slice_connected
  exact (sliceAllAction S).connectedSpace_quot

instance instT2BInt (S : SmoothVacuumBlackHoleExterior) : T2Space (BInt S) := by
  have : T2Space S.SliceInt := sliceInt_t2 S
  exact (sliceIntAction S).t2Space_quot

instance instSecondCountBInt (S : SmoothVacuumBlackHoleExterior) : SecondCountableTopology (BInt S) := by
  have : SecondCountableTopology S.SliceInt := sliceInt_secondCountable S
  exact (sliceIntAction S).secondCountable_quot

instance instConnectedBInt (S : SmoothVacuumBlackHoleExterior) : ConnectedSpace (BInt S) := by
  have : ConnectedSpace S.SliceInt := sliceInt_connected S
  exact (sliceIntAction S).connectedSpace_quot

theorem sliceMarking_mem_slice (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    S.sliceMarking.map q ∈ S.slice := by
  have h := Set.mem_range_self (f := S.sliceMarking.map) q
  rw [S.sliceMarking_range] at h; exact h.1

theorem sliceMarking_mem_exterior (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    S.sliceMarking.map q ∈ S.exterior := by
  have h := Set.mem_range_self (f := S.sliceMarking.map) q
  rw [S.sliceMarking_range] at h; exact h.2

/-- Open embedding `S.SliceInt → S.slice`. -/
def sliceIntToSlice (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) : S.slice :=
  ⟨S.sliceMarking.map q, sliceMarking_mem_slice S q⟩

theorem sliceIntToSlice_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    sliceIntToSlice S (axialSlice S θ₁ θ₂ q) = (sliceAllAction S).act θ₁ θ₂ (sliceIntToSlice S q) :=
  Subtype.ext (sliceMarking_axialSlice S θ₁ θ₂ q)

theorem sliceIntToSlice_range (S : SmoothVacuumBlackHoleExterior) :
    Set.range (sliceIntToSlice S) = {p : S.slice | p.1 ∈ S.exterior} := by
  ext ⟨p, hp⟩
  simp only [mem_range, sliceIntToSlice, Subtype.mk.injEq, mem_ofPred_eq]
  have hr : (∃ q, S.sliceMarking.map q = p) ↔ p ∈ S.slice ∩ S.exterior := by
    change p ∈ Set.range S.sliceMarking.map ↔ p ∈ S.slice ∩ S.exterior
    rw [S.sliceMarking_range]; rfl
  simpa [hp] using hr

theorem sliceIntToSlice_isOpenEmbedding (S : SmoothVacuumBlackHoleExterior) :
    Topology.IsOpenEmbedding (sliceIntToSlice S) := by
  have hemb : Topology.IsEmbedding (sliceIntToSlice S) := by
    have hcomp : Subtype.val ∘ sliceIntToSlice S = S.sliceMarking.map := rfl
    exact Topology.IsEmbedding.of_comp (S.sliceMarking.embedded.isEmbedding.continuous.subtype_mk _)
      continuous_subtype_val (by rw [hcomp]; exact S.sliceMarking.embedded.isEmbedding)
  refine ⟨hemb, ?_⟩
  rw [sliceIntToSlice_range]
  exact (isOpen_exterior S).preimage continuous_subtype_val

/-- Canonical open inclusion `BInt S ↪ BAll S`. -/
def inclIntToAll (S : SmoothVacuumBlackHoleExterior) : BInt S → BAll S :=
  Quotient.lift (fun q => qAll S (sliceIntToSlice S q)) fun q₁ q₂ h => by
    rcases h with ⟨θ₁, θ₂, h⟩
    rw [← h]
    change qAll S (sliceIntToSlice S q₁) = qAll S (sliceIntToSlice S (axialSlice S θ₁ θ₂ q₁))
    rw [sliceIntToSlice_axial]
    exact ((sliceAllAction S).proj_act θ₁ θ₂ (sliceIntToSlice S q₁)).symm

theorem inclIntToAll_qInt (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) :
    inclIntToAll S (qInt S q) = qAll S (sliceIntToSlice S q) := rfl

theorem inclIntToAll_isOpenEmbedding (S : SmoothVacuumBlackHoleExterior) :
    Topology.IsOpenEmbedding (inclIntToAll S) := by
  have hcont : Continuous (inclIntToAll S) :=
    continuous_quot_lift _ ((sliceAllAction S).continuous_proj.comp
      (sliceIntToSlice_isOpenEmbedding S).continuous)
  have hinj : Function.Injective (inclIntToAll S) := by
    intro b₁ b₂ heq
    induction b₁ using Quotient.ind with
    | _ q₁ =>
      induction b₂ using Quotient.ind with
      | _ q₂ =>
        obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp heq
        apply Quotient.sound
        refine ⟨θ₁, θ₂, S.sliceMarking.embedded.isEmbedding.injective ?_⟩
        change S.sliceMarking.map (axialSlice S θ₁ θ₂ q₁) = S.sliceMarking.map q₂
        rw [sliceMarking_axialSlice]
        exact congrArg Subtype.val hact
  have hopen : IsOpenMap (inclIntToAll S) := by
    intro U hU
    have hpre_o : IsOpen (qInt S ⁻¹' U) := hU.preimage (sliceIntAction S).continuous_proj
    have himg : inclIntToAll S '' U = qAll S '' (sliceIntToSlice S '' (qInt S ⁻¹' U)) := by
      ext b; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hxU, rfl⟩
        induction x using Quotient.ind with
        | _ q => exact ⟨sliceIntToSlice S q, ⟨q, hxU, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨qInt S q, hq, rfl⟩
    rw [himg]
    exact (sliceAllAction S).isOpenMap_proj _ ((sliceIntToSlice_isOpenEmbedding S).isOpenMap _ hpre_o)
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

theorem range_inclIntToAll_compl (S : SmoothVacuumBlackHoleExterior) :
    (Set.range (inclIntToAll S))ᶜ = qAll S '' {p : S.slice | p.1 ∈ Set.range S.horizonEmb} := by
  ext b
  induction b using Quotient.ind with
  | _ p =>
    simp only [mem_compl_iff, mem_range, mem_image, mem_ofPred_eq]
    constructor
    · intro hnot
      have hp_not_ext : p.1 ∉ S.exterior := by
        intro hext
        have hp_mem : p ∈ Set.range (sliceIntToSlice S) := by
          rw [sliceIntToSlice_range]; exact hext
        obtain ⟨q, hq⟩ := hp_mem
        exact hnot ⟨qInt S q, by rw [inclIntToAll_qInt, hq]; rfl⟩
      have hp_hor : p.1 ∈ Set.range S.horizonEmb := by
        rw [S.horizonEmb_range]
        have hsub := S.slice_subset p.2
        rcases hsub with hext | hfut
        · exact absurd hext hp_not_ext
        · exact ⟨p.2, hfut.1⟩
      exact ⟨p, hp_hor, rfl⟩
    · rintro ⟨p', hp'_hor, heq⟩ ⟨b', hb'⟩
      induction b' using Quotient.ind with
      | _ q =>
        have heq' : qAll S (sliceIntToSlice S q) = qAll S p' := hb'.trans heq.symm
        obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp heq'
        have hp'_ext : p'.1 ∈ S.exterior := by
          rw [← congrArg Subtype.val hact]
          exact axialFlow_mem_exterior S θ₁ θ₂ (sliceMarking_mem_exterior S q)
        have hp'_hor' : p'.1 ∈ Set.range S.horizonEmb := hp'_hor
        rw [S.horizonEmb_range] at hp'_hor'
        have hfr : p'.1 ∈ frontier S.exterior := hp'_hor'.2
        rw [(isOpen_exterior S).frontier_eq] at hfr
        exact hfr.2 hp'_ext

/-- Ambient coordinate evaluation of `Φ₁` and `Φ₂` on `S.endChart ![0, p, 0, q₀, 0]`. -/
theorem endChart_Φ₁_eq (S : SmoothVacuumBlackHoleExterior) {p q₀ : ℝ}
    (hr : S.R_end < Real.sqrt (p ^ 2 + q₀ ^ 2)) :
    let x : Coord5 := ![0, p, 0, q₀, 0]
    S.Φ₁ (S.endChart x) = p • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single 2 1) := by
  intro x
  have hrad : S.R_end < spatialRadius x := by
    change S.R_end < Real.sqrt (p ^ 2 + 0 ^ 2 + q₀ ^ 2 + 0 ^ 2)
    simpa [add_zero] using hr
  let γ : ℝ → Coord5 := fun θ => axialRot5 θ 0 x
  have hcomp_eq : (fun θ => S.axialFlow θ 0 (S.endChart x)) = S.endChart ∘ γ := by
    funext θ; exact (S.endChart_axial θ 0 x hrad).symm
  have hγ0 : γ 0 = x := by ext i; fin_cases i <;> simp [γ, axialRot5, x]
  have hγ_d : HasDerivAt γ (p • Pi.single 2 1 : Coord5) 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [γ, axialRot5, x] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have h := (Real.hasDerivAt_cos 0).mul_const p
      simpa [γ, axialRot5, x] using h
    · have h := (Real.hasDerivAt_sin 0).mul_const p
      simpa [γ, axialRot5, x] using h
    · simpa [γ, axialRot5, x] using hasDerivAt_const (0 : ℝ) q₀
    · simpa [γ, axialRot5, x] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hend_open : IsOpen (endDomain S.R_end) := by
    unfold endDomain spatialRadius
    exact isOpen_lt continuous_const (Real.continuous_sqrt.comp (by fun_prop))
  have hend_at : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (γ 0) := by
    rw [hγ0]
    exact (S.endChart_smooth.contMDiffAt (hend_open.mem_nhds hrad)).mdifferentiableAt (by simp)
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = p • Pi.single 2 1 := by
    rw [hγ_d.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact one_smul ℝ _
  have haux : ∀ {f : ℝ → S.M} (_ : f = S.endChart ∘ γ),
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ) : Coord5) =
        (p • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single 2 1) : Coord5) := by
    rintro _ rfl
    have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ)
      hend_at hγ_d.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [hvel] at hchain
    have hpt : ∀ {y : Coord5} (_ : y = x),
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (p • Pi.single 2 1) : Coord5) =
          (p • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single 2 1) : Coord5) := by
      rintro _ rfl
      exact (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x).map_smul p (Pi.single 2 1)
    exact (congrArg (fun v : TangentSpace 𝓘(ℝ, Coord5) ((S.endChart ∘ γ) 0) => (v : Coord5)) hchain).trans
      (hpt hγ0)
  rw [S.Φ₁_gen]
  exact haux hcomp_eq

theorem endChart_Φ₂_eq (S : SmoothVacuumBlackHoleExterior) {p q₀ : ℝ}
    (hr : S.R_end < Real.sqrt (p ^ 2 + q₀ ^ 2)) :
    let x : Coord5 := ![0, p, 0, q₀, 0]
    S.Φ₂ (S.endChart x) = q₀ • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single 4 1) := by
  intro x
  have hrad : S.R_end < spatialRadius x := by
    change S.R_end < Real.sqrt (p ^ 2 + 0 ^ 2 + q₀ ^ 2 + 0 ^ 2)
    simpa [add_zero] using hr
  let γ : ℝ → Coord5 := fun θ => axialRot5 0 θ x
  have hcomp_eq : (fun θ => S.axialFlow 0 θ (S.endChart x)) = S.endChart ∘ γ := by
    funext θ; exact (S.endChart_axial 0 θ x hrad).symm
  have hγ0 : γ 0 = x := by ext i; fin_cases i <;> simp [γ, axialRot5, x]
  have hγ_d : HasDerivAt γ (q₀ • Pi.single 4 1 : Coord5) 0 := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [γ, axialRot5, x] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [γ, axialRot5, x] using hasDerivAt_const (0 : ℝ) p
    · simpa [γ, axialRot5, x] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have h := (Real.hasDerivAt_cos 0).mul_const q₀
      simpa [γ, axialRot5, x] using h
    · have h := (Real.hasDerivAt_sin 0).mul_const q₀
      simpa [γ, axialRot5, x] using h
  have hend_open : IsOpen (endDomain S.R_end) := by
    unfold endDomain spatialRadius
    exact isOpen_lt continuous_const (Real.continuous_sqrt.comp (by fun_prop))
  have hend_at : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (γ 0) := by
    rw [hγ0]
    exact (S.endChart_smooth.contMDiffAt (hend_open.mem_nhds hrad)).mdifferentiableAt (by simp)
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = q₀ • Pi.single 4 1 := by
    rw [hγ_d.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact one_smul ℝ _
  have haux : ∀ {f : ℝ → S.M} (_ : f = S.endChart ∘ γ),
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ) : Coord5) =
        (q₀ • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single 4 1) : Coord5) := by
    rintro _ rfl
    have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5)) (0 : ℝ)
      hend_at hγ_d.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [hvel] at hchain
    have hpt : ∀ {y : Coord5} (_ : y = x),
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart y (q₀ • Pi.single 4 1) : Coord5) =
          (q₀ • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single 4 1) : Coord5) := by
      rintro _ rfl
      exact (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x).map_smul q₀ (Pi.single 4 1)
    exact (congrArg (fun v : TangentSpace 𝓘(ℝ, Coord5) ((S.endChart ∘ γ) 0) => (v : Coord5)) hchain).trans
      (hpt hγ0)
  rw [S.Φ₂_gen]
  exact haux hcomp_eq

theorem mfderiv_endChart_injective (S : SmoothVacuumBlackHoleExterior) {x : Coord5}
    (hx : x ∈ endDomain S.R_end) :
    Function.Injective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x) := by
  have hend_open : IsOpen (endDomain S.R_end) := by
    unfold endDomain spatialRadius
    exact isOpen_lt continuous_const (Real.continuous_sqrt.comp (by fun_prop))
  have hcomp_id : (S.endChartInv ∘ S.endChart) =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset (hend_open.mem_nhds hx) fun y hy => S.endChart_left_inv y hy
  have hd1 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x :=
    (S.endChart_smooth.contMDiffAt (hend_open.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChartInv (S.endChart x) :=
    (S.endChartInv_smooth.contMDiffAt (S.endChart_open.mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
  have hfd : HasFDerivAt (S.endChartInv ∘ S.endChart) (ContinuousLinearMap.id ℝ Coord5) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq hcomp_id
  have hret : ∀ u : Coord5,
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChartInv (S.endChart x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x u) : Coord5) = u := fun u => by
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) (I'' := 𝓘(ℝ, Coord5))
      x hd2 hd1 u
    have hmf : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.endChartInv ∘ S.endChart) x =
        ContinuousLinearMap.id ℝ Coord5 := hfd.hasMFDerivAt.mfderiv
    rw [← hc, hmf]; rfl
  intro u v huv
  exact (hret u).symm.trans
    ((congrArg (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChartInv (S.endChart x)) huv).trans (hret v))

/-- Every positive-quadrant end slice point `S.endChart ![0, p, 0, q₀, 0]` (`p > 0, q₀ > 0`,
`√(p² + q₀²) > R_end`) lies in `S.slice ∩ regularExterior S` and has trivial stabilizer `(2πℤ)²`. -/
theorem endChart_quadrant_regular_and_free (S : SmoothVacuumBlackHoleExterior) {p q₀ : ℝ}
    (hp : 0 < p) (hq₀ : 0 < q₀) (hr : S.R_end < Real.sqrt (p ^ 2 + q₀ ^ 2)) :
    let x : Coord5 := ![0, p, 0, q₀, 0]
    S.endChart x ∈ S.slice ∧ S.endChart x ∈ regularExterior S ∧
    (∀ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ (S.endChart x) = S.endChart x ↔
      ∃ k₁ k₂ : ℤ, θ₁ = k₁ * (2 * Real.pi) ∧ θ₂ = k₂ * (2 * Real.pi)) := by
  intro x
  have hrad : x ∈ endDomain S.R_end := by
    change S.R_end < Real.sqrt (p ^ 2 + 0 ^ 2 + q₀ ^ 2 + 0 ^ 2)
    simpa [add_zero] using hr
  have hslice_mem : S.endChart x ∈ S.slice ∩ S.endRegion := by
    change S.endChart x ∈ S.slice ∩ endRegionOf S.endChart S.R_end
    rw [S.slice_end_compat]; exact ⟨x, ⟨hrad, rfl⟩, rfl⟩
  have hext : S.endChart x ∈ S.exterior := endRegion_subset_exterior S hslice_mem.2
  have hreg : S.endChart x ∈ regularExterior S := by
    refine ⟨hext, fun c hc => ?_⟩
    let T := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x
    let e2 : TangentSpace 𝓘(ℝ, Coord5) x := Pi.single 2 1
    let e4 : TangentSpace 𝓘(ℝ, Coord5) x := Pi.single 4 1
    have h1 : T ((c 0 * p) • e2 + (c 1 * q₀) • e4) = 0 := by
      rw [T.map_add, T.map_smul, T.map_smul, ← smul_smul, ← smul_smul]
      change c 0 • (p • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single 2 1)) +
        c 1 • (q₀ • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart x (Pi.single 4 1)) = 0
      rw [← endChart_Φ₁_eq S hr, ← endChart_Φ₂_eq S hr]
      exact hc
    have h0 : (c 0 * p) • (Pi.single 2 1 : Coord5) + (c 1 * q₀) • (Pi.single 4 1 : Coord5) = 0 :=
      mfderiv_endChart_injective S hrad (h1.trans (map_zero T).symm)
    have h2 : c 0 * p = 0 := by
      have h := congrFun h0 2
      simpa [Pi.single_apply] using h
    have h4 : c 1 * q₀ = 0 := by
      have h := congrFun h0 4
      simpa [Pi.single_apply] using h
    ext i; fin_cases i
    · exact (mul_eq_zero.mp h2).resolve_right hp.ne'
    · exact (mul_eq_zero.mp h4).resolve_right hq₀.ne'
  refine ⟨hslice_mem.1, hreg, fun θ₁ θ₂ => ⟨fun hfix => ?_, ?_⟩⟩
  · have hrot : S.endChart (axialRot5 θ₁ θ₂ x) = S.endChart x := by
      rw [S.endChart_axial θ₁ θ₂ x hrad]; exact hfix
    have hrad_rot : axialRot5 θ₁ θ₂ x ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius (axialRot5 θ₁ θ₂ x)
      rw [spatialRadius_axialRot5]; exact hrad
    have hx_eq : axialRot5 θ₁ θ₂ x = x := by
      have := congrArg S.endChartInv hrot
      rwa [S.endChart_left_inv _ hrad_rot, S.endChart_left_inv _ hrad] at this
    have hc1 : Real.cos θ₁ = 1 := by
      have h1 := congrFun hx_eq 1
      simp [axialRot5, x] at h1
      exact mul_right_cancel₀ hp.ne' (by linarith)
    have hs1 : Real.sin θ₁ = 0 := by
      have h2 := congrFun hx_eq 2
      simp [axialRot5, x] at h2
      exact h2.resolve_right hp.ne'
    have hc2 : Real.cos θ₂ = 1 := by
      have h3 := congrFun hx_eq 3
      simp [axialRot5, x] at h3
      exact mul_right_cancel₀ hq₀.ne' (by linarith)
    have hs2 : Real.sin θ₂ = 0 := by
      have h4 := congrFun hx_eq 4
      simp [axialRot5, x] at h4
      exact h4.resolve_right hq₀.ne'
    obtain ⟨k₁, hk₁⟩ := (rot2_eq_one_iff θ₁).mp (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rot2, hc1, hs1])
    obtain ⟨k₂, hk₂⟩ := (rot2_eq_one_iff θ₂).mp (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rot2, hc2, hs2])
    exact ⟨k₁, k₂, hk₁, hk₂⟩
  · rintro ⟨k₁, k₂, rfl, rfl⟩
    have h := periodic_z_action S.axialFlow S.axial_period₁ S.axial_period₂ k₁ k₂ 0 0 (S.endChart x)
    simpa [S.axial_zero] using h

/-- Regular interior slice locus `{q : S.SliceInt | S.sliceMarking.map q ∈ regularExterior S}`. -/
def sliceIntReg (S : SmoothVacuumBlackHoleExterior) : Set S.SliceInt :=
  {q : S.SliceInt | S.sliceMarking.map q ∈ regularExterior S}

theorem isOpen_sliceIntReg (S : SmoothVacuumBlackHoleExterior) : IsOpen (sliceIntReg S) :=
  (isOpen_regularExterior S).preimage S.sliceMarking.embedded.isEmbedding.continuous

theorem sliceIntReg_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {q : S.SliceInt}
    (hq : q ∈ sliceIntReg S) : axialSlice S θ₁ θ₂ q ∈ sliceIntReg S := by
  change S.sliceMarking.map (axialSlice S θ₁ θ₂ q) ∈ regularExterior S
  rw [sliceMarking_axialSlice]
  exact axialFlow_mem_regularExterior S θ₁ θ₂ hq

theorem sliceIntReg_nonempty (S : SmoothVacuumBlackHoleExterior) : (sliceIntReg S).Nonempty := by
  let R : ℝ := S.R_end + 1
  have hR_pos : 0 < R := by linarith [S.R_end_pos]
  have hr : S.R_end < Real.sqrt (R ^ 2 + R ^ 2) := by
    have hlt : R < Real.sqrt (R ^ 2 + R ^ 2) := by
      rw [Real.lt_sqrt hR_pos.le]; nlinarith
    linarith
  obtain ⟨hsl, hreg, _⟩ := endChart_quadrant_regular_and_free S hR_pos hR_pos hr
  have hmem : S.endChart ![0, R, 0, R, 0] ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]; exact ⟨hsl, hreg.1⟩
  obtain ⟨q, hq⟩ := hmem
  exact ⟨q, by change S.sliceMarking.map q ∈ regularExterior S; rw [hq]; exact hreg⟩

theorem dense_sliceIntReg (S : SmoothVacuumBlackHoleExterior) : Dense (sliceIntReg S) := by
  intro q₀
  by_cases hreg : q₀ ∈ sliceIntReg S
  · exact subset_closure hreg
  · by_cases hcor : S.sliceMarking.map q₀ ∈ axisCorners S
    · obtain ⟨vL, vR, ⟨C⟩⟩ := rawAxisCornerChart_exists S hcor
      rw [mem_closure_iff_nhds]
      intro U hU
      have hcont0 : ContinuousAt C.sliceMap 0 :=
        (C.sliceMap_smooth.contMDiffAt
          ((isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const).mem_nhds
            (by simp [sq_pos_of_pos C.r_euc_pos]))).continuousAt
      have hpre : C.sliceMap ⁻¹' U ∈ 𝓝 (0 : Coord4) := by
        rw [← C.sliceMap_zero] at hU; exact hcont0.preimage_mem_nhds hU
      obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
      let t : ℝ := min (ε / 2) (C.r_euc / 4)
      have ht_pos : 0 < t := lt_min (by positivity) (by linarith [C.r_euc_pos])
      have ht_lt : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
      let w : Coord4 := ![t, 0, t, 0]
      have hw_ball : w ∈ Metric.ball (0 : Coord4) ε := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε_pos]
        intro i; fin_cases i <;>
          simp [w, Real.norm_eq_abs, abs_of_pos ht_pos, ht_lt, hε_pos]
      have hw_euc : ∑ i : Fin 4, w i ^ 2 < C.r_euc ^ 2 := by
        have ht_le : t ≤ C.r_euc / 4 := min_le_right _ _
        simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        nlinarith [C.r_euc_pos]
      exact ⟨C.sliceMap w, hball hw_ball,
        (C.sliceMap_regular_iff w hw_euc).mpr ⟨Or.inl ht_pos.ne', Or.inl ht_pos.ne'⟩⟩
    · obtain ⟨v, ⟨C⟩⟩ := openAxisSliceChart_exists S hreg hcor
      rw [mem_closure_iff_nhds]
      intro U hU
      have hdom_open : IsOpen {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 < C.δ ^ 2 ∧ |w.2.2| < C.δ} :=
        (isOpen_lt ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))
          continuous_const).inter (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const)
      have hcont0 : ContinuousAt C.sliceMap (0, 0, 0) :=
        (C.sliceMap_smooth.contMDiffAt (hdom_open.mem_nhds
          ⟨by simp [sq_pos_of_pos C.δ_pos], by simp [C.δ_pos]⟩)).continuousAt
      have hpre : C.sliceMap ⁻¹' U ∈ 𝓝 ((0, 0, 0) : ℝ × ℝ × ℝ) := by
        rw [← C.sliceMap_zero] at hU; exact hcont0.preimage_mem_nhds hU
      obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
      let t : ℝ := min (ε / 2) (C.δ / 2)
      have ht_pos : 0 < t := lt_min (by positivity) (by linarith [C.δ_pos])
      let w : ℝ × ℝ × ℝ := (t, 0, 0)
      have hw_ball : w ∈ Metric.ball ((0, 0, 0) : ℝ × ℝ × ℝ) ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simp [w, hε_pos], by simp [w, hε_pos]⟩
        change |t - 0| < ε
        rw [sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
      have hw_sq : w.1 ^ 2 + w.2.1 ^ 2 < C.δ ^ 2 := by
        have ht_le : t ≤ C.δ / 2 := min_le_right _ _
        dsimp only [w]; nlinarith [C.δ_pos]
      have hw_z : |w.2.2| < C.δ := by simp [w, C.δ_pos]
      exact ⟨C.sliceMap w, hball hw_ball,
        (C.sliceMap_regular_iff w hw_sq hw_z).mpr (Or.inl ht_pos.ne')⟩

theorem isConnected_sliceIntReg (S : SmoothVacuumBlackHoleExterior) :
    IsConnected (sliceIntReg S) := by
  have : ConnectedSpace S.SliceInt := sliceInt_connected S
  refine isConnected_of_dense_puncture (isOpen_sliceIntReg S) (sliceIntReg_nonempty S)
    (dense_sliceIntReg S) ?_
  intro q₀
  by_cases hreg : q₀ ∈ sliceIntReg S
  · obtain ⟨C⟩ := regularSliceChart_exists S hreg
    let D : Set Plane := {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2}
    let W : Set S.SliceInt := {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
      w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 ∧ axialSlice S θ₁ θ₂ (C.sliceMap w) = q}
    have hW_sub : W ⊆ sliceIntReg S := by
      rintro _ ⟨θ₁, θ₂, w, hw, rfl⟩
      exact sliceIntReg_axial S θ₁ θ₂ (C.sliceMap_regular w hw)
    have hW_conn : IsConnected W := by
      let F : (ℝ × ℝ) × Plane → S.SliceInt := fun p => axialSlice S p.1.1 p.1.2 (C.sliceMap p.2)
      have hF_cont : ContinuousOn F ((Set.univ : Set (ℝ × ℝ)) ×ˢ D) :=
        (axialSlice_smooth S).continuous.continuousOn.comp
          (continuousOn_fst.prodMk (C.sliceMap_smooth.continuousOn.comp continuousOn_snd
            fun _ hp => hp.2)) (fun _ _ => mem_univ _)
      have hW_eq : W = F '' ((Set.univ : Set (ℝ × ℝ)) ×ˢ D) := by
        ext q; simp only [W, F, mem_ofPred_eq, mem_image, mem_prod, mem_univ, true_and, D]
        constructor
        · rintro ⟨θ₁, θ₂, w, hw, rfl⟩; exact ⟨((θ₁, θ₂), w), hw, rfl⟩
        · rintro ⟨⟨⟨θ₁, θ₂⟩, w⟩, hw, rfl⟩; exact ⟨θ₁, θ₂, w, hw, rfl⟩
      rw [hW_eq]
      exact (isConnected_univ.prod (isConnected_planeDisk C.δ_pos)).image F hF_cont
    refine ⟨W, C.tube_open, ⟨0, 0, (0, 0), by simp [sq_pos_of_pos C.δ_pos], by
      rw [C.sliceMap_zero, axialSlice_zero]⟩, ?_, ?_⟩
    · rw [inter_eq_left.mpr hW_sub]; exact hW_conn.isPreconnected
    · rw [inter_eq_left.mpr hW_sub]; exact hW_conn.nonempty
  · by_cases hcor : S.sliceMarking.map q₀ ∈ axisCorners S
    · obtain ⟨vL, vR, ⟨C⟩⟩ := rawAxisCornerChart_exists S hcor
      let B4 : Set Coord4 := {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < C.r_euc ^ 2}
      let B4reg : Set Coord4 := {w : Coord4 | ∑ i : Fin 4, w i ^ 2 < C.r_euc ^ 2 ∧
        (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0)}
      have hinter : C.sliceMap '' B4 ∩ sliceIntReg S = C.sliceMap '' B4reg := by
        ext q; simp only [mem_inter_iff, mem_image, B4, B4reg, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hqreg⟩
          exact ⟨w, ⟨hw, (C.sliceMap_regular_iff w hw).mp hqreg⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hne1, hne2⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, (C.sliceMap_regular_iff w hw).mpr ⟨hne1, hne2⟩⟩
      have hconn_reg : IsConnected (C.sliceMap '' B4reg) :=
        (isConnected_cornerRegBall C.r_euc_pos).image C.sliceMap
          (C.sliceMap_smooth.continuousOn.mono fun _ hw => hw.1)
      refine ⟨C.sliceMap '' B4, C.sliceMap_open,
        ⟨0, by simp [B4, sq_pos_of_pos C.r_euc_pos], C.sliceMap_zero⟩,
        hinter ▸ hconn_reg.isPreconnected, hinter ▸ hconn_reg.nonempty⟩
    · obtain ⟨v, ⟨C⟩⟩ := openAxisSliceChart_exists S hreg hcor
      let W : Set S.SliceInt := {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : ℝ × ℝ × ℝ,
        w.1 ^ 2 + w.2.1 ^ 2 < C.δ ^ 2 ∧ |w.2.2| < C.δ ∧ axialSlice S θ₁ θ₂ (C.sliceMap w) = q}
      let Dreg : Set (ℝ × ℝ × ℝ) := {w : ℝ × ℝ × ℝ |
        (w.1 ≠ 0 ∨ w.2.1 ≠ 0) ∧ w.1 ^ 2 + w.2.1 ^ 2 < C.δ ^ 2 ∧ |w.2.2| < C.δ}
      have hDreg_conn : IsConnected Dreg := by
        let e : Plane × ℝ → ℝ × ℝ × ℝ := fun p => (p.1.1, p.1.2, p.2)
        have he_cont : Continuous e :=
          (continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
        have heq : Dreg = e '' ({w : Plane | w ≠ (0, 0) ∧ w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2} ×ˢ
            Set.Ioo (-C.δ) C.δ) := by
          ext ⟨x, y, z⟩
          simp only [Dreg, mem_ofPred_eq, mem_image, mem_prod, mem_Ioo, e, Prod.mk.injEq]
          constructor
          · rintro ⟨hne, hsq, hz⟩
            refine ⟨((x, y), z), ⟨⟨fun h => by
              rcases hne with hx | hy
              · exact hx (congrArg Prod.fst h)
              · exact hy (congrArg Prod.snd h), hsq⟩, abs_lt.mp hz⟩, rfl, rfl, rfl⟩
          · rintro ⟨⟨⟨x', y'⟩, z'⟩, ⟨⟨hne, hsq⟩, hz⟩, rfl, rfl, rfl⟩
            refine ⟨?_, hsq, abs_lt.mpr hz⟩
            by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        rw [heq]
        exact ((isConnected_puncturedPlaneDisk C.δ_pos).prod
          (isConnected_Ioo (by linarith [C.δ_pos]))).image e he_cont.continuousOn
      let F : (ℝ × ℝ) × (ℝ × ℝ × ℝ) → S.SliceInt :=
        fun p => axialSlice S p.1.1 p.1.2 (C.sliceMap p.2)
      have hF_cont : ContinuousOn F ((Set.univ : Set (ℝ × ℝ)) ×ˢ Dreg) :=
        (axialSlice_smooth S).continuous.continuousOn.comp
          (continuousOn_fst.prodMk (C.sliceMap_smooth.continuousOn.comp continuousOn_snd
            fun _ hp => ⟨hp.2.2.1, hp.2.2.2⟩)) (fun _ _ => mem_univ _)
      have hinter : W ∩ sliceIntReg S = F '' ((Set.univ : Set (ℝ × ℝ)) ×ˢ Dreg) := by
        ext q
        simp only [W, F, Dreg, mem_inter_iff, mem_ofPred_eq, mem_image, mem_prod, mem_univ, true_and]
        constructor
        · rintro ⟨⟨θ₁, θ₂, w, hsq, hz, rfl⟩, hqreg⟩
          have hwreg : C.sliceMap w ∈ sliceIntReg S := by
            have := sliceIntReg_axial S (-θ₁) (-θ₂) hqreg
            rwa [← axialSlice_add, neg_add_cancel, neg_add_cancel, axialSlice_zero] at this
          exact ⟨((θ₁, θ₂), w), ⟨(C.sliceMap_regular_iff w hsq hz).mp hwreg, hsq, hz⟩, rfl⟩
        · rintro ⟨⟨⟨θ₁, θ₂⟩, w⟩, ⟨hne, hsq, hz⟩, rfl⟩
          exact ⟨⟨θ₁, θ₂, w, hsq, hz, rfl⟩,
            sliceIntReg_axial S θ₁ θ₂ ((C.sliceMap_regular_iff w hsq hz).mpr hne)⟩
      have hconn_reg : IsConnected (W ∩ sliceIntReg S) := by
        rw [hinter]
        exact (isConnected_univ.prod hDreg_conn).image F hF_cont
      refine ⟨W, C.tube_open, ⟨0, 0, (0, 0, 0), by simp [sq_pos_of_pos C.δ_pos], by simp [C.δ_pos], by
        rw [C.sliceMap_zero, axialSlice_zero]⟩, hconn_reg.isPreconnected, hconn_reg.nonempty⟩

/-- Regular interior orbit locus inside `BInt S`. -/
def BRegSet (S : SmoothVacuumBlackHoleExterior) : Set (BInt S) := qInt S '' sliceIntReg S

/-- Regular interior orbit space `BReg S` (the subtype `BRegSet S ⊆ BInt S`). -/
abbrev BReg (S : SmoothVacuumBlackHoleExterior) : Type := {b : BInt S // b ∈ BRegSet S}

theorem qInt_preimage_BRegSet (S : SmoothVacuumBlackHoleExterior) :
    qInt S ⁻¹' BRegSet S = sliceIntReg S := by
  ext q
  simp only [mem_preimage, BRegSet, mem_image]
  constructor
  · rintro ⟨q', hq', heq⟩
    obtain ⟨θ₁, θ₂, h⟩ := ((sliceIntAction S).proj_eq_iff q' q).mp heq
    rw [← h]; exact sliceIntReg_axial S θ₁ θ₂ hq'
  · intro hq; exact ⟨q, hq, rfl⟩

theorem isOpen_BRegSet (S : SmoothVacuumBlackHoleExterior) : IsOpen (BRegSet S) :=
  (sliceIntAction S).isOpenMap_proj _ (isOpen_sliceIntReg S)

theorem isConnected_BRegSet (S : SmoothVacuumBlackHoleExterior) : IsConnected (BRegSet S) :=
  (isConnected_sliceIntReg S).image (qInt S) (sliceIntAction S).continuous_proj.continuousOn

instance instT2BReg (S : SmoothVacuumBlackHoleExterior) : T2Space (BReg S) := inferInstance

instance instSecondCountBReg (S : SmoothVacuumBlackHoleExterior) : SecondCountableTopology (BReg S) :=
  inferInstance

instance instConnectedBReg (S : SmoothVacuumBlackHoleExterior) : ConnectedSpace (BReg S) :=
  isConnected_iff_connectedSpace.mp (isConnected_BRegSet S)

end ConcreteOrbitSpaces

/-! ## Section 4: Free Regular Locus, Smooth Local Charts, and `C^∞` Transitions -/

section FreeRegularCharts

/-- Free `T²`-action predicate on `S.SliceInt`: stabilizer equals `(2πℤ)²`. -/
def IsFreeSlice (S : SmoothVacuumBlackHoleExterior) (q : S.SliceInt) : Prop :=
  ∀ θ₁ θ₂ : ℝ, axialSlice S θ₁ θ₂ q = q →
    ∃ p k : ℤ, θ₁ = p * (2 * Real.pi) ∧ θ₂ = k * (2 * Real.pi)

theorem isFreeSlice_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) {q : S.SliceInt}
    (hf : IsFreeSlice S q) : IsFreeSlice S (axialSlice S θ₁ θ₂ q) := by
  intro a₁ a₂ hfix
  apply hf a₁ a₂
  have h1 := congrArg (axialSlice S (-θ₁) (-θ₂)) hfix
  rw [← axialSlice_add, ← axialSlice_add, ← axialSlice_add] at h1
  have h2 : -θ₁ + a₁ + θ₁ = a₁ := by ring
  have h3 : -θ₂ + a₂ + θ₂ = a₂ := by ring
  rw [h2, h3, neg_add_cancel, neg_add_cancel, axialSlice_zero] at h1
  exact h1

/-- Free regular orbit locus `BFreeSet S ⊆ BRegSet S`. -/
def BFreeSet (S : SmoothVacuumBlackHoleExterior) : Set (BInt S) :=
  qInt S '' {q ∈ sliceIntReg S | IsFreeSlice S q}

theorem BFreeSet_subset_BRegSet (S : SmoothVacuumBlackHoleExterior) :
    BFreeSet S ⊆ BRegSet S :=
  Set.image_mono fun _ h => h.1

theorem qInt_preimage_BFreeSet (S : SmoothVacuumBlackHoleExterior) :
    qInt S ⁻¹' BFreeSet S = {q ∈ sliceIntReg S | IsFreeSlice S q} := by
  ext q
  simp only [mem_preimage, BFreeSet, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨q', ⟨hq'r, hq'f⟩, heq⟩
    obtain ⟨θ₁, θ₂, h⟩ := ((sliceIntAction S).proj_eq_iff q' q).mp heq
    rw [← h]; exact ⟨sliceIntReg_axial S θ₁ θ₂ hq'r, isFreeSlice_axial S θ₁ θ₂ hq'f⟩
  · intro hq; exact ⟨q, hq, rfl⟩

theorem RegularSliceChart.m_eq_one_iff {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) : C.m = 1 ↔ IsFreeSlice S q₀ := by
  constructor
  · intro hm θ₁ θ₂ hfix
    obtain ⟨k, p, q, h1, h2⟩ := (C.stab_iff θ₁ θ₂).mp hfix
    have hk0 : k.1 = 0 := by omega
    exact ⟨p, q, by simpa [hk0] using h1, by simpa [hk0] using h2⟩
  · intro hf
    by_contra hne
    have hm2 : 2 ≤ C.m := by have := C.m_pos; omega
    obtain ⟨p, q, hp, hq⟩ := hf C.α₁ C.α₂ C.gen_fix
    have hrot : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S C.α₁ C.α₂) q₀ C.e₁ = C.e₁ := by
      have hper := axialSliceIsoCLM_period_z S p q 0 0 q₀
      simp only [zero_add] at hper
      change axialSliceIsoCLM S C.α₁ C.α₂ q₀ C.e₁ = C.e₁
      rw [hp, hq, hper, axialSliceIsoCLM_zero]; rfl
    rw [C.gen_rot_e₁] at hrot
    have hcos : Real.cos (2 * Real.pi / C.m) = 1 := by
      have h1 := congrArg (fun v => (gSlice S).form q₀ C.e₁ v) hrot
      simp only [map_add, map_smul, smul_eq_mul, C.e₁_unit, C.e₁₂_orth, mul_one, mul_zero,
        add_zero] at h1
      exact h1
    have hlt : 0 < 2 * Real.pi / C.m ∧ 2 * Real.pi / C.m < 2 * Real.pi := by
      have hmr : (2 : ℝ) ≤ (C.m : ℝ) := by exact_mod_cast hm2
      exact ⟨div_pos (by linarith [Real.pi_pos]) (by linarith),
        (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])⟩
    have hsin : Real.sin (2 * Real.pi / C.m) = 0 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi / C.m)
      rw [hcos] at this; exact sq_eq_zero_iff.mp (by linarith)
    obtain ⟨k, hk⟩ := (rot2_eq_one_iff (2 * Real.pi / C.m)).mp (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rot2, hcos, hsin])
    have hk0 : k = 0 := by
      by_contra hkn
      rcases lt_or_gt_of_ne hkn with hneg | hpos
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
        nlinarith [Real.pi_pos]
    rw [hk0] at hk; simp at hk; linarith

/-- The open quotient tube `U_C = qInt '' (C.sliceMap '' D_δ)` of a `RegularSliceChart` in `BInt S`. -/
def RegularSliceChart.quotTube {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) : Set (BInt S) :=
  qInt S '' (C.sliceMap '' {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2})

theorem RegularSliceChart.qInt_preimage_quotTube {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) :
    qInt S ⁻¹' C.quotTube = {q : S.SliceInt | ∃ θ₁ θ₂ : ℝ, ∃ w : Plane,
      w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 ∧ axialSlice S θ₁ θ₂ (C.sliceMap w) = q} := by
  ext q
  simp only [mem_preimage, RegularSliceChart.quotTube, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, heq⟩
    obtain ⟨θ₁, θ₂, h⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
    exact ⟨θ₁, θ₂, w, hw, h⟩
  · rintro ⟨θ₁, θ₂, w, hw, rfl⟩
    exact ⟨C.sliceMap w, ⟨w, hw, rfl⟩, ((sliceIntAction S).proj_act θ₁ θ₂ _).symm⟩

theorem RegularSliceChart.isOpen_quotTube {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) : IsOpen C.quotTube := by
  rw [isOpen_coinduced]
  change IsOpen (qInt S ⁻¹' C.quotTube)
  rw [C.qInt_preimage_quotTube]
  exact C.tube_open

theorem RegularSliceChart.quotTube_subset_BRegSet {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) : C.quotTube ⊆ BRegSet S := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨C.sliceMap w, C.sliceMap_regular w hw, rfl⟩

theorem RegularSliceChart.quotTube_punctured_subset_BFreeSet {S : SmoothVacuumBlackHoleExterior}
    {q₀ : S.SliceInt} (C : RegularSliceChart S q₀) :
    C.quotTube \ {qInt S q₀} ⊆ BFreeSet S := by
  rintro _ ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hne⟩
  have hw_ne : w ≠ (0, 0) := by
    intro h0; apply hne; rw [h0, C.sliceMap_zero]; rfl
  exact ⟨C.sliceMap w, ⟨C.sliceMap_regular w hw, C.punctured_free w hw_ne hw⟩, rfl⟩

theorem isOpen_BFreeSet (S : SmoothVacuumBlackHoleExterior) : IsOpen (BFreeSet S) := by
  rw [isOpen_iff_forall_mem_open]
  intro b hb
  obtain ⟨q₀, ⟨hq₀r, hq₀f⟩, rfl⟩ := hb
  obtain ⟨C⟩ := regularSliceChart_exists S hq₀r
  refine ⟨C.quotTube, ?_, C.isOpen_quotTube,
    ⟨q₀, ⟨(0, 0), by simp [sq_pos_of_pos C.δ_pos], C.sliceMap_zero⟩, rfl⟩⟩
  intro x hx
  by_cases h0 : x = qInt S q₀
  · rw [h0]; exact ⟨q₀, ⟨hq₀r, hq₀f⟩, rfl⟩
  · exact C.quotTube_punctured_subset_BFreeSet ⟨hx, h0⟩

theorem BFreeSet_nonempty (S : SmoothVacuumBlackHoleExterior) : (BFreeSet S).Nonempty := by
  let R : ℝ := S.R_end + 1
  have hR_pos : 0 < R := by linarith [S.R_end_pos]
  have hr : S.R_end < Real.sqrt (R ^ 2 + R ^ 2) := by
    have hlt : R < Real.sqrt (R ^ 2 + R ^ 2) := by rw [Real.lt_sqrt hR_pos.le]; nlinarith
    linarith
  obtain ⟨hsl, hreg, hfree⟩ := endChart_quadrant_regular_and_free S hR_pos hR_pos hr
  have hmem : S.endChart ![0, R, 0, R, 0] ∈ Set.range S.sliceMarking.map := by
    rw [S.sliceMarking_range]; exact ⟨hsl, hreg.1⟩
  obtain ⟨q, hq⟩ := hmem
  refine ⟨qInt S q, q, ⟨by change S.sliceMarking.map q ∈ regularExterior S; rw [hq]; exact hreg, ?_⟩, rfl⟩
  intro θ₁ θ₂ hfix
  have hfixM : S.axialFlow θ₁ θ₂ (S.endChart ![0, R, 0, R, 0]) = S.endChart ![0, R, 0, R, 0] := by
    rw [← hq, ← sliceMarking_axialSlice, hfix]
  exact (hfree θ₁ θ₂).mp hfixM

/-- The free regular locus `BFreeSet S` is connected inside `BInt S` (hence inside `BReg S`). -/
theorem isConnected_BFreeSet (S : SmoothVacuumBlackHoleExterior) : IsConnected (BFreeSet S) := by
  let U : Set (BReg S) := {b : BReg S | b.1 ∈ BFreeSet S}
  have hU_open : IsOpen U := (isOpen_BFreeSet S).preimage continuous_subtype_val
  have hU_ne : U.Nonempty := by
    obtain ⟨b, hb⟩ := BFreeSet_nonempty S
    exact ⟨⟨b, BFreeSet_subset_BRegSet S hb⟩, hb⟩
  have hU_dense : Dense U := by
    intro ⟨b, hb⟩
    by_cases hbf : b ∈ BFreeSet S
    · exact subset_closure hbf
    · obtain ⟨q₀, hq₀r, rfl⟩ := hb
      obtain ⟨C⟩ := regularSliceChart_exists S hq₀r
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨V₀, hV₀_sub, hV₀o, hbV0⟩ := mem_nhds_iff.mp hV
      -- `qInt ∘ C.sliceMap` is continuous at `(0, 0)` and sends `(ε, 0)` into `BFreeSet S`!
      have hcont0 : ContinuousAt (fun w : Plane => qInt S (C.sliceMap w)) (0, 0) :=
        (sliceIntAction S).continuous_proj.continuousAt.comp
          (C.sliceMap_smooth.contMDiffAt
            ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds
              (by simp [sq_pos_of_pos C.δ_pos]))).continuousAt
      obtain ⟨W, hWo, hW_eq⟩ := isOpen_induced_iff.mp hV₀o
      have hbW : qInt S q₀ ∈ W := by
        have : (⟨qInt S q₀, ⟨q₀, hq₀r, rfl⟩⟩ : BReg S) ∈ V₀ := hbV0
        rw [← hW_eq] at this; exact this
      have hpre : (fun w : Plane => qInt S (C.sliceMap w)) ⁻¹' W ∈ 𝓝 ((0, 0) : Plane) := by
        rw [← C.sliceMap_zero] at hbW; exact hcont0.preimage_mem_nhds (hWo.mem_nhds hbW)
      obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
      let t : ℝ := min (ε / 2) (C.δ / 2)
      have ht_pos : 0 < t := lt_min (by positivity) (by linarith [C.δ_pos])
      let w : Plane := (t, 0)
      have hw_ball : w ∈ Metric.ball ((0, 0) : Plane) ε := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simp [w, hε_pos]⟩
        change |t - 0| < ε; rw [sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 := by
        have ht_le : t ≤ C.δ / 2 := min_le_right _ _
        dsimp only [w]; nlinarith [C.δ_pos]
      have hw_free : qInt S (C.sliceMap w) ∈ BFreeSet S :=
        ⟨C.sliceMap w, ⟨C.sliceMap_regular w hw_sq, C.punctured_free w
          (fun h => ht_pos.ne' (congrArg Prod.fst h)) hw_sq⟩, rfl⟩
      have hw_V0 : (⟨qInt S (C.sliceMap w), BFreeSet_subset_BRegSet S hw_free⟩ : BReg S) ∈ V₀ := by
        rw [← hW_eq]; exact hball hw_ball
      exact ⟨⟨qInt S (C.sliceMap w), BFreeSet_subset_BRegSet S hw_free⟩, hV₀_sub hw_V0, hw_free⟩
  have hU_conn : IsConnected U := by
    refine isConnected_of_dense_puncture hU_open hU_ne hU_dense ?_
    intro ⟨b, hb⟩
    obtain ⟨q₀, hq₀r, rfl⟩ := hb
    obtain ⟨C⟩ := regularSliceChart_exists S hq₀r
    let W : Set (BReg S) := Subtype.val ⁻¹' C.quotTube
    have hWo : IsOpen W := C.isOpen_quotTube.preimage continuous_subtype_val
    have hbW : (⟨qInt S q₀, ⟨q₀, hq₀r, rfl⟩⟩ : BReg S) ∈ W :=
      ⟨q₀, ⟨(0, 0), by simp [sq_pos_of_pos C.δ_pos], C.sliceMap_zero⟩, rfl⟩
    let Dp : Set Plane := {w : Plane | w ≠ (0, 0) ∧ w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2}
    let D : Set Plane := {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2}
    let f : Plane → BInt S := fun w => qInt S (C.sliceMap w)
    have hf_cont : ContinuousOn f D :=
      (sliceIntAction S).continuous_proj.continuousOn.comp C.sliceMap_smooth.continuousOn
        (fun _ _ => mem_univ _)
    let fReg : Plane → BReg S := fun w =>
      if hw : w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2 then
        ⟨qInt S (C.sliceMap w), ⟨C.sliceMap w, C.sliceMap_regular w hw, rfl⟩⟩
      else ⟨qInt S q₀, ⟨q₀, hq₀r, rfl⟩⟩
    have hfReg_cont : ContinuousOn fReg D := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : Continuous (fun p : D => (⟨f p.1, ⟨C.sliceMap p.1, C.sliceMap_regular p.1 p.2, rfl⟩⟩ : BReg S)) :=
        Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hf_cont) _
      refine hsub.congr fun p => Subtype.ext ?_
      change f p.1 = (fReg p.1).1
      have hp : p.1.1 ^ 2 + p.1.2 ^ 2 < C.δ ^ 2 := p.2
      simp only [fReg, hp, ↓reduceDIte, f]
    by_cases hbf : qInt S q₀ ∈ BFreeSet S
    · have hsub : W ⊆ U := fun x hx => by
        by_cases h0 : x.1 = qInt S q₀
        · change x.1 ∈ BFreeSet S; rw [h0]; exact hbf
        · exact C.quotTube_punctured_subset_BFreeSet ⟨hx, h0⟩
      have hW_eq : W = fReg '' D := by
        ext ⟨y, hyR⟩
        simp only [W, mem_preimage, RegularSliceChart.quotTube, mem_image, D, mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨w, hw, Subtype.ext (by simp only [fReg, hw, ↓reduceDIte])⟩
        · rintro ⟨w, hw, hfeq⟩
          have hyeq : qInt S (C.sliceMap w) = y := by
            have := congrArg Subtype.val hfeq
            simpa only [fReg, hw, ↓reduceDIte] using this
          exact ⟨C.sliceMap w, ⟨w, hw, rfl⟩, hyeq⟩
      have hW_conn : IsConnected W := by
        rw [hW_eq]; exact (isConnected_planeDisk C.δ_pos).image fReg hfReg_cont
      refine ⟨W, hWo, hbW, ?_, ?_⟩
      · rw [inter_eq_left.mpr hsub]; exact hW_conn.isPreconnected
      · rw [inter_eq_left.mpr hsub]; exact hW_conn.nonempty
    · have hWU_eq : W ∩ U = fReg '' Dp := by
        ext ⟨y, hyR⟩
        simp only [W, U, Dp, mem_inter_iff, mem_preimage, RegularSliceChart.quotTube, mem_image, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hyf⟩
          have hw_ne : w ≠ (0, 0) := by
            intro h0
            have hyf' : qInt S (C.sliceMap w) ∈ BFreeSet S := hyf
            rw [h0, C.sliceMap_zero] at hyf'
            exact hbf hyf'
          exact ⟨w, ⟨hw_ne, hw⟩, Subtype.ext (by simp only [fReg, hw, ↓reduceDIte])⟩
        · rintro ⟨w, ⟨hw_ne, hw⟩, hfeq⟩
          have hyeq : qInt S (C.sliceMap w) = y := by
            have := congrArg Subtype.val hfeq
            simpa only [fReg, hw, ↓reduceDIte] using this
          have hwf : qInt S (C.sliceMap w) ∈ BFreeSet S :=
            ⟨C.sliceMap w, ⟨C.sliceMap_regular w hw, C.punctured_free w hw_ne hw⟩, rfl⟩
          exact ⟨⟨C.sliceMap w, ⟨w, hw, rfl⟩, hyeq⟩, by rw [← hyeq]; exact hwf⟩
      have hWU_conn : IsConnected (W ∩ U) := by
        rw [hWU_eq]
        exact (isConnected_puncturedPlaneDisk C.δ_pos).image fReg (hfReg_cont.mono fun _ hw => hw.2)
      exact ⟨W, hWo, hbW, hWU_conn.isPreconnected, hWU_conn.nonempty⟩
  have heq : BFreeSet S = Subtype.val '' U := by
    ext b; simp only [U, mem_image, mem_ofPred_eq]
    constructor
    · intro hb; exact ⟨⟨b, BFreeSet_subset_BRegSet S hb⟩, hb, rfl⟩
    · rintro ⟨⟨b, _⟩, hb, rfl⟩; exact hb
  rw [heq]
  exact hU_conn.image Subtype.val continuous_subtype_val.continuousOn

theorem mfderiv_axialSlice_bijective (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (q : S.SliceInt) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) q) := by
  let f1 : S.SliceInt → S.SliceInt := axialSlice S θ₁ θ₂
  let f2 : S.SliceInt → S.SliceInt := axialSlice S (-θ₁) (-θ₂)
  have hf1_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ f1 :=
    (axialSlice_smooth S).comp ((contMDiff_const (c := (θ₁, θ₂))).prodMk contMDiff_id)
  have hf2_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ f2 :=
    (axialSlice_smooth S).comp ((contMDiff_const (c := (-θ₁, -θ₂))).prodMk contMDiff_id)
  have h12 : f2 ∘ f1 = id := by funext z; simp [f1, f2, ← axialSlice_add, axialSlice_zero]
  have h21 : f1 ∘ f2 = id := by funext z; simp [f1, f2, ← axialSlice_add, axialSlice_zero]
  refine ⟨fun u v huv => ?_, fun v => ⟨mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) f2 (f1 q) v, ?_⟩⟩
  · have hret : ∀ z : TangentSpace 𝓘(ℝ, Coord4) q,
        mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) f2 (f1 q) (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) f1 q z) = z := fun z => by
      have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4))
        q (hf2_sm.mdifferentiable (by simp) (f1 q)) (hf1_sm.mdifferentiable (by simp) q) z
      rw [← hc, h12, mfderiv_id]; rfl
    exact (hret u).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) f2 (f1 q)) huv).trans (hret v))
  · have hf21 : f2 (f1 q) = q := congrFun h12 q
    have hc := mfderiv_comp_apply (I := 𝓘(ℝ, Coord4)) (I' := 𝓘(ℝ, Coord4)) (I'' := 𝓘(ℝ, Coord4))
      (f1 q) (hf1_sm.mdifferentiable (by simp) (f2 (f1 q))) (hf2_sm.mdifferentiable (by simp) (f1 q)) v
    have hpt : ∀ {q' : S.SliceInt} (_ : q' = q) (w : Coord4),
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) f1 q' w : Coord4) =
          (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) f1 q w : Coord4) := by rintro _ rfl _; rfl
    have h1 : (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) f1 (f2 (f1 q))
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) f2 (f1 q) v) : Coord4) = v := by
      rw [← hc, h21, mfderiv_id]; rfl
    exact (hpt hf21 _).symm.trans h1

/-- Open map property of `w ↦ qInt S (C.sliceMap w)` on `{w | w.1² + w.2² < C.δ²}` for ANY
`RegularSliceChart S q₀`. -/
theorem RegularSliceChart.isOpen_image_quot {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) {V : Set Plane} (hVo : IsOpen V)
    (hVsub : V ⊆ {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2}) :
    IsOpen ((fun w => qInt S (C.sliceMap w)) '' V) := by
  rw [isOpen_coinduced]
  let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C.sliceMap (x 2, x 3))
  let Ω : Set Coord4 := {x : Coord4 | (x 2, x 3) ∈ V}
  have hΩo : IsOpen Ω :=
    hVo.preimage ((continuous_apply (2 : Fin 4)).prodMk (continuous_apply (3 : Fin 4)))
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 Ω := by
    have hp23 : ContDiff ℝ ∞ (fun x : Coord4 => (x 2, x 3)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))
    have hp01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : Coord4 => (x 0, x 1)) Ω :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn
    have hsm_slice : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun x : Coord4 => C.sliceMap (x 2, x 3)) Ω :=
      C.sliceMap_smooth.comp hp23.contMDiff.contMDiffOn (fun x hx => hVsub hx)
    exact (axialSlice_smooth S).comp_contMDiffOn (hp01.prodMk hsm_slice)
  have hF4_bij : ∀ x ∈ Ω, Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x) := by
    intro x hx
    let w : Plane := (x 2, x 3)
    let sh : Coord4 → Coord4 := fun y => y - ![x 0, x 1, 0, 0]
    have hsh_x : sh x = ![0, 0, w.1, w.2] := by
      ext i; fin_cases i
      · change x 0 - x 0 = 0; ring
      · change x 1 - x 1 = 0; ring
      · change x 2 - 0 = w.1; simp [w]
      · change x 3 - 0 = w.2; simp [w]
    have hF4_eq : F4 = axialSlice S (x 0) (x 1) ∘ (F4 ∘ sh) := by
      funext y; dsimp only [Function.comp_apply, F4, sh]
      rw [← axialSlice_add]; simp
    have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℝ Coord4) x :=
      (hasFDerivAt_id x).sub_const ![x 0, x 1, 0, 0]
    have hsh_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sh x :=
      hsh_fd.hasMFDerivAt.mdifferentiableAt
    have hsh_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sh x) := by
      rw [hsh_fd.hasMFDerivAt.mfderiv]; exact Function.bijective_id
    have hact_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S (x 0) (x 1)) :=
      (axialSlice_smooth S).comp
        (((contMDiff_const (c := x 0)).prodMk (contMDiff_const (c := x 1))).prodMk contMDiff_id)
    have hF4_at0 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (sh x) := by
      rw [hsh_x]
      exact (hF4_sm.contMDiffAt (hΩo.mem_nhds (by simpa [Ω, w] using hx))).mdifferentiableAt (by simp)
    have hchain : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x =
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S (x 0) (x 1)) (F4 (sh x))).comp
          ((mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (sh x)).comp
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sh x)) := by
      conv_lhs => rw [hF4_eq]
      rw [mfderiv_comp x (hact_sm.mdifferentiable (by simp) (F4 (sh x))) (hF4_at0.comp x hsh_md),
          mfderiv_comp x hF4_at0 hsh_md]
      rfl
    rw [hchain]
    have hbij_F4 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (sh x)) := by
      have haux : ∀ {y : Coord4} (_ : y = ![0, 0, w.1, w.2]),
          Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, w.1, w.2]) →
          Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 y) := by rintro _ rfl h; exact h
      exact haux hsh_x (C.F4_diffeo w (hVsub hx))
    exact (mfderiv_axialSlice_bijective S (x 0) (x 1) (F4 (sh x))).comp (hbij_F4.comp hsh_bij)
  have hpre_eq : qInt S ⁻¹' ((fun w => qInt S (C.sliceMap w)) '' V) = F4 '' Ω := by
    ext q; simp only [mem_preimage, mem_image, Ω, mem_ofPred_eq, F4]
    constructor
    · rintro ⟨w, hwV, heq⟩
      obtain ⟨θ₁, θ₂, h⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
      exact ⟨![θ₁, θ₂, w.1, w.2], hwV, h⟩
    · rintro ⟨x, hxV, rfl⟩
      exact ⟨(x 2, x 3), hxV, ((sliceIntAction S).proj_act (x 0) (x 1) _).symm⟩
  change IsOpen (qInt S ⁻¹' ((fun w => qInt S (C.sliceMap w)) '' V))
  rw [hpre_eq]
  exact isOpen_image_of_bijective_mfderiv rfl hΩo hF4_sm hF4_bij

/-- When `C.m = 1` (i.e. `IsFreeSlice S q₀`), `C.sliceMap` descends to an explicit
`OpenPartialHomeomorph (BInt S) Plane` with `source = C.quotTube`,
`target = {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2}`, and `symm w = qInt S (C.sliceMap w)`. -/
def RegularSliceChart.freeChart {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (hm1 : C.m = 1) : OpenPartialHomeomorph (BInt S) Plane := by
  classical
  let D : Set Plane := {w : Plane | w.1 ^ 2 + w.2 ^ 2 < C.δ ^ 2}
  have hDo : IsOpen D := isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  let invF : Plane → BInt S := fun w => qInt S (C.sliceMap w)
  have hinv_inj : Set.InjOn invF D := by
    intro w hw w' hw' heq
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
    obtain ⟨k, _, _, _, _, hrot⟩ := (C.tube_inj θ₁ θ₂ w w' hw hw').mp hact
    have hk0 : k.1 = 0 := by omega
    simpa [hk0, rotPlane_zero] using hrot
  have hinv_cont : ContinuousOn invF D :=
    (sliceIntAction S).continuous_proj.continuousOn.comp C.sliceMap_smooth.continuousOn
      (fun _ _ => mem_univ _)
  have hinv_img : invF '' D = C.quotTube := by
    ext b; simp only [invF, RegularSliceChart.quotTube, mem_image, D]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨C.sliceMap w, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
  let toF : BInt S → Plane := fun b =>
    if h : b ∈ C.quotTube then (by rw [← hinv_img] at h; exact h.choose) else (0, 0)
  have htoF_mem : ∀ b (h : b ∈ C.quotTube), toF b ∈ D ∧ invF (toF b) = b := by
    intro b h
    have h' : b ∈ invF '' D := hinv_img ▸ h
    simp only [toF, h, ↓reduceDIte]
    exact h'.choose_spec
  have htoF_inv : ∀ w ∈ D, toF (invF w) = w := by
    intro w hw
    have hm : invF w ∈ C.quotTube := hinv_img ▸ ⟨w, hw, rfl⟩
    exact hinv_inj (htoF_mem _ hm).1 hw (htoF_mem _ hm).2
  have htoF_cont : ContinuousOn toF C.quotTube := by
    intro b hb
    rw [continuousWithinAt_iff_continuousAt (C.isOpen_quotTube.mem_nhds hb)]
    rw [ContinuousAt, tendsto_nhds]
    intro V hVo htoV
    have hVD_o : IsOpen (V ∩ D) := hVo.inter hDo
    have himg_o : IsOpen (invF '' (V ∩ D)) := C.isOpen_image_quot hVD_o Set.inter_subset_right
    have hb_in : b ∈ invF '' (V ∩ D) :=
      ⟨toF b, ⟨htoV, (htoF_mem b hb).1⟩, (htoF_mem b hb).2⟩
    refine Filter.mem_of_superset (himg_o.mem_nhds hb_in) ?_
    rintro _ ⟨w, ⟨hwV, hwD⟩, rfl⟩
    change toF (invF w) ∈ V
    rwa [htoF_inv w hwD]
  exact
    { toFun := toF
      invFun := invF
      source := C.quotTube
      target := D
      map_source' := fun b hb => (htoF_mem b hb).1
      map_target' := fun w hw => hinv_img ▸ ⟨w, hw, rfl⟩
      left_inv' := fun b hb => (htoF_mem b hb).2
      right_inv' := htoF_inv
      open_source := C.isOpen_quotTube
      open_target := hDo
      continuousOn_toFun := htoF_cont
      continuousOn_invFun := hinv_cont }

theorem RegularSliceChart.freeChart_symm_eq {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (hm1 : C.m = 1) (w : Plane) :
    (C.freeChart hm1).symm w = qInt S (C.sliceMap w) := rfl

theorem RegularSliceChart.freeChart_center {S : SmoothVacuumBlackHoleExterior} {q₀ : S.SliceInt}
    (C : RegularSliceChart S q₀) (hm1 : C.m = 1) :
    (C.freeChart hm1) (qInt S q₀) = (0, 0) := by
  have h := (C.freeChart hm1).right_inv (show (0, 0) ∈ (C.freeChart hm1).target by
    change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C.δ ^ 2; simp [sq_pos_of_pos C.δ_pos])
  simpa [RegularSliceChart.freeChart_symm_eq, C.sliceMap_zero] using h

/-- Smoothness (`C^∞`) of the chart transition `(C₂.freeChart hm₂) ∘ (C₁.freeChart hm₁).symm`
between ANY two `m = 1` `RegularSliceChart`s! -/
theorem freeChart_transition_smooth {S : SmoothVacuumBlackHoleExterior} {q₁ q₂ : S.SliceInt}
    (C₁ : RegularSliceChart S q₁) (hm₁ : C₁.m = 1)
    (C₂ : RegularSliceChart S q₂) (hm₂ : C₂.m = 1)
    {w₁ : Plane} (hw₁ : w₁ ∈ (C₁.freeChart hm₁).target)
    (hin : (C₁.freeChart hm₁).symm w₁ ∈ (C₂.freeChart hm₂).source) :
    ContDiffAt ℝ ∞ ((C₂.freeChart hm₂) ∘ (C₁.freeChart hm₁).symm) w₁ := by
  let w₂ : Plane := (C₂.freeChart hm₂) ((C₁.freeChart hm₁).symm w₁)
  have hw₂ : w₂ ∈ (C₂.freeChart hm₂).target := (C₂.freeChart hm₂).map_source hin
  have hw₂_sq : w₂.1 ^ 2 + w₂.2 ^ 2 < C₂.δ ^ 2 := hw₂
  have heq_b : qInt S (C₂.sliceMap w₂) = qInt S (C₁.sliceMap w₁) := (C₂.freeChart hm₂).left_inv hin
  obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq_b
  let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C₂.sliceMap (x 2, x 3))
  let x₀ : Coord4 := ![θ₁, θ₂, w₂.1, w₂.2]
  have hF4_x0 : F4 x₀ = C₁.sliceMap w₁ := hact
  let Ω : Set Coord4 := {x : Coord4 | (x 2) ^ 2 + (x 3) ^ 2 < C₂.δ ^ 2}
  have hΩo : IsOpen Ω :=
    isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
      continuous_const
  have hx0_Ω : x₀ ∈ Ω := by simpa [Ω, x₀] using hw₂_sq
  have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 Ω := by
    have hp23 : ContDiff ℝ ∞ (fun x : Coord4 => (x 2, x 3)) :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))
    have hp01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x : Coord4 => (x 0, x 1)) Ω :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn.prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn
    have hsm_slice : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
        (fun x : Coord4 => C₂.sliceMap (x 2, x 3)) Ω :=
      C₂.sliceMap_smooth.comp hp23.contMDiff.contMDiffOn (fun _ hx => hx)
    exact (axialSlice_smooth S).comp_contMDiffOn (hp01.prodMk hsm_slice)
  have hF4_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀) := by
    let sh : Coord4 → Coord4 := fun y => y - ![θ₁, θ₂, 0, 0]
    have hsh_x0 : sh x₀ = ![0, 0, w₂.1, w₂.2] := by ext i; fin_cases i <;> simp [sh, x₀]
    have hF4_eq : F4 = axialSlice S θ₁ θ₂ ∘ (F4 ∘ sh) := by
      funext y; dsimp only [Function.comp_apply, F4, sh]
      rw [← axialSlice_add]; simp
    have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℝ Coord4) x₀ :=
      (hasFDerivAt_id x₀).sub_const ![θ₁, θ₂, 0, 0]
    have hsh_md : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sh x₀ :=
      hsh_fd.hasMFDerivAt.mdifferentiableAt
    have hsh_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sh x₀) := by
      rw [hsh_fd.hasMFDerivAt.mfderiv]; exact Function.bijective_id
    have hact_sm : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ (axialSlice S θ₁ θ₂) :=
      (axialSlice_smooth S).comp
        (((contMDiff_const (c := θ₁)).prodMk (contMDiff_const (c := θ₂))).prodMk contMDiff_id)
    have hF4_at0 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (sh x₀) := by
      rw [hsh_x0]
      exact (hF4_sm.contMDiffAt (hΩo.mem_nhds (by simpa [Ω] using hw₂_sq))).mdifferentiableAt (by simp)
    have hchain : mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 x₀ =
        (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) (axialSlice S θ₁ θ₂) (F4 (sh x₀))).comp
          ((mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (sh x₀)).comp
            (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) sh x₀)) := by
      conv_lhs => rw [hF4_eq]
      rw [mfderiv_comp x₀ (hact_sm.mdifferentiable (by simp) (F4 (sh x₀))) (hF4_at0.comp x₀ hsh_md),
          mfderiv_comp x₀ hF4_at0 hsh_md]
      rfl
    rw [hchain]
    have hbij_F4 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 (sh x₀)) := by
      have haux : ∀ {y : Coord4} (_ : y = ![0, 0, w₂.1, w₂.2]),
          Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 ![0, 0, w₂.1, w₂.2]) →
          Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 y) := by rintro _ rfl h; exact h
      exact haux hsh_x0 (C₂.F4_diffeo w₂ hw₂_sq)
    exact (mfderiv_axialSlice_bijective S θ₁ θ₂ (F4 (sh x₀))).comp (hbij_F4.comp hsh_bij)
  obtain ⟨η, V, G, hη_pos, hball_sub_Ω, hVo, hFx₀V, himg, _, hleft, hFG, _, hG_sm, _⟩ :=
    local_diffeo_of_bijective_mfderiv rfl hΩo hx0_Ω hF4_sm hF4_bij
  -- Local smooth formula `w ↦ ((G (C₁.sliceMap w)) 2, (G (C₁.sliceMap w)) 3)` agrees with the transition!
  let loc : Plane → Plane := fun w => ((G (C₁.sliceMap w)) 2, (G (C₁.sliceMap w)) 3)
  have hC1_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ C₁.sliceMap w₁ :=
    C₁.sliceMap_smooth.contMDiffAt ((C₁.freeChart hm₁).open_target.mem_nhds hw₁)
  have hG_at : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ G (C₁.sliceMap w₁) :=
    hG_sm.contMDiffAt (hVo.mem_nhds (hF4_x0 ▸ hFx₀V))
  have hloc_sm : ContDiffAt ℝ ∞ loc w₁ := by
    have hcomp : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ (G ∘ C₁.sliceMap) w₁ :=
      hG_at.comp w₁ hC1_at
    have hcd : ContDiffAt ℝ ∞ (G ∘ C₁.sliceMap) w₁ := contMDiffAt_iff_contDiffAt.mp hcomp
    exact (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiffAt).comp w₁ hcd).prodMk
      (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4)).contDiffAt).comp w₁ hcd)
  have hnhds : {w : Plane | w ∈ (C₁.freeChart hm₁).target ∧ C₁.sliceMap w ∈ V} ∈ 𝓝 w₁ :=
    Filter.inter_mem ((C₁.freeChart hm₁).open_target.mem_nhds hw₁)
      (hC1_at.continuousAt.preimage_mem_nhds (hVo.mem_nhds (hF4_x0 ▸ hFx₀V)))
  refine hloc_sm.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with w ⟨_, hwV⟩
  have hG_mem : G (C₁.sliceMap w) ∈ Metric.ball x₀ η := by
    rw [← himg] at hwV; obtain ⟨z, hz, hzw⟩ := hwV; rw [← hzw, hleft z hz]; exact hz
  have hGw_Ω : G (C₁.sliceMap w) ∈ Ω := hball_sub_Ω hG_mem
  have hF_eq : F4 (G (C₁.sliceMap w)) = C₁.sliceMap w := hFG _ hwV
  have hq_eq : qInt S (C₁.sliceMap w) = qInt S (C₂.sliceMap (loc w)) := by
    rw [← hF_eq]; exact (sliceIntAction S).proj_act _ _ _
  change (C₂.freeChart hm₂) (qInt S (C₁.sliceMap w)) = loc w
  rw [hq_eq]
  exact (C₂.freeChart hm₂).right_inv hGw_Ω

/-- The derivative of a transition between two `m = 1` `RegularSliceChart`s is a
`ContinuousLinearEquiv` `Plane ≃L[ℝ] Plane`. -/
theorem freeChart_transition_hasFDerivAt_equiv {S : SmoothVacuumBlackHoleExterior}
    {q₁ q₂ : S.SliceInt}
    (C₁ : RegularSliceChart S q₁) (hm₁ : C₁.m = 1)
    (C₂ : RegularSliceChart S q₂) (hm₂ : C₂.m = 1)
    {w₁ : Plane} (hw₁ : w₁ ∈ (C₁.freeChart hm₁).target)
    (hin : (C₁.freeChart hm₁).symm w₁ ∈ (C₂.freeChart hm₂).source) :
    ∃ L : Plane ≃L[ℝ] Plane,
      HasFDerivAt ((C₂.freeChart hm₂) ∘ (C₁.freeChart hm₁).symm)
        (L : Plane →L[ℝ] Plane) w₁ := by
  let φ₁ := C₁.freeChart hm₁
  let φ₂ := C₂.freeChart hm₂
  let w₂ : Plane := φ₂ (φ₁.symm w₁)
  have hw₂ : w₂ ∈ φ₂.target := φ₂.map_source hin
  have hin2 : φ₂.symm w₂ ∈ φ₁.source := by
    rw [φ₂.left_inv hin]; exact φ₁.map_target hw₁
  have hw21 : (φ₁ ∘ φ₂.symm) w₂ = w₁ := by
    change φ₁ (φ₂.symm (φ₂ (φ₁.symm w₁))) = w₁
    rw [φ₂.left_inv hin, φ₁.right_inv hw₁]
  have hd1 : DifferentiableAt ℝ (φ₂ ∘ φ₁.symm) w₁ :=
    (freeChart_transition_smooth C₁ hm₁ C₂ hm₂ hw₁ hin).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (φ₁ ∘ φ₂.symm) w₂ :=
    (freeChart_transition_smooth C₂ hm₂ C₁ hm₁ hw₂ hin2).differentiableAt (by simp)
  let A : Plane →L[ℝ] Plane := fderiv ℝ (φ₂ ∘ φ₁.symm) w₁
  let B : Plane →L[ℝ] Plane := fderiv ℝ (φ₁ ∘ φ₂.symm) w₂
  have hopen1 : IsOpen (φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source) :=
    φ₁.continuousOn_invFun.isOpen_inter_preimage φ₁.open_target φ₂.open_source
  have hopen2 : IsOpen (φ₂.target ∩ φ₂.symm ⁻¹' φ₁.source) :=
    φ₂.continuousOn_invFun.isOpen_inter_preimage φ₂.open_target φ₁.open_source
  have hBA : B.comp A = ContinuousLinearMap.id ℝ Plane := by
    have hcomp := hd2.hasFDerivAt.comp w₁ hd1.hasFDerivAt
    have hev : ((φ₁ ∘ φ₂.symm) ∘ (φ₂ ∘ φ₁.symm)) =ᶠ[𝓝 w₁] id := by
      filter_upwards [hopen1.mem_nhds ⟨hw₁, hin⟩] with w ⟨hw_t, hw_s⟩
      simp only [Function.comp_apply, id_eq]
      rw [φ₂.left_inv hw_s, φ₁.right_inv hw_t]
    exact hcomp.unique ((hasFDerivAt_id w₁).congr_of_eventuallyEq hev)
  have hAB : A.comp B = ContinuousLinearMap.id ℝ Plane := by
    have hd1' : HasFDerivAt (φ₂ ∘ φ₁.symm) A ((φ₁ ∘ φ₂.symm) w₂) := by
      rw [hw21]; exact hd1.hasFDerivAt
    have hcomp := hd1'.comp w₂ hd2.hasFDerivAt
    have hev : ((φ₂ ∘ φ₁.symm) ∘ (φ₁ ∘ φ₂.symm)) =ᶠ[𝓝 w₂] id := by
      filter_upwards [hopen2.mem_nhds ⟨hw₂, hin2⟩] with w ⟨hw_t, hw_s⟩
      simp only [Function.comp_apply, id_eq]
      rw [φ₁.left_inv hw_s, φ₂.right_inv hw_t]
    exact hcomp.unique ((hasFDerivAt_id w₂).congr_of_eventuallyEq hev)
  refine ⟨ContinuousLinearEquiv.equivOfInverse A B
      (fun x => by simpa using congrArg (fun L => L x) hBA)
      (fun x => by simpa using congrArg (fun L => L x) hAB),
    hd1.hasFDerivAt⟩

end FreeRegularCharts

/-! ## Section 5: Closed Asymptotic End Half-Strip and Global Strip Monopole -/

section AsymptoticEndStrip

/-- `g(Φ₁, Φ₁)` is continuous on `S.M` and invariant under `S.axialFlow`. -/
theorem continuous_gΦ₁Φ₁ (S : SmoothVacuumBlackHoleExterior) :
    Continuous (fun p : S.M => S.g.form p (S.Φ₁ p) (S.Φ₁ p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact continuousAt_metric_pair S continuousAt_id
    (Φ₁_smooth S).continuous.continuousAt (Φ₁_smooth S).continuous.continuousAt

theorem gΦ₁Φ₁_axial (S : SmoothVacuumBlackHoleExterior) (θ₁ θ₂ : ℝ) (p : S.M) :
    S.g.form (S.axialFlow θ₁ θ₂ p) (S.Φ₁ (S.axialFlow θ₁ θ₂ p)) (S.Φ₁ (S.axialFlow θ₁ θ₂ p)) =
    S.g.form p (S.Φ₁ p) (S.Φ₁ p) := by
  rw [← mfderiv_axialFlow_Φ₁ S θ₁ θ₂ p]
  exact S.axial_isom θ₁ θ₂ p (S.Φ₁ p) (S.Φ₁ p)

/-- Closedness + explicit smooth inverse data for an asymptotically flat end half-strip
`u ∈ [-2, ∞) × [-2, 2] ↦ S.endChart ![0, R + u.1, 0, R + u.2, 0]` where `g(Φ₁, Φ₁) ≥ (R + u.1)² / 2 > M_thr`. -/
structure EndStripData (S : SmoothVacuumBlackHoleExterior) (M_thr : ℝ) where
  R : ℝ
  R_gt : S.R_end + 4 < R
  R_thr : M_thr < (R - 2) ^ 2 / 2
  slicePt : Plane → S.SliceInt
  slicePt_eq : ∀ u : Plane, -2 ≤ u.1 → |u.2| ≤ 2 →
    S.sliceMarking.map (slicePt u) = S.endChart ![0, R + u.1, 0, R + u.2, 0]
  slicePt_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ slicePt
    {u : Plane | -2 < u.1 ∧ |u.2| < 2}
  slicePt_cont_closed : ContinuousOn slicePt {u : Plane | -2 ≤ u.1 ∧ |u.2| ≤ 2}
  slicePt_reg : ∀ u : Plane, -2 ≤ u.1 → |u.2| ≤ 2 → slicePt u ∈ sliceIntReg S
  slicePt_free : ∀ u : Plane, -2 ≤ u.1 → |u.2| ≤ 2 → IsFreeSlice S (slicePt u)
  gΦ₁_lower : ∀ u : Plane, -2 ≤ u.1 → |u.2| ≤ 2 →
    (R + u.1) ^ 2 / 2 ≤
      S.g.form (S.sliceMarking.map (slicePt u))
        (S.Φ₁ (S.sliceMarking.map (slicePt u))) (S.Φ₁ (S.sliceMarking.map (slicePt u)))
  mapInt_inj : Set.InjOn (fun u => qInt S (slicePt u)) {u : Plane | -2 ≤ u.1 ∧ |u.2| ≤ 2}
  /-- Closedness of the image of ANY closed subset `F ⊆ [-2, ∞) × [-2, 2]` in `BAll S`! -/
  isClosed_image_all : ∀ F : Set Plane, IsClosed F → F ⊆ {u : Plane | -2 ≤ u.1 ∧ |u.2| ≤ 2} →
    IsClosed ((fun u => inclIntToAll S (qInt S (slicePt u))) '' F)
  /-- Open-neighborhood chart inverse on `(-2, ∞) × (-2, 2)` in `BInt S`! -/
  openChart : OpenPartialHomeomorph (BInt S) Plane
  openChart_target : openChart.target = {u : Plane | -2 < u.1 ∧ |u.2| < 2}
  openChart_symm : ∀ u : Plane, -2 < u.1 → |u.2| < 2 → openChart.symm u = qInt S (slicePt u)
  /-- Smooth transition from any `m = 1` `RegularSliceChart` at `slicePt (0, 0)` to `openChart`! -/
  transition_smooth : ∀ (C : RegularSliceChart S (slicePt (0, 0))) (hm1 : C.m = 1),
    ContDiffAt ℝ ∞ (openChart ∘ (C.freeChart hm1).symm) (0, 0) ∧
    ∃ L : Plane ≃L[ℝ] Plane, HasFDerivAt (openChart ∘ (C.freeChart hm1).symm) (L : Plane →L[ℝ] Plane) (0, 0)

def EndStripData.mapInt {S : SmoothVacuumBlackHoleExterior} {M_thr : ℝ}
    (E : EndStripData S M_thr) (u : Plane) : BInt S :=
  qInt S (E.slicePt u)

def EndStripData.mapAll {S : SmoothVacuumBlackHoleExterior} {M_thr : ℝ}
    (E : EndStripData S M_thr) (u : Plane) : BAll S :=
  inclIntToAll S (E.mapInt u)

theorem exists_endStripData (S : SmoothVacuumBlackHoleExterior) (M_thr : ℝ) :
    Nonempty (EndStripData S M_thr) := by
  classical
  obtain ⟨C₀, hC₀⟩ := S.endChart_decay 2 2 0
  let C_pos : ℝ := max |C₀| 1
  have hCpos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R : ℝ := max (S.R_end + 5) (max (Real.sqrt (2 * C_pos) + 5) (Real.sqrt (2 * max M_thr 0 + 1) + 5))
  have hR_end : S.R_end + 4 < R := by
    have : S.R_end + 5 ≤ R := le_max_left _ _
    linarith
  have hR_pos : 0 < R - 2 := by linarith [S.R_end_pos]
  have hR_thr : M_thr < (R - 2) ^ 2 / 2 := by
    have h1 : Real.sqrt (2 * max M_thr 0 + 1) + 5 ≤ R :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : Real.sqrt (2 * max M_thr 0 + 1) < R - 2 := by linarith
    have h3 : 2 * max M_thr 0 + 1 < (R - 2) ^ 2 :=
      (Real.sqrt_lt' hR_pos).mp h2
    linarith [le_max_left M_thr 0]
  have hR_decay : 2 * C_pos ≤ (R - 2) ^ 2 := by
    have h1 : Real.sqrt (2 * C_pos) + 5 ≤ R :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : Real.sqrt (2 * C_pos) ≤ R - 2 := by linarith
    have h3 : (Real.sqrt (2 * C_pos)) ^ 2 ≤ (R - 2) ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * C_pos)]
    rwa [Real.sq_sqrt (by positivity)] at h3
  let H_cl : Set Plane := {u : Plane | -2 ≤ u.1 ∧ |u.2| ≤ 2}
  let H_op : Set Plane := {u : Plane | -2 < u.1 ∧ |u.2| < 2}
  have hHop_open : IsOpen H_op :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd.abs continuous_const)
  -- Helper coordinates and positivity on `H_cl` (and slightly larger `H_big = {-3 < u.1 ∧ |u.2| < 3}`):
  let H_big : Set Plane := {u : Plane | -3 < u.1 ∧ |u.2| < 3}
  have hHbig_open : IsOpen H_big :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd.abs continuous_const)
  have hcl_sub_big : H_cl ⊆ H_big := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let embed5 : Plane → Coord5 := fun u => ![0, R + u.1, 0, R + u.2, 0]
  have hembed5_sm : ContDiff ℝ ∞ embed5 := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const.add contDiff_fst
    · exact contDiff_const
    · exact contDiff_const.add contDiff_snd
    · exact contDiff_const
  have hrad_big : ∀ u ∈ H_big, 0 < R + u.1 ∧ 0 < R + u.2 ∧
      S.R_end < Real.sqrt ((R + u.1) ^ 2 + (R + u.2) ^ 2) ∧ embed5 u ∈ endDomain S.R_end := by
    intro u ⟨hu1, hu2⟩
    have hp : 0 < R + u.1 := by linarith [S.R_end_pos]
    have hq : 0 < R + u.2 := by have := (abs_lt.mp hu2).1; linarith [S.R_end_pos]
    have hgt : S.R_end < R + u.1 := by linarith
    have hlt_sq : S.R_end < Real.sqrt ((R + u.1) ^ 2 + (R + u.2) ^ 2) := by
      rw [Real.lt_sqrt S.R_end_pos.le]; nlinarith [S.R_end_pos]
    have hdom : embed5 u ∈ endDomain S.R_end := by
      change S.R_end < Real.sqrt ((R + u.1) ^ 2 + 0 ^ 2 + (R + u.2) ^ 2 + 0 ^ 2)
      simpa [add_zero] using hlt_sq
    exact ⟨hp, hq, hlt_sq, hdom⟩
  let slicePt : Plane → S.SliceInt := fun u => sliceProj S (S.endChart (embed5 u))
  have hslicePt_eq : ∀ u ∈ H_big, S.sliceMarking.map (slicePt u) = S.endChart (embed5 u) := by
    intro u hu
    obtain ⟨hp, hq, hlt_sq, _⟩ := hrad_big u hu
    obtain ⟨hsl, hreg, _⟩ := endChart_quadrant_regular_and_free S hp hq hlt_sq
    have hmem : S.endChart (embed5 u) ∈ Set.range S.sliceMarking.map := by
      rw [S.sliceMarking_range]; exact ⟨hsl, hreg.1⟩
    obtain ⟨q, hq_eq⟩ := hmem
    dsimp only [slicePt]
    rw [← hq_eq, sliceProj_sliceMarking]
  have hslicePt_sm_big : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ slicePt H_big := by
    have h1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (fun u => S.endChart (embed5 u)) H_big :=
      S.endChart_smooth.comp hembed5_sm.contMDiff.contMDiffOn (fun u hu => (hrad_big u hu).2.2.2)
    exact (sliceProj_smoothOn S).comp h1 fun u hu => by
      obtain ⟨hp, hq, hlt_sq, _⟩ := hrad_big u hu
      exact (endChart_quadrant_regular_and_free S hp hq hlt_sq).2.1.1
  have hslicePt_reg : ∀ u ∈ H_big, slicePt u ∈ sliceIntReg S := by
    intro u hu
    change S.sliceMarking.map (slicePt u) ∈ regularExterior S
    rw [hslicePt_eq u hu]
    obtain ⟨hp, hq, hlt_sq, _⟩ := hrad_big u hu
    exact (endChart_quadrant_regular_and_free S hp hq hlt_sq).2.1
  have hslicePt_free : ∀ u ∈ H_big, IsFreeSlice S (slicePt u) := by
    intro u hu θ₁ θ₂ hfix
    obtain ⟨hp, hq, hlt_sq, _⟩ := hrad_big u hu
    have hfixM : S.axialFlow θ₁ θ₂ (S.endChart (embed5 u)) = S.endChart (embed5 u) := by
      rw [← hslicePt_eq u hu, ← sliceMarking_axialSlice, hfix]
    exact ((endChart_quadrant_regular_and_free S hp hq hlt_sq).2.2 θ₁ θ₂).mp hfixM
  -- `g(Φ₁, Φ₁) ≥ (R + u.1)² / 2` on `H_cl` via `S.endChart_decay 2 2 0`!
  have hgΦ₁_lower : ∀ u ∈ H_cl, (R + u.1) ^ 2 / 2 ≤
      S.g.form (S.sliceMarking.map (slicePt u))
        (S.Φ₁ (S.sliceMarking.map (slicePt u))) (S.Φ₁ (S.sliceMarking.map (slicePt u))) := by
    intro u hu
    obtain ⟨hp, hq, hlt_sq, hdom⟩ := hrad_big u (hcl_sub_big hu)
    rw [hslicePt_eq u (hcl_sub_big hu), endChart_Φ₁_eq S hlt_sq]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    set g22 := S.g.form (S.endChart (embed5 u))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (embed5 u) (Pi.single 2 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) S.endChart (embed5 u) (Pi.single 2 1))
    have hdec := hC₀ (embed5 u) hdom
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hdec
    have hmink : minkowski5 2 2 = 1 := by simp [minkowski5]
    rw [hmink, Nat.cast_zero, sub_zero] at hdec
    have hr_ge : R - 2 ≤ spatialRadius (embed5 u) := by
      have h1 : R - 2 ≤ R + u.1 := by linarith [hu.1]
      have h2 : R + u.1 ≤ spatialRadius (embed5 u) := by
        change R + u.1 ≤ Real.sqrt ((R + u.1) ^ 2 + 0 ^ 2 + (R + u.2) ^ 2 + 0 ^ 2)
        rw [Real.le_sqrt hp.le (by positivity)]; nlinarith
      exact h1.trans h2
    have hr_ge_one : 1 ≤ spatialRadius (embed5 u) := by linarith [S.R_end_pos]
    have hr_pow : (spatialRadius (embed5 u)) ^ (-S.α_decay) ≤ (spatialRadius (embed5 u)) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr_ge_one (by linarith [S.α_decay_ge])
    have hr_pow2 : (spatialRadius (embed5 u)) ^ (-2 : ℝ) = 1 / (spatialRadius (embed5 u)) ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, one_div]
    have hsq_ge : 2 * C_pos ≤ (spatialRadius (embed5 u)) ^ 2 :=
      hR_decay.trans (by nlinarith)
    have hdiff_le : |g22 - 1| ≤ 1 / 2 := by
      have hC0_le : C₀ ≤ C_pos := (le_abs_self C₀).trans (le_max_left _ _)
      calc |g22 - 1| ≤ C₀ * (spatialRadius (embed5 u)) ^ (-S.α_decay) := hdec
        _ ≤ C_pos * (spatialRadius (embed5 u)) ^ (-2 : ℝ) := by
            have h1 : C₀ * (spatialRadius (embed5 u)) ^ (-S.α_decay) ≤
                C_pos * (spatialRadius (embed5 u)) ^ (-S.α_decay) :=
              mul_le_mul_of_nonneg_right hC0_le (Real.rpow_nonneg (by positivity) _)
            have h2 : C_pos * (spatialRadius (embed5 u)) ^ (-S.α_decay) ≤
                C_pos * (spatialRadius (embed5 u)) ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_left hr_pow hCpos.le
            exact h1.trans h2
        _ = C_pos / (spatialRadius (embed5 u)) ^ 2 := by rw [hr_pow2]; ring
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    have hg22_ge : (1 : ℝ) / 2 ≤ g22 := by linarith [(abs_le.mp hdiff_le).1]
    nlinarith [sq_nonneg (R + u.1)]
  -- Orbit injectivity of `mapInt` on `H_big` (using `S.endChart_left_inv` + radial invariants of `axialRot5`):
  let mapInt : Plane → BInt S := fun u => qInt S (slicePt u)
  let mapAll : Plane → BAll S := fun u => inclIntToAll S (mapInt u)
  have hmapInt_inj_big : Set.InjOn mapInt H_big := by
    intro u hu v hv heq
    obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
    change axialSlice S θ₁ θ₂ (slicePt u) = slicePt v at hact
    have hM := congrArg S.sliceMarking.map hact
    rw [sliceMarking_axialSlice, hslicePt_eq u hu, hslicePt_eq v hv,
      ← S.endChart_axial θ₁ θ₂ (embed5 u) (hrad_big u hu).2.2.2] at hM
    have hrad_rot : axialRot5 θ₁ θ₂ (embed5 u) ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius (axialRot5 θ₁ θ₂ (embed5 u))
      rw [spatialRadius_axialRot5]; exact (hrad_big u hu).2.2.2
    have hx_eq : axialRot5 θ₁ θ₂ (embed5 u) = embed5 v := by
      have := congrArg S.endChartInv hM
      rwa [S.endChart_left_inv _ hrad_rot, S.endChart_left_inv _ (hrad_big v hv).2.2.2] at this
    have h1 : (R + u.1) ^ 2 = (R + v.1) ^ 2 := by
      have hc1 : Real.cos θ₁ * (R + u.1) = R + v.1 := by
        simpa [axialRot5, embed5] using congrFun hx_eq 1
      have hc2 : Real.sin θ₁ * (R + u.1) = 0 := by
        simpa [axialRot5, embed5] using congrFun hx_eq 2
      calc (R + u.1) ^ 2 = (Real.cos θ₁ * (R + u.1)) ^ 2 + (Real.sin θ₁ * (R + u.1)) ^ 2 := by
            nlinarith [Real.sin_sq_add_cos_sq θ₁]
        _ = (R + v.1) ^ 2 + 0 ^ 2 := by rw [hc1, hc2]
        _ = (R + v.1) ^ 2 := by ring
    have h2 : (R + u.2) ^ 2 = (R + v.2) ^ 2 := by
      have hc3 : Real.cos θ₂ * (R + u.2) = R + v.2 := by
        simpa [axialRot5, embed5] using congrFun hx_eq 3
      have hc4 : Real.sin θ₂ * (R + u.2) = 0 := by
        simpa [axialRot5, embed5] using congrFun hx_eq 4
      calc (R + u.2) ^ 2 = (Real.cos θ₂ * (R + u.2)) ^ 2 + (Real.sin θ₂ * (R + u.2)) ^ 2 := by
            nlinarith [Real.sin_sq_add_cos_sq θ₂]
        _ = (R + v.2) ^ 2 + 0 ^ 2 := by rw [hc3, hc4]
        _ = (R + v.2) ^ 2 := by ring
    have hu1_pos := (hrad_big u hu).1; have hv1_pos := (hrad_big v hv).1
    have hu2_pos := (hrad_big u hu).2.1; have hv2_pos := (hrad_big v hv).2.1
    exact Prod.ext (by nlinarith) (by nlinarith)
  -- Closedness of `mapAll '' F` in `BAll S` for ANY closed `F ⊆ H_cl` via `g(Φ₁, Φ₁)` coercivity!
  have hisClosed_all : ∀ F : Set Plane, IsClosed F → F ⊆ H_cl → IsClosed (mapAll '' F) := by
    intro F hF_cl hF_sub
    rw [← closure_subset_iff_isClosed]
    intro b hb
    induction b using Quotient.ind with
    | _ p =>
      let M_b : ℝ := S.g.form p.1 (S.Φ₁ p.1) (S.Φ₁ p.1) + 1
      let W_b : Set S.slice := {q : S.slice | S.g.form q.1 (S.Φ₁ q.1) (S.Φ₁ q.1) < M_b}
      have hWb_o : IsOpen W_b :=
        (isOpen_lt ((continuous_gΦ₁Φ₁ S).comp continuous_subtype_val) continuous_const)
      have hp_Wb : p ∈ W_b := by
        change S.g.form p.1 (S.Φ₁ p.1) (S.Φ₁ p.1) < S.g.form p.1 (S.Φ₁ p.1) (S.Φ₁ p.1) + 1
        linarith
      let V_b : Set (BAll S) := qAll S '' W_b
      have hVb_o : IsOpen V_b := (sliceAllAction S).isOpenMap_proj W_b hWb_o
      have hpb_Vb : qAll S p ∈ V_b := ⟨p, hp_Wb, rfl⟩
      let P_max : ℝ := Real.sqrt (2 * max M_b 0) + 2
      let K_F : Set Plane := F ∩ (Set.Icc (-2 : ℝ) P_max ×ˢ Set.Icc (-2 : ℝ) 2)
      have hKF_comp : IsCompact K_F := (isCompact_Icc.prod isCompact_Icc).inter_left hF_cl
      have hKF_img_cl : IsClosed (mapAll '' K_F) :=
        (hKF_comp.image_of_continuousOn
          (((inclIntToAll_isOpenEmbedding S).continuous.comp
            (sliceIntAction S).continuous_proj).continuousOn.comp
            (hslicePt_sm_big.continuousOn.mono (fun u hu => hcl_sub_big (hF_sub hu.1)))
            (fun _ _ => mem_univ _))).isClosed
      have hVb_inter : V_b ∩ mapAll '' F ⊆ mapAll '' K_F := by
        rintro _ ⟨⟨q, hq_Wb, hq_eq⟩, ⟨u, huF, rfl⟩⟩
        refine ⟨u, ⟨huF, ⟨(hF_sub huF).1, ?_⟩, abs_le.mp (hF_sub huF).2⟩, rfl⟩
        obtain ⟨θ₁, θ₂, hact⟩ := ((sliceAllAction S).proj_eq_iff _ _).mp hq_eq
        have hg_eq : S.g.form (S.sliceMarking.map (slicePt u))
            (S.Φ₁ (S.sliceMarking.map (slicePt u))) (S.Φ₁ (S.sliceMarking.map (slicePt u))) =
            S.g.form q.1 (S.Φ₁ q.1) (S.Φ₁ q.1) := by
          have hM : S.axialFlow θ₁ θ₂ q.1 = S.sliceMarking.map (slicePt u) := congrArg Subtype.val hact
          rw [← hM]; exact gΦ₁Φ₁_axial S θ₁ θ₂ q.1
        have hlow := hgΦ₁_lower u (hF_sub huF)
        have hq_lt : S.g.form q.1 (S.Φ₁ q.1) (S.Φ₁ q.1) < M_b := hq_Wb
        have hlt : (R + u.1) ^ 2 / 2 < M_b := by linarith
        have hlt2 : (R + u.1) ^ 2 < 2 * max M_b 0 := by linarith [le_max_left M_b 0]
        have hle_sqrt : R + u.1 ≤ Real.sqrt (2 * max M_b 0) := by
          rw [Real.le_sqrt (hrad_big u (hcl_sub_big (hF_sub huF))).1.le (by positivity)]
          exact hlt2.le
        have hR_ge2 : 2 ≤ R := by linarith [S.R_end_pos, hR_end]
        dsimp only [P_max]; linarith
      have hmem_cl : qAll S p ∈ closure (mapAll '' K_F) := by
        rw [mem_closure_iff]
        intro O hOo hpO
        have hne := (mem_closure_iff.mp hb) (O ∩ V_b) (hOo.inter hVb_o) ⟨hpO, hpb_Vb⟩
        obtain ⟨y, ⟨hyO, hyVb⟩, hyF⟩ := hne
        exact ⟨y, hyO, hVb_inter ⟨hyVb, hyF⟩⟩
      rw [hKF_img_cl.closure_eq] at hmem_cl
      obtain ⟨u, huKF, hu_eq⟩ := hmem_cl
      exact ⟨u, huKF.1, hu_eq⟩
  -- Explicit smooth `OpenPartialHomeomorph` on `H_op` via `S.endChartInv`!
  let radCoords : S.SliceInt → Plane := fun q =>
    let x := S.endChartInv (S.sliceMarking.map q)
    (Real.sqrt (x 1 ^ 2 + x 2 ^ 2) - R, Real.sqrt (x 3 ^ 2 + x 4 ^ 2) - R)
  have hradCoords_axial : ∀ θ₁ θ₂ (q : S.SliceInt), S.sliceMarking.map q ∈ S.endRegion →
      radCoords (axialSlice S θ₁ θ₂ q) = radCoords q := by
    intro θ₁ θ₂ q hq_end
    obtain ⟨x, hx_dom, hx_eq⟩ := hq_end
    have hinv_q : S.endChartInv (S.sliceMarking.map q) = x := by
      rw [← hx_eq, S.endChart_left_inv x hx_dom]
    have hrot_dom : axialRot5 θ₁ θ₂ x ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius (axialRot5 θ₁ θ₂ x)
      rw [spatialRadius_axialRot5]; exact hx_dom
    have hinv_rot : S.endChartInv (S.sliceMarking.map (axialSlice S θ₁ θ₂ q)) = axialRot5 θ₁ θ₂ x := by
      rw [sliceMarking_axialSlice, ← hx_eq, ← S.endChart_axial θ₁ θ₂ x hx_dom,
        S.endChart_left_inv _ hrot_dom]
    dsimp only [radCoords]
    rw [hinv_rot, hinv_q]
    have h1 : (axialRot5 θ₁ θ₂ x 1) ^ 2 + (axialRot5 θ₁ θ₂ x 2) ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
      simp [axialRot5]
      nlinarith [Real.sin_sq_add_cos_sq θ₁]
    have h2 : (axialRot5 θ₁ θ₂ x 3) ^ 2 + (axialRot5 θ₁ θ₂ x 4) ^ 2 = x 3 ^ 2 + x 4 ^ 2 := by
      simp [axialRot5]
      nlinarith [Real.sin_sq_add_cos_sq θ₂]
    rw [h1, h2]
  have hradCoords_slicePt : ∀ u ∈ H_big, radCoords (slicePt u) = u := by
    intro u hu
    obtain ⟨hp, hq, _, hdom⟩ := hrad_big u hu
    dsimp only [radCoords]
    rw [hslicePt_eq u hu, S.endChart_left_inv _ hdom]
    simp [embed5, Real.sqrt_sq hp.le, Real.sqrt_sq hq.le]
  let U_slice : Set S.SliceInt :=
    {q : S.SliceInt | S.sliceMarking.map q ∈ S.endRegion ∧ radCoords q ∈ H_op}
  have hU_slice_open : IsOpen U_slice := by
    have h1 : IsOpen {q : S.SliceInt | S.sliceMarking.map q ∈ S.endRegion} :=
      S.endChart_open.preimage S.sliceMarking.embedded.isEmbedding.continuous
    have hrad_cont : ContinuousOn radCoords {q : S.SliceInt | S.sliceMarking.map q ∈ S.endRegion} := by
      have hinv_c : ContinuousOn (fun q : S.SliceInt => S.endChartInv (S.sliceMarking.map q))
          {q : S.SliceInt | S.sliceMarking.map q ∈ S.endRegion} :=
        S.endChartInv_smooth.continuousOn.comp S.sliceMarking.embedded.isEmbedding.continuous.continuousOn
          (fun _ hq => hq)
      exact ((Real.continuous_sqrt.comp_continuousOn
          (((continuous_apply (1 : Fin 5)).comp_continuousOn hinv_c).pow 2 |>.add
            (((continuous_apply (2 : Fin 5)).comp_continuousOn hinv_c).pow 2))).sub continuousOn_const).prodMk
        ((Real.continuous_sqrt.comp_continuousOn
          (((continuous_apply (3 : Fin 5)).comp_continuousOn hinv_c).pow 2 |>.add
            (((continuous_apply (4 : Fin 5)).comp_continuousOn hinv_c).pow 2))).sub continuousOn_const)
    exact hrad_cont.isOpen_inter_preimage h1 hHop_open
  have hU_slice_eq : U_slice = qInt S ⁻¹' (mapInt '' H_op) := by
    ext q; simp only [U_slice, mem_ofPred_eq, mem_preimage, mem_image, mapInt]
    constructor
    · rintro ⟨hq_end, hq_op⟩
      have hmem : S.sliceMarking.map q ∈ S.slice ∩ endRegionOf S.endChart S.R_end :=
        ⟨sliceMarking_mem_slice S q, hq_end⟩
      rw [S.slice_end_compat] at hmem
      obtain ⟨x, ⟨hx_dom, hx0⟩, hx_eq⟩ := hmem
      have hinv : S.endChartInv (S.sliceMarking.map q) = x := by
        rw [← hx_eq, S.endChart_left_inv x hx_dom]
      let u : Plane := radCoords q
      have hu_big : u ∈ H_big := ⟨by linarith [hq_op.1], by linarith [hq_op.2]⟩
      have hρ1 : Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = R + u.1 := by
        change Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = R + (Real.sqrt ((S.endChartInv (S.sliceMarking.map q) 1) ^ 2 +
          (S.endChartInv (S.sliceMarking.map q) 2) ^ 2) - R)
        rw [hinv]; ring
      have hρ2 : Real.sqrt (x 3 ^ 2 + x 4 ^ 2) = R + u.2 := by
        change Real.sqrt (x 3 ^ 2 + x 4 ^ 2) = R + (Real.sqrt ((S.endChartInv (S.sliceMarking.map q) 3) ^ 2 +
          (S.endChartInv (S.sliceMarking.map q) 4) ^ 2) - R)
        rw [hinv]; ring
      have hnorm1 : ‖planeToC (x 1, x 2)‖ = R + u.1 := by
        have hsq : ‖planeToC (x 1, x 2)‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := planeToC_norm_sq _
        rw [← hρ1, ← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hnorm2 : ‖planeToC (x 3, x 4)‖ = R + u.2 := by
        have hsq : ‖planeToC (x 3, x 4)‖ ^ 2 = x 3 ^ 2 + x 4 ^ 2 := planeToC_norm_sq _
        rw [← hρ2, ← hsq, Real.sqrt_sq (norm_nonneg _)]
      let θ₁ : ℝ := Complex.arg (planeToC (x 1, x 2))
      let θ₂ : ℝ := Complex.arg (planeToC (x 3, x 4))
      have hrot_eq : axialRot5 θ₁ θ₂ (embed5 u) = x := by
        have he1 := Complex.norm_mul_exp_arg_mul_I (planeToC (x 1, x 2))
        have he2 := Complex.norm_mul_exp_arg_mul_I (planeToC (x 3, x 4))
        rw [hnorm1] at he1; rw [hnorm2] at he2
        have hre1 := congrArg Complex.re he1
        have him1 := congrArg Complex.im he1
        have hre2 := congrArg Complex.re he2
        have him2 := congrArg Complex.im he2
        simp only [planeToC_re, planeToC_im, Complex.mul_re, Complex.mul_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre1 him1 hre2 him2
        ext i; fin_cases i
        · exact hx0.symm
        · change Real.cos θ₁ * (R + u.1) - Real.sin θ₁ * 0 = x 1
          rw [mul_zero, sub_zero, mul_comm]; exact hre1
        · change Real.sin θ₁ * (R + u.1) + Real.cos θ₁ * 0 = x 2
          rw [mul_zero, add_zero, mul_comm]; exact him1
        · change Real.cos θ₂ * (R + u.2) - Real.sin θ₂ * 0 = x 3
          rw [mul_zero, sub_zero, mul_comm]; exact hre2
        · change Real.sin θ₂ * (R + u.2) + Real.cos θ₂ * 0 = x 4
          rw [mul_zero, add_zero, mul_comm]; exact him2
      refine ⟨u, hq_op, Quotient.sound ⟨θ₁, θ₂, S.sliceMarking.embedded.isEmbedding.injective ?_⟩⟩
      change S.sliceMarking.map (axialSlice S θ₁ θ₂ (slicePt u)) = S.sliceMarking.map q
      rw [sliceMarking_axialSlice, hslicePt_eq u hu_big,
        ← S.endChart_axial θ₁ θ₂ (embed5 u) (hrad_big u hu_big).2.2.2, hrot_eq, hx_eq]
    · rintro ⟨u, hu_op, heq⟩
      have hu_big : u ∈ H_big := ⟨by linarith [hu_op.1], by linarith [hu_op.2]⟩
      obtain ⟨θ₁, θ₂, hact⟩ := ((sliceIntAction S).proj_eq_iff _ _).mp heq
      change axialSlice S θ₁ θ₂ (slicePt u) = q at hact
      have hsu_end : S.sliceMarking.map (slicePt u) ∈ S.endRegion := by
        rw [hslicePt_eq u hu_big]; exact ⟨embed5 u, (hrad_big u hu_big).2.2.2, rfl⟩
      have hq_end : S.sliceMarking.map q ∈ S.endRegion := by
        rw [← hact, sliceMarking_axialSlice]
        exact axialFlow_mem_endRegion S θ₁ θ₂ hsu_end
      refine ⟨hq_end, ?_⟩
      rw [← hact, hradCoords_axial θ₁ θ₂ (slicePt u) hsu_end, hradCoords_slicePt u hu_big]
      exact hu_op
  let U_B : Set (BInt S) := mapInt '' H_op
  have hUB_open : IsOpen U_B := by
    rw [isOpen_coinduced]
    change IsOpen (qInt S ⁻¹' (mapInt '' H_op))
    rw [← hU_slice_eq]; exact hU_slice_open
  let toOp : BInt S → Plane := Quotient.lift (fun q =>
    if S.sliceMarking.map q ∈ S.endRegion then radCoords q else (0, 0)) fun q₁ q₂ h => by
      rcases h with ⟨θ₁, θ₂, h⟩
      rw [← h]
      symm
      change (if S.sliceMarking.map (axialSlice S θ₁ θ₂ q₁) ∈ S.endRegion then
          radCoords (axialSlice S θ₁ θ₂ q₁) else (0, 0)) =
        if S.sliceMarking.map q₁ ∈ S.endRegion then radCoords q₁ else (0, 0)
      by_cases h1 : S.sliceMarking.map q₁ ∈ S.endRegion
      · have h2 : S.sliceMarking.map (axialSlice S θ₁ θ₂ q₁) ∈ S.endRegion := by
          rw [sliceMarking_axialSlice]; exact axialFlow_mem_endRegion S θ₁ θ₂ h1
        simp only [h1, h2, ↓reduceIte]
        exact hradCoords_axial θ₁ θ₂ q₁ h1
      · have h2 : S.sliceMarking.map (axialSlice S θ₁ θ₂ q₁) ∉ S.endRegion := by
          intro hm; apply h1
          have h3 := axialFlow_mem_endRegion S (-θ₁) (-θ₂) (by rwa [← sliceMarking_axialSlice] :
            S.axialFlow θ₁ θ₂ (S.sliceMarking.map q₁) ∈ S.endRegion)
          rwa [← S.axial_add, neg_add_cancel, neg_add_cancel, S.axial_zero] at h3
        simp only [h1, h2, ↓reduceIte]
  have htoOp_mapInt : ∀ u ∈ H_big, toOp (mapInt u) = u := by
    intro u hu
    change (if S.sliceMarking.map (slicePt u) ∈ S.endRegion then radCoords (slicePt u) else (0, 0)) = u
    have hend : S.sliceMarking.map (slicePt u) ∈ S.endRegion := by
      rw [hslicePt_eq u hu]; exact ⟨embed5 u, (hrad_big u hu).2.2.2, rfl⟩
    simp only [hend, ↓reduceIte, hradCoords_slicePt u hu]
  have htoOp_cont : ContinuousOn toOp U_B := by
    intro b hb
    rw [continuousWithinAt_iff_continuousAt (hUB_open.mem_nhds hb)]
    rw [ContinuousAt, tendsto_nhds]
    intro V hVo htoV
    have hpre_o : IsOpen (qInt S ⁻¹' (U_B ∩ toOp ⁻¹' V)) := by
      have heq_pre : qInt S ⁻¹' (U_B ∩ toOp ⁻¹' V) =
          U_slice ∩ radCoords ⁻¹' V := by
        ext q; simp only [mem_preimage, mem_inter_iff]
        constructor
        · rintro ⟨hqU, hqV⟩
          have hqs : q ∈ U_slice := by rw [hU_slice_eq]; exact hqU
          refine ⟨hqs, ?_⟩
          have hto : toOp (qInt S q) = radCoords q := by
            change (if S.sliceMarking.map q ∈ S.endRegion then radCoords q else (0, 0)) = radCoords q
            simp [hqs.1]
          rwa [← hto]
        · rintro ⟨hqs, hqV⟩
          refine ⟨by change q ∈ qInt S ⁻¹' (mapInt '' H_op); rw [← hU_slice_eq]; exact hqs, ?_⟩
          have hto : toOp (qInt S q) = radCoords q := by
            change (if S.sliceMarking.map q ∈ S.endRegion then radCoords q else (0, 0)) = radCoords q
            simp [hqs.1]
          rwa [hto]
      rw [heq_pre]
      have hrad_c : ContinuousOn radCoords U_slice := by
        have hinv_c : ContinuousOn (fun q : S.SliceInt => S.endChartInv (S.sliceMarking.map q)) U_slice :=
          S.endChartInv_smooth.continuousOn.comp S.sliceMarking.embedded.isEmbedding.continuous.continuousOn
            (fun _ hq => hq.1)
        exact ((Real.continuous_sqrt.comp_continuousOn
            (((continuous_apply (1 : Fin 5)).comp_continuousOn hinv_c).pow 2 |>.add
              (((continuous_apply (2 : Fin 5)).comp_continuousOn hinv_c).pow 2))).sub continuousOn_const).prodMk
          ((Real.continuous_sqrt.comp_continuousOn
            (((continuous_apply (3 : Fin 5)).comp_continuousOn hinv_c).pow 2 |>.add
              (((continuous_apply (4 : Fin 5)).comp_continuousOn hinv_c).pow 2))).sub continuousOn_const)
      exact hrad_c.isOpen_inter_preimage hU_slice_open hVo
    have hUV_o : IsOpen (U_B ∩ toOp ⁻¹' V) := by
      rw [isOpen_coinduced]; exact hpre_o
    exact Filter.mem_of_superset (hUV_o.mem_nhds ⟨hb, htoV⟩) fun _ hx => hx.2
  let openChart : OpenPartialHomeomorph (BInt S) Plane :=
    { toFun := toOp
      invFun := mapInt
      source := U_B
      target := H_op
      map_source' := by
        rintro _ ⟨u, hu, rfl⟩
        rw [htoOp_mapInt u ⟨by linarith [hu.1], by linarith [hu.2]⟩]; exact hu
      map_target' := fun u hu => ⟨u, hu, rfl⟩
      left_inv' := by
        rintro _ ⟨u, hu, rfl⟩
        rw [htoOp_mapInt u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      right_inv' := fun u hu => htoOp_mapInt u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      open_source := hUB_open
      open_target := hHop_open
      continuousOn_toFun := htoOp_cont
      continuousOn_invFun := (sliceIntAction S).continuous_proj.continuousOn.comp
        (hslicePt_sm_big.continuousOn.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (fun _ _ => mem_univ _) }
  -- Smooth transition `openChart ∘ (C.freeChart hm1).symm` and its inverse at `(0, 0)`!
  have htrans : ∀ (C : RegularSliceChart S (slicePt (0, 0))) (hm1 : C.m = 1),
      ContDiffAt ℝ ∞ (openChart ∘ (C.freeChart hm1).symm) (0, 0) ∧
      ∃ L : Plane ≃L[ℝ] Plane,
        HasFDerivAt (openChart ∘ (C.freeChart hm1).symm) (L : Plane →L[ℝ] Plane) (0, 0) := by
    intro C hm1
    have h0_op : ((0, 0) : Plane) ∈ H_op := ⟨by norm_num, by norm_num⟩
    have h0_big : ((0, 0) : Plane) ∈ H_big := ⟨by norm_num, by norm_num⟩
    have h0_end : S.sliceMarking.map (slicePt (0, 0)) ∈ S.endRegion := by
      rw [hslicePt_eq (0, 0) h0_big]; exact ⟨embed5 (0, 0), (hrad_big (0, 0) h0_big).2.2.2, rfl⟩
    -- Forward transition `openChart ∘ (C.freeChart hm1).symm` agrees near `(0, 0)` with `radCoords ∘ C.sliceMap`!
    have hrad_sm : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Plane) ∞ radCoords (slicePt (0, 0)) := by
      have hinv_sm : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) ∞
          (fun q => S.endChartInv (S.sliceMarking.map q)) (slicePt (0, 0)) :=
        (S.endChartInv_smooth.contMDiffAt (S.endChart_open.mem_nhds h0_end)).comp (slicePt (0, 0))
          S.sliceMarking.embedded.contMDiff.contMDiffAt
      have hx0 : S.endChartInv (S.sliceMarking.map (slicePt (0, 0))) = embed5 (0, 0) := by
        rw [hslicePt_eq (0, 0) h0_big, S.endChart_left_inv _ (hrad_big (0, 0) h0_big).2.2.2]
      have hpos1 : (embed5 (0, 0) 1) ^ 2 + (embed5 (0, 0) 2) ^ 2 ≠ 0 := by
        have hR0 : 0 < R := by linarith [S.R_end_pos]
        simp [embed5]; positivity
      have hpos2 : (embed5 (0, 0) 3) ^ 2 + (embed5 (0, 0) 4) ^ 2 ≠ 0 := by
        have hR0 : 0 < R := by linarith [S.R_end_pos]
        simp [embed5]; positivity
      let gRad : Coord5 → Plane := fun x =>
        (Real.sqrt (x 1 ^ 2 + x 2 ^ 2) - R, Real.sqrt (x 3 ^ 2 + x 4 ^ 2) - R)
      have hgRad_sm : ContDiffAt ℝ ∞ gRad (embed5 (0, 0)) := by
        have hs1 : ContDiffAt ℝ ∞ (fun x : Coord5 => x 1 ^ 2 + x 2 ^ 2) (embed5 (0, 0)) :=
          (((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5)).pow 2).add
            ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (2 : Fin 5)).pow 2)).contDiffAt
        have hs2 : ContDiffAt ℝ ∞ (fun x : Coord5 => x 3 ^ 2 + x 4 ^ 2) (embed5 (0, 0)) :=
          (((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (3 : Fin 5)).pow 2).add
            ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (4 : Fin 5)).pow 2)).contDiffAt
        exact ((hs1.sqrt hpos1).sub contDiffAt_const).prodMk ((hs2.sqrt hpos2).sub contDiffAt_const)
      have hgRad_at : ContMDiffAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ gRad
          (S.endChartInv (S.sliceMarking.map (slicePt (0, 0)))) := by
        rw [hx0]; exact hgRad_sm.contMDiffAt
      exact hgRad_at.comp (slicePt (0, 0)) hinv_sm
    have hC_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ C.sliceMap (0, 0) :=
      C.sliceMap_smooth.contMDiffAt
        ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds
          (by simp [sq_pos_of_pos C.δ_pos]))
    have hfwd_cd : ContDiffAt ℝ ∞ (radCoords ∘ C.sliceMap) (0, 0) :=
      contMDiffAt_iff_contDiffAt.mp ((C.sliceMap_zero.symm ▸ hrad_sm).comp (0, 0) hC_at)
    have hfwd_ev : (openChart ∘ (C.freeChart hm1).symm) =ᶠ[𝓝 (0, 0)] (radCoords ∘ C.sliceMap) := by
      have hnhds := hC_at.continuousAt.preimage_mem_nhds
        ((S.endChart_open.preimage S.sliceMarking.embedded.isEmbedding.continuous).mem_nhds
          (show S.sliceMarking.map (C.sliceMap (0, 0)) ∈ S.endRegion by
            rw [C.sliceMap_zero]; exact h0_end))
      filter_upwards [hnhds] with w hw
      have hw' : S.sliceMarking.map (C.sliceMap w) ∈ S.endRegion := hw
      change (if S.sliceMarking.map (C.sliceMap w) ∈ S.endRegion then radCoords (C.sliceMap w) else (0, 0)) = _
      simp only [hw', ↓reduceIte]; rfl
    have hfwd_sm : ContDiffAt ℝ ∞ (openChart ∘ (C.freeChart hm1).symm) (0, 0) :=
      hfwd_cd.congr_of_eventuallyEq hfwd_ev
    -- Backward transition `(C.freeChart hm1) ∘ openChart.symm` is ALSO `C^∞` at `(0, 0)` (by `F4` local inverse)!
    let F4 : Coord4 → S.SliceInt := fun x => axialSlice S (x 0) (x 1) (C.sliceMap (x 2, x 3))
    let Ω4 : Set Coord4 := {x : Coord4 | x 2 ^ 2 + x 3 ^ 2 < C.δ ^ 2}
    have hΩ4_o : IsOpen Ω4 :=
      isOpen_lt (((continuous_apply (2 : Fin 4)).pow 2).add ((continuous_apply (3 : Fin 4)).pow 2))
        continuous_const
    have hF4_sm : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ F4 Ω4 := by
      have hp23 : ContDiff ℝ ∞ (fun x : Coord4 => (x 2, x 3)) :=
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).prodMk
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4))
      have hp01 : ContMDiffOn 𝓘(ℝ, Coord4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun x : Coord4 => (x 0, x 1)) Ω4 :=
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4)).contMDiff.contMDiffOn.prodMk
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1 : Fin 4)).contMDiff.contMDiffOn
      have hsm_slice : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞
          (fun x : Coord4 => C.sliceMap (x 2, x 3)) Ω4 :=
        C.sliceMap_smooth.comp hp23.contMDiff.contMDiffOn (fun _ hx => hx)
      exact (axialSlice_smooth S).comp_contMDiffOn (hp01.prodMk hsm_slice)
    have h04_eq : (![0, 0, 0, 0] : Coord4) = 0 := by ext i; fin_cases i <;> rfl
    have hF4_0 : F4 0 = slicePt (0, 0) := by
      change axialSlice S 0 0 (C.sliceMap (0, 0)) = slicePt (0, 0)
      rw [C.sliceMap_zero, axialSlice_zero]
    have hF4_bij0 : Function.Bijective (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) F4 0) := by
      rw [← h04_eq]; exact C.F4_diffeo (0, 0) (by simp [sq_pos_of_pos C.δ_pos])
    obtain ⟨η4, V4, G4, _, hball4_Ω, hV4o, hF0V4, himg4, _, hleft4, hFG4, _, hG4_sm, _⟩ :=
      local_diffeo_of_bijective_mfderiv rfl hΩ4_o
        (show (0 : Coord4) ∈ Ω4 by simp [Ω4, sq_pos_of_pos C.δ_pos]) hF4_sm hF4_bij0
    have hsp_at : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord4) ∞ slicePt (0, 0) :=
      hslicePt_sm_big.contMDiffAt (hHbig_open.mem_nhds h0_big)
    have hG4_at : ContMDiffAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4) ∞ G4 (slicePt (0, 0)) :=
      hG4_sm.contMDiffAt (hV4o.mem_nhds (hF4_0 ▸ hF0V4))
    have hbwd_cd : ContDiffAt ℝ ∞ (fun u : Plane => ((G4 (slicePt u)) 2, (G4 (slicePt u)) 3)) (0, 0) := by
      have hcd := contMDiffAt_iff_contDiffAt.mp (hG4_at.comp (0, 0) hsp_at)
      exact (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiffAt).comp (0, 0) hcd).prodMk
        (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3 : Fin 4)).contDiffAt).comp (0, 0) hcd)
    have hbwd_ev : ((C.freeChart hm1) ∘ openChart.symm) =ᶠ[𝓝 (0, 0)]
        (fun u : Plane => ((G4 (slicePt u)) 2, (G4 (slicePt u)) 3)) := by
      filter_upwards [hsp_at.continuousAt.preimage_mem_nhds (hV4o.mem_nhds (hF4_0 ▸ hF0V4))] with u huV
      have hG4_mem : G4 (slicePt u) ∈ Metric.ball (0 : Coord4) η4 := by
        rw [← himg4] at huV; obtain ⟨z, hz, hzw⟩ := huV; rw [← hzw, hleft4 z hz]; exact hz
      have hGu_Ω : G4 (slicePt u) ∈ Ω4 := hball4_Ω hG4_mem
      have hFeq : F4 (G4 (slicePt u)) = slicePt u := hFG4 _ huV
      have hq : qInt S (slicePt u) = qInt S (C.sliceMap ((G4 (slicePt u)) 2, (G4 (slicePt u)) 3)) := by
        conv_lhs => rw [← hFeq]
        exact (sliceIntAction S).proj_act _ _ _
      change (C.freeChart hm1) (qInt S (slicePt u)) = _
      rw [hq]; exact (C.freeChart hm1).right_inv hGu_Ω
    have hbwd_sm : ContDiffAt ℝ ∞ ((C.freeChart hm1) ∘ openChart.symm) (0, 0) :=
      hbwd_cd.congr_of_eventuallyEq hbwd_ev
    have hd1 := hfwd_sm.differentiableAt (by simp)
    have hd2 := hbwd_sm.differentiableAt (by simp)
    let A := fderiv ℝ (openChart ∘ (C.freeChart hm1).symm) (0, 0)
    let B := fderiv ℝ ((C.freeChart hm1) ∘ openChart.symm) (0, 0)
    have h0_src1 : (C.freeChart hm1).symm (0, 0) ∈ openChart.source := by
      change qInt S (C.sliceMap (0, 0)) ∈ U_B
      rw [C.sliceMap_zero]; exact ⟨(0, 0), h0_op, rfl⟩
    have h0_src2 : openChart.symm (0, 0) ∈ (C.freeChart hm1).source := by
      change qInt S (slicePt (0, 0)) ∈ C.quotTube
      exact ⟨slicePt (0, 0), ⟨(0, 0), by simp [sq_pos_of_pos C.δ_pos], C.sliceMap_zero⟩, rfl⟩
    have hval0 : (openChart ∘ (C.freeChart hm1).symm) (0, 0) = (0, 0) := by
      change toOp (qInt S (C.sliceMap (0, 0))) = (0, 0)
      rw [C.sliceMap_zero]; exact htoOp_mapInt (0, 0) h0_big
    have hval0' : ((C.freeChart hm1) ∘ openChart.symm) (0, 0) = (0, 0) := by
      change (C.freeChart hm1) (qInt S (slicePt (0, 0))) = (0, 0)
      exact C.freeChart_center hm1
    have hBA : B.comp A = ContinuousLinearMap.id ℝ Plane := by
      have hd2' : HasFDerivAt ((C.freeChart hm1) ∘ openChart.symm) B
          ((openChart ∘ (C.freeChart hm1).symm) (0, 0)) := by
        rw [hval0]; exact hd2.hasFDerivAt
      have hcomp := hd2'.comp (0, 0) hd1.hasFDerivAt
      have ho1 : IsOpen ((C.freeChart hm1).target ∩ (C.freeChart hm1).symm ⁻¹' openChart.source) :=
        (C.freeChart hm1).continuousOn_invFun.isOpen_inter_preimage
          (C.freeChart hm1).open_target openChart.open_source
      have h0_tgt1 : ((0, 0) : Plane) ∈ (C.freeChart hm1).target := by
        change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < C.δ ^ 2; simp [sq_pos_of_pos C.δ_pos]
      have hev : (((C.freeChart hm1) ∘ openChart.symm) ∘ (openChart ∘ (C.freeChart hm1).symm)) =ᶠ[𝓝 (0, 0)] id := by
        filter_upwards [ho1.mem_nhds ⟨h0_tgt1, h0_src1⟩] with w ⟨hwt, hws⟩
        simp only [Function.comp_apply, id_eq]
        rw [openChart.left_inv hws, (C.freeChart hm1).right_inv hwt]
      exact hcomp.unique ((hasFDerivAt_id (0, 0)).congr_of_eventuallyEq hev)
    have hAB : A.comp B = ContinuousLinearMap.id ℝ Plane := by
      have hd1' : HasFDerivAt (openChart ∘ (C.freeChart hm1).symm) A
          (((C.freeChart hm1) ∘ openChart.symm) (0, 0)) := by
        rw [hval0']; exact hd1.hasFDerivAt
      have hcomp := hd1'.comp (0, 0) hd2.hasFDerivAt
      have ho2 : IsOpen (openChart.target ∩ openChart.symm ⁻¹' (C.freeChart hm1).source) :=
        openChart.continuousOn_invFun.isOpen_inter_preimage
          openChart.open_target (C.freeChart hm1).open_source
      have hev : ((openChart ∘ (C.freeChart hm1).symm) ∘ ((C.freeChart hm1) ∘ openChart.symm)) =ᶠ[𝓝 (0, 0)] id := by
        filter_upwards [ho2.mem_nhds ⟨h0_op, h0_src2⟩] with w ⟨hwt, hws⟩
        simp only [Function.comp_apply, id_eq]
        rw [(C.freeChart hm1).left_inv hws, openChart.right_inv hwt]
      exact hcomp.unique ((hasFDerivAt_id (0, 0)).congr_of_eventuallyEq hev)
    exact ⟨hfwd_sm, ContinuousLinearEquiv.equivOfInverse A B
        (fun x => by simpa using congrArg (fun L => L x) hBA)
        (fun x => by simpa using congrArg (fun L => L x) hAB),
      hd1.hasFDerivAt⟩
  exact ⟨{
    R := R
    R_gt := hR_end
    R_thr := hR_thr
    slicePt := slicePt
    slicePt_eq := fun u hu1 hu2 => hslicePt_eq u (hcl_sub_big ⟨hu1, hu2⟩)
    slicePt_smooth := hslicePt_sm_big.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    slicePt_cont_closed := hslicePt_sm_big.continuousOn.mono hcl_sub_big
    slicePt_reg := fun u hu1 hu2 => hslicePt_reg u (hcl_sub_big ⟨hu1, hu2⟩)
    slicePt_free := fun u hu1 hu2 => hslicePt_free u (hcl_sub_big ⟨hu1, hu2⟩)
    gΦ₁_lower := fun u hu1 hu2 => hgΦ₁_lower u ⟨hu1, hu2⟩
    mapInt_inj := hmapInt_inj_big.mono hcl_sub_big
    isClosed_image_all := hisClosed_all
    openChart := openChart
    openChart_target := rfl
    openChart_symm := fun _ _ _ => rfl
    transition_smooth := htrans }⟩

/-- Global `S¹`-valued strip monopole on `BAll S \ {E.mapAll (0, 0)}` glued from
`stripMonopoleMap` on `E.openChart` and `1` outside the closed support
`E.mapAll '' ([-1, ∞) × [-1, 1])`. -/
def EndStripData.stripMonopoleOnBAll {S : SmoothVacuumBlackHoleExterior} {M_thr : ℝ}
    (E : EndStripData S M_thr) (b : BAll S) : ℂ :=
  open Classical in
  if h : ∃ b' : BInt S, inclIntToAll S b' = b ∧ b' ∈ E.openChart.source then
    stripMonopoleMap (E.openChart h.choose)
  else 1

theorem EndStripData.stripMonopoleOnBAll_norm {S : SmoothVacuumBlackHoleExterior} {M_thr : ℝ}
    (E : EndStripData S M_thr) (b : BAll S) : ‖E.stripMonopoleOnBAll b‖ = 1 := by
  classical
  unfold EndStripData.stripMonopoleOnBAll
  split_ifs
  · exact stripMonopoleMap_norm _
  · exact norm_one

theorem EndStripData.stripMonopoleOnBAll_on_strip {S : SmoothVacuumBlackHoleExterior} {M_thr : ℝ}
    (E : EndStripData S M_thr) {u : Plane} (hu1 : -2 < u.1) (hu2 : |u.2| < 2) :
    E.stripMonopoleOnBAll (E.mapAll u) = stripMonopoleMap u := by
  classical
  have hmem : E.mapInt u ∈ E.openChart.source := by
    change qInt S (E.slicePt u) ∈ E.openChart.source
    rw [← E.openChart_symm u hu1 hu2]
    exact E.openChart.map_target (E.openChart_target ▸ ⟨hu1, hu2⟩)
  have hex : ∃ b' : BInt S, inclIntToAll S b' = E.mapAll u ∧ b' ∈ E.openChart.source :=
    ⟨E.mapInt u, rfl, hmem⟩
  unfold EndStripData.stripMonopoleOnBAll
  simp only [hex, ↓reduceDIte]
  have heq : hex.choose = E.mapInt u := (inclIntToAll_isOpenEmbedding S).injective hex.choose_spec.1
  rw [heq]
  change stripMonopoleMap (E.openChart (qInt S (E.slicePt u))) = stripMonopoleMap u
  rw [← E.openChart_symm u hu1 hu2, E.openChart.right_inv (E.openChart_target ▸ ⟨hu1, hu2⟩)]

theorem EndStripData.stripMonopoleOnBAll_outside {S : SmoothVacuumBlackHoleExterior} {M_thr : ℝ}
    (E : EndStripData S M_thr) {b : BAll S}
    (hb : b ∉ E.mapAll '' {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1}) :
    E.stripMonopoleOnBAll b = 1 := by
  classical
  unfold EndStripData.stripMonopoleOnBAll
  split_ifs with hex
  · apply stripMonopoleMap_outside
    by_contra hnot
    push Not at hnot
    let u := E.openChart hex.choose
    have hu_t : u ∈ E.openChart.target := E.openChart.map_source hex.choose_spec.2
    rw [E.openChart_target] at hu_t
    have hb_eq : E.mapAll u = b := by
      have h1 := E.openChart.left_inv hex.choose_spec.2
      rw [E.openChart_symm u hu_t.1 hu_t.2] at h1
      change inclIntToAll S (qInt S (E.slicePt u)) = b
      rw [h1]; exact hex.choose_spec.1
    exact hb ⟨u, ⟨hnot.1.le, hnot.2.le⟩, hb_eq⟩
  · rfl

theorem EndStripData.stripMonopoleOnBAll_continuousOn {S : SmoothVacuumBlackHoleExterior} {M_thr : ℝ}
    (E : EndStripData S M_thr) :
    ContinuousOn E.stripMonopoleOnBAll ({E.mapAll (0, 0)}ᶜ) := by
  classical
  let K_supp : Set Plane := {u : Plane | -1 ≤ u.1 ∧ |u.2| ≤ 1}
  have hK_cl : IsClosed K_supp :=
    (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_snd.abs continuous_const)
  have hK_sub : K_supp ⊆ {u : Plane | -2 ≤ u.1 ∧ |u.2| ≤ 2} :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hOut_open : IsOpen (E.mapAll '' K_supp)ᶜ :=
    (E.isClosed_image_all K_supp hK_cl hK_sub).isOpen_compl
  intro b hb
  by_cases hmem : b ∈ (E.mapAll '' K_supp)ᶜ
  · have hc : ContinuousAt E.stripMonopoleOnBAll b :=
      continuousAt_const.congr (Filter.mem_of_superset (hOut_open.mem_nhds hmem)
        fun y hy => (E.stripMonopoleOnBAll_outside hy).symm)
    exact hc.continuousWithinAt
  · rw [mem_compl_iff, not_not] at hmem
    obtain ⟨u, huK, rfl⟩ := hmem
    have hu_op : -2 < u.1 ∧ |u.2| < 2 := ⟨by linarith [huK.1], by linarith [huK.2]⟩
    have hu_ne : u ≠ (0, 0) := fun h0 => hb (by rw [h0]; rfl)
    have hsrc_u : E.mapInt u ∈ E.openChart.source := by
      change qInt S (E.slicePt u) ∈ E.openChart.source
      rw [← E.openChart_symm u hu_op.1 hu_op.2]
      exact E.openChart.map_target (E.openChart_target ▸ hu_op)
    have hval_u : E.openChart (E.mapInt u) = u := by
      change E.openChart (qInt S (E.slicePt u)) = u
      rw [← E.openChart_symm u hu_op.1 hu_op.2]
      exact E.openChart.right_inv (E.openChart_target ▸ hu_op)
    let V : Set (BInt S) := {b' ∈ E.openChart.source | E.openChart b' ≠ (0, 0)}
    have hVo : IsOpen V :=
      E.openChart.continuousOn_toFun.isOpen_inter_preimage E.openChart.open_source
        isClosed_singleton.isOpen_compl
    have hu_V : E.mapInt u ∈ V := ⟨hsrc_u, by rw [hval_u]; exact hu_ne⟩
    have hcomp_c : ContinuousOn (fun b' : BInt S => stripMonopoleMap (E.openChart b')) V :=
      stripMonopoleMap_continuousOn.comp (E.openChart.continuousOn_toFun.mono fun _ hy => hy.1)
        (fun _ hy => hy.2)
    have hval_on : ∀ b' ∈ E.openChart.source,
        E.stripMonopoleOnBAll (inclIntToAll S b') = stripMonopoleMap (E.openChart b') := by
      intro b' hb'
      have hex : ∃ b₁ : BInt S, inclIntToAll S b₁ = inclIntToAll S b' ∧ b₁ ∈ E.openChart.source :=
        ⟨b', rfl, hb'⟩
      unfold EndStripData.stripMonopoleOnBAll
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = b' := (inclIntToAll_isOpenEmbedding S).injective hex.choose_spec.1
      rw [hch]
    have hca : ContinuousAt E.stripMonopoleOnBAll (E.mapAll u) := by
      rw [ContinuousAt, tendsto_nhds]
      intro W hWo hW
      have hW_u : stripMonopoleMap (E.openChart (E.mapInt u)) ∈ W := by
        rwa [← hval_on (E.mapInt u) hsrc_u]
      have hpre_o : IsOpen (V ∩ (fun b' => stripMonopoleMap (E.openChart b')) ⁻¹' W) :=
        hcomp_c.isOpen_inter_preimage hVo hWo
      have himg_o : IsOpen (inclIntToAll S '' (V ∩ (fun b' => stripMonopoleMap (E.openChart b')) ⁻¹' W)) :=
        (inclIntToAll_isOpenEmbedding S).isOpenMap _ hpre_o
      refine Filter.mem_of_superset
        (himg_o.mem_nhds ⟨E.mapInt u, ⟨hu_V, hW_u⟩, rfl⟩) ?_
      rintro _ ⟨b', ⟨hb'V, hb'W⟩, rfl⟩
      change E.stripMonopoleOnBAll (inclIntToAll S b') ∈ W
      rw [hval_on b' hb'V.1]
      exact hb'W
    exact hca.continuousWithinAt

/-- Restriction of `E.stripMonopoleOnBAll` to `BInt S`. -/
def EndStripData.stripMonopoleOnBInt {S : SmoothVacuumBlackHoleExterior} {M_thr : ℝ}
    (E : EndStripData S M_thr) (b : BInt S) : ℂ :=
  E.stripMonopoleOnBAll (inclIntToAll S b)

theorem EndStripData.stripMonopoleOnBInt_continuousOn {S : SmoothVacuumBlackHoleExterior}
    {M_thr : ℝ} (E : EndStripData S M_thr) :
    ContinuousOn E.stripMonopoleOnBInt ({E.mapInt (0, 0)}ᶜ) :=
  E.stripMonopoleOnBAll_continuousOn.comp (inclIntToAll_isOpenEmbedding S).continuous.continuousOn
    fun _ hb h => hb ((inclIntToAll_isOpenEmbedding S).injective h)

end AsymptoticEndStrip

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.OrbitManifold
