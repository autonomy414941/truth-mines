module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.ChartVacuum
public import TruthMines.Results.VacuumBlackLensNonexistence.Bridges.PoincareHarmonic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Orientation and Smooth Harmonic Conjugate on Simply Connected `c1.B_reg`

Uses a unified flat-cover lifting lemma (`exists_global_primitive_of_local_cocycle` via
`IsCoveringMap.existsUnique_continuousMap_lifts` on simply connected `c1.B_reg`) to construct:
1. A globally coherent orientation sign `chartSign : LocalCircularChart → {1, -1}` across all
   connected circular charts of `c1.B_reg`, and
2. A globally smooth harmonic conjugate `xB : c1.B_reg → ℝ` satisfying
   `partialP a (xB ∘ lc.chart.symm) z = chartSign lc * hodgeStar lc.q (yB ∘ lc.chart.symm) z a`
   on every `LocalCircularChart lc`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Matrix Set Topology
open scoped ContDiff Manifold Matrix

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Reduction

noncomputable section

/-! ## 1. Unified Flat-Cover Lifting on Simply Connected Manifolds -/

/-- Total space of the discrete-fiber flat covering over `B` with fiber `G`. -/
private structure CocycleCover (B G : Type*) where
  base : B
  height : G

/-- **Unified flat-cover cocycle lifting theorem:**
On any simply connected, locally path-connected space `B`, if every `b : B` has an open
neighborhood `V b` and a local shift `loc b : B → G` (into an additive abelian group `G`) with
`loc b b = 0` such that `loc b₁ - loc b₂` is locally constant on `V b₁ ∩ V b₂`, then there exists
a global section `F : B → G` agreeing with `u ↦ F b + loc b u` on a neighborhood of every `b`. -/
theorem exists_global_primitive_of_local_cocycle {B G : Type*}
    [TopologicalSpace B] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    [AddCommGroup G]
    (V : B → Set B) (hV_open : ∀ b, IsOpen (V b)) (hV_mem : ∀ b, b ∈ V b)
    (loc : B → B → G) (hloc_zero : ∀ b, loc b b = 0)
    (hcocycle : ∀ b₁ b₂ u, u ∈ V b₁ → u ∈ V b₂ →
      ∃ W : Set B, IsOpen W ∧ u ∈ W ∧ W ⊆ V b₁ ∩ V b₂ ∧
        ∀ v ∈ W, loc b₁ v - loc b₁ u = loc b₂ v - loc b₂ u) :
    ∃ F : B → G, ∀ b : B, ∃ W : Set B, IsOpen W ∧ b ∈ W ∧ W ⊆ V b ∧
      ∀ u ∈ W, F u = F b + loc b u := by
  classical
  -- Leaf topology on `CocycleCover B G`
  let topCC : TopologicalSpace (CocycleCover B G) :=
    { IsOpen := fun S => ∀ q ∈ S, ∃ W : Set B, IsOpen W ∧ q.base ∈ W ∧ W ⊆ V q.base ∧
        ∀ u ∈ W, CocycleCover.mk u (q.height + loc q.base u) ∈ S
      isOpen_univ := fun q _ => ⟨V q.base, hV_open q.base, hV_mem q.base, subset_rfl,
        fun _ _ => trivial⟩
      isOpen_inter := fun S T hS hT q ⟨hqS, hqT⟩ => by
        obtain ⟨W₁, hW₁, hq₁, hsub₁, h1⟩ := hS q hqS
        obtain ⟨W₂, hW₂, hq₂, hsub₂, h2⟩ := hT q hqT
        exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hq₁, hq₂⟩, inter_subset_left.trans hsub₁,
          fun u ⟨hu₁, hu₂⟩ => ⟨h1 u hu₁, h2 u hu₂⟩⟩
      isOpen_sUnion := fun F hF q ⟨S, hSF, hqS⟩ => by
        obtain ⟨W, hW, hqW, hsub, hmem⟩ := hF S hSF q hqS
        exact ⟨W, hW, hqW, hsub, fun u hu => ⟨S, hSF, hmem u hu⟩⟩ }
  let : TopologicalSpace (CocycleCover B G) := topCC
  -- Prove `CocycleCover.base : CocycleCover B G → B` is a covering map
  have hcov : IsCoveringMap (CocycleCover.base : CocycleCover B G → B) := by
    intro p
    have hpre_open : IsOpen ((CocycleCover.base : CocycleCover B G → B) ⁻¹' V p) := by
      intro q hq
      obtain ⟨W, hW, hqW, hsub, _⟩ := hcocycle p q.base q.base hq (hV_mem q.base)
      exact ⟨W, hW, hqW, hsub.trans inter_subset_right, fun u hu => (hsub hu).1⟩
    have hsheet_open : ∀ c : G,
        IsOpen {q : CocycleCover B G | q.base ∈ V p ∧ q.height - loc p q.base = c} := by
      intro c q ⟨hqV, hqc⟩
      obtain ⟨W, hW, hqW, hsub, hdiff⟩ := hcocycle p q.base q.base hqV (hV_mem q.base)
      refine ⟨W, hW, hqW, hsub.trans inter_subset_right, fun u hu => ⟨(hsub hu).1, ?_⟩⟩
      have hd := hdiff u hu
      rw [hloc_zero q.base, sub_zero] at hd
      calc (q.height + loc q.base u) - loc p u
          = q.height + (loc p u - loc p q.base) - loc p u := by rw [← hd]
        _ = q.height - loc p q.base := by abel
        _ = c := hqc
    have hdisc_fiber : DiscreteTopology (CocycleCover.base ⁻¹' {p} : Set (CocycleCover B G)) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro q₀
      rw [isOpen_induced_iff]
      refine ⟨{q : CocycleCover B G | q.base ∈ V p ∧ q.height - loc p q.base = q₀.1.height},
        hsheet_open q₀.1.height, ?_⟩
      ext q
      constructor
      · rintro ⟨_, hq_h⟩
        apply Subtype.ext
        rcases q with ⟨⟨b, h⟩, hqb⟩
        rcases q₀ with ⟨⟨b₀, h₀⟩, hq0b⟩
        have hb : b = p := hqb
        have hb₀ : b₀ = p := hq0b
        subst hb; subst hb₀
        simp only [hloc_zero, sub_zero] at hq_h
        simp [hq_h]
      · intro hq
        rw [Set.mem_singleton_iff] at hq
        rw [hq]
        have hb : q₀.1.base = p := q₀.2
        exact ⟨by rw [hb]; exact hV_mem p, by rw [hb, hloc_zero, sub_zero]⟩
    let H : (CocycleCover.base ⁻¹' V p : Set (CocycleCover B G)) ≃ₜ
        V p × (CocycleCover.base ⁻¹' {p} : Set (CocycleCover B G)) :=
      { toFun := fun x =>
          (⟨x.1.base, x.2⟩, ⟨⟨p, x.1.height - loc p x.1.base⟩, rfl⟩)
        invFun := fun y =>
          ⟨⟨y.1.1, y.2.1.height + loc p y.1.1⟩, y.1.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          cases x with | mk q hq =>
          cases q with | mk b h =>
          simp [sub_add_cancel]
        right_inv := fun y => by
          rcases y with ⟨⟨b, hb⟩, ⟨⟨bp, h⟩, hbp⟩⟩
          have hbp' : bp = p := hbp
          subst hbp'
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            simp [add_sub_cancel_right]
        continuous_toFun := by
          refine Continuous.prodMk ?_ ?_
          · refine Continuous.subtype_mk ?_ _
            rw [continuous_def]
            intro W hW
            rw [isOpen_induced_iff]
            refine ⟨CocycleCover.base ⁻¹' W, ?_, rfl⟩
            intro q hq
            exact ⟨W ∩ V q.base, hW.inter (hV_open q.base), ⟨hq, hV_mem q.base⟩,
              inter_subset_right, fun u hu => hu.1⟩
          · rw [continuous_discrete_rng]
            intro q₀
            rw [isOpen_induced_iff]
            refine ⟨{q : CocycleCover B G | q.base ∈ V p ∧ q.height - loc p q.base = q₀.1.height},
              hsheet_open q₀.1.height, ?_⟩
            ext x
            have hq0b : q₀.1.base = p := q₀.2
            constructor
            · rintro ⟨_, h⟩
              apply Subtype.ext
              cases hq0 : q₀.1 with | mk b₀ h₀ =>
              simp only [hq0] at hq0b h
              subst hq0b
              simp [h]
            · intro h
              have hval : x.1.height - loc p x.1.base = q₀.1.height :=
                congrArg (fun r : (CocycleCover.base ⁻¹' {p} : Set (CocycleCover B G)) => r.1.height) h
              exact ⟨x.2, hval⟩
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          rw [continuous_def]
          intro S hS
          rw [isOpen_iff_mem_nhds]
          rintro ⟨⟨b, hb⟩, q₀⟩ hmem
          have hq_mem : CocycleCover.mk b (q₀.1.height + loc p b) ∈ S := hmem
          obtain ⟨W₀, hW₀, hbW₀, hsub₀, hS_W₀⟩ := hS (CocycleCover.mk b (q₀.1.height + loc p b)) hq_mem
          obtain ⟨W₁, hW₁, hbW₁, hsub₁, hdiff⟩ := hcocycle p b b hb (hV_mem b)
          let W : Set B := W₀ ∩ W₁
          have hW_open : IsOpen W := hW₀.inter hW₁
          have hbW : b ∈ W := ⟨hbW₀, hbW₁⟩
          let W_V : Set (V p) := Subtype.val ⁻¹' W
          have hW_V_open : IsOpen W_V := hW_open.preimage continuous_subtype_val
          have hnhds : W_V ×ˢ ({q₀} : Set (CocycleCover.base ⁻¹' {p} : Set (CocycleCover B G))) ∈
              𝓝 ((⟨b, hb⟩ : V p), q₀) :=
            (hW_V_open.prod (isOpen_discrete ({q₀} : Set _))).mem_nhds ⟨hbW, rfl⟩
          refine Filter.mem_of_superset hnhds ?_
          rintro ⟨⟨u, hu⟩, q₀'⟩ ⟨huW, hq0'⟩
          have hqeq : q₀' = q₀ := hq0'
          change CocycleCover.mk u (q₀'.1.height + loc p u) ∈ S
          rw [hqeq]
          have hd := hdiff u huW.2
          rw [hloc_zero b, sub_zero] at hd
          have heq_h : q₀.1.height + loc p u = (q₀.1.height + loc p b) + loc b u := by
            rw [← hd]; abel
          rw [heq_h]
          exact hS_W₀ u huW.1 }
    exact ⟨hdisc_fiber, V p, hV_mem p, hV_open p, hpre_open, H, fun _ => rfl⟩
  -- Lift `ContinuousMap.id B` through `hcov`
  have : Nonempty B := (simply_connected_iff_paths_homotopic'.mp ‹SimplyConnectedSpace B›).1.nonempty
  let p₀ : B := Classical.arbitrary B
  obtain ⟨s, ⟨_, hs_comp⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id B) p₀ ⟨p₀, 0⟩ rfl
  have hs_base : ∀ b : B, (s b).base = b := fun b => congrFun hs_comp b
  let F : B → G := fun b => (s b).height
  refine ⟨F, fun b => ?_⟩
  let S_leaf : Set (CocycleCover B G) :=
    {q : CocycleCover B G | q.base ∈ V b ∧ q.height = F b + loc b q.base}
  have hS_open : IsOpen S_leaf := by
    intro q ⟨hqV, hqh⟩
    obtain ⟨W, hW, hqW, hsub, hdiff⟩ := hcocycle b q.base q.base hqV (hV_mem q.base)
    refine ⟨W, hW, hqW, hsub.trans inter_subset_right, fun u hu => ⟨(hsub hu).1, ?_⟩⟩
    have hd := hdiff u hu
    rw [hloc_zero q.base, sub_zero] at hd
    rw [hqh, ← hd]
    abel_nf
  have hsb : s b ∈ S_leaf := by
    refine ⟨?_, ?_⟩
    · rw [hs_base b]; exact hV_mem b
    · rw [hs_base b, hloc_zero b, add_zero]
  let W : Set B := V b ∩ s ⁻¹' S_leaf
  have hW_open : IsOpen W := (hV_open b).inter (hS_open.preimage s.continuous)
  have hbW : b ∈ W := ⟨hV_mem b, hsb⟩
  refine ⟨W, hW_open, hbW, inter_subset_left, fun u hu => ?_⟩
  have hsu := hu.2.2
  rw [hs_base u] at hsu
  exact hsu

/-! ## 2. Global Orientation on Simply Connected `c1.B_reg` -/

/-- `LocallyPathConnectedSpace` instance for any smooth 2-manifold modeled on `Plane`. -/
theorem locallyPathConnectedSpace_Breg (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) :
    LocallyPathConnectedSpace c1.B_reg := by
  refine ⟨fun b => ⟨fun S => ?_⟩⟩
  constructor
  · intro hS
    rw [mem_nhds_iff] at hS
    obtain ⟨U, hUS, hU_open, hbU⟩ := hS
    let e := chartAt Plane b
    have hb_e : b ∈ e.source := mem_chart_source Plane b
    have hV_open : IsOpen (e.symm ⁻¹' (U ∩ e.source) ∩ e.target) := by
      have h1 : ContinuousOn e.symm e.target := e.continuousOn_symm
      simpa [Set.inter_comm] using h1.isOpen_inter_preimage e.open_target (hU_open.inter e.open_source)
    have hmem_t : e b ∈ e.symm ⁻¹' (U ∩ e.source) ∩ e.target := by
      refine ⟨?_, e.map_source hb_e⟩
      change e.symm (e b) ∈ U ∩ e.source
      rw [e.left_inv hb_e]
      exact ⟨hbU, hb_e⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open (e b) hmem_t
    let W : Set c1.B_reg := e.symm '' Metric.ball (e b) r
    have hW_sub_U : W ⊆ U := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hball hz).1.1
    have hW_sub_src : W ⊆ e.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hball hz).1.2
    have hW_open : IsOpen W := by
      have heq : W = e.source ∩ e ⁻¹' Metric.ball (e b) r := by
        ext u
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨(hball hz).1.2, ?_⟩
          change e (e.symm z) ∈ Metric.ball (e b) r
          rwa [e.right_inv (hball hz).2]
        · rintro ⟨hu_src, hu_ball⟩
          exact ⟨e u, hu_ball, e.left_inv hu_src⟩
      rw [heq]
      exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hbW : b ∈ W := ⟨e b, Metric.mem_ball_self hr, e.left_inv hb_e⟩
    have hW_pc : IsPathConnected W := by
      have hball_pc : IsPathConnected (Metric.ball (e b) r) :=
        (convex_ball (e b) r).isPathConnected ⟨e b, Metric.mem_ball_self hr⟩
      exact hball_pc.image' (e.continuousOn_symm.mono (fun z hz => (hball hz).2))
    exact ⟨W, ⟨hW_open.mem_nhds hbW, hW_pc⟩, hW_sub_U.trans hUS⟩
  · rintro ⟨W, ⟨hW_nhds, _⟩, hWS⟩
    exact Filter.mem_of_superset hW_nhds hWS

/-- Transition Jacobian determinant sign in `ZMod 2`: `0` if `det J(lc₁ ∘ lc₂⁻¹) > 0`, `1` if `< 0`. -/
def transitionSignZ2 (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc₁ lc₂ : LocalCircularChart S c1.B_reg c1.proj) (b : c1.B_reg) : ZMod 2 :=
  if 0 < (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) (lc₂.chart b)).det then 0 else 1

/-- Transition Jacobian chain rule on a triple overlap of `LocalCircularChart`s. -/
theorem planeJac_transition_mul (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc₁ lc₂ lc₃ : LocalCircularChart S c1.B_reg c1.proj) {b : c1.B_reg}
    (h₁ : b ∈ lc₁.chart.source) (h₂ : b ∈ lc₂.chart.source) (h₃ : b ∈ lc₃.chart.source) :
    planeJac (fun u => lc₁.chart (lc₃.chart.symm u)) (lc₃.chart b) =
      planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) (lc₂.chart b) *
      planeJac (fun u => lc₂.chart (lc₃.chart.symm u)) (lc₃.chart b) := by
  let φ₁₂ : Plane → Plane := fun u => lc₁.chart (lc₂.chart.symm u)
  let φ₂₃ : Plane → Plane := fun u => lc₂.chart (lc₃.chart.symm u)
  let φ₁₃ : Plane → Plane := fun u => lc₁.chart (lc₃.chart.symm u)
  have hz₂ : lc₂.chart b ∈ lc₂.chart.target := lc₂.chart.map_source h₂
  have hz₃ : lc₃.chart b ∈ lc₃.chart.target := lc₃.chart.map_source h₃
  have hφ₂₃_at : φ₂₃ (lc₃.chart b) = lc₂.chart b := by simp [φ₂₃, lc₃.chart.left_inv h₃]
  have hφ₁₂_diff : DifferentiableAt ℝ φ₁₂ (lc₂.chart b) := by
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ₁₂ (lc₂.chart b) :=
      (contMDiffAt_of_mem_maximalAtlas lc₁.chart_mem (by rwa [lc₂.chart.left_inv h₂])).comp
        (lc₂.chart b) (contMDiffAt_symm_of_mem_maximalAtlas lc₂.chart_mem hz₂)
    exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
  have hφ₂₃_diff : DifferentiableAt ℝ φ₂₃ (lc₃.chart b) := by
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ₂₃ (lc₃.chart b) :=
      (contMDiffAt_of_mem_maximalAtlas lc₂.chart_mem (by rwa [lc₃.chart.left_inv h₃])).comp
        (lc₃.chart b) (contMDiffAt_symm_of_mem_maximalAtlas lc₃.chart_mem hz₃)
    exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
  have hev : φ₁₃ =ᶠ[𝓝 (lc₃.chart b)] φ₁₂ ∘ φ₂₃ := by
    have hopen : IsOpen (lc₃.chart.target ∩ lc₃.chart.symm ⁻¹' lc₂.chart.source) :=
      lc₃.chart.continuousOn_symm.isOpen_inter_preimage lc₃.chart.open_target lc₂.chart.open_source
    have hmem : lc₃.chart b ∈ lc₃.chart.target ∩ lc₃.chart.symm ⁻¹' lc₂.chart.source :=
      ⟨hz₃, by change lc₃.chart.symm (lc₃.chart b) ∈ lc₂.chart.source; rwa [lc₃.chart.left_inv h₃]⟩
    filter_upwards [hopen.mem_nhds hmem] with u hu
    simp only [Function.comp_apply, φ₁₃, φ₁₂, φ₂₃]
    rw [lc₂.chart.left_inv hu.2]
  have hfd : fderiv ℝ φ₁₃ (lc₃.chart b) =
      (fderiv ℝ φ₁₂ (lc₂.chart b)).comp (fderiv ℝ φ₂₃ (lc₃.chart b)) := by
    rw [hev.fderiv_eq]
    have hcomp := ((by rwa [hφ₂₃_at] : DifferentiableAt ℝ φ₁₂ (φ₂₃ (lc₃.chart b))).hasFDerivAt.comp
      (lc₃.chart b) hφ₂₃_diff.hasFDerivAt).fderiv
    rwa [hφ₂₃_at] at hcomp
  ext a c
  have hv := DFunLike.congr_fun hfd (planeBasis c)
  rw [ContinuousLinearMap.comp_apply,
      fderiv_plane_eq_planeJac (((by rwa [hφ₂₃_at] : DifferentiableAt ℝ φ₁₂ (φ₂₃ (lc₃.chart b))).comp
        (lc₃.chart b) hφ₂₃_diff).congr_of_eventuallyEq hev) c,
      fderiv_plane_eq_planeJac hφ₂₃_diff c] at hv
  have hsplit : (planeJac φ₂₃ (lc₃.chart b) 0 c, planeJac φ₂₃ (lc₃.chart b) 1 c) =
      planeJac φ₂₃ (lc₃.chart b) 0 c • planeBasis 0 +
      planeJac φ₂₃ (lc₃.chart b) 1 c • planeBasis 1 := by
    ext <;> simp [planeBasis]
  rw [hsplit, map_add, map_smul, map_smul,
      fderiv_plane_eq_planeJac hφ₁₂_diff 0, fderiv_plane_eq_planeJac hφ₁₂_diff 1] at hv
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a
  · have := congrArg Prod.fst hv
    simpa [φ₁₃, φ₁₂, φ₂₃, smul_eq_mul, mul_comm] using this
  · have := congrArg Prod.snd hv
    simpa [φ₁₃, φ₁₂, φ₂₃, smul_eq_mul, mul_comm] using this

theorem transitionSignZ2_self (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc : LocalCircularChart S c1.B_reg c1.proj) {b : c1.B_reg} (hb : b ∈ lc.chart.source) :
    transitionSignZ2 S c1 lc lc b = 0 := by
  unfold transitionSignZ2
  have hev : (fun u => lc.chart (lc.chart.symm u)) =ᶠ[𝓝 (lc.chart b)] id := by
    filter_upwards [lc.chart.open_target.mem_nhds (lc.chart.map_source hb)] with u hu
    exact lc.chart.right_inv hu
  have hJ : planeJac (fun u => lc.chart (lc.chart.symm u)) (lc.chart b) = 1 := by
    ext a c
    have hfd : fderiv ℝ (fun u => lc.chart (lc.chart.symm u)) (lc.chart b) =
        ContinuousLinearMap.id ℝ Plane := by
      rw [hev.fderiv_eq, fderiv_id]
    have h1 := fderiv_plane_eq_planeJac (differentiableAt_id.congr_of_eventuallyEq hev) c
    rw [hfd, ContinuousLinearMap.id_apply] at h1
    fin_cases a <;> fin_cases c <;>
    · simp only [planeBasis] at h1
      first | exact (congrArg Prod.fst h1).symm | exact (congrArg Prod.snd h1).symm
  rw [hJ, Matrix.det_one]
  norm_num

theorem transitionSignZ2_add (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc₁ lc₂ lc₃ : LocalCircularChart S c1.B_reg c1.proj) {b : c1.B_reg}
    (h₁ : b ∈ lc₁.chart.source) (h₂ : b ∈ lc₂.chart.source) (h₃ : b ∈ lc₃.chart.source) :
    transitionSignZ2 S c1 lc₁ lc₃ b =
      transitionSignZ2 S c1 lc₁ lc₂ b + transitionSignZ2 S c1 lc₂ lc₃ b := by
  unfold transitionSignZ2
  have hmul := planeJac_transition_mul S c1 lc₁ lc₂ lc₃ h₁ h₂ h₃
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul] at hdet
  have hne₁₂ : (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) (lc₂.chart b)).det ≠ 0 :=
    (localCircularChart_overlap_metric S c1 lc₁ lc₂ (lc₂.chart.map_source h₂)
      (by rwa [lc₂.chart.left_inv h₂])).2
  have hne₂₃ : (planeJac (fun u => lc₂.chart (lc₃.chart.symm u)) (lc₃.chart b)).det ≠ 0 :=
    (localCircularChart_overlap_metric S c1 lc₂ lc₃ (lc₃.chart.map_source h₃)
      (by rwa [lc₃.chart.left_inv h₃])).2
  rw [hdet]
  by_cases h1 : 0 < (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) (lc₂.chart b)).det <;>
  by_cases h2 : 0 < (planeJac (fun u => lc₂.chart (lc₃.chart.symm u)) (lc₃.chart b)).det
  · simp [h1, h2, mul_pos h1 h2]
  · have h2neg : (planeJac (fun u => lc₂.chart (lc₃.chart.symm u)) (lc₃.chart b)).det < 0 :=
      lt_of_le_of_ne (not_lt.mp h2) hne₂₃
    have hm : ¬ 0 < (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) (lc₂.chart b)).det *
        (planeJac (fun u => lc₂.chart (lc₃.chart.symm u)) (lc₃.chart b)).det :=
      not_lt.mpr (mul_neg_of_pos_of_neg h1 h2neg).le
    simp [h1, h2, hm]
  · have h1neg : (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) (lc₂.chart b)).det < 0 :=
      lt_of_le_of_ne (not_lt.mp h1) hne₁₂
    have hm : ¬ 0 < (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) (lc₂.chart b)).det *
        (planeJac (fun u => lc₂.chart (lc₃.chart.symm u)) (lc₃.chart b)).det :=
      not_lt.mpr (mul_neg_of_neg_of_pos h1neg h2).le
    simp [h1, h2, hm]
  · have h1neg : (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) (lc₂.chart b)).det < 0 :=
      lt_of_le_of_ne (not_lt.mp h1) hne₁₂
    have h2neg : (planeJac (fun u => lc₂.chart (lc₃.chart.symm u)) (lc₃.chart b)).det < 0 :=
      lt_of_le_of_ne (not_lt.mp h2) hne₂₃
    have hm : 0 < (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) (lc₂.chart b)).det *
        (planeJac (fun u => lc₂.chart (lc₃.chart.symm u)) (lc₃.chart b)).det :=
      mul_pos_of_neg_of_neg h1neg h2neg
    simp [h1, h2, hm]
    decide

/-- `transitionSignZ2` is locally constant on the overlap `lc₁.chart.source ∩ lc₂.chart.source`. -/
theorem transitionSignZ2_locally_const (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc₁ lc₂ : LocalCircularChart S c1.B_reg c1.proj) {b₀ : c1.B_reg}
    (h₁ : b₀ ∈ lc₁.chart.source) (h₂ : b₀ ∈ lc₂.chart.source) :
    ∃ W : Set c1.B_reg, IsOpen W ∧ b₀ ∈ W ∧ W ⊆ lc₁.chart.source ∩ lc₂.chart.source ∧
      ∀ b ∈ W, transitionSignZ2 S c1 lc₁ lc₂ b = transitionSignZ2 S c1 lc₁ lc₂ b₀ := by
  let φ : Plane → Plane := fun u => lc₁.chart (lc₂.chart.symm u)
  have hφ_open : IsOpen (lc₂.chart.target ∩ lc₂.chart.symm ⁻¹' lc₁.chart.source) :=
    lc₂.chart.continuousOn_symm.isOpen_inter_preimage lc₂.chart.open_target lc₁.chart.open_source
  have hφ_mem : lc₂.chart b₀ ∈ lc₂.chart.target ∩ lc₂.chart.symm ⁻¹' lc₁.chart.source :=
    ⟨lc₂.chart.map_source h₂, by change lc₂.chart.symm (lc₂.chart b₀) ∈ lc₁.chart.source; rwa [lc₂.chart.left_inv h₂]⟩
  have hφ_diff_on : ∀ z ∈ lc₂.chart.target ∩ lc₂.chart.symm ⁻¹' lc₁.chart.source, DifferentiableAt ℝ φ z := by
    intro z hz
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ z :=
      (contMDiffAt_of_mem_maximalAtlas lc₁.chart_mem hz.2).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas lc₂.chart_mem hz.1)
    exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
  have hφ_sm : ContDiffAt ℝ ∞ φ (lc₂.chart b₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ (lc₂.chart b₀) :=
      (contMDiffAt_of_mem_maximalAtlas lc₁.chart_mem hφ_mem.2).comp
        (lc₂.chart b₀) (contMDiffAt_symm_of_mem_maximalAtlas lc₂.chart_mem hφ_mem.1)
    exact contMDiffAt_iff_contDiffAt.mp h1
  have hdet_cont : ContinuousAt (fun b : c1.B_reg => (planeJac φ (lc₂.chart b)).det) b₀ := by
    have hdet_plane : ContinuousAt (fun z : Plane => (planeJac φ z).det) (lc₂.chart b₀) := by
      have hfd : ContinuousAt (fun z : Plane => fderiv ℝ φ z) (lc₂.chart b₀) :=
        (hφ_sm.fderiv_right (m := ∞) (by simp)).continuousAt
      have hent : ∀ a c : Fin 2, ContinuousAt (fun z : Plane => planeJac φ z a c) (lc₂.chart b₀) := by
        intro a c
        have hcomp : ContinuousAt (fun z : Plane => fderiv ℝ φ z (planeBasis c)) (lc₂.chart b₀) :=
          hfd.clm_apply continuousAt_const
        have h1 : ContinuousAt (fun z : Plane => (fderiv ℝ φ z (planeBasis c)).1) (lc₂.chart b₀) :=
          continuous_fst.continuousAt.comp hcomp
        have h2 : ContinuousAt (fun z : Plane => (fderiv ℝ φ z (planeBasis c)).2) (lc₂.chart b₀) :=
          continuous_snd.continuousAt.comp hcomp
        fin_cases a
        · refine h1.congr ?_
          filter_upwards [hφ_open.mem_nhds hφ_mem] with z hz
          exact congrArg Prod.fst (fderiv_plane_eq_planeJac (hφ_diff_on z hz) c)
        · refine h2.congr ?_
          filter_upwards [hφ_open.mem_nhds hφ_mem] with z hz
          exact congrArg Prod.snd (fderiv_plane_eq_planeJac (hφ_diff_on z hz) c)
      simp_rw [Matrix.det_fin_two]
      exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
    exact hdet_plane.comp (lc₂.chart.continuousOn.continuousAt (lc₂.chart.open_source.mem_nhds h₂))
  have hne : (planeJac φ (lc₂.chart b₀)).det ≠ 0 :=
    (localCircularChart_overlap_metric S c1 lc₁ lc₂ (lc₂.chart.map_source h₂)
      (by rwa [lc₂.chart.left_inv h₂])).2
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hnhds : {b : c1.B_reg | (planeJac φ (lc₂.chart b)).det < 0} ∈ 𝓝 b₀ :=
      hdet_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)
    rw [mem_nhds_iff] at hnhds
    obtain ⟨U, hU_sub, hU_open, hb₀U⟩ := hnhds
    refine ⟨U ∩ (lc₁.chart.source ∩ lc₂.chart.source),
      hU_open.inter (lc₁.chart.open_source.inter lc₂.chart.open_source),
      ⟨hb₀U, h₁, h₂⟩, inter_subset_right, fun b hb => ?_⟩
    have hbn : (planeJac φ (lc₂.chart b)).det < 0 := hU_sub hb.1
    simp [transitionSignZ2, φ, not_lt.mpr hbn.le, not_lt.mpr hneg.le]
  · have hnhds : {b : c1.B_reg | 0 < (planeJac φ (lc₂.chart b)).det} ∈ 𝓝 b₀ :=
      hdet_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
    rw [mem_nhds_iff] at hnhds
    obtain ⟨U, hU_sub, hU_open, hb₀U⟩ := hnhds
    refine ⟨U ∩ (lc₁.chart.source ∩ lc₂.chart.source),
      hU_open.inter (lc₁.chart.open_source.inter lc₂.chart.open_source),
      ⟨hb₀U, h₁, h₂⟩, inter_subset_right, fun b hb => ?_⟩
    have hbp : 0 < (planeJac φ (lc₂.chart b)).det := hU_sub hb.1
    simp [transitionSignZ2, φ, hbp, hpos]

/-- Global orientation on `c1.B_reg`: assigns a coherent sign `σ(lc) ∈ {1, -1}` to every
connected `LocalCircularChart lc` so that on every overlap `lc₁, lc₂`,
`σ(lc₂) = σ(lc₁) * sign(det J(lc₁ ∘ lc₂⁻¹))`. -/
theorem exists_global_orientation (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) :
    ∃ chartSign : LocalCircularChart S c1.B_reg c1.proj → ℝ,
      (∀ lc, chartSign lc = 1 ∨ chartSign lc = -1) ∧
      ∀ (lc₁ lc₂ : LocalCircularChart S c1.B_reg c1.proj) (z : Plane),
        z ∈ lc₂.chart.target → lc₂.chart.symm z ∈ lc₁.chart.source →
        chartSign lc₂ = chartSign lc₁ *
          (if 0 < (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) z).det then (1 : ℝ) else -1) := by
  classical
  have : LocallyPathConnectedSpace c1.B_reg := locallyPathConnectedSpace_Breg S c1
  let ref : c1.B_reg → LocalCircularChart S c1.B_reg c1.proj := fun b => (c1.atlas b).choose
  have href_mem : ∀ b, b ∈ (ref b).chart.source := fun b => (c1.atlas b).choose_spec
  let V : c1.B_reg → Set c1.B_reg := fun b => (ref b).chart.source
  let loc : c1.B_reg → c1.B_reg → ZMod 2 := fun b u => transitionSignZ2 S c1 (ref u) (ref b) u
  have hloc_zero : ∀ b, loc b b = 0 := fun b => transitionSignZ2_self S c1 (ref b) (href_mem b)
  have hcocycle : ∀ b₁ b₂ u, u ∈ V b₁ → u ∈ V b₂ →
      ∃ W : Set c1.B_reg, IsOpen W ∧ u ∈ W ∧ W ⊆ V b₁ ∩ V b₂ ∧
        ∀ v ∈ W, loc b₁ v - loc b₁ u = loc b₂ v - loc b₂ u := by
    intro b₁ b₂ u hu₁ hu₂
    obtain ⟨W, hW_open, huW, hW_sub, hconst⟩ :=
      transitionSignZ2_locally_const S c1 (ref b₂) (ref b₁) hu₂ hu₁
    refine ⟨W, hW_open, huW, fun v hv => ⟨(hW_sub hv).2, (hW_sub hv).1⟩, fun v hv => ?_⟩
    have hv₁ : v ∈ (ref b₁).chart.source := (hW_sub hv).2
    have hv₂ : v ∈ (ref b₂).chart.source := (hW_sub hv).1
    have hadd_v := transitionSignZ2_add S c1 (ref v) (ref b₂) (ref b₁) (href_mem v) hv₂ hv₁
    have hadd_u := transitionSignZ2_add S c1 (ref u) (ref b₂) (ref b₁) (href_mem u) hu₂ hu₁
    have hcv := hconst v hv
    change transitionSignZ2 S c1 (ref v) (ref b₁) v - transitionSignZ2 S c1 (ref u) (ref b₁) u =
      transitionSignZ2 S c1 (ref v) (ref b₂) v - transitionSignZ2 S c1 (ref u) (ref b₂) u
    rw [hadd_v, hadd_u, hcv]
    abel
  obtain ⟨orient, horient⟩ := exists_global_primitive_of_local_cocycle V
    (fun b => (ref b).chart.open_source) href_mem loc hloc_zero hcocycle
  -- For any `lc`, the function `b ↦ orient b + transitionSignZ2 S c1 lc (ref b) b` is locally constant on `lc.chart.source`
  have hlc_const : ∀ lc : LocalCircularChart S c1.B_reg c1.proj,
      ∀ b₁ ∈ lc.chart.source, ∀ b₂ ∈ lc.chart.source,
        orient b₁ + transitionSignZ2 S c1 lc (ref b₁) b₁ =
        orient b₂ + transitionSignZ2 S c1 lc (ref b₂) b₂ := by
    intro lc b₁ hb₁ b₂ hb₂
    let f : c1.B_reg → ZMod 2 := fun b => orient b + transitionSignZ2 S c1 lc (ref b) b
    have hconn : IsConnected lc.chart.source := by
      have heq : lc.chart.source = lc.chart.symm '' lc.chart.target := by
        ext u; constructor
        · intro hu; exact ⟨lc.chart u, lc.chart.map_source hu, lc.chart.left_inv hu⟩
        · rintro ⟨z, hz, rfl⟩; exact lc.chart.map_target hz
      rw [heq]
      exact lc.chart_connected.image lc.chart.symm lc.chart.continuousOn_symm
    have hloc_c : ∀ b ∈ lc.chart.source, ∃ W : Set c1.B_reg, IsOpen W ∧ b ∈ W ∧
        ∀ u ∈ W ∩ lc.chart.source, f u = f b := by
      intro b hb
      obtain ⟨W₁, hW₁, hbW₁, hsub₁, hF₁⟩ := horient b
      obtain ⟨W₂, hW₂, hbW₂, hsub₂, hT₂⟩ :=
        transitionSignZ2_locally_const S c1 lc (ref b) hb (href_mem b)
      refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hbW₁, hbW₂⟩, fun u ⟨⟨hu₁, hu₂⟩, hu_lc⟩ => ?_⟩
      have hu_refb : u ∈ (ref b).chart.source := hsub₁ hu₁
      have hFu : orient u = orient b + transitionSignZ2 S c1 (ref u) (ref b) u := hF₁ u hu₁
      have hadd := transitionSignZ2_add S c1 lc (ref u) (ref b) hu_lc (href_mem u) hu_refb
      have h2_eq : ∀ x : ZMod 2, x + x = 0 := by decide
      have hsym : transitionSignZ2 S c1 (ref u) (ref b) u + transitionSignZ2 S c1 lc (ref u) u =
          transitionSignZ2 S c1 lc (ref b) u := by
        rw [add_comm, hadd]
      calc f u = orient b + transitionSignZ2 S c1 (ref u) (ref b) u +
              transitionSignZ2 S c1 lc (ref u) u := by simp only [f, hFu]
        _ = orient b + (transitionSignZ2 S c1 (ref u) (ref b) u +
              transitionSignZ2 S c1 lc (ref u) u) := add_assoc _ _ _
        _ = orient b + transitionSignZ2 S c1 lc (ref b) u := by rw [hsym]
        _ = orient b + transitionSignZ2 S c1 lc (ref b) b := by rw [hT₂ u hu₂]
    -- A locally constant function on a connected set is constant
    let val : ZMod 2 := f b₁
    let A : Set c1.B_reg := {b ∈ lc.chart.source | f b = val}
    let B' : Set c1.B_reg := {b ∈ lc.chart.source | f b ≠ val}
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro b ⟨hb, hfb⟩
      obtain ⟨W, hW, hbW, hW_eq⟩ := hloc_c b hb
      filter_upwards [(hW.inter lc.chart.open_source).mem_nhds ⟨hbW, hb⟩] with u ⟨huW, hu_lc⟩
      exact ⟨hu_lc, (hW_eq u ⟨huW, hu_lc⟩).trans hfb⟩
    have hB_open : IsOpen B' := by
      rw [isOpen_iff_mem_nhds]
      intro b ⟨hb, hfb⟩
      obtain ⟨W, hW, hbW, hW_eq⟩ := hloc_c b hb
      filter_upwards [(hW.inter lc.chart.open_source).mem_nhds ⟨hbW, hb⟩] with u ⟨huW, hu_lc⟩
      exact ⟨hu_lc, by rwa [hW_eq u ⟨huW, hu_lc⟩]⟩
    by_contra hne
    have hcov_AB : lc.chart.source ⊆ A ∪ B' := fun b hb => by
      by_cases h : f b = val
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, h⟩
    have hdisj : (lc.chart.source ∩ (A ∩ B')).Nonempty :=
      hconn.isPreconnected A B' hA_open hB_open hcov_AB
        ⟨b₁, hb₁, hb₁, rfl⟩ ⟨b₂, hb₂, hb₂, Ne.symm hne⟩
    obtain ⟨b, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hdisj
    exact h2 h1
  let lcBit : LocalCircularChart S c1.B_reg c1.proj → ZMod 2 := fun lc =>
    let z₀ := lc.chart_connected.nonempty.some
    let b₀ := lc.chart.symm z₀
    orient b₀ + transitionSignZ2 S c1 lc (ref b₀) b₀
  have hlcBit_eq : ∀ lc b, b ∈ lc.chart.source →
      lcBit lc = orient b + transitionSignZ2 S c1 lc (ref b) b := by
    intro lc b hb
    exact hlc_const lc _ (lc.chart.map_target lc.chart_connected.nonempty.some_mem) b hb
  let toSign : ZMod 2 → ℝ := fun x => if x = 0 then 1 else -1
  have htoSign_add : ∀ x y : ZMod 2, toSign (x + y) = toSign x * toSign y := by
    intro x y; fin_cases x <;> fin_cases y <;>
      simp [toSign, show (1 : ZMod 2) + 1 = 0 by decide]
  refine ⟨fun lc => toSign (lcBit lc), fun lc => by
    simp only [toSign]; split_ifs <;> simp, ?_⟩
  intro lc₁ lc₂ z hz hmem
  let b := lc₂.chart.symm z
  have hb₁ : b ∈ lc₁.chart.source := hmem
  have hb₂ : b ∈ lc₂.chart.source := lc₂.chart.map_target hz
  have hbit₁ := hlcBit_eq lc₁ b hb₁
  have hbit₂ := hlcBit_eq lc₂ b hb₂
  have hadd := transitionSignZ2_add S c1 lc₁ lc₂ (ref b) hb₁ hb₂ (href_mem b)
  have h2_eq : ∀ x : ZMod 2, x + x = 0 := by decide
  have hrel : lcBit lc₂ = lcBit lc₁ + transitionSignZ2 S c1 lc₁ lc₂ b := by
    rw [hbit₁, hbit₂, hadd]
    have hcomm : orient b + (transitionSignZ2 S c1 lc₁ lc₂ b + transitionSignZ2 S c1 lc₂ (ref b) b) +
        transitionSignZ2 S c1 lc₁ lc₂ b =
        orient b + transitionSignZ2 S c1 lc₂ (ref b) b +
          (transitionSignZ2 S c1 lc₁ lc₂ b + transitionSignZ2 S c1 lc₁ lc₂ b) := by abel
    rw [hcomm, h2_eq, add_zero]
  dsimp only
  rw [hrel, htoSign_add]
  congr 1
  by_cases h : 0 < (planeJac (fun u => lc₁.chart (lc₂.chart.symm u)) z).det
  · simp [toSign, transitionSignZ2, b, lc₂.chart.right_inv hz, h]
  · simp [toSign, transitionSignZ2, b, lc₂.chart.right_inv hz, h, show (1 : ZMod 2) ≠ 0 by decide]

/-! ## 3. Global Smooth Harmonic Conjugate `xB : c1.B_reg → ℝ` -/

/-- Smoothness of `hodgeStar lc.q (yB ∘ lc.chart.symm)` on `lc.chart.target`. -/
theorem hodgeStar_yB_smooth (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S)
    (lc : LocalCircularChart S c1.B_reg c1.proj) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => WeylMap.hodgeStar lc.q (fun u => yB S c1 (lc.chart.symm u)) z a)
      lc.chart.target := by
  have hy_sm := yB_comp_chart_symm_smooth S c1 lc
  have hdy_sm : ∀ c : Fin 2, ContDiffOn ℝ ∞
      (fun z => WeylMap.partialP c (fun u => yB S c1 (lc.chart.symm u)) z) lc.chart.target := by
    intro c z hz
    have h1 := (hy_sm.contDiffAt (lc.chart.open_target.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
    have h2 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (fun u => yB S c1 (lc.chart.symm u)) w (planeBasis c)) z :=
      h1.clm_apply contDiffAt_const
    refine h2.contDiffWithinAt.congr (fun w _ => ?_) ?_
    · fin_cases c <;> rfl
    · fin_cases c <;> rfl
  intro z hz
  have hnhds := lc.chart.open_target.mem_nhds hz
  have hq_at : ∀ i j, ContDiffAt ℝ ∞ (fun w => lc.q w i j) z :=
    fun i j => (lc.q_smooth i j).contDiffAt hnhds
  have hdet_at : ContDiffAt ℝ ∞ (fun w => (lc.q w).det) z := by
    simp_rw [Matrix.det_fin_two]
    exact ((hq_at 0 0).mul (hq_at 1 1)).sub ((hq_at 0 1).mul (hq_at 1 0))
  have hsqrt_at : ContDiffAt ℝ ∞ (fun w => Real.sqrt (lc.q w).det) z :=
    WeylMap.contDiffAt_sqrt_comp hdet_at (lc.q_pos z hz).det_pos
  have hinv_at : ∀ i j, ContDiffAt ℝ ∞ (fun w => (lc.q w)⁻¹ i j) z :=
    fun i j => TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
      hq_at (lc.q_pos z hz).det_ne_zero i j
  have hdy0 := (hdy_sm 0).contDiffAt hnhds
  have hdy1 := (hdy_sm 1).contDiffAt hnhds
  fin_cases a
  · exact (hsqrt_at.neg.mul (((hinv_at 1 0).mul hdy0).add ((hinv_at 1 1).mul hdy1))).contDiffWithinAt
  · exact (hsqrt_at.mul (((hinv_at 0 0).mul hdy0).add ((hinv_at 0 1).mul hdy1))).contDiffWithinAt

/-- Existence of a globally smooth harmonic conjugate `xB : c1.B_reg → ℝ` with chart-consistent
Hodge-star sign `chartSign lc ∈ {1, -1}` on every `LocalCircularChart lc`. -/
theorem exists_global_harmonic_conjugate (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) :
    ∃ (xB : c1.B_reg → ℝ) (chartSign : LocalCircularChart S c1.B_reg c1.proj → ℝ),
      ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ xB ∧
      (∀ lc, chartSign lc = 1 ∨ chartSign lc = -1) ∧
      ∀ (lc : LocalCircularChart S c1.B_reg c1.proj) (z : Plane), z ∈ lc.chart.target →
        ∀ a : Fin 2,
          WeylMap.partialP a (fun u => xB (lc.chart.symm u)) z =
            chartSign lc * WeylMap.hodgeStar lc.q (fun u => yB S c1 (lc.chart.symm u)) z a := by
  classical
  have : LocallyPathConnectedSpace c1.B_reg := locallyPathConnectedSpace_Breg S c1
  obtain ⟨chartSign, hsign_pm, hsign_overlap⟩ := exists_global_orientation S c1
  let ref : c1.B_reg → LocalCircularChart S c1.B_reg c1.proj := fun b => (c1.atlas b).choose
  have href_mem : ∀ b, b ∈ (ref b).chart.source := fun b => (c1.atlas b).choose_spec
  have hball : ∀ b : c1.B_reg, ∃ r > 0, Metric.ball ((ref b).chart b) r ⊆ (ref b).chart.target :=
    fun b => Metric.isOpen_iff.mp (ref b).chart.open_target _ ((ref b).chart.map_source (href_mem b))
  let rad : c1.B_reg → ℝ := fun b => (hball b).choose
  have hrad_pos : ∀ b, 0 < rad b := fun b => (hball b).choose_spec.1
  have hrad_sub : ∀ b, Metric.ball ((ref b).chart b) (rad b) ⊆ (ref b).chart.target :=
    fun b => (hball b).choose_spec.2
  let η : ∀ (lc : LocalCircularChart S c1.B_reg c1.proj), Plane → Fin 2 → ℝ :=
    fun lc z a => chartSign lc * WeylMap.hodgeStar lc.q (fun u => yB S c1 (lc.chart.symm u)) z a
  have hη_sm : ∀ lc a, ContDiffOn ℝ ∞ (fun z => η lc z a) lc.chart.target :=
    fun lc a => contDiffOn_const.mul (hodgeStar_yB_smooth S c1 lc a)
  have hη_closed : ∀ lc, ∀ z ∈ lc.chart.target,
      WeylMap.partialP 0 (fun w => η lc w 1) z = WeylMap.partialP 1 (fun w => η lc w 0) z := by
    intro lc z hz
    have hd0 : DifferentiableAt ℝ (fun w => WeylMap.hodgeStar lc.q (fun u => yB S c1 (lc.chart.symm u)) w 1) z :=
      ((hodgeStar_yB_smooth S c1 lc 1).contDiffAt (lc.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ (fun w => WeylMap.hodgeStar lc.q (fun u => yB S c1 (lc.chart.symm u)) w 0) z :=
      ((hodgeStar_yB_smooth S c1 lc 0).contDiffAt (lc.chart.open_target.mem_nhds hz)).differentiableAt (by simp)
    simp only [η]
    rw [WeylMap.partialP_const_mul 0 (chartSign lc) hd0,
        WeylMap.partialP_const_mul 1 (chartSign lc) hd1]
    congr 1
    exact WeylMap.closed_hodgeStar_of_harmonic lc.q (fun u => yB S c1 (lc.chart.symm u)) z
      (lc.q_pos z hz).det_pos (localCircularChart_harmonic_yB S c1 lc hz)
  -- Local neighborhoods `V b` and local primitives `loc b`
  let V : c1.B_reg → Set c1.B_reg := fun b =>
    (ref b).chart.source ∩ (ref b).chart ⁻¹' Metric.ball ((ref b).chart b) (rad b)
  have hV_open : ∀ b, IsOpen (V b) := fun b =>
    (ref b).chart.continuousOn.isOpen_inter_preimage (ref b).chart.open_source Metric.isOpen_ball
  have hV_mem : ∀ b, b ∈ V b := fun b => ⟨href_mem b, Metric.mem_ball_self (hrad_pos b)⟩
  let locPlane : c1.B_reg → Plane → ℝ := fun b =>
    Bridges.radialPrimitive (η (ref b)) ((ref b).chart b)
  let loc : c1.B_reg → c1.B_reg → ℝ := fun b u => locPlane b ((ref b).chart u)
  have hloc_zero : ∀ b, loc b b = 0 := fun b => Bridges.radialPrimitive_self _ _
  have hlocPlane_deriv : ∀ b, ∀ z ∈ Metric.ball ((ref b).chart b) (rad b),
      HasFDerivAt (locPlane b) (Bridges.planeCovector (η (ref b) z)) z := by
    intro b z hz
    refine Bridges.hasFDerivAt_radialPrimitive_starShaped Metric.isOpen_ball ?_
      (fun a => ((hη_sm (ref b) a).mono (hrad_sub b)).of_le (by simp))
      (fun w hw => hη_closed (ref b) w (hrad_sub b hw)) z hz
    intro w hw t ht
    have heq : (ref b).chart b + t • (w - (ref b).chart b) =
        (1 - t) • (ref b).chart b + t • w := by ext <;> simp <;> ring
    rw [heq]
    exact convex_ball _ _ (Metric.mem_ball_self (hrad_pos b)) hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
  -- Helper: comparing derivatives of `locPlane b₁` and `locPlane b₂ ∘ φ₂₁` on overlaps
  have hcocycle : ∀ b₁ b₂ u, u ∈ V b₁ → u ∈ V b₂ →
      ∃ W : Set c1.B_reg, IsOpen W ∧ u ∈ W ∧ W ⊆ V b₁ ∩ V b₂ ∧
        ∀ v ∈ W, loc b₁ v - loc b₁ u = loc b₂ v - loc b₂ u := by
    intro b₁ b₂ u hu₁ hu₂
    let lc₁ := ref b₁
    let lc₂ := ref b₂
    let U_plane : Set Plane := lc₁.chart.target ∩ lc₁.chart.symm ⁻¹' (V b₁ ∩ V b₂)
    have hU_open : IsOpen U_plane :=
      lc₁.chart.continuousOn_symm.isOpen_inter_preimage lc₁.chart.open_target
        ((hV_open b₁).inter (hV_open b₂))
    have hu_plane : lc₁.chart u ∈ U_plane := by
      refine ⟨lc₁.chart.map_source hu₁.1, ?_⟩
      change lc₁.chart.symm (lc₁.chart u) ∈ V b₁ ∩ V b₂
      rw [lc₁.chart.left_inv hu₁.1]
      exact ⟨hu₁, hu₂⟩
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hU_open (lc₁.chart u) hu_plane
    let W : Set c1.B_reg := lc₁.chart.source ∩ lc₁.chart ⁻¹' Metric.ball (lc₁.chart u) ε
    have hW_open : IsOpen W :=
      lc₁.chart.continuousOn.isOpen_inter_preimage lc₁.chart.open_source Metric.isOpen_ball
    have huW : u ∈ W := ⟨hu₁.1, Metric.mem_ball_self hε⟩
    have hW_sub : W ⊆ V b₁ ∩ V b₂ := by
      intro v hv
      have h1 := (hball_sub hv.2).2
      change lc₁.chart.symm (lc₁.chart v) ∈ V b₁ ∩ V b₂ at h1
      rwa [lc₁.chart.left_inv hv.1] at h1
    refine ⟨W, hW_open, huW, hW_sub, fun v hv => ?_⟩
    -- Compare `f₁ z := locPlane b₁ z` and `f₂ z := locPlane b₂ (lc₂.chart (lc₁.chart.symm z))`
    -- on the convex ball `Metric.ball (lc₁.chart u) ε`!
    let φ : Plane → Plane := fun z => lc₂.chart (lc₁.chart.symm z)
    let f₁ : Plane → ℝ := locPlane b₁
    let f₂ : Plane → ℝ := fun z => locPlane b₂ (φ z)
    have hder_eq : ∀ z ∈ Metric.ball (lc₁.chart u) ε,
        HasFDerivAt f₁ (Bridges.planeCovector (η lc₁ z)) z ∧
        HasFDerivAt f₂ (Bridges.planeCovector (η lc₁ z)) z := by
      intro z hz
      have hmemV : lc₁.chart.symm z ∈ V b₁ ∩ V b₂ := (hball_sub hz).2
      have hz₁ : z ∈ lc₁.chart.target := (hball_sub hz).1
      have hz_b₁ : z ∈ Metric.ball (lc₁.chart b₁) (rad b₁) := by
        have := hmemV.1.2
        change lc₁.chart (lc₁.chart.symm z) ∈ Metric.ball (lc₁.chart b₁) (rad b₁) at this
        rwa [lc₁.chart.right_inv hz₁] at this
      have hφz_b₂ : φ z ∈ Metric.ball (lc₂.chart b₂) (rad b₂) := hmemV.2.2
      have hder₁ : HasFDerivAt f₁ (Bridges.planeCovector (η lc₁ z)) z := hlocPlane_deriv b₁ z hz_b₁
      have hder₂_outer : HasFDerivAt (locPlane b₂) (Bridges.planeCovector (η lc₂ (φ z))) (φ z) :=
        hlocPlane_deriv b₂ (φ z) hφz_b₂
      have hφ_diff : DifferentiableAt ℝ φ z := by
        have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ z :=
          (contMDiffAt_of_mem_maximalAtlas lc₂.chart_mem hmemV.2.1).comp z
            (contMDiffAt_symm_of_mem_maximalAtlas lc₁.chart_mem hz₁)
        exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
      have hder₂_raw : HasFDerivAt f₂ ((Bridges.planeCovector (η lc₂ (φ z))).comp (fderiv ℝ φ z)) z :=
        hder₂_outer.comp z hφ_diff.hasFDerivAt
      -- Show the covectors agree via `hodgeStar_comp_diffeo` + `hsign_overlap`!
      have hcov_eq : (Bridges.planeCovector (η lc₂ (φ z))).comp (fderiv ℝ φ z) =
          Bridges.planeCovector (η lc₁ z) := by
        obtain ⟨hmet, hdet⟩ := localCircularChart_overlap_metric S c1 lc₂ lc₁ hz₁ hmemV.2.1
        have hy₂_diff : DifferentiableAt ℝ (fun w => yB S c1 (lc₂.chart.symm w)) (φ z) :=
          ((yB_comp_chart_symm_smooth S c1 lc₂).contDiffAt
            (lc₂.chart.open_target.mem_nhds (lc₂.chart.map_source hmemV.2.1))).differentiableAt (by simp)
        have hy_eq : (fun w => yB S c1 (lc₁.chart.symm w)) =ᶠ[𝓝 z]
            (fun w => yB S c1 (lc₂.chart.symm (φ w))) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
          have hw2 := (hball_sub hw).2.2.1
          simp only [φ, lc₂.chart.left_inv hw2]
        have hhs := hodgeStar_comp_diffeo (lc₂.q_pos (φ z) (lc₂.chart.map_source hmemV.2.1))
          hmet hdet hφ_diff hy₂_diff hy_eq
        have hsgn := hsign_overlap lc₂ lc₁ z hz₁ hmemV.2.1
        apply ContinuousLinearMap.ext
        rintro ⟨u₁, u₂⟩
        have hsplit : (u₁, u₂) = u₁ • planeBasis 0 + u₂ • planeBasis 1 := by
          ext <;> simp [planeBasis]
        rw [hsplit]
        simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul]
        have hterm : ∀ a : Fin 2,
            Bridges.planeCovector (η lc₂ (φ z)) (fderiv ℝ φ z (planeBasis a)) = η lc₁ z a := by
          intro a
          rw [fderiv_plane_eq_planeJac hφ_diff a, Bridges.planeCovector_apply]
          simp only [η, hsgn]
          have ha := hhs a
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] at ha
          rw [ha]
          split_ifs <;> ring
        rw [hterm 0, hterm 1]
        simp [Bridges.planeCovector_apply, planeBasis]
      rw [hcov_eq] at hder₂_raw
      exact ⟨hder₁, hder₂_raw⟩
    -- Apply 1D MVT along the segment from `lc₁.chart u` to `lc₁.chart v` in the convex ball
    let z₁ := lc₁.chart u
    let z₂ := lc₁.chart v
    let h : ℝ → ℝ := fun t => f₁ (z₁ + t • (z₂ - z₁)) - f₂ (z₁ + t • (z₂ - z₁))
    have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h 0 t := by
      intro t ht
      have hpt : z₁ + t • (z₂ - z₁) ∈ Metric.ball z₁ ε := by
        have heq : z₁ + t • (z₂ - z₁) = (1 - t) • z₁ + t • z₂ := by ext <;> simp <;> ring
        rw [heq]
        exact convex_ball z₁ ε (Metric.mem_ball_self hε) hv.2 (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hseg : HasDerivAt (fun s : ℝ => z₁ + s • (z₂ - z₁)) (z₂ - z₁) t := by
        simpa using ((hasDerivAt_id' t).smul_const (z₂ - z₁)).const_add z₁
      have ⟨h1, h2⟩ := hder_eq _ hpt
      have h1' := h1.comp_hasDerivAt t hseg
      have h2' := h2.comp_hasDerivAt t hseg
      have h12 := h1'.fun_sub h2'
      rw [sub_self] at h12
      exact h12
    have hval : h 1 = h 0 := by
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h zero_lt_one
        (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hh_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      have hc0 : deriv h c = 0 := (hh_deriv c ⟨hc.1.le, hc.2.le⟩).deriv
      rw [hc0] at hslope
      linarith
    simp only [h, one_smul, add_sub_cancel, zero_smul, add_zero, f₁, f₂, φ, z₁, z₂,
      lc₁.chart.left_inv hu₁.1, lc₁.chart.left_inv hv.1] at hval
    change locPlane b₁ (lc₁.chart v) - locPlane b₁ (lc₁.chart u) =
      locPlane b₂ (lc₂.chart v) - locPlane b₂ (lc₂.chart u)
    linarith
  -- Apply the unified flat-cover cocycle lifting theorem!
  obtain ⟨xB, hxB_loc⟩ := exists_global_primitive_of_local_cocycle V hV_open hV_mem loc hloc_zero hcocycle
  -- Prove the Hodge-star equation on EVERY `LocalCircularChart lc` and smoothness of `xB`
  have hxB_hodge : ∀ (lc : LocalCircularChart S c1.B_reg c1.proj) (z : Plane), z ∈ lc.chart.target →
      HasFDerivAt (fun u => xB (lc.chart.symm u)) (Bridges.planeCovector (η lc z)) z := by
    intro lc z hz
    let b := lc.chart.symm z
    have hb_lc : b ∈ lc.chart.source := lc.chart.map_target hz
    obtain ⟨W, hW_open, hbW, hW_sub, hW_eq⟩ := hxB_loc b
    let φ : Plane → Plane := fun u => (ref b).chart (lc.chart.symm u)
    have hagree : (fun u => xB (lc.chart.symm u)) =ᶠ[𝓝 z] (fun u => xB b + locPlane b (φ u)) := by
      have hopen : IsOpen (lc.chart.target ∩ lc.chart.symm ⁻¹' W) :=
        lc.chart.continuousOn_symm.isOpen_inter_preimage lc.chart.open_target hW_open
      filter_upwards [hopen.mem_nhds ⟨hz, hbW⟩] with u hu
      exact hW_eq (lc.chart.symm u) hu.2
    have hφz : φ z = (ref b).chart b := rfl
    have hder_outer : HasFDerivAt (locPlane b) (Bridges.planeCovector (η (ref b) (φ z))) (φ z) := by
      rw [hφz]; exact hlocPlane_deriv b _ (Metric.mem_ball_self (hrad_pos b))
    have hφ_diff : DifferentiableAt ℝ φ z := by
      have h1 : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ φ z :=
        (contMDiffAt_of_mem_maximalAtlas (ref b).chart_mem (href_mem b)).comp z
          (contMDiffAt_symm_of_mem_maximalAtlas lc.chart_mem hz)
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    have hder_comp : HasFDerivAt (fun u => xB b + locPlane b (φ u))
        ((Bridges.planeCovector (η (ref b) (φ z))).comp (fderiv ℝ φ z)) z :=
      (hder_outer.comp z hφ_diff.hasFDerivAt).const_add (xB b)
    have hcov_eq : (Bridges.planeCovector (η (ref b) (φ z))).comp (fderiv ℝ φ z) =
        Bridges.planeCovector (η lc z) := by
      obtain ⟨hmet, hdet⟩ := localCircularChart_overlap_metric S c1 (ref b) lc hz (href_mem b)
      have hy_ref_diff : DifferentiableAt ℝ (fun w => yB S c1 ((ref b).chart.symm w)) (φ z) :=
        ((yB_comp_chart_symm_smooth S c1 (ref b)).contDiffAt
          ((ref b).chart.open_target.mem_nhds ((ref b).chart.map_source (href_mem b)))).differentiableAt (by simp)
      have hy_eq : (fun w => yB S c1 (lc.chart.symm w)) =ᶠ[𝓝 z]
          (fun w => yB S c1 ((ref b).chart.symm (φ w))) := by
        have hopen : IsOpen (lc.chart.target ∩ lc.chart.symm ⁻¹' (ref b).chart.source) :=
          lc.chart.continuousOn_symm.isOpen_inter_preimage lc.chart.open_target (ref b).chart.open_source
        filter_upwards [hopen.mem_nhds ⟨hz, href_mem b⟩] with w hw
        simp only [φ, (ref b).chart.left_inv hw.2]
      have hhs := hodgeStar_comp_diffeo ((ref b).q_pos (φ z) ((ref b).chart.map_source (href_mem b)))
        hmet hdet hφ_diff hy_ref_diff hy_eq
      have hsgn := hsign_overlap (ref b) lc z hz (href_mem b)
      apply ContinuousLinearMap.ext
      rintro ⟨u₁, u₂⟩
      have hsplit : (u₁, u₂) = u₁ • planeBasis 0 + u₂ • planeBasis 1 := by
        ext <;> simp [planeBasis]
      rw [hsplit]
      simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul]
      have hterm : ∀ a : Fin 2,
          Bridges.planeCovector (η (ref b) (φ z)) (fderiv ℝ φ z (planeBasis a)) = η lc z a := by
        intro a
        rw [fderiv_plane_eq_planeJac hφ_diff a, Bridges.planeCovector_apply]
        simp only [η, hsgn]
        have ha := hhs a
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] at ha
        rw [ha]
        split_ifs <;> ring
      rw [hterm 0, hterm 1]
      simp [Bridges.planeCovector_apply, planeBasis]
    rw [hcov_eq] at hder_comp
    exact hder_comp.congr_of_eventuallyEq hagree
  have hxB_sm : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ xB := by
    intro b
    let lc := ref b
    have hb : b ∈ lc.chart.source := href_mem b
    have hcd : ContDiffOn ℝ ∞ (fun u => xB (lc.chart.symm u)) lc.chart.target :=
      Bridges.contDiffOn_infty_of_hasFDerivAt_planeCovector lc.chart.open_target
        (hxB_hodge lc) (hη_sm lc)
    have hcomp : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞
        ((fun u => xB (lc.chart.symm u)) ∘ lc.chart) b :=
      (contMDiffAt_iff_contDiffAt.mpr
        (hcd.contDiffAt (lc.chart.open_target.mem_nhds (lc.chart.map_source hb)))).comp b
        (contMDiffAt_of_mem_maximalAtlas lc.chart_mem hb)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [lc.chart.open_source.mem_nhds hb] with u hu
    simp [lc.chart.left_inv hu]
  refine ⟨xB, chartSign, hxB_sm, hsign_pm, fun lc z hz a => ?_⟩
  exact Bridges.partialP_of_hasFDerivAt_planeCovector (hxB_hodge lc z hz) a

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
