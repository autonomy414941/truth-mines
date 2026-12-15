import TruthMines.TutteFiveFlowConjecture.MinimalZeroKempeSep
import TruthMines.TutteFiveFlowConjecture.CubicHubClawFiveFlow

/-!
# Unconditional Three-Arm Decomposition of Minimal `K_{1,3}` Hub-Claw Circulations at `r_f(G) = 3`

Combines universal shared-vertex minimal-zero Kempe non-connectivity
(`not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal`) with iterative leaf partner-color
alignment to prove that on *any* loopless cubic multigraph `G`:

1. `not_mem_kempeComp_hubClaw_leaves_of_minimal`:
   in any minimal Klein-four circulation `φ` (`(zeroEdges φ).card = flowResistance G`) with a
   `K_{1,3}` hub-claw zero configuration `IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃`, **no two leaves
   ever lie in the same `(a, b)`-Kempe component** for any distinct nonzero colors `a ≠ b`
   (closing a `2`-color trail through two zero spokes at `h` would erase *both* spokes, violating
   minimality). Thus the leaf-to-leaf Kempe-join branch is universally impossible at minimal
   flow resistance (`r_f(G) = 3`).
2. `hubClaw_minimal_align_three_leaves` & `hubClaw_minimal_three_disjoint_monochromatic_arms`:
   for *every* choice of distinct nonzero colors `a ≠ cStar` (with `b = a + cStar`), Kempe
   component swaps align all three leaves `u₁, u₂, u₃` to partner color `a` while preserving
   `zeroEdges φ' = incidentEdges G h`, decomposing `G` around `h` into **three pairwise disjoint
   cycle-bearing `(a, cStar)`-Kempe arms `K₁, K₂, K₃`** (`u_i ∈ K_i`, `h ∉ K_i`), each of odd
   vertex and cut cardinality with `cutEdges G K_i ∩ zeroEdges φ' = {e_i}` and
   `cutEdges G K_i \ {e_i} ⊆ colorEdges φ' b` (all three arms sharing the single boundary color `b`).
3. `flowResistance_three_cubic_threeSevenCutArms_or_threeMatching`:
   on every cyclically `6`-edge-connected loopless cubic graph with `flowResistance G = 3`, every
   minimal integer `4`-flow `f` (`(zeroEdges f).card = 3`) is *either* a `K_{1,3}` hub-claw
   (`weakOddness G ≤ 4`) decomposing into **three pairwise disjoint `≥ 7`-cut monochromatic
   cyclic arms**, *or* a `3 K_2` matching (`|V(Z(f))| = 6`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma kleinSwap_self_left_claw :
    ∀ p q : ZMod 2 × ZMod 2, kleinSwap p q p = q := by
  decide

private lemma klein_third_nonzero_claw :
    ∀ a cStar : ZMod 2 × ZMod 2,
      a ≠ 0 → cStar ≠ 0 → a ≠ cStar →
      a + cStar ≠ 0 ∧ a + cStar ≠ a ∧ a + cStar ≠ cStar := by
  decide

/-- **Universal Hub-Claw Minimal-Zero Leaf Separation**:
in any minimal Klein-four circulation `φ` (`(zeroEdges φ).card = flowResistance G`) forming a
hub-claw `IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃`, no two distinct leaves lie in the same
`(a, b)`-Kempe component for any distinct nonzero colors `a ≠ b`. -/
theorem not_mem_kempeComp_hubClaw_leaves_of_minimal
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {h : V} {e₁ e₂ e₃ : E} {u₁ u₂ u₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃)
    {a b : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    u₂ ∉ compOf G (kempeEdges φ a b) u₁ ∧
    u₃ ∉ compOf G (kempeEdges φ a b) u₁ ∧
    u₁ ∉ compOf G (kempeEdges φ a b) u₂ ∧
    u₃ ∉ compOf G (kempeEdges φ a b) u₂ ∧
    u₁ ∉ compOf G (kempeEdges φ a b) u₃ ∧
    u₂ ∉ compOf G (kempeEdges φ a b) u₃ := by
  have he₁ : e₁ ∈ zeroEdges φ := by rw [hc.zero_eq, hc.inc_h]; simp
  have he₂ : e₂ ∈ zeroEdges φ := by rw [hc.zero_eq, hc.inc_h]; simp
  have he₃ : e₃ ∈ zeroEdges φ := by rw [hc.zero_eq, hc.inc_h]; simp
  exact ⟨
    not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal hφ hmin he₁ he₂ hc.ne12_e hc.ep1 hc.ep2 ha hb hab,
    not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal hφ hmin he₁ he₃ hc.ne13_e hc.ep1 hc.ep3 ha hb hab,
    not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal hφ hmin he₂ he₁ hc.ne12_e.symm hc.ep2 hc.ep1 ha hb hab,
    not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal hφ hmin he₂ he₃ hc.ne23_e hc.ep2 hc.ep3 ha hb hab,
    not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal hφ hmin he₃ he₁ hc.ne13_e.symm hc.ep3 hc.ep1 ha hb hab,
    not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal hφ hmin he₃ he₂ hc.ne23_e.symm hc.ep3 hc.ep2 ha hb hab⟩

/-- Helper aligning the first hub leaf `x` to target partner color `a ≠ 0` while preserving
minimality, the hub-claw zero set, and any partner-color predicates at `y` and `z`. -/
private lemma hubClaw_minimal_align_first_leaf
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {h : V} {ex ey ez : E} {x y z : V}
    (hc : IsHubClawZero G φ h ex ey ez x y z)
    {a : ZMod 2 × ZMod 2} (ha : a ≠ 0) :
    ∃ φ' : E → ZMod 2 × ZMod 2,
      IsCirculation G φ' ∧
      zeroEdges φ' = zeroEdges φ ∧
      IsHubClawZero G φ' h ex ey ez x y z ∧
      HasPartnerColor G φ' x a ∧
      (∀ cy : ZMod 2 × ZMod 2, HasPartnerColor G φ y cy → HasPartnerColor G φ' y cy) ∧
      (∀ cz : ZMod 2 × ZMod 2, HasPartnerColor G φ z cz → HasPartnerColor G φ' z cz) := by
  rcases hc.inter_zeroEdges_leaves hcubic.1 with ⟨hzx, _, _⟩
  rcases exists_hasPartnerColor_of_zeroDeg_eq_one hcubic hφ (by rw [hzx]; simp) with ⟨cx, hcx, _⟩
  by_cases hcxa : cx = a
  · exact ⟨φ, hφ, rfl, hc, hcxa ▸ hcx, fun _ hy => hy, fun _ hz => hz⟩
  · let φ' := kempeSwapComponent G φ cx a x
    have hφ' : IsCirculation G φ' := isCirculation_kempeSwapComponent hφ hcx.1 ha x
    have hZ' : zeroEdges φ' = zeroEdges φ := zeroEdges_kempeSwapComponent G φ hcx.1 ha x
    have hsep := not_mem_kempeComp_hubClaw_leaves_of_minimal hφ hmin hc hcx.1 ha hcxa
    have hx' : HasPartnerColor G φ' x a := by
      have hm := hasPartnerColor_kempeSwapComponent_mem hcx.1 ha
        (mem_compOf_self G (kempeEdges φ cx a) x) hcx
      rwa [kleinSwap_self_left_claw cx a] at hm
    refine ⟨φ', hφ', hZ', { hc with zero_eq := hZ'.trans hc.zero_eq }, hx', ?_, ?_⟩
    · intro cy hy
      exact hasPartnerColor_kempeSwapComponent_notMem cx a hsep.1 hy
    · intro cz hz
      exact hasPartnerColor_kempeSwapComponent_notMem cx a hsep.2.1 hz

/-- **Three-Leaf Partner-Color Alignment Theorem**:
for any minimal hub-claw Klein-four circulation `φ` (`(zeroEdges φ).card = flowResistance G`) and
any target nonzero color `a ≠ 0`, up to three Kempe component swaps produce a minimal hub-claw
Klein-four circulation `φ'` (`zeroEdges φ' = zeroEdges φ`) in which all three leaves `u₁, u₂, u₃`
have partner color `a`. -/
theorem hubClaw_minimal_align_three_leaves
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G)
    {h : V} {e₁ e₂ e₃ : E} {u₁ u₂ u₃ : V}
    (hc : IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃)
    {a : ZMod 2 × ZMod 2} (ha : a ≠ 0) :
    ∃ φ' : E → ZMod 2 × ZMod 2,
      IsCirculation G φ' ∧
      zeroEdges φ' = zeroEdges φ ∧
      IsHubClawZero G φ' h e₁ e₂ e₃ u₁ u₂ u₃ ∧
      HasPartnerColor G φ' u₁ a ∧
      HasPartnerColor G φ' u₂ a ∧
      HasPartnerColor G φ' u₃ a := by
  rcases hubClaw_minimal_align_first_leaf hcubic hφ hmin hc ha with
    ⟨φ₁, hφ₁, hZ₁, hc₁, hu₁_1, _, _⟩
  have hmin₁ : (zeroEdges φ₁).card = flowResistance G := by rw [hZ₁]; exact hmin
  rcases hubClaw_minimal_align_first_leaf hcubic hφ₁ hmin₁ hc₁.swap12 ha with
    ⟨φ₂, hφ₂, hZ₂, hc₂_sw, hu₂_2, hkeep₁_2, _⟩
  have hu₁_2 : HasPartnerColor G φ₂ u₁ a := hkeep₁_2 a hu₁_1
  have hmin₂ : (zeroEdges φ₂).card = flowResistance G := by rw [hZ₂]; exact hmin₁
  have hc₂_321 : IsHubClawZero G φ₂ h e₃ e₂ e₁ u₃ u₂ u₁ := hc₂_sw.swap23.swap12
  rcases hubClaw_minimal_align_first_leaf hcubic hφ₂ hmin₂ hc₂_321 ha with
    ⟨φ₃, hφ₃, hZ₃, hc₃_321, hu₃_3, hkeep₂_3, hkeep₁_3⟩
  have hc₃ : IsHubClawZero G φ₃ h e₁ e₂ e₃ u₁ u₂ u₃ := hc₃_321.swap12.swap23.swap12
  exact ⟨φ₃, hφ₃, hZ₃.trans (hZ₂.trans hZ₁), hc₃,
    hkeep₁_3 a hu₁_2, hkeep₂_3 a hu₂_2, hu₃_3⟩

/-- Structure bundling all topological, parity, cycle, and monochromatic cut properties of a
single isolated `(a, cStar)`-Kempe hub-claw arm around spoke `(e, u)` centered at hub `h`. -/
structure IsMonochromaticHubArm {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (φ : E → ZMod 2 × ZMod 2)
    (a cStar b : ZMod 2 × ZMod 2) (h : V) (e : E) (u : V) : Prop where
  spoke_mem : e ∈ incidentEdges G h
  spoke_endpoints : ({G.src e, G.dst e} : Finset V) = {h, u}
  hub_notMem : h ∉ compOf G (kempeEdges φ a cStar) u
  contains_cycle : ContainsCycleIn G (compOf G (kempeEdges φ a cStar) u)
  odd_card : Odd (compOf G (kempeEdges φ a cStar) u).card
  odd_cut : Odd (cutEdges G (compOf G (kempeEdges φ a cStar) u)).card
  spoke_in_cut : e ∈ cutEdges G (compOf G (kempeEdges φ a cStar) u)
  cut_inter_zero : cutEdges G (compOf G (kempeEdges φ a cStar) u) ∩ zeroEdges φ = {e}
  cut_sdiff_mono : cutEdges G (compOf G (kempeEdges φ a cStar) u) \ {e} ⊆ colorEdges φ b

private lemma isMonochromaticHubArm_of_isolated
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {h : V} {ex ey ez : E} {x y z : V}
    (hc : IsHubClawZero G φ h ex ey ez x y z)
    {a cStar : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar)
    (hx_col : HasPartnerColor G φ x a)
    (hy_not : y ∉ compOf G (kempeEdges φ a cStar) x)
    (hz_not : z ∉ compOf G (kempeEdges φ a cStar) x) :
    IsMonochromaticHubArm G φ a cStar (a + cStar) h ex x := by
  rcases isolated_hubClaw_arm_properties hcubic hφ hc ha hcs hacs hx_col hy_not hz_not with
    ⟨hh_not, hcyc, hoddK, hoddCut, hex_cut, hmono⟩
  have hex_inc : ex ∈ incidentEdges G h := by rw [hc.inc_h]; simp
  have hex_zero : ex ∈ zeroEdges φ := by rw [hc.zero_eq]; exact hex_inc
  have hb0 : a + cStar ≠ 0 := (klein_third_nonzero_claw a cStar ha hcs hacs).1
  have hcut_zero : cutEdges G (compOf G (kempeEdges φ a cStar) x) ∩ zeroEdges φ = {ex} := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨he_cut, he_Z⟩
      by_contra hne
      have he_b : e ∈ colorEdges φ (a + cStar) :=
        hmono (Finset.mem_sdiff.mpr ⟨he_cut, Finset.notMem_singleton.mpr hne⟩)
      exact hb0 ((Finset.mem_filter.mp he_b).2.symm.trans (Finset.mem_filter.mp he_Z).2)
    · rintro rfl
      exact ⟨hex_cut, hex_zero⟩
  exact {
    spoke_mem := hex_inc
    spoke_endpoints := hc.ep1
    hub_notMem := hh_not
    contains_cycle := hcyc
    odd_card := hoddK
    odd_cut := hoddCut
    spoke_in_cut := hex_cut
    cut_inter_zero := hcut_zero
    cut_sdiff_mono := hmono
  }

/-- **Unconditional Three-Arm Decomposition of Minimal Hub-Claw Circulations**:
for every loopless cubic multigraph `G`, every minimal Klein-four circulation `φ`
(`(zeroEdges φ).card = flowResistance G`) centered at a `4`-vertex hub-claw `h`
(`zeroEdges φ = incidentEdges G h`), and every pair of distinct nonzero colors `a ≠ cStar`
(with `b = a + cStar`), Kempe switching produces a minimal Klein-four circulation `φ'`
(`zeroEdges φ' = incidentEdges G h`) decomposing `G` around `h` into **three pairwise disjoint
monochromatic cycle-bearing arms** `K₁, K₂, K₃` along the three spokes `(e₁, u₁), (e₂, u₂), (e₃, u₃)`. -/
theorem hubClaw_minimal_three_disjoint_monochromatic_arms
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmin : (zeroEdges φ).card = flowResistance G) {h : V}
    (hZ : zeroEdges φ = incidentEdges G h)
    (hD4 : (edgeEndpoints G (zeroEdges φ)).card = 4)
    {a cStar : ZMod 2 × ZMod 2} (ha : a ≠ 0) (hcs : cStar ≠ 0) (hacs : a ≠ cStar) :
    ∃ (φ' : E → ZMod 2 × ZMod 2) (e₁ e₂ e₃ : E) (u₁ u₂ u₃ : V),
      IsCirculation G φ' ∧
      zeroEdges φ' = incidentEdges G h ∧
      IsHubClawZero G φ' h e₁ e₂ e₃ u₁ u₂ u₃ ∧
      Disjoint (compOf G (kempeEdges φ' a cStar) u₁) (compOf G (kempeEdges φ' a cStar) u₂) ∧
      Disjoint (compOf G (kempeEdges φ' a cStar) u₁) (compOf G (kempeEdges φ' a cStar) u₃) ∧
      Disjoint (compOf G (kempeEdges φ' a cStar) u₂) (compOf G (kempeEdges φ' a cStar) u₃) ∧
      IsMonochromaticHubArm G φ' a cStar (a + cStar) h e₁ u₁ ∧
      IsMonochromaticHubArm G φ' a cStar (a + cStar) h e₂ u₂ ∧
      IsMonochromaticHubArm G φ' a cStar (a + cStar) h e₃ u₃ := by
  rcases exists_isHubClawZero_of_zeroEdges_eq_incidentEdges hcubic hZ hD4 with
    ⟨e₁, e₂, e₃, u₁, u₂, u₃, hc⟩
  rcases hubClaw_minimal_align_three_leaves hcubic hφ hmin hc ha with
    ⟨φ', hφ', hZ', hc', hu₁, hu₂, hu₃⟩
  have hmin' : (zeroEdges φ').card = flowResistance G := by rw [hZ']; exact hmin
  rcases not_mem_kempeComp_hubClaw_leaves_of_minimal hφ' hmin' hc' ha hcs hacs with
    ⟨h21, h31, h12, h32, h13, h23⟩
  let H := kempeEdges φ' a cStar
  have hdisj_of_notMem : ∀ {x y : V}, y ∉ compOf G H x → Disjoint (compOf G H x) (compOf G H y) := by
    intro x y hy_not
    rw [Finset.disjoint_left]
    intro v hvx hvy
    apply hy_not
    rw [← compOf_eq_of_mem G H hvx, compOf_eq_of_mem G H hvy]
    exact mem_compOf_self G H y
  exact ⟨φ', e₁, e₂, e₃, u₁, u₂, u₃, hφ', hZ'.trans hZ, hc',
    hdisj_of_notMem h21, hdisj_of_notMem h31, hdisj_of_notMem h32,
    isMonochromaticHubArm_of_isolated hcubic hφ' hc' ha hcs hacs hu₁ h21 h31,
    isMonochromaticHubArm_of_isolated hcubic hφ' hc'.swap12 ha hcs hacs hu₂ h12 h32,
    isMonochromaticHubArm_of_isolated hcubic hφ' hc'.swap23.swap12 ha hcs hacs hu₃ h13 h23⟩

/-- **Sharp Cyclically `6`-Edge-Connected Cubic `r_f(G) = 3` Dichotomy (Three `≥ 7`-Cut Hub Arms vs. `3 K_2` Matching)**:
on every cyclically `6`-edge-connected loopless cubic multigraph `G` with `flowResistance G = 3`,
every minimal integer `4`-flow `f` (`(zeroEdges f).card = 3`) satisfies *either*:
1. **Hub-claw three-arm structure (`weakOddness G ≤ 4`)**: `zeroEdges f = incidentEdges G h`
   lifts via Kempe switching to a minimal Klein-four circulation `φ'` (`zeroEdges φ' = incidentEdges G h`)
   whose three spoke leaves `u₁, u₂, u₃` form **three pairwise disjoint cycle-bearing arms**
   `K₁, K₂, K₃` avoiding `h`, each satisfying `IsMonochromaticHubArm` with the *same* boundary
   color `b = (1, 1)` (`a = (1, 0), cStar = (0, 1)`), odd cut cardinality `≥ 7`, and `≥ 6`
   parallel color-`b` cut edges; *or*
2. **`3 K_2` matching structure**: `Z(f)` is a `3`-edge matching (`|V(Z(f))| = |oddZeroVerts G f| = 6`). -/
theorem flowResistance_three_cubic_threeSevenCutArms_or_threeMatching
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6) (hrf3 : flowResistance G = 3)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hZ3 : (zeroEdges f).card = 3) :
    (weakOddness G ≤ 4 ∧
      ∃ (h : V) (φ' : E → ZMod 2 × ZMod 2) (e₁ e₂ e₃ : E) (u₁ u₂ u₃ : V),
        let a : ZMod 2 × ZMod 2 := (1, 0)
        let cStar : ZMod 2 × ZMod 2 := (0, 1)
        let b : ZMod 2 × ZMod 2 := (1, 1)
        let K₁ := compOf G (kempeEdges φ' a cStar) u₁
        let K₂ := compOf G (kempeEdges φ' a cStar) u₂
        let K₃ := compOf G (kempeEdges φ' a cStar) u₃
        zeroEdges f = incidentEdges G h ∧
        IsCirculation G φ' ∧
        zeroEdges φ' = incidentEdges G h ∧
        IsHubClawZero G φ' h e₁ e₂ e₃ u₁ u₂ u₃ ∧
        Disjoint K₁ K₂ ∧ Disjoint K₁ K₃ ∧ Disjoint K₂ K₃ ∧
        IsMonochromaticHubArm G φ' a cStar b h e₁ u₁ ∧
        IsMonochromaticHubArm G φ' a cStar b h e₂ u₂ ∧
        IsMonochromaticHubArm G φ' a cStar b h e₃ u₃ ∧
        7 ≤ (cutEdges G K₁).card ∧ 6 ≤ (cutEdges G K₁ ∩ colorEdges φ' b).card ∧
        7 ≤ (cutEdges G K₂).card ∧ 6 ≤ (cutEdges G K₂ ∩ colorEdges φ' b).card ∧
        7 ≤ (cutEdges G K₃).card ∧ 6 ≤ (cutEdges G K₃ ∩ colorEdges φ' b).card) ∨
    ((∀ v : V, (incidentEdges G v ∩ zeroEdges f).card ≤ 1) ∧
      (edgeEndpoints G (zeroEdges f)).card = 6 ∧
      (oddZeroVerts G f).card = 6) := by
  rcases cubic_flowResistance_three_zeroEdges_dichotomy hcubic hrf3 hf hZ3 with
    ⟨h, hZf_eq, hD4, _, hwo4⟩ | hmatch
  · left
    rcases (exists_intFourFlow_zeroSubset_iff_kleinFour G (zeroEdges f)).mp
        ⟨f, hf, Finset.Subset.refl _⟩ with ⟨φ, hφ, hZφ_sub⟩
    have hZφ_eq : zeroEdges φ = incidentEdges G h := by
      rw [← hZf_eq]
      apply Finset.eq_of_subset_of_card_le hZφ_sub
      have hge3 : 3 ≤ (zeroEdges φ).card := by
        rw [← hrf3]
        by_contra hlt
        have hrf_le : flowResistance G ≤ (zeroEdges φ).card :=
          (flowResistance_le_iff G _).mpr
            ((hasFlowResistanceLe_iff_kleinFourZerosLe G _).mpr ⟨φ, hφ, le_rfl⟩)
        omega
      omega
    have hmin_φ : (zeroEdges φ).card = flowResistance G := by
      rw [hZφ_eq, ← hZf_eq, hZ3, hrf3]
    have hD4_φ : (edgeEndpoints G (zeroEdges φ)).card = 4 := by
      rwa [hZφ_eq, ← hZf_eq]
    let a : ZMod 2 × ZMod 2 := (1, 0)
    let cStar : ZMod 2 × ZMod 2 := (0, 1)
    have ha : a ≠ 0 := by decide
    have hcs : cStar ≠ 0 := by decide
    have hacs : a ≠ cStar := by decide
    have hab_eq : a + cStar = ((1, 1) : ZMod 2 × ZMod 2) := by decide
    rcases hubClaw_minimal_three_disjoint_monochromatic_arms
        hcubic hφ hmin_φ hZφ_eq hD4_φ ha hcs hacs with
      ⟨φ', e₁, e₂, e₃, u₁, u₂, u₃, hφ', hZφ', hc', hd12, hd13, hd23, ha1, ha2, ha3⟩
    rw [hab_eq] at ha1 ha2 ha3
    let b : ZMod 2 × ZMod 2 := (1, 1)
    have harm_bounds : ∀ {e : E} {u : V} {Kother : Finset V},
        IsMonochromaticHubArm G φ' a cStar b h e u →
        Disjoint (compOf G (kempeEdges φ' a cStar) u) Kother →
        ContainsCycleIn G Kother →
        7 ≤ (cutEdges G (compOf G (kempeEdges φ' a cStar) u)).card ∧
        6 ≤ (cutEdges G (compOf G (kempeEdges φ' a cStar) u) ∩ colorEdges φ' b).card := by
      intro e u Kother harm hdisj hcyc_other
      set K := compOf G (kempeEdges φ' a cStar) u
      have hsub_compl : Kother ⊆ Finset.univ \ K := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_right.mp hdisj hv⟩
      have h6 : 6 ≤ (cutEdges G K).card :=
        hcyc6 K harm.contains_cycle (containsCycleIn_mono hsub_compl hcyc_other)
      have hodd : Odd (cutEdges G K).card := harm.odd_cut
      have h7 : 7 ≤ (cutEdges G K).card := by
        rcases hodd with ⟨m, hm⟩; omega
      have hb6 : 6 ≤ (cutEdges G K ∩ colorEdges φ' b).card := by
        have hsub : cutEdges G K \ {e} ⊆ cutEdges G K ∩ colorEdges φ' b :=
          Finset.subset_inter Finset.sdiff_subset harm.cut_sdiff_mono
        have hle := Finset.card_le_card hsub
        have hsdiff : (cutEdges G K \ {e}).card + 1 = (cutEdges G K).card := by
          rw [← Finset.erase_eq, Finset.card_erase_add_one harm.spoke_in_cut]
        omega
      exact ⟨h7, hb6⟩
    rcases harm_bounds ha1 hd12 ha2.contains_cycle with ⟨h7_1, hb6_1⟩
    rcases harm_bounds ha2 hd12.symm ha1.contains_cycle with ⟨h7_2, hb6_2⟩
    rcases harm_bounds ha3 hd13.symm ha1.contains_cycle with ⟨h7_3, hb6_3⟩
    exact ⟨hwo4, h, φ', e₁, e₂, e₃, u₁, u₂, u₃, hZf_eq, hφ', hZφ', hc',
      hd12, hd13, hd23, ha1, ha2, ha3, h7_1, hb6_1, h7_2, hb6_2, h7_3, hb6_3⟩
  · exact Or.inr hmatch

end TruthMines.TutteFiveFlowConjecture
