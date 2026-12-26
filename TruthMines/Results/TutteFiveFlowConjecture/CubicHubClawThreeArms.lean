module

public import TruthMines.Results.TutteFiveFlowConjecture.MinimalZeroKempeSep

/-!
# Aligning the three leaf colors

For a minimal Klein-four circulation whose zeros are the three edges at
one vertex, the opposite endpoints are distinct and pairwise separated
in every two-color subgraph. Switching components aligns their nonzero
colors without changing the zero set.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-- The three opposite endpoints are distinct. If two coincided, the
empty path between them would already be a forbidden Kempe join. -/
lemma exists_isHubClawZero_of_minimal
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} {h : V}
    (hφ : IsCirculation G φ) (hmin : (zeroEdges φ).card = flowResistance G)
    (hZ : zeroEdges φ = incidentEdges G h) :
    ∃ e₁ e₂ e₃ : E, ∃ u₁ u₂ u₃ : V, IsHubClawZero G φ h e₁ e₂ e₃ u₁ u₂ u₃ := by
  rcases hcubic.2 h with ⟨e₁, e₂, e₃, h12e, h13e, h23e, hinch0⟩
  have hinch : incidentEdges G h = ({e₁, e₂, e₃} : Finset E) := hinch0
  have hne : ∀ e ∈ incidentEdges G h, ∃ u : V, ({G.src e, G.dst e} : Finset V) = {h, u} := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with hdst | hsrc
    · exact ⟨G.src e, by rw [hdst, Finset.pair_comm]⟩
    · exact ⟨G.dst e, by rw [hsrc]⟩
  rcases hne e₁ (by rw [hinch]; simp) with ⟨u₁, hep1⟩
  rcases hne e₂ (by rw [hinch]; simp) with ⟨u₂, hep2⟩
  rcases hne e₃ (by rw [hinch]; simp) with ⟨u₃, hep3⟩
  have distinct {e f : E} {u v : V} (he : e ∈ zeroEdges φ) (hf : f ∈ zeroEdges φ)
      (hne : e ≠ f) (heu : ({G.src e, G.dst e} : Finset V) = {h, u})
      (hfv : ({G.src f, G.dst f} : Finset V) = {h, v}) : u ≠ v := by
    rintro rfl
    exact not_mem_kempeComp_of_sharedVertex_zeroEdges_of_minimal hφ hmin he hf hne heu hfv
      (a := (1, 0)) (b := (0, 1)) (by decide) (by decide) (by decide)
      (mem_compOf_self _ _ _)
  have he₁ : e₁ ∈ zeroEdges φ := by rw [hZ, hinch]; simp
  have he₂ : e₂ ∈ zeroEdges φ := by rw [hZ, hinch]; simp
  have he₃ : e₃ ∈ zeroEdges φ := by rw [hZ, hinch]; simp
  exact ⟨e₁, e₂, e₃, u₁, u₂, u₃, hZ, hinch, h12e, h13e, h23e,
    distinct he₁ he₂ h12e hep1 hep2, distinct he₁ he₃ h13e hep1 hep3,
    distinct he₂ he₃ h23e hep2 hep3, hep1, hep2, hep3⟩

private lemma kleinSwap_self_left_claw :
    ∀ p q : ZMod 2 × ZMod 2, kleinSwap p q p = q := by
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

end TruthMines.Results.TutteFiveFlowConjecture
