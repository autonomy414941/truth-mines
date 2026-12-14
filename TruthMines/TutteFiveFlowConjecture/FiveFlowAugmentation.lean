import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow
import TruthMines.TutteFiveFlowConjecture.BalancedValuation
import TruthMines.TutteFiveFlowConjecture.FlowResistanceBounds

/-!
# Residual Augmentation, Two-Color Kempe Cycle Covers, and Cut-Separated `5`-Flow Theorems

Extends the Eulerian sign-lifting, Hoffman–Bondy–Jaeger balanced-valuation, and Klein-four
circulation framework across both the `r_f(G) ≤ 1` regime and the arbitrary flow-resistance regime
`r_f(G) ≥ 3` (where `FlowResistanceSnarkFamily.lean` demonstrates that oddness `ω(G)` is unbounded):

1. **Asymmetric Sign-Aligned Residual Augmentation
   (`hasNowhereZeroIntFlow_five_of_signAlignedAugmentation`)**:
   given integer `{-1, 0, +1}`-circulations `ψ₁, ψ₂` and a residual integer circulation `g` taking
   nonzero values in `{±1, ±2, ±3, ±4}` on `ψ₁ = ψ₂ = 0`, values in `{0, ψ₂}` on `ψ₂ ≠ 0`, and
   bidirectional values in `{0, ψ₁, 2ψ₁, 3ψ₁, -2ψ₁, -3ψ₁, -4ψ₁}` on `ψ₂ = 0 ∧ ψ₁ ≠ 0`, the flow
   `F = ψ₁ + 2 * ψ₂ + g` is a nowhere-zero integer `5`-flow.
2. **Two-Color and Single-Color Kempe Cycle-Cover `5`-Flow Theorems
   (`hasNowhereZeroIntFlow_five_of_kleinFour_twoColorCycleCover`,
   `hasNowhereZeroIntFlow_five_of_kleinFour_singleColorCycleCover`)**:
   if `φ : E → ZMod 2 × ZMod 2` is any Klein-four circulation on `G` (of arbitrary flow resistance
   `r_f(G)` and arbitrary oddness `ω(G)`), `c₁ ≠ c₂` are two distinct nonzero colors, and
   `η₁, η₂ : E → ZMod 2` are `(ZMod 2)`-circulations jointly covering `zeroEdges φ` with
   `supp(η₁) ⊆ zeroEdges φ ∪ colorEdges φ c₁` and `supp(η₂) ⊆ zeroEdges φ ∪ colorEdges φ c₂`, then
   `F = 3 * ψ₁ + ψ₂ + γ₁ + 2 * γ₂` is a nowhere-zero integer `5`-flow (handling degree-`3` vertices
   of `zeroEdges φ` without any sign-alignment hypotheses).
3. **Zero-Set Cut-Separation `5`-Flow Theorem & Unconditional `r_f(G) ≤ 1` `5`-Flow Theorem
   (`hasNowhereZeroIntFlow_five_of_intFourFlow_cut_bound`,
   `hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_one`)**:
   via Hoffman–Bondy–Jaeger `[1, 4]` circulation duality, any finite multigraph admitting an integer
   `4`-flow `f` whose zero set `Z = zeroEdges f` satisfies `5 * |∂(S) ∩ Z| ≤ |∂(S)| + 3` on every
   cut `∂(S)` meeting `Z` admits a nowhere-zero integer `5`-flow. In particular, *every* finite
   bridgeless oriented multigraph with `flowResistance G ≤ 1` admits a nowhere-zero integer `5`-flow.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma prod_fst_sum_zmod2 {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2 × ZMod 2) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [ha, ih]

private lemma prod_snd_sum_zmod2 {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2 × ZMod 2) :
    (∑ x ∈ s, f x).2 = ∑ x ∈ s, (f x).2 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [ha, ih]

private lemma klein_exists_second_nonzero :
    ∀ c : ZMod 2 × ZMod 2, c ≠ 0 → ∃ c₂ : ZMod 2 × ZMod 2, c₂ ≠ 0 ∧ c₂ ≠ c := by decide

private def kleinBasisMap (c₁ c₂ x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if x = 0 then (0, 0)
  else if x = c₁ then (1, 0)
  else if x = c₂ then (0, 1)
  else (1, 1)

private lemma kleinBasisMap_zero :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, kleinBasisMap c₁ c₂ 0 = 0 := by decide

private lemma kleinBasisMap_add :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
      ∀ x y : ZMod 2 × ZMod 2,
        kleinBasisMap c₁ c₂ (x + y) = kleinBasisMap c₁ c₂ x + kleinBasisMap c₁ c₂ y := by decide

private lemma kleinBasisMap_four_cases :
    ∀ c₁ c₂ : ZMod 2 × ZMod 2, c₁ ≠ 0 → c₂ ≠ 0 → c₁ ≠ c₂ →
      ∀ x : ZMod 2 × ZMod 2,
        (x = 0 ∧ kleinBasisMap c₁ c₂ x = (0, 0)) ∨
        (x = c₁ ∧ kleinBasisMap c₁ c₂ x = (1, 0)) ∨
        (x = c₂ ∧ kleinBasisMap c₁ c₂ x = (0, 1)) ∨
        (x ≠ 0 ∧ x ≠ c₁ ∧ x ≠ c₂ ∧ kleinBasisMap c₁ c₂ x = (1, 1)) := by
  decide

private lemma map_sum_klein {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ZMod 2 × ZMod 2)
    (m : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2)
    (h0 : m 0 = 0) (hadd : ∀ x y, m (x + y) = m x + m y) :
    m (∑ a ∈ s, f a) = ∑ a ∈ s, m (f a) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert a s ha ih => simp only [Finset.sum_insert ha, hadd, ih]

private lemma sign_ne_zero_of_mod2_ne_zero {θ : ℤ} {h : ZMod 2}
    (hmod : (θ : ZMod 2) = h) (hnz : h ≠ 0) : θ ≠ 0 := by
  intro h0
  apply hnz
  rw [← hmod, h0]
  simp

/-- **Asymmetric Sign-Aligned Residual Augmentation for Nowhere-Zero `5`-Flows**:
if `ψ₁, ψ₂ : E → ℤ` are `{-1, 0, +1}`-circulations on `G` and `g : E → ℤ` is a residual integer
circulation satisfying the asymmetric bidirectional slack bounds on the zero edges, the `ψ₂`-active
subgraph, and the `ψ₁`-only fiber, then `F = ψ₁ + 2 * ψ₂ + g` is a nowhere-zero integer `5`-flow
on `G`. -/
theorem hasNowhereZeroIntFlow_five_of_signAlignedAugmentation
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {ψ₁ ψ₂ g : E → ℤ}
    (hψ₁_circ : IsCirculation G ψ₁) (hψ₂_circ : IsCirculation G ψ₂) (hg_circ : IsCirculation G g)
    (hψ₁_abs : ∀ e : E, |ψ₁ e| ≤ 1) (hψ₂_abs : ∀ e : E, |ψ₂ e| ≤ 1)
    (hzero : ∀ e : E, ψ₁ e = 0 → ψ₂ e = 0 → g e ≠ 0 ∧ |g e| ≤ 4)
    (hψ₂_act : ∀ e : E, ψ₂ e ≠ 0 → g e = 0 ∨ g e = ψ₂ e)
    (hψ₁_only : ∀ e : E, ψ₂ e = 0 → ψ₁ e ≠ 0 →
      g e = 0 ∨ g e = ψ₁ e ∨ g e = 2 * ψ₁ e ∨ g e = 3 * ψ₁ e ∨
      g e = -2 * ψ₁ e ∨ g e = -3 * ψ₁ e ∨ g e = -4 * ψ₁ e) :
    HasNowhereZeroIntFlow G 5 := by
  let F : E → ℤ := fun e => ψ₁ e + 2 * ψ₂ e + g e
  have hF_circ : IsCirculation G F := by
    intro v
    dsimp [F]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hψ₁_circ v, hψ₂_circ v, hg_circ v]
  refine ⟨F, hF_circ, fun e => ?_⟩
  have h1 := hψ₁_abs e
  have h2 := hψ₂_abs e
  rw [abs_le] at h1 h2
  dsimp [F]
  by_cases h2z : ψ₂ e = 0
  · by_cases h1z : ψ₁ e = 0
    · rcases hzero e h1z h2z with ⟨hgnz, hgb⟩
      rw [abs_le] at hgb
      constructor
      · omega
      · rw [abs_lt]; omega
    · rcases hψ₁_only e h2z h1z with hg | hg | hg | hg | hg | hg | hg <;>
      · constructor
        · omega
        · rw [abs_lt]; omega
  · rcases hψ₂_act e h2z with hg | hg <;>
    · constructor
      · omega
      · rw [abs_lt]; omega

/-- **Two-Color Kempe Cycle-Cover `5`-Flow Theorem (`r_f(G)` Arbitrary)**:
let `φ : E → ZMod 2 × ZMod 2` be any Klein-four circulation on a finite oriented multigraph `G`
(of arbitrary flow resistance `r_f(G)` and arbitrary oddness `ω(G)`), and let `c₁, c₂` be any two
distinct nonzero Klein-four values (`c₁ ≠ 0`, `c₂ ≠ 0`, `c₁ ≠ c₂`). If there exist two
`(ZMod 2)`-circulations `η₁, η₂ : E → ZMod 2` that jointly cover `zeroEdges φ`
(`∀ e ∈ zeroEdges φ, η₁ e ≠ 0 ∨ η₂ e ≠ 0`) with `supp(η₁) ⊆ zeroEdges φ ∪ colorEdges φ c₁` and
`supp(η₂) ⊆ zeroEdges φ ∪ colorEdges φ c₂`, then `G` admits a nowhere-zero integer `5`-flow
(`F = 3 * ψ₁ + ψ₂ + γ₁ + 2 * γ₂`, requiring no sign alignment among `ψ₁, ψ₂, γ₁, γ₂`). -/
theorem hasNowhereZeroIntFlow_five_of_kleinFour_twoColorCycleCover
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {c₁ c₂ : ZMod 2 × ZMod 2} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h12 : c₁ ≠ c₂)
    {η₁ η₂ : E → ZMod 2} (hη₁ : IsCirculation G η₁) (hη₂ : IsCirculation G η₂)
    (hcover : ∀ e ∈ zeroEdges φ, η₁ e ≠ 0 ∨ η₂ e ≠ 0)
    (hsupp₁ : ∀ e : E, η₁ e ≠ 0 → e ∈ zeroEdges φ ∪ colorEdges φ c₁)
    (hsupp₂ : ∀ e : E, η₂ e ≠ 0 → e ∈ zeroEdges φ ∪ colorEdges φ c₂) :
    HasNowhereZeroIntFlow G 5 := by
  let α := kleinBasisMap c₁ c₂
  have hα0 : α 0 = 0 := kleinBasisMap_zero c₁ c₂
  have hαadd : ∀ x y, α (x + y) = α x + α y := kleinBasisMap_add c₁ c₂ hc₁ hc₂ h12
  let φ' : E → ZMod 2 × ZMod 2 := fun e => α (φ e)
  have hφ'_circ : IsCirculation G φ' := by
    intro v
    dsimp [φ']
    rw [← map_sum_klein _ _ α hα0 hαadd, ← map_sum_klein _ _ α hα0 hαadd, hφ v]
  let g₁ : E → ZMod 2 := fun e => (φ' e).1
  let g₂ : E → ZMod 2 := fun e => (φ' e).2
  have hg₁_circ : IsCirculation G g₁ := by
    intro v
    have h := congrArg Prod.fst (hφ'_circ v)
    rwa [prod_fst_sum_zmod2, prod_fst_sum_zmod2] at h
  have hg₂_circ : IsCirculation G g₂ := by
    intro v
    have h := congrArg Prod.snd (hφ'_circ v)
    rwa [prod_snd_sum_zmod2, prod_snd_sum_zmod2] at h
  rcases lift_zmod2_circulation_to_sign hg₁_circ with ⟨ψ₁, hψ₁_circ, hψ₁_abs, hψ₁_mod, hψ₁_zero⟩
  rcases lift_zmod2_circulation_to_sign hg₂_circ with ⟨ψ₂, hψ₂_circ, hψ₂_abs, hψ₂_mod, hψ₂_zero⟩
  rcases lift_zmod2_circulation_to_sign hη₁ with ⟨γ₁, hγ₁_circ, hγ₁_abs, hγ₁_mod, hγ₁_zero⟩
  rcases lift_zmod2_circulation_to_sign hη₂ with ⟨γ₂, hγ₂_circ, hγ₂_abs, hγ₂_mod, hγ₂_zero⟩
  let F : E → ℤ := fun e => 3 * ψ₁ e + ψ₂ e + γ₁ e + 2 * γ₂ e
  have hF_circ : IsCirculation G F := by
    intro v
    dsimp [F]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      hψ₁_circ v, hψ₂_circ v, hγ₁_circ v, hγ₂_circ v]
  refine ⟨F, hF_circ, fun e => ?_⟩
  have hb1 := hψ₁_abs e
  have hb2 := hψ₂_abs e
  have hc1 := hγ₁_abs e
  have hc2 := hγ₂_abs e
  rw [abs_le] at hb1 hb2 hc1 hc2
  dsimp [F]
  have hcls := kleinBasisMap_four_cases c₁ c₂ hc₁ hc₂ h12 (φ e)
  rcases hcls with ⟨hφ0, hαeq⟩ | ⟨hφc1, hαeq⟩ | ⟨hφc2, hαeq⟩ | ⟨hφnz, hφnc1, hφnc2, hαeq⟩
  · -- `φ e = 0`: `ψ₁ e = ψ₂ e = 0` and `γ₁ e ≠ 0 ∨ γ₂ e ≠ 0`, so `F e = γ₁ e + 2 γ₂ e ∈ {±1, ±2, ±3}`
    have hψ10 : ψ₁ e = 0 := hψ₁_zero e (by dsimp [g₁, φ', α]; rw [hαeq])
    have hψ20 : ψ₂ e = 0 := hψ₂_zero e (by dsimp [g₂, φ', α]; rw [hαeq])
    have heZ : e ∈ zeroEdges φ := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hφ0⟩
    rcases hcover e heZ with h1nz | h2nz
    · have hγ1nz : γ₁ e ≠ 0 := sign_ne_zero_of_mod2_ne_zero (hγ₁_mod e) h1nz
      constructor
      · omega
      · rw [abs_lt]; omega
    · have hγ2nz : γ₂ e ≠ 0 := sign_ne_zero_of_mod2_ne_zero (hγ₂_mod e) h2nz
      constructor
      · omega
      · rw [abs_lt]; omega
  · -- `φ e = c₁`: `|ψ₁ e| = 1`, `ψ₂ e = 0`, `γ₂ e = 0`, so `F e = 3 ψ₁ e + γ₁ e ∈ {±2, ±3, ±4}`
    have hψ1nz : ψ₁ e ≠ 0 :=
      sign_ne_zero_of_mod2_ne_zero (hψ₁_mod e) (by dsimp [g₁, φ', α]; rw [hαeq]; decide)
    have hψ20 : ψ₂ e = 0 := hψ₂_zero e (by dsimp [g₂, φ', α]; rw [hαeq])
    have hη20 : η₂ e = 0 := by
      by_contra hnz
      have hm := hsupp₂ e hnz
      simp only [Finset.mem_union, zeroEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, hφc1] at hm
      rcases hm with h0 | heq
      · exact hc₁ h0
      · exact h12 heq
    have hγ20 : γ₂ e = 0 := hγ₂_zero e hη20
    constructor
    · omega
    · rw [abs_lt]; omega
  · -- `φ e = c₂`: `ψ₁ e = 0`, `|ψ₂ e| = 1`, `γ₁ e = 0`, so `F e = ψ₂ e + 2 γ₂ e ∈ {±1, ±3}`
    have hψ10 : ψ₁ e = 0 := hψ₁_zero e (by dsimp [g₁, φ', α]; rw [hαeq])
    have hψ2nz : ψ₂ e ≠ 0 :=
      sign_ne_zero_of_mod2_ne_zero (hψ₂_mod e) (by dsimp [g₂, φ', α]; rw [hαeq]; decide)
    have hη10 : η₁ e = 0 := by
      by_contra hnz
      have hm := hsupp₁ e hnz
      simp only [Finset.mem_union, zeroEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, hφc2] at hm
      rcases hm with h0 | heq
      · exact hc₂ h0
      · exact h12 heq.symm
    have hγ10 : γ₁ e = 0 := hγ₁_zero e hη10
    constructor
    · omega
    · rw [abs_lt]; omega
  · -- `φ e = c₁ + c₂`: `|ψ₁ e| = |ψ₂ e| = 1`, `γ₁ e = γ₂ e = 0`, so `F e = 3 ψ₁ e + ψ₂ e ∈ {±2, ±4}`
    have hψ1nz : ψ₁ e ≠ 0 :=
      sign_ne_zero_of_mod2_ne_zero (hψ₁_mod e) (by dsimp [g₁, φ', α]; rw [hαeq]; decide)
    have hψ2nz : ψ₂ e ≠ 0 :=
      sign_ne_zero_of_mod2_ne_zero (hψ₂_mod e) (by dsimp [g₂, φ', α]; rw [hαeq]; decide)
    have hη10 : η₁ e = 0 := by
      by_contra hnz
      have hm := hsupp₁ e hnz
      simp only [Finset.mem_union, zeroEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
        true_and] at hm
      rcases hm with h0 | heq
      · exact hφnz h0
      · exact hφnc1 heq
    have hη20 : η₂ e = 0 := by
      by_contra hnz
      have hm := hsupp₂ e hnz
      simp only [Finset.mem_union, zeroEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
        true_and] at hm
      rcases hm with h0 | heq
      · exact hφnz h0
      · exact hφnc2 heq
    have hγ10 : γ₁ e = 0 := hγ₁_zero e hη10
    have hγ20 : γ₂ e = 0 := hγ₂_zero e hη20
    constructor
    · omega
    · rw [abs_lt]; omega

/-- **Single-Color Kempe Cycle-Cover `5`-Flow Theorem (`r_f(G)` Arbitrary)**:
specialization of `hasNowhereZeroIntFlow_five_of_kleinFour_twoColorCycleCover` with `η₂ = 0`. -/
theorem hasNowhereZeroIntFlow_five_of_kleinFour_singleColorCycleCover
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    {c : ZMod 2 × ZMod 2} (hc : c ≠ 0)
    {η : E → ZMod 2} (hη : IsCirculation G η)
    (hcover : ∀ e ∈ zeroEdges φ, η e ≠ 0)
    (hsupp : ∀ e : E, η e ≠ 0 → e ∈ zeroEdges φ ∪ colorEdges φ c) :
    HasNowhereZeroIntFlow G 5 := by
  rcases klein_exists_second_nonzero c hc with ⟨c₂, hc₂, hcc₂⟩
  exact hasNowhereZeroIntFlow_five_of_kleinFour_twoColorCycleCover
    hφ hc hc₂ hcc₂.symm hη (fun _ => by simp)
    (fun e he => Or.inl (hcover e he))
    hsupp
    (fun _ h => False.elim (h rfl))

/-- **Zero-Set Cut-Separation `5`-Flow Theorem (`5 |∂(S) ∩ Z(f)| ≤ |∂(S)| + 3`)**:
if `f : E → ℤ` is any integer `4`-flow (`IsIntFourFlow G f`) on a finite oriented multigraph `G`
such that every vertex cut `∂(S)` meeting `Z = zeroEdges f` satisfies
`5 * (cutEdges G S ∩ zeroEdges f).card ≤ (cutEdges G S).card + 3`, then `G` admits a nowhere-zero
integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_cut_bound
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hcut : ∀ S : Finset V,
      1 ≤ (cutEdges G S ∩ zeroEdges f).card →
      5 * (cutEdges G S ∩ zeroEdges f).card ≤ (cutEdges G S).card + 3) :
    HasNowhereZeroIntFlow G 5 := by
  rcases hf with ⟨hf_circ, hf_bnd⟩
  let flip : E → Bool := fun e => decide (f e < 0)
  let D := flipOrientation G flip
  let fPos : E → ℤ := fun e => |f e|
  have hfPos_circ : IsCirculation D fPos := by
    rw [signed_circulation_iff_flipped]
    have heq : (fun e => if flip e then -fPos e else fPos e) = f := by
      ext e
      dsimp [flip, fPos]
      by_cases hneg : f e < 0
      · simp [hneg, abs_of_neg hneg]
      · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
    rwa [heq]
  let Z := zeroEdges f
  have hfPos_zero : ∀ e ∈ Z, fPos e = 0 := by
    intro e he
    have h0 : f e = 0 := (Finset.mem_filter.mp he).2
    simp [fPos, h0]
  have hfPos_nz : ∀ e : E, e ∉ Z → 1 ≤ fPos e ∧ fPos e ≤ 3 := by
    intro e he
    have hnz : f e ≠ 0 := fun h0 => he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h0⟩)
    have hlt := hf_bnd e
    have hpos : 0 < |f e| := abs_pos.mpr hnz
    have hle3 : |f e| ≤ 3 := by
      rw [abs_lt] at hlt
      rw [abs_le]
      omega
    exact ⟨hpos, hle3⟩
  rw [hasNowhereZeroIntFlow_iff_balancedOrientation G (by norm_num : 2 ≤ 5)]
  refine ⟨flip, fun S => ?_⟩
  let A := outCutEdges D S \ Z
  let B := inCutEdges D S \ Z
  let Zout := outCutEdges D S ∩ Z
  let Zin := inCutEdges D S ∩ Z
  have hout_union : A ∪ Zout = outCutEdges D S := Finset.sdiff_union_inter _ _
  have hin_union : B ∪ Zin = inCutEdges D S := Finset.sdiff_union_inter _ _
  have hout_card : (outCutEdges D S).card = A.card + Zout.card := by
    rw [← hout_union, Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _)]
  have hin_card : (inCutEdges D S).card = B.card + Zin.card := by
    rw [← hin_union, Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _)]
  have hcut_eq_D : cutEdges D S = cutEdges G S := cutEdges_flipOrientation G flip S
  have hz_card : (cutEdges G S ∩ Z).card = Zout.card + Zin.card := by
    have hzeq : cutEdges D S ∩ Z = Zout ∪ Zin := by
      dsimp [cutEdges, Zout, Zin]
      exact Finset.union_inter_distrib_right _ _ _
    have hdisj_z : Disjoint Zout Zin :=
      (disjoint_outCutEdges_inCutEdges D S).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← hcut_eq_D, hzeq, Finset.card_union_of_disjoint hdisj_z]
  have htot_card : (cutEdges G S).card = A.card + B.card + (Zout.card + Zin.card) := by
    rw [← hcut_eq_D, card_cutEdges, hout_card, hin_card]
    omega
  -- Compare `A.card` and `B.card` via cut-flow conservation of `fPos`
  have hbal_f := circulation_cut_eq hfPos_circ S
  have hsum_out : ∑ e ∈ outCutEdges D S, fPos e = ∑ e ∈ A, fPos e := by
    rw [← hout_union, Finset.sum_union (Finset.disjoint_sdiff_inter _ _)]
    have hz0 : ∑ e ∈ Zout, fPos e = 0 :=
      Finset.sum_eq_zero fun e he => hfPos_zero e (Finset.mem_inter.mp he).2
    rw [hz0, add_zero]
  have hsum_in : ∑ e ∈ inCutEdges D S, fPos e = ∑ e ∈ B, fPos e := by
    rw [← hin_union, Finset.sum_union (Finset.disjoint_sdiff_inter _ _)]
    have hz0 : ∑ e ∈ Zin, fPos e = 0 :=
      Finset.sum_eq_zero fun e he => hfPos_zero e (Finset.mem_inter.mp he).2
    rw [hz0, add_zero]
  have hA_lo : (A.card : ℤ) ≤ ∑ e ∈ A, fPos e := by
    calc
      (A.card : ℤ) = ∑ _e ∈ A, (1 : ℤ) := by simp
      _ ≤ ∑ e ∈ A, fPos e :=
        Finset.sum_le_sum fun e he => (hfPos_nz e (Finset.mem_sdiff.mp he).2).1
  have hA_hi : ∑ e ∈ A, fPos e ≤ 3 * (A.card : ℤ) := by
    calc
      ∑ e ∈ A, fPos e ≤ ∑ _e ∈ A, (3 : ℤ) :=
        Finset.sum_le_sum fun e he => (hfPos_nz e (Finset.mem_sdiff.mp he).2).2
      _ = 3 * (A.card : ℤ) := by simp [mul_comm]
  have hB_lo : (B.card : ℤ) ≤ ∑ e ∈ B, fPos e := by
    calc
      (B.card : ℤ) = ∑ _e ∈ B, (1 : ℤ) := by simp
      _ ≤ ∑ e ∈ B, fPos e :=
        Finset.sum_le_sum fun e he => (hfPos_nz e (Finset.mem_sdiff.mp he).2).1
  have hB_hi : ∑ e ∈ B, fPos e ≤ 3 * (B.card : ℤ) := by
    calc
      ∑ e ∈ B, fPos e ≤ ∑ _e ∈ B, (3 : ℤ) :=
        Finset.sum_le_sum fun e he => (hfPos_nz e (Finset.mem_sdiff.mp he).2).2
      _ = 3 * (B.card : ℤ) := by simp [mul_comm]
  have hAB : A.card ≤ 3 * B.card := by
    have : (A.card : ℤ) ≤ 3 * (B.card : ℤ) := by linarith
    exact_mod_cast this
  have hBA : B.card ≤ 3 * A.card := by
    have : (B.card : ℤ) ≤ 3 * (A.card : ℤ) := by linarith
    exact_mod_cast this
  -- Establish `(outCutEdges D S).card ≤ 4 * (inCutEdges D S).card` and its symmetric counterpart
  have hp4q : (outCutEdges D S).card ≤ 4 * (inCutEdges D S).card ∧
      (inCutEdges D S).card ≤ 4 * (outCutEdges D S).card := by
    rw [hout_card, hin_card]
    by_cases hz0 : Zout.card + Zin.card = 0
    · omega
    · have hz1 : 1 ≤ (cutEdges G S ∩ Z).card := by omega
      have hsep := hcut S hz1
      rw [hz_card, htot_card] at hsep
      omega
  change (5 : ℤ) * |((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)| ≤
    ((5 : ℤ) - 2) * ((cutEdges G S).card : ℤ)
  have hcard_sum : (cutEdges G S).card = (outCutEdges D S).card + (inCutEdges D S).card := by
    rw [← hcut_eq_D, card_cutEdges]
  rw [hcard_sum]
  rcases le_or_gt 0 (((outCutEdges D S).card : ℤ) - ((inCutEdges D S).card : ℤ)) with h0 | h0
  · rw [abs_of_nonneg h0]; omega
  · rw [abs_of_neg h0]; omega

/-- **Unconditional `r_f(G) ≤ 1` Nowhere-Zero `5`-Flow Theorem**:
every finite bridgeless oriented multigraph `G` (`IsBridgeless G`, with arbitrary vertex degrees)
satisfying `flowResistance G ≤ 1` admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_isBridgeless_of_flowResistance_le_one
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hrf : flowResistance G ≤ 1) :
    HasNowhereZeroIntFlow G 5 := by
  rw [flowResistance_le_iff] at hrf
  rcases hrf with ⟨f, hf, hcard⟩
  refine hasNowhereZeroIntFlow_five_of_intFourFlow_cut_bound hf fun S hz1 => ?_
  have hle1 : (cutEdges G S ∩ zeroEdges f).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hcard
  rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hz1) with ⟨e₀, he₀⟩
  have he₀_cut : e₀ ∈ cutEdges G S := (Finset.mem_inter.mp he₀).1
  rcases hbr S e₀ ((mem_cutEdges_iff G S e₀).mp he₀_cut) with ⟨e', hne, hcross'⟩
  have he'_cut : e' ∈ cutEdges G S := (mem_cutEdges_iff G S e').mpr hcross'
  have hcut_ge2 : 2 ≤ (cutEdges G S).card :=
    Finset.one_lt_card.mpr ⟨e', he'_cut, e₀, he₀_cut, hne⟩
  omega

end TruthMines.TutteFiveFlowConjecture
