import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow
import TruthMines.TutteFiveFlowConjecture.FlowResistanceBounds

/-!
# Residual Augmentation and Single-Color Kempe Cycle-Cover Reductions for `5`-Flows (`r_f(G) ≥ 3`)

Extends the Eulerian sign-lifting and Klein-four circulation framework into the high
flow-resistance regime `r_f(G) ≥ 3` (where `FlowResistanceSnarkFamily.lean` demonstrates that
oddness `ω(G)` is no longer bounded by `r_f(G)`):

1. **Asymmetric Sign-Aligned Residual Augmentation
   (`hasNowhereZeroIntFlow_five_of_signAlignedAugmentation`)**:
   given integer `{-1, 0, +1}`-circulations `ψ₁, ψ₂` (such as the Eulerian sign lifts of any
   `(ZMod 2 × ZMod 2)`-circulation of arbitrary flow resistance `r_f(G) ≥ 3`) and an integer
   residual circulation `g` taking nonzero values in `{±1, ±2, ±3, ±4}` on `ψ₁ = ψ₂ = 0`,
   values in `{0, ψ₂}` on `ψ₂ ≠ 0`, and bidirectional values in
   `{0, ψ₁, 2ψ₁, 3ψ₁, -2ψ₁, -3ψ₁, -4ψ₁}` on `ψ₂ = 0 ∧ ψ₁ ≠ 0`, the combined flow
   `F = ψ₁ + 2 * ψ₂ + g` is a nowhere-zero integer `5`-flow.
2. **Single-Color Kempe Cycle-Cover `5`-Flow Theorem
   (`hasNowhereZeroIntFlow_five_of_kleinFour_singleColorCycleCover`)**:
   if `φ : E → ZMod 2 × ZMod 2` is any Klein-four circulation on `G` (with arbitrarily many zero
   edges and arbitrarily large graph oddness `ω(G)`) and `η : E → ZMod 2` is any `(ZMod 2)`-even
   subgraph circulation covering `zeroEdges φ` inside `zeroEdges φ ∪ colorEdges φ c` for a single
   nonzero color `c ≠ 0`, then `G` admits a nowhere-zero integer `5`-flow (`F = ψ₁ + 3 * ψ₂ + 2 * γ`,
   requiring no orientation alignment between `ψ₁` and `γ`).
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

private def kleinBasisMap (c c₂ x : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if x = 0 then (0, 0)
  else if x = c then (1, 0)
  else if x = c₂ then (0, 1)
  else (1, 1)

private lemma kleinBasisMap_zero :
    ∀ c c₂ : ZMod 2 × ZMod 2, kleinBasisMap c c₂ 0 = 0 := by decide

private lemma kleinBasisMap_add :
    ∀ c c₂ : ZMod 2 × ZMod 2, c ≠ 0 → c₂ ≠ 0 → c ≠ c₂ →
      ∀ x y : ZMod 2 × ZMod 2,
        kleinBasisMap c c₂ (x + y) = kleinBasisMap c c₂ x + kleinBasisMap c c₂ y := by decide

private lemma kleinBasisMap_cases :
    ∀ c c₂ : ZMod 2 × ZMod 2, c ≠ 0 → c₂ ≠ 0 → c ≠ c₂ →
      ∀ x : ZMod 2 × ZMod 2,
        (x = 0 ∧ kleinBasisMap c c₂ x = (0, 0)) ∨
        (x = c ∧ kleinBasisMap c c₂ x = (1, 0)) ∨
        (x ≠ 0 ∧ x ≠ c ∧ (kleinBasisMap c c₂ x).1 = 0 ∧ (kleinBasisMap c c₂ x).2 ≠ 0) ∨
        (x ≠ 0 ∧ x ≠ c ∧ (kleinBasisMap c c₂ x).1 ≠ 0 ∧ (kleinBasisMap c c₂ x).2 ≠ 0) := by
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

/-- **Single-Color Kempe Cycle-Cover `5`-Flow Theorem (`r_f(G)` Arbitrary)**:
let `φ : E → ZMod 2 × ZMod 2` be any Klein-four circulation on a finite oriented multigraph `G`
(of arbitrary flow resistance `r_f(G)` and arbitrary oddness `ω(G)`), and let `c ≠ 0` be any
nonzero Klein-four value. If there exists a `(ZMod 2)`-circulation `η : E → ZMod 2` covering
`zeroEdges φ` (`∀ e ∈ zeroEdges φ, η e ≠ 0`) and supported inside `zeroEdges φ ∪ colorEdges φ c`,
then `G` admits a nowhere-zero integer `5`-flow. -/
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
  let α := kleinBasisMap c c₂
  have hα0 : α 0 = 0 := kleinBasisMap_zero c c₂
  have hαadd : ∀ x y, α (x + y) = α x + α y := kleinBasisMap_add c c₂ hc hc₂ hcc₂.symm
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
  rcases lift_zmod2_circulation_to_sign hη with ⟨γ, hγ_circ, hγ_abs, hγ_mod, hγ_zero⟩
  let F : E → ℤ := fun e => ψ₁ e + 3 * ψ₂ e + 2 * γ e
  have hF_circ : IsCirculation G F := by
    intro v
    dsimp [F]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hψ₁_circ v, hψ₂_circ v, hγ_circ v]
  refine ⟨F, hF_circ, fun e => ?_⟩
  have h1 := hψ₁_abs e
  have h2 := hψ₂_abs e
  have h3 := hγ_abs e
  rw [abs_le] at h1 h2 h3
  dsimp [F]
  have hcls := kleinBasisMap_cases c c₂ hc hc₂ hcc₂.symm (φ e)
  rcases hcls with ⟨hφ0, hαeq⟩ | ⟨hφc, hαeq⟩ | ⟨hφnz, hφnc, hf0, hs1⟩ | ⟨hφnz, hφnc, hf1, hs1⟩
  · -- `φ e = 0` (`e ∈ zeroEdges φ`): `ψ₁ e = ψ₂ e = 0` and `|γ e| = 1`, so `F e ∈ {±2}`
    have hg10 : g₁ e = 0 := by dsimp [g₁, φ', α]; rw [hαeq]
    have hg20 : g₂ e = 0 := by dsimp [g₂, φ', α]; rw [hαeq]
    have hψ10 : ψ₁ e = 0 := hψ₁_zero e hg10
    have hψ20 : ψ₂ e = 0 := hψ₂_zero e hg20
    have heZ : e ∈ zeroEdges φ := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hφ0⟩
    have hγnz : γ e ≠ 0 := sign_ne_zero_of_mod2_ne_zero (hγ_mod e) (hcover e heZ)
    constructor
    · omega
    · rw [abs_lt]; omega
  · -- `φ e = c` (`e ∈ colorEdges φ c`): `|ψ₁ e| = 1`, `ψ₂ e = 0`, `|γ e| ≤ 1`, so `F e ∈ {±1, ±3}`
    have hg11 : g₁ e ≠ 0 := by dsimp [g₁, φ', α]; rw [hαeq]; decide
    have hg20 : g₂ e = 0 := by dsimp [g₂, φ', α]; rw [hαeq]
    have hψ1nz : ψ₁ e ≠ 0 := sign_ne_zero_of_mod2_ne_zero (hψ₁_mod e) hg11
    have hψ20 : ψ₂ e = 0 := hψ₂_zero e hg20
    constructor
    · omega
    · rw [abs_lt]; omega
  · -- `φ e = c₂`: `η e = 0 → γ e = 0`, `ψ₁ e = 0`, `|ψ₂ e| = 1`, so `F e ∈ {±3}`
    have hη0 : η e = 0 := by
      by_contra hηnz
      have hmem := hsupp e hηnz
      simp only [Finset.mem_union, zeroEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      rcases hmem with h0 | hc'
      · exact hφnz h0
      · exact hφnc hc'
    have hγ0 : γ e = 0 := hγ_zero e hη0
    have hψ10 : ψ₁ e = 0 := hψ₁_zero e hf0
    have hψ2nz : ψ₂ e ≠ 0 := sign_ne_zero_of_mod2_ne_zero (hψ₂_mod e) hs1
    constructor
    · omega
    · rw [abs_lt]; omega
  · -- `φ e = c + c₂`: `η e = 0 → γ e = 0`, `|ψ₁ e| = 1`, `|ψ₂ e| = 1`, so `F e ∈ {±2, ±4}`
    have hη0 : η e = 0 := by
      by_contra hηnz
      have hmem := hsupp e hηnz
      simp only [Finset.mem_union, zeroEdges, colorEdges, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      rcases hmem with h0 | hc'
      · exact hφnz h0
      · exact hφnc hc'
    have hγ0 : γ e = 0 := hγ_zero e hη0
    have hψ1nz : ψ₁ e ≠ 0 := sign_ne_zero_of_mod2_ne_zero (hψ₁_mod e) hf1
    have hψ2nz : ψ₂ e ≠ 0 := sign_ne_zero_of_mod2_ne_zero (hψ₂_mod e) hs1
    constructor
    · omega
    · rw [abs_lt]; omega

end TruthMines.TutteFiveFlowConjecture
