import TruthMines.Frontier
import TruthMines.FusionSystemDadeCancellation.Main

/-!
# Named Abstract Cancellation Theorems for Fusion Systems

This module registers the abstract fusion-system cancellation theorems formally proved in
`TruthMines.FusionSystemDadeCancellation`:

- `AbstractFusionSystemDadeCancellation`: the abstract alternating-sum cancellation identity
  for any isomorphism-invariant, radical-vanishing defect-indexed `LocalInvariant` (the core
  cancellation mechanism resolving KLLS 2019 Conjecture 2.12 once instantiated to `w_Q(·, ·, d)`
  via KLLS Lemma 7.5 and AKO Theorem I.5.5).
- `AbstractFusionSystemKnorrRobinsonCancellation`: the corresponding abstract alternating-sum
  identity for any global invariant agreeing with `globalInvariant wStar` (resolving KLLS 2019
  Conjecture 2.11 once combined with KLLS Theorem 1.1 `k = m*` and Lemma 7.5).
- `AbstractLocalWeightAlternatingSum`: the abstract alternating-sum identity for any
  radical-vanishing local weight invariant (instantiated to `w(F, α)` via KLLS Lemma 4.11).

Scope note: `Irr^d`, `w_Q`, `w*_Q`, `z(k_α ·)`, KLLS Theorem 1.1, KLLS Lemmas 4.11 & 7.5, and
AKO Theorem I.5.5 (`NormalizerSaturation`) are not themselves formalized in Lean; they are
supplied as explicit hypotheses here and verified on paper and by exact computation in
`experiments/fusion-system-dade-cancellation/`.
-/

set_option autoImplicit false

namespace TruthMines.FusionSystemDadeCancellation

open scoped BigOperators
open FusionSystemOn

/-! ## Formally verified abstract cancellation schemas -/

/-- **Abstract Dade Cancellation Schema for Saturated Fusion Systems** (underlying KLLS 2019,
Conjecture 2.12): for every saturated fusion system `F` on a non-trivial finite `p`-group
`T ≤ S`, every `F`-compatible family `α`, and every isomorphism-invariant radical-vanishing
defect-`d` local invariant `w_d` (assuming `NormalizerSaturation`, i.e., AKO Theorem I.5.5),
`∑_σ (-1)^|σ| * globalInvariant (w_d d) (N_F(σ)) (α(σ)) = globalInvariant (w_d d) F α`. -/
@[open_question, search_keys "abstract fusion system Dade cancellation" "master alternating-sum cancellation" "saturated fusion system" "KLLS Conjecture 2.12" "arXiv:1810.01453"]
def AbstractFusionSystemDadeCancellation : Prop :=
  ∀ (S : Type) [Group S] [Fintype S]
    (p : ℕ) [Fact p.Prime] (T : Subgroup S) (F : FusionSystemOn S T),
    IsPGroup p T → T ≠ ⊥ → F.IsSaturated p → NormalizerSaturation S p →
    ∀ (K : TwistingSystem.{0, 0} S) (w_d : ℕ → LocalInvariant p S K ℤ)
      (α : CompatibleFamily F K) (d : ℕ)
      (cRepsF : CentricReps F) (chReps : ChainReps F)
      (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
        CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ))),
      ∑ σ ∈ chReps.reps.attach,
        ((-1 : ℤ) ^ σ.1.len) *
          globalInvariant (w_d d) (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
            (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) =
      globalInvariant (w_d d) F α cRepsF

/-- Formal proof of `AbstractFusionSystemDadeCancellation`. -/
theorem abstractFusionSystemDadeCancellation_proved : AbstractFusionSystemDadeCancellation :=
  fun _ _ _ _ _ _ F hPGrp hNt hSat hNS _ w_d α d cRepsF chReps cRepsN =>
    klls_conjecture_2_12_dade F hPGrp hNt hSat hNS w_d α d cRepsF chReps cRepsN

/-- **Abstract Knörr–Robinson Cancellation Schema for Saturated Fusion Systems** (underlying
KLLS 2019, Conjecture 2.11): for every saturated fusion system `F` on a non-trivial finite
`p`-group `T ≤ S`, every `F`-compatible family `α`, and any global invariant `k` equal to
`globalInvariant wStar` on `F` and each `N_F(σ)` (modeling KLLS Theorem 1.1 `k = m*`),
`∑_σ (-1)^|σ| * k(N_F(σ), α(σ)) = k(F, α)`. -/
@[open_question, search_keys "abstract fusion system Knorr-Robinson cancellation" "master alternating-sum cancellation" "saturated fusion system" "KLLS Conjecture 2.11" "arXiv:1810.01453"]
def AbstractFusionSystemKnorrRobinsonCancellation : Prop :=
  ∀ (S : Type) [Group S] [Fintype S]
    (p : ℕ) [Fact p.Prime] (T : Subgroup S) (F : FusionSystemOn S T),
    IsPGroup p T → T ≠ ⊥ → F.IsSaturated p → NormalizerSaturation S p →
    ∀ (K : TwistingSystem.{0, 0} S) (wStar : LocalInvariant p S K ℤ)
      (α : CompatibleFamily F K)
      (cRepsF : CentricReps F) (chReps : ChainReps F)
      (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
        CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ)))
      (kF : ℤ) (kN : ∀ σ (_hσ : σ ∈ chReps.reps), ℤ),
      kF = globalInvariant wStar F α cRepsF →
      (∀ σ (hσ : σ ∈ chReps.reps),
        kN σ hσ = globalInvariant wStar (F.normalizerChain σ (chReps.mem_top_le σ hσ))
          (α.restrictToChain σ (chReps.mem_top_le σ hσ)) (cRepsN σ hσ)) →
      ∑ σ ∈ chReps.reps.attach, ((-1 : ℤ) ^ σ.1.len) * kN σ.1 σ.2 = kF

/-- Formal proof of `AbstractFusionSystemKnorrRobinsonCancellation`. -/
theorem abstractFusionSystemKnorrRobinsonCancellation_proved :
    AbstractFusionSystemKnorrRobinsonCancellation :=
  fun _ _ _ _ _ _ F hPGrp hNt hSat hNS _ wStar α cRepsF chReps cRepsN kF kN hKF hKN =>
    klls_conjecture_2_11_knorr_robinson F hPGrp hNt hSat hNS wStar α cRepsF chReps cRepsN kF kN hKF hKN

/-- **Abstract Local Weight Alternating-Sum Schema for Saturated Fusion Systems:**
for every saturated fusion system `F` on a non-trivial finite `p`-group `T ≤ S`, every
`F`-compatible family `α`, and any isomorphism-invariant radical-vanishing local weight count
`zLocal` (instantiated to `z(k_α Out_E(P))` via KLLS Lemma 4.11),
`∑_σ (-1)^|σ| * globalInvariant zLocal (N_F(σ)) (α(σ)) = globalInvariant zLocal F α`. -/
@[open_question, search_keys "abstract local weight alternating sum" "master alternating-sum cancellation" "saturated fusion system" "KLLS"]
def AbstractLocalWeightAlternatingSum : Prop :=
  ∀ (S : Type) [Group S] [Fintype S]
    (p : ℕ) [Fact p.Prime] (T : Subgroup S) (F : FusionSystemOn S T),
    IsPGroup p T → T ≠ ⊥ → F.IsSaturated p → NormalizerSaturation S p →
    ∀ (K : TwistingSystem.{0, 0} S) (zLocal : LocalInvariant p S K ℤ)
      (α : CompatibleFamily F K)
      (cRepsF : CentricReps F) (chReps : ChainReps F)
      (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
        CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ))),
      ∑ σ ∈ chReps.reps.attach,
        ((-1 : ℤ) ^ σ.1.len) *
          globalInvariant zLocal (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
            (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) =
      globalInvariant zLocal F α cRepsF

/-- Formal proof of `AbstractLocalWeightAlternatingSum`. -/
theorem abstractLocalWeightAlternatingSum_proved : AbstractLocalWeightAlternatingSum :=
  fun _ _ _ _ _ _ F hPGrp hNt hSat hNS _ zLocal α cRepsF chReps cRepsN =>
    local_weight_alternating_sum F hPGrp hNt hSat hNS zLocal α cRepsF chReps cRepsN

end TruthMines.FusionSystemDadeCancellation
