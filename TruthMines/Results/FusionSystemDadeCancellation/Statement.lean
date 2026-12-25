module

public import TruthMines.Results.FusionSystemDadeCancellation.Statement.Defs

/-!
# Definitions and Claims for Abstract Fusion System Dade / Knörr–Robinson Cancellation

Declares `NormalizerSaturation`, `CentricReps`, `ChainReps`, `globalInvariant`, and the three
abstract fusion-system cancellation claims:
- `Claim.abstractFusionSystemDadeCancellation`
- `Claim.abstractFusionSystemKnorrRobinsonCancellation`
- `Claim.abstractLocalWeightAlternatingSum`
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FusionSystemDadeCancellation

open scoped BigOperators

namespace FusionSystemOn

variable {S : Type*} [Group S] [Fintype S] [DecidableEq S]

/-- Puig's Normalizer Saturation Theorem (Aschbacher–Kessar–Oliver, Theorem I.5.5;
Linckelmann, Theorem 8.3.1): for every fully `E`-normalized non-trivial subgroup `Q` of a
saturated fusion system `E` on a finite `p`-subgroup `T ≤ S`, the normalizer fusion system
`N_E(Q)` is saturated. -/
def NormalizerSaturation (S : Type*) [Group S] [Fintype S] (p : ℕ) : Prop :=
  ∀ {T : Subgroup S} (E : FusionSystemOn S T), IsPGroup p T → E.IsSaturated p →
    ∀ {Q : Subgroup S} (hQne : Q ≠ ⊥) (hQT : Q ≤ T),
      E.IsFullyNormalized Q → (E.normalizerSub Q hQne hQT).IsSaturated p


/-- A `Finset` `reps` is a complete irredundant set of `E`-conjugacy class representatives of
`E`-centric subgroups of `T`. -/
structure CentricReps {T : Subgroup S} (E : FusionSystemOn S T) where
  reps : Finset (Subgroup S)
  mem_centric : ∀ P ∈ reps, E.IsCentric P
  pairwise_not_conj : ∀ P ∈ reps, ∀ Q ∈ reps, E.IsConjugate P Q → P = Q
  complete : ∀ P : Subgroup S, E.IsCentric P → ∃ Q ∈ reps, E.IsConjugate P Q

/-- A `Finset` `reps` is a complete irredundant set of fully `F`-normalized representatives of
`F`-isomorphism classes of normal chains in `S_◁(C)` (chains of non-trivial subgroups of `T`). -/
structure ChainReps {T : Subgroup S} (F : FusionSystemOn S T) where
  reps : Finset (NormalChain S)
  mem_top_le : ∀ σ ∈ reps, σ.top ≤ T
  mem_fullyNorm : ∀ σ ∈ reps, IsFullyNormalizedChain σ.len F σ rfl
  pairwise_not_iso : ∀ σ ∈ reps, ∀ τ ∈ reps, F.ChainIso σ τ → σ = τ
  complete : ∀ σ : NormalChain S, σ.top ≤ T → ∃ τ ∈ reps, F.ChainIso σ τ

/-- The global fusion-system invariant `Φ_Ψ(E, α) := ∑_{P ∈ E^c / E} Ψ(E, P, α_P)`. -/
def globalInvariant {p : ℕ} {T : Subgroup S} {K : TwistingSystem S} {A : Type*} [AddCommGroup A]
    (Ψ : LocalInvariant p S K A) (E : FusionSystemOn S T) (α : CompatibleFamily E K)
    (cReps : CentricReps E) : A :=
  ∑ P ∈ cReps.reps.attach, Ψ.eval E P.1 (cReps.mem_centric P.1 P.2).1 (α.atSub P.1)


end FusionSystemOn

open FusionSystemOn

/-- **Abstract Dade Cancellation Schema for Saturated Fusion Systems** (underlying KLLS 2019,
Conjecture 2.12). -/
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

/-- **Abstract Knörr–Robinson Cancellation Schema for Saturated Fusion Systems** (underlying
KLLS 2019, Conjecture 2.11). -/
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

/-- **Abstract Local Weight Alternating-Sum Schema for Saturated Fusion Systems**. -/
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

/-! ## Claims -/

def Claim.abstractFusionSystemDadeCancellation : Prop :=
  AbstractFusionSystemDadeCancellation

def Claim.abstractFusionSystemKnorrRobinsonCancellation : Prop :=
  AbstractFusionSystemKnorrRobinsonCancellation

def Claim.abstractLocalWeightAlternatingSum : Prop :=
  AbstractLocalWeightAlternatingSum

end TruthMines.Results.FusionSystemDadeCancellation
