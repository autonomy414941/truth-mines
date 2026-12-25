module

public import TruthMines.Results.FusionSystemDadeCancellation.Cancellation

/-!
# Abstract Cancellation Schemas for KLLS Conjectures 2.11 and 2.12

This module applies `FusionSystemOn.master_alternating_sum_cancellation` from
`Cancellation.lean` to derive the abstract cancellation schemas underlying the paper's
resolution of Kessar–Linckelmann–Lynd–Semeraro (Adv. Math. 357, 2019; arXiv:1810.01453v2)
Conjectures 2.11 and 2.12:

- **Corollary 2 (`klls_conjecture_2_12_dade`)**: Abstract alternating-sum cancellation schema
  for any family `w_d : ℕ → LocalInvariant p S K ℤ` (instantiated in the accompanying paper
  proof to `w_Q(·, ·, d)`, which satisfies radical vanishing by KLLS 2019, Lemma 7.5), together
  with the summed version (`klls_conjecture_2_12_summed`) and the centric-chain refinement
  (`centric_chains_dade_refinement`).
- **Corollary 3 (`klls_conjecture_2_11_knorr_robinson`)**: Abstract alternating-sum schema for
  any global invariant `k` equal to `globalInvariant wStar` on `F` and each `N_F(σ)` (instantiated
  in the paper proof via KLLS 2019, Theorem 1.1 `k = m*` and Lemma 7.5).
- **Corollary 4 (`local_weight_alternating_sum`)**: Abstract alternating-sum schema for any
  radical-vanishing local weight invariant `zLocal` (instantiated in the paper proof to
  `z(k_α Out_E(P))` via KLLS 2019, Lemma 4.11).

Scope note: Lean formally verifies the fusion-system cancellation machinery (assuming
`NormalizerSaturation`, i.e., AKO Theorem I.5.5) for arbitrary `LocalInvariant`s and
`CompatibleFamily` data. Concrete block/character invariants (`Irr^d`, `w_Q`, `w*_Q`, `z(k_α ·)`)
and KLLS Theorem 1.1 / Lemmas 4.11 & 7.5 are established on paper in
`experiments/fusion-system-dade-cancellation/README.md` and checked computationally in `verify.py`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FusionSystemDadeCancellation

open scoped BigOperators
open FusionSystemOn

section Corollaries

variable {S : Type*} [Group S] [Fintype S]

/-- **Corollary 2 (KLLS Conjecture 2.12 — Dade's Ordinary Conjecture for Fusion Systems)**:
For every saturated fusion system `F` on a non-trivial finite `p`-group `T ≤ S`, every
`F`-compatible family `α`, every defect `d : ℕ`, and any isomorphism-invariant,
radical-vanishing defect-`d` local invariant `w_d` (such as `w_Q(·, ·, d)`, which satisfies
radical vanishing by KLLS 2019, Lemma 7.5):
```
  ∑_{σ ∈ [S_◁(C)]} (-1)^|σ| * m(N_F(σ), α(σ), d) = m(F, α, d).
``` -/
theorem klls_conjecture_2_12_dade
    {p : ℕ} [Fact p.Prime] {T : Subgroup S} (F : FusionSystemOn S T)
    (hPGrp : IsPGroup p T) (hNontriv : T ≠ ⊥) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    {K : TwistingSystem S} (w_d : ℕ → LocalInvariant p S K ℤ)
    (α : CompatibleFamily F K) (d : ℕ)
    (cRepsF : CentricReps F) (chReps : ChainReps F)
    (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
      CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ))) :
    ∑ σ ∈ chReps.reps.attach,
      ((-1 : ℤ) ^ σ.1.len) *
        globalInvariant (w_d d) (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
          (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) =
    globalInvariant (w_d d) F α cRepsF := by
  simpa [zsmul_eq_mul] using
    F.master_alternating_sum_cancellation hPGrp hNontriv hSat hNormSat (w_d d) α cRepsF chReps cRepsN

/-- Summed version of KLLS Conjecture 2.12 over any finite set of defects `D : Finset ℕ`:
`∑_σ (-1)^|σ| * (∑_{d ∈ D} m(N_F(σ), α(σ), d)) = ∑_{d ∈ D} m(F, α, d)`. -/
theorem klls_conjecture_2_12_summed
    {p : ℕ} [Fact p.Prime] {T : Subgroup S} (F : FusionSystemOn S T)
    (hPGrp : IsPGroup p T) (hNontriv : T ≠ ⊥) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    {K : TwistingSystem S} (w_d : ℕ → LocalInvariant p S K ℤ)
    (α : CompatibleFamily F K) (D : Finset ℕ)
    (cRepsF : CentricReps F) (chReps : ChainReps F)
    (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
      CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ))) :
    ∑ σ ∈ chReps.reps.attach,
      ((-1 : ℤ) ^ σ.1.len) *
        (∑ d ∈ D, globalInvariant (w_d d) (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
          (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2)) =
    ∑ d ∈ D, globalInvariant (w_d d) F α cRepsF := by
  have hSwap :
      ∑ σ ∈ chReps.reps.attach,
        ((-1 : ℤ) ^ σ.1.len) *
          (∑ d ∈ D, globalInvariant (w_d d) (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
            (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2)) =
      ∑ d ∈ D, ∑ σ ∈ chReps.reps.attach,
        ((-1 : ℤ) ^ σ.1.len) *
          globalInvariant (w_d d) (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
            (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hSwap]
  apply Finset.sum_congr rfl
  intro d _
  exact klls_conjecture_2_12_dade F hPGrp hNontriv hSat hNormSat w_d α d cRepsF chReps cRepsN

/-- **Corollary 3 (KLLS Conjecture 2.11 — Knörr–Robinson for Fusion Systems)**:
For every saturated fusion system `F` on a non-trivial finite `p`-group `T ≤ S`, every
`F`-compatible family `α`, any dual local invariant `wStar` (such as `w*_Q`, satisfying
radical vanishing by KLLS 2019, Lemma 7.5), and any global invariant `kInv` agreeing with
`m* = globalInvariant wStar` on `F` and each `N_F(σ)` (KLLS 2019, Theorem 1.1):
```
  ∑_{σ ∈ [S_◁(C)]} (-1)^|σ| * k(N_F(σ), α(σ)) = k(F, α).
``` -/
theorem klls_conjecture_2_11_knorr_robinson
    {p : ℕ} [Fact p.Prime] {T : Subgroup S} (F : FusionSystemOn S T)
    (hPGrp : IsPGroup p T) (hNontriv : T ≠ ⊥) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    {K : TwistingSystem S} (wStar : LocalInvariant p S K ℤ)
    (α : CompatibleFamily F K)
    (cRepsF : CentricReps F) (chReps : ChainReps F)
    (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
      CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ)))
    (kF : ℤ) (kN : ∀ σ (_hσ : σ ∈ chReps.reps), ℤ)
    (hKllsThm11_F : kF = globalInvariant wStar F α cRepsF)
    (hKllsThm11_N : ∀ σ (hσ : σ ∈ chReps.reps),
      kN σ hσ = globalInvariant wStar (F.normalizerChain σ (chReps.mem_top_le σ hσ))
        (α.restrictToChain σ (chReps.mem_top_le σ hσ)) (cRepsN σ hσ)) :
    ∑ σ ∈ chReps.reps.attach, ((-1 : ℤ) ^ σ.1.len) * kN σ.1 σ.2 = kF := by
  rw [hKllsThm11_F]
  have hEq :
      ∑ σ ∈ chReps.reps.attach, ((-1 : ℤ) ^ σ.1.len) * kN σ.1 σ.2 =
      ∑ σ ∈ chReps.reps.attach,
        ((-1 : ℤ) ^ σ.1.len) *
          globalInvariant wStar (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
            (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) := by
    apply Finset.sum_congr rfl
    intro σ _
    rw [hKllsThm11_N σ.1 σ.2]
  rw [hEq]
  simpa [zsmul_eq_mul] using
    F.master_alternating_sum_cancellation hPGrp hNontriv hSat hNormSat wStar α cRepsF chReps cRepsN

/-- **Corollary 4 (Local Weight Alternating-Sum Identity)**:
For any isomorphism-invariant, radical-vanishing local weight count `zLocal` (such as
`z(k_α Out_E(P))`, satisfying radical vanishing by KLLS 2019, Lemma 4.11):
```
  ∑_{σ ∈ [S_◁(C)]} (-1)^|σ| * w(N_F(σ), α(σ)) = w(F, α).
``` -/
theorem local_weight_alternating_sum
    {p : ℕ} [Fact p.Prime] {T : Subgroup S} (F : FusionSystemOn S T)
    (hPGrp : IsPGroup p T) (hNontriv : T ≠ ⊥) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    {K : TwistingSystem S} (zLocal : LocalInvariant p S K ℤ)
    (α : CompatibleFamily F K)
    (cRepsF : CentricReps F) (chReps : ChainReps F)
    (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
      CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ))) :
    ∑ σ ∈ chReps.reps.attach,
      ((-1 : ℤ) ^ σ.1.len) *
        globalInvariant zLocal (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
          (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) =
    globalInvariant zLocal F α cRepsF := by
  simpa [zsmul_eq_mul] using
    F.master_alternating_sum_cancellation hPGrp hNontriv hSat hNormSat zLocal α cRepsF chReps cRepsN

open Classical in
/-- **Centric-Chain Refinement of KLLS Conjecture 2.12**:
The alternating sum restricted to chains starting at `F`-centric subgroups already equals
`m(F, α, d)`, while the complementary subsum over chains starting at non-`F`-centric
subgroups vanishes identically. -/
theorem centric_chains_dade_refinement
    {p : ℕ} [Fact p.Prime] {T : Subgroup S} (F : FusionSystemOn S T)
    (hPGrp : IsPGroup p T) (hNontriv : T ≠ ⊥) (hSat : F.IsSaturated p)
    (hNormSat : NormalizerSaturation S p)
    {K : TwistingSystem S} (w_d : ℕ → LocalInvariant p S K ℤ)
    (α : CompatibleFamily F K) (d : ℕ)
    (cRepsF : CentricReps F) (chReps : ChainReps F)
    (cRepsN : ∀ σ (hσ : σ ∈ chReps.reps),
      CentricReps (F.normalizerChain σ (chReps.mem_top_le σ hσ))) :
    (∑ σ ∈ chReps.reps.attach.filter (fun σ => F.IsCentric σ.1.bot),
      ((-1 : ℤ) ^ σ.1.len) *
        globalInvariant (w_d d) (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
          (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) =
      globalInvariant (w_d d) F α cRepsF) ∧
    (∑ σ ∈ chReps.reps.attach.filter (fun σ => ¬ F.IsCentric σ.1.bot),
      ((-1 : ℤ) ^ σ.1.len) *
        globalInvariant (w_d d) (F.normalizerChain σ.1 (chReps.mem_top_le σ.1 σ.2))
          (α.restrictToChain σ.1 (chReps.mem_top_le σ.1 σ.2)) (cRepsN σ.1 σ.2) = 0) := by
  constructor
  · simpa [zsmul_eq_mul] using
      F.centric_chains_alternating_sum hPGrp hNontriv hSat hNormSat (w_d d) α cRepsF chReps cRepsN
  · simpa [zsmul_eq_mul] using
      F.noncentric_bottom_alternating_sum_eq_zero hPGrp hNontriv hSat hNormSat (w_d d) α cRepsF chReps cRepsN

end Corollaries

end TruthMines.Results.FusionSystemDadeCancellation
