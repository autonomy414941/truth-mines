import TruthMines.Frontier
import TruthMines.UnionClosedProtocolCeiling.ProtocolReductionAndKernel

/-!
# Frontier Questions: Prescribed-Mean Finite-Mixture `C_3(P)` Protocol Ceiling

This module registers the settled prescribed-mean finite-mixture `C_3^{fin}(P)` obstruction theorem
(`PrescribedMeanFiniteMixtureCThreeCeiling`, proved via `liu_c_three_multi_arity_ceiling`), which
sharpens the mean quantification of Eriksson's unrelaxed `C_3(P)` ceiling (*AIRR
`ARR-2026-2BGYGXV08Q9WW940`*, v1, 6 Dec 2026, Section 3, Theorem 3.4) from testing all laws of mean
at least `m` (using a super-mean probe `m + (1 - m) t y > m`) to testing **only finitely supported
laws of prescribed mean `P.mean = m`**, thereby ruling out coordinate-mean-adaptive finite protocol
schedules (`mean_adaptive_c_three_protocol_ceiling`, `supermean_probe_evaded_by_adaptive_indep`),
criteria restricted to exact-uniform-frequency union-closed families, and arbitrary non-PSD
`BernoulliProtocol` kernels, alongside **Frankl's Union-Closed Sets Conjecture (1979)** as the open
target.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosedProtocolCeiling

/-! ## Settled questions -/

/-- **Prescribed-Mean Finite-Mixture Multi-Arity and Unrelaxed `C_3^{fin}(P)` Protocol Ceiling.**

With the ten-digit certified enclosure
`3828852599 / 10000000000 < liuCeilingConst < 38288526 / 100000000`, every explicit finite convex
combination of `k`-tuple independent union protocols (`arities : Finset ℕ`, `2 ≤ k`) and arbitrary
`BernoulliProtocol` couplings (`N : ℕ`) that satisfies Liu's unrelaxed `C_3^{fin}(P)` entropy
inequality with factor `γ ≥ 1` **merely on finitely supported laws `P` of one prescribed mean
`P.mean = m`** (`0 < m < 1`) obeys `1 - m ≤ liuCeilingConst`, and strictly `1 - m < liuCeilingConst`
whenever `1 < γ`. Beyond Eriksson's Theorem 3.4 (*AIRR `ARR-2026-2BGYGXV08Q9WW940`*, v1, 2026,
which requires validity for all laws with `P.mean ≥ m` and probes at `P.mean > m`), this rules out
mean-adaptive finite protocol schedules `M(μ)` that vary weights and protocols with `μ = P.mean`
(such as schedules setting `w₀(μ) = 1` for all `μ > m`, which evade every strict-supermean probe),
as well as reductions restricted to exact-uniform-frequency families and non-conditionally-i.i.d.
`BernoulliProtocol` kernels. -/
@[open_question, search_keys "ARR-2026-2BGYGXV08Q9WW940" "Eriksson" "2306.08824" "2610.02295" "22225967" "conditionally IID coupling" "union-closed sets conjecture"]
def PrescribedMeanFiniteMixtureCThreeCeiling : Prop :=
  ((3828852599 : ℝ) / 10000000000 < liuCeilingConst ∧
    liuCeilingConst < (38288526 : ℝ) / 100000000) ∧
  ∀ (arities : Finset ℕ), (∀ k ∈ arities, 2 ≤ k) →
  ∀ (wInd : ℕ → ℝ), (∀ k ∈ arities, 0 ≤ wInd k) →
  ∀ (N : ℕ) (wProt : Fin N → ℝ), (∀ j : Fin N, 0 ≤ wProt j) →
  (∑ k ∈ arities, wInd k) + (∑ j : Fin N, wProt j) = 1 →
  ∀ (prot : Fin N → BernoulliProtocol) {m γ : ℝ},
    0 < m → m < 1 → 1 ≤ γ →
    (∀ {n : ℕ} (P : FiniteProbLaw n), P.mean = m →
      ∀ (ρ : Fin N → FiniteCThreeDecomposition P),
        γ * P.expectedEntropy ≤
          (∑ k ∈ arities, wInd k * P.indepTupleEntropy k) +
            (∑ j : Fin N, wProt j * (ρ j).integral (prot j).kernel)) →
    (1 - m ≤ liuCeilingConst ∧ (1 < γ → 1 - m < liuCeilingConst))

/-- Proof of `PrescribedMeanFiniteMixtureCThreeCeiling`. -/
theorem prescribedMeanFiniteMixtureCThreeCeiling_proved :
    PrescribedMeanFiniteMixtureCThreeCeiling := by
  refine ⟨liuCeilingConst_enclosure, ?_⟩
  intro arities harities wInd hwInd N wProt hwProt hsum prot m γ hm0 hm1 hγ1 hcrit
  have h := liu_c_three_multi_arity_ceiling arities harities wInd hwInd N wProt hwProt
    hsum prot hm0 hm1 hγ1 hcrit
  exact ⟨h.1.2, fun hγ_gt => (h.2 hγ_gt).2⟩

/-! ## Open questions -/

/-- **Frankl's Union-Closed Sets Conjecture (1979).**

Every finite union-closed family `ℱ` of sets with `2 ≤ ℱ.card` (equivalently, containing at least
one nonempty set) has a ground element `a ∈ ℱ.biUnion id` belonging to at least half (`1 / 2`) of
the members of `ℱ`. -/
@[open_question, search_keys "Frankl union-closed sets conjecture" "union-closed family" "2211.09055" "2306.08824" "2610.02295"]
def FranklUnionClosedSetsConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (ℱ : Finset (Finset α)),
    2 ≤ ℱ.card → IsUnionClosed ℱ →
      ∃ a ∈ ℱ.biUnion id, (1 : ℝ) / 2 ≤ elemFreq ℱ a

end TruthMines.UnionClosedProtocolCeiling
