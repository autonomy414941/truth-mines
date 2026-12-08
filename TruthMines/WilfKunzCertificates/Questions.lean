import TruthMines.Frontier
import TruthMines.WilfKunzCertificates.Main

/-! # Wilf counterexamples at fixed embedding dimension and Zhai's limiting density -/

namespace TruthMines.WilfKunzCertificates

/-- At every fixed embedding dimension `e`, only finitely many numerical semigroups violate
Wilf's inequality `c(S) ≤ e(S) n(S)`. -/
@[open_question, search_keys "Wilf's conjecture" "embedding dimension" "finitely many counterexamples"]
def FiniteWilfCounterexamplesAtFixedEmbeddingDim : Prop :=
  ∀ e : ℕ, ({S : AddSubmonoid ℕ | ∃ hS : IsNumericalSemigroup S,
    embeddingDim S hS = e ∧ e * leftCount S hS < conductor S hS}).Finite

theorem finiteWilfCounterexamplesAtFixedEmbeddingDim_proved :
    FiniteWilfCounterexamplesAtFixedEmbeddingDim :=
  finite_wilf_counterexamples_fixed_embedding_dim

/-- Zhai's equality question (Zhai, §5, Question 1): for every `e ≥ 3`, the limit as
`M → ∞` of `F(M, e) = inf { n(S)/c(S) : e(S) = e, m(S) > M }` equals `1 / e`. -/
@[open_question, search_keys "Zhai" "Wilf's conjecture" "asymptotic density" "numerical semigroup"]
def ZhaiLimitingDensityEqualsInverseEmbeddingDim : Prop :=
  ∀ e : ℕ, 3 ≤ e → ∀ L : ℝ,
    Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L) → L = 1 / (e : ℝ)

theorem zhaiLimitingDensityEqualsInverseEmbeddingDim_refuted :
    ¬ ZhaiLimitingDensityEqualsInverseEmbeddingDim := by
  intro h
  obtain ⟨L, hL, -⟩ := zhai_limit_exists_and_ge (e := 3) le_rfl
  exact zhai_limit_ne_inv (e := 3) le_rfl hL (h 3 le_rfl L hL)

end TruthMines.WilfKunzCertificates
