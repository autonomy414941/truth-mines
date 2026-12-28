-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.Statement
public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.GlobalPairEuler
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Continuation

/-! The unconditional number-field Beyond Endoscopy evaluation, with
the literal projective-conic signs and ungrouped ideal summation. -/
@[expose] public noncomputable section

open NumberField Filter
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical Topology
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

variable {K : Type} [Field K] [NumberField K]

private theorem beKloostermanClosedForm_unit_mul (c : 𝓞 K) (u : (𝓞 K)ˣ) (z : ℂ) :
    beKloostermanClosedForm K ((u:𝓞 K)*c) z = beKloostermanClosedForm K c z := by
  have H : Ideal.span {(u:𝓞 K)*c}=Ideal.span {c} := by
    rw [←Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr u.isUnit]
    simp
  simp [beKloostermanClosedForm,H]

theorem unconditional_beyond_endoscopy_kloosterman_dirichlet_series :
    Claim.unconditional_beyond_endoscopy_kloosterman_dirichlet_series := by
  intro K _ _
  refine ⟨uniformizerFamily_exists K,cosetSection_exists K,?_,?_⟩
  · intro p₁ p₂ rep₁ rep₂ hp₁ hp₂ hr₁ hr₂ c a d ha hd
    exact beKloostermanSum_invariant p₁ p₂ hp₁ hp₂ rep₁ rep₂ hr₁ hr₂ c ha hd
  · intro c hc
    obtain ⟨g,hg,_⟩:=existsContinuation K
    refine ⟨beContinuation c g,beContinuation_meromorphic c hg,?_,
      fun z hz hne=>beContinuation_analytic c hg hz hne,beContinuation_residue hc hg⟩
    intro z hz
    refine ⟨beContinuation_closed hc hg hz,?_⟩
    intro p rep u hp hrep
    rw [beContinuation_closed hc hg hz,←beKloostermanClosedForm_unit_mul c u z]
    exact actual_double_hasSum p hp rep hrep (mul_ne_zero u.ne_zero hc) hz

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
