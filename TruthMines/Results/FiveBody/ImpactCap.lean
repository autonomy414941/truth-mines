module

public import TruthMines.Results.FiveBody.TripleCoverage

/-!
# Choosing the impact and spin constants before the speed scale
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open PhaseChange

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {t T A B U E C F K v k : ℝ}

variable {N G D : ℝ} {i j : ι}

open Real

structure ImpactCap (hm : ∀ i, 0 < M i) (E G N K : ℝ) : Prop where
  fixed : 4 ≤ K
  small : N+1 ≤ K
  triple : N+G*N ≤ K
  exclude : 4*N*(N+G*N) ≤ K
  energy : ∀ p, 128*momentumLimit hm p E ≤ K
  impulse : ∀ p, let m := labelMasses M hm p
    128*π*(8*m.triple.μ*m.total) ≤ m.triple.μ⁻¹*K

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem impact_cap_eventually (hm : ∀ i, 0 < M i) (E G N : ℝ) :
    ∀ᶠ K in atTop, ImpactCap hm E G N K := by
  have he : ∀ᶠ K in atTop, ∀ p, 128*momentumLimit hm p E ≤ K :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hi : ∀ᶠ K in atTop, ∀ p, let m := labelMasses M hm p
      128*π*(8*m.triple.μ*m.total) ≤ m.triple.μ⁻¹*K := by
    refine eventually_all.mpr fun p => ?_
    let m := labelMasses M hm p
    filter_upwards [eventually_ge_atTop (m.triple.μ * (128*π*(8*m.triple.μ*m.total)))] with K hk
    exact (le_inv_mul_iff₀ m.triple.μ_pos).mpr hk
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (N+1),
    eventually_ge_atTop (N+G*N),eventually_ge_atTop (4*N*(N+G*N)),he,hi]
    with K h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

omit [DecidableEq ι] in
lemma MatchedCap.positive (hn : MatchedCap hm B U G N) : 0 < N :=
  zero_lt_one.trans_le (hn.base.trans hn.ceiling)

lemma impact_data (hp : Parameters hm A B U) (E : ℝ) :
    ∃ G N K F, 2*(2*A+6) ≤ G ∧ A/2 ≤ G ∧ MatchedCap hm B U G N ∧
      ImpactCap hm E G N K ∧ DirectCap hm E U G N F ∧ ∀ p, SlabCap hm p E U K F := by
  let G := 2*(2*A+6)
  have hg : 1 ≤ G := by unfold G; linarith [hp.size]
  obtain ⟨N,hn⟩ := (matched_cap_eventually hm B U hg).exists
  obtain ⟨K,hk⟩ := (impact_cap_eventually hm E G N).exists
  have hs : ∀ᶠ F in atTop, ∀ p, SlabCap hm p E U K F :=
    eventually_all.mpr fun p => slab_cap_eventually hm p E U K
  obtain ⟨F,hf,hs'⟩ := ((direct_cap_eventually hm E U G N).and hs).exists
  exact ⟨G,N,K,F,le_rfl,by unfold G; linarith [hp.size],hn,hk,hf,hs'⟩

end TruthMines.FiveBody
