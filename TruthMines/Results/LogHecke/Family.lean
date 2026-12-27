module

public import TruthMines.Results.LogHecke.Statement
public import TruthMines.Results.SubWeyl.Solution
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # The series in the critical-line claim is unambiguously specified -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.LogHecke

open Filter Topology Set
open scoped ComplexConjugate

open TruthMines.Results.SubWeyl DiscEight

theorem nonempty :
    ∃ ψ : Ideal R →*₀ ℂ, IsAngular ψ ∧
      ∀ j : ℤ, j ≠ 0 → ∃ L : ℂ → ℂ, Represents ψ j L := by
  obtain ⟨ψ,hψ,hn,hsep,_,_,g,_,L,hL,_⟩ := raySubWeyl
  refine ⟨ψ,⟨hψ,hn,hsep⟩,fun j hj => ?_⟩
  let q : NonzeroIdeal := ⟨⊤, top_ne_bot⟩
  have h := hL q (fun _ => 1) (fun _ _ => rfl) j hj
  refine ⟨_,h.1,fun s hs => ?_⟩
  exact (h.2 s hs).congr_fun fun _ => (one_mul _).symm

theorem Represents.unique {ψ : Ideal R →*₀ ℂ} {j : ℤ} {F G : ℂ → ℂ}
    (hF : Represents ψ j F) (hG : Represents ψ j G) : F = G := by
  have ha : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.1.analyticAt z
  refine ha.eq_of_eventuallyEq (fun z _ => hG.1.analyticAt z) (z₀ := 2) ?_
  have hr : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hr] with s hs
  exact (hF.2 s hs).unique (hG.2 s hs)

end TruthMines.Results.LogHecke
