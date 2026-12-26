module

public import TruthMines.Results.VacuumSimilarityRigidity.Statement
import TruthMines.Results.VacuumSimilarityRigidity.MetricTangent

/-! # No nonflat connection tangent in a slowly varying vacuum interior -/

public section
set_option autoImplicit false

namespace TruthMines.Results.VacuumSimilarityRigidity

theorem noNonflatTangent.{u,v} : Claim.noNonflatTangent.{u,v} := by
  intro X _ _ _ _ g D hc ht hs hr r z
  have weak (A : Symbols) (h : StrongLimit (fun n => coefficients D (z.e n)) A) : Flat A := by
    intro a b i j ψ hψ
    exact tendsto_nhds_unique
      (weak_continuity h (zoom_regular hs r z) a b i j hψ)
      (weak_vanishes hs ht hc hr r z a b i j hψ)
  refine ⟨weak, ?_, ?_⟩
  · intro H hH h
    have lim := metric_strong hc ht hs z.atlas z.covers hH h (modelSymbols H)
      (fun _ _ _ _ _ => rfl)
    exact classical_flat_profile hH (weak _ lim)
  intro Y _ _ _ g' D' hc' ht' hs' e' he' hcov' h y hy
  have lim := metric_strong hc ht hs z.atlas z.covers (chart_profile g' he' hcov') h
    (coefficients D' e')
    (fun a i b _ hx => chart_symbols g' he' hc' ht' a i b (hcov' hx))
  exact smooth_flat hs' ht' he' hcov' (weak _ lim) hy

end TruthMines.Results.VacuumSimilarityRigidity
