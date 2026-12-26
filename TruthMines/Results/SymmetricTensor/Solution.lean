module

public import TruthMines.Results.SymmetricTensor.Statement
import TruthMines.Results.SymmetricTensor.Sample

/-! # Effective zero exclusion uniform in the symmetric powers -/

namespace TruthMines.Results.SymmetricTensor

open Filter

public theorem symmetricTensor : Claim.symmetricTensor := by
  intro ι m n l L μ a b c z f hm hL hs h hh hh' hz
  obtain ⟨hw,hzsq,hf,hQ,hU,hA⟩ := hs
  let u := 1/(100000000000*L)
  let ε := 1/1000000000/((m:ℝ)+1)
  have hl : 0 < L := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have huL : u*L = 1/100000000000 := by unfold u; field_simp
  have he : 10*u*L < 1/1000000000 := by linarith
  have he' : 10*u*(L/((m:ℝ)+1)) < ε := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right he (by positivity)
  have hep : 0 ≤ ε := by unfold ε; positivity
  have size : ((m:ℝ)+1)*ε = 1/1000000000 := mul_div_cancel₀ _ (by positivity)
  let w := fun j => u*μ u j
  have h1 : ∀ᶠ s in atTop, Upper (sample w s) m a ε :=
    simultaneous (fun i hi => sample_bound (hU i hi) (by positivity) hu hu' he')
  have h2 : ∀ᶠ s in atTop, Mixed (sample w s) m a b c ε := by
    unfold Mixed
    apply simultaneous
    intro i hi
    simpa only [zero_add,w] using sample_bound (hA i hi) (by positivity) hu hu' he'
  have h3 := sample_bound hQ hl hu hu' he
  have h4 := sample_zero hf hL hu hu' huL hh hh' hz
  obtain ⟨s,h₁,h₂,h₃,h₄⟩ := (h1.and (h2.and (h3.and h4))).exists
  exact incompatible h₁ hep size
    (sample_positive (fun j => mul_nonneg hu.le (hw u hu hu' j)) s)
    hm h₂ hzsq h₃ h₄

end TruthMines.Results.SymmetricTensor
