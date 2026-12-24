module

public import TruthMines.MixedRamification.Generic
public import TruthMines.MixedRamification.GraphComparison
public import TruthMines.MixedRamification.Markings

/-!
# Weight-one transport across the mixed ramification boundary

On both ramified systems the source tensor is recovered from the
same target tensor by two rational changes on the six-space and
actual maps between period tori. On their projective presentations
the maps have algebraic graphs.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

theorem mixed_graphs {m : ℤ} (hm : 0 < m) :
    GraphsCompare (form ℚ (m • source)) (form ℚ partner)
      sqrtFive (direct m 4 11) 5 auxiliary auxiliary ∧
    GraphsCompare (form ℚ (m • twist)) (form ℚ partner)
      sqrtFive (direct m 15 22) 5 auxiliary auxiliary :=
  ⟨(mixed_ks hm).1.graphs,(mixed_ks hm).2.graphs⟩

theorem odd_transport {m : ℤ} (hm : m = 1 ∨ m = 2 ∨ m = 6) :
    Marked (m • source) ∧ Marked (m • twist) ∧ Marked partner ∧
    Spin.Ramified 3 6 (m • source) ∧ Spin.Ramified 5 5 (m • twist) ∧
    ¬Witt.Fits ℚ_[3] (m • source) ∧ ¬Witt.Fits ℚ_[5] (m • twist) ∧
    (∃ f : Six →ₗ[ℚ] (Fin 8 → ℚ), Function.Injective f ∧
      ∀ x, form ℚ ambient (f x) = form ℚ partner x) ∧
    ¬regular.Countable ∧
    (∀ a ∈ regular, ExactPeriod (form ℚ (m • source)) a ∧
      ExactPeriod (form ℚ (m • twist)) a ∧ ExactPeriod (form ℚ partner) a) ∧
    GraphsCompare (form ℚ (m • source)) (form ℚ partner)
      sqrtFive (direct m 4 11) 5 auxiliary auxiliary ∧
    GraphsCompare (form ℚ (m • twist)) (form ℚ partner)
      sqrtFive (direct m 15 22) 5 auxiliary auxiliary := by
  have h : 0 < m := by omega
  obtain ⟨hs,ht,hp⟩ := seven_markings hm
  obtain ⟨_,_,h₃,h₅,_,_,e₃,e₅,he⟩ := mixed_lifts hm
  obtain ⟨hg,hr⟩ := generic_periods h
  exact ⟨hs,ht,hp,h₃,h₅,e₃,e₅,he,hg,hr,mixed_graphs h⟩

end Family

end

end TruthMines.MixedRamification
