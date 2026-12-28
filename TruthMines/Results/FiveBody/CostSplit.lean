module

public import TruthMines.Results.FiveBody.PassageCharge

/-!
# Splitting the work at the instantaneous phase cost

Charge the part already dominated by the phase cost directly. The
complement can have arbitrary measurability because we only need
an upper bound for the integral of a nonnegative indicator.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Real
variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {hm : ∀ i, 0 < M i}
    {p : Fin 5 ≃ ι} {q u : ℝ → Config ι} {a b c t T Q v U E : ℝ}

variable {C K H L : ℝ} {f g : ℝ → ENNReal}

lemma charge_remainder {s : Set ℝ} (hs : MeasurableSet s) (hg : AEMeasurable g (volume.restrict s))
    {D : ENNReal}
    (h : let R := {t ∈ s | g t < f t}
         (∫⁻ t in R, R.indicator f t) ≤ D) :
    (∫⁻ t in s, f t) ≤ (∫⁻ t in s, g t) + D := by
  let R := {t ∈ s | g t < f t}
  have he : (∫⁻ t, R.indicator f t) ≤ D := by
    have hu := lintegral_indicator_le (μ := volume) (R.indicator f) R
    rw [indicator_indicator,inter_self] at hu
    exact hu.trans h
  refine le_trans (b := ∫⁻ t in s, g t + R.indicator f t)
    (setLIntegral_mono' hs ?_) ?_
  · intro t ht
    rcases lt_or_ge (g t) (f t) with h'|h'
    · rw [indicator_of_mem (show t ∈ R from ⟨ht,h'⟩)]
      exact le_add_self
    · exact h'.trans le_self_add
  · rw [lintegral_add_left' hg]
    exact add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans he)

def Covered (hm : ∀ i, 0 < M i) (p : Fin 5 ≃ ι) (q u : ℝ → Config ι) (Q C K H L v t : ℝ)
    (price cost : ENNReal) :=
  price ≤ cost ∨
    (Important hm p q u Q K H L t ∧ AdmissibleWork hm p q u C K v t price)

theorem Stopped.compare_cost [DecidableEq ι] {A B : ℝ} (h : Stopped hm A B v T q u)
    (hp : Parameters hm A B U) (hz : Box M E (q 0,u 0)) (hT : T ≤ E)
    (hw : VisitConstants hm E v U Q C K H L)
    (h₀ : (labeled q u p).clearance₃ (labelMasses M hm p) 0 < Q)
    (hg : ∀ t ∈ Icc 0 T, MeetsSlabs hm p q u Q K H L t (g t))
    (hm' : AEMeasurable g (volume.restrict (Icc 0 T)))
    (ha : a ∈ Icc 0 T)
    (hf : ∀ t ∈ Icc a T, Covered hm p q u Q C K H L v t (f t) (g t)) :
    ENNReal.ofReal (1/(1+2*K)^3) ≤ (∫⁻ t in Icc 0 T, g t) ∨
    (∫⁻ t in Icc a T, f t) ≤ (1+ENNReal.ofReal (512000*π*C^6)) * ∫⁻ t in Icc 0 T, g t := by
  classical
  let R := {t ∈ Icc a T | g t < f t}
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have he (t : ℝ) (ht : t ∈ R) := (hf t ht.1).resolve_left ht.2.not_ge
  have hi : ∀ t ∈ R, t ∈ Icc 0 T ∧ Important hm p q u Q K H L t :=
    fun t ht => ⟨hsub ht.1,(he t ht).1⟩
  have hh : ∀ t ∈ Icc 0 T, R.indicator f t ≠ 0 →
      AdmissibleWork hm p q u C K v t (R.indicator f t) := by
    intro t _ hn
    have ht : t ∈ R := by by_contra hu; simp [hu] at hn
    rw [indicator_of_mem ht]
    exact (he t ht).2
  rcases h.sum_charges hp hz hT hw h₀ hi hh hg with h'|h'
  · exact Or.inl h'
  right
  rw [add_mul,one_mul]
  exact (charge_remainder measurableSet_Icc (hm'.mono_measure
    (Measure.restrict_mono hsub le_rfl)) h').trans
    (add_le_add (lintegral_mono_set hsub) le_rfl)

end TruthMines.FiveBody
