module

public import TruthMines.Results.SubWeyl.Power

/-!
# Frequencies and compact families of amplitudes

For a jointly smooth family on a fixed compact parameter set, all
fixed derivatives have uniform bounds on the support.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real
open scoped ContDiff

def character (f : ℝ → ℂ) (p x : ℝ) := f x * wave (p*log x)

def conductor (p q : ℝ) := (2+|p|)*(2+|q|)

theorem conductor_ge (p q : ℝ) : 1 ≤ conductor p q :=
  one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg p]) (by linarith [abs_nonneg q])

theorem conductor_pos (p q : ℝ) : 0 < conductor p q := zero_lt_one.trans_le (conductor_ge p q)

variable {L : Scale} {K : Set ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

theorem compact_light {F : E → ℝ → ℂ} (hc : IsCompact K) (hu : IsCompact U)
    (hF : Joint F) (hs : ∀ a ∈ U, tsupport (F a) ⊆ K) {θ : ℕ → E}
    (hθ : ∀ i, θ i ∈ U) : Light L (fun i => F (θ i)) := by
  refine SymbolOn.light ?_ (Eventually.of_forall fun i => hs _ (hθ i)) hc
  refine ⟨Eventually.of_forall fun _ => hF.slice _,?_⟩
  intro k
  obtain ⟨C,h⟩ := (hu.prod hc).exists_bound_of_continuousOn
    (hF.jet k).continuous.continuousOn
  exact SoftOn.of_const (C := C) (Eventually.of_forall fun i x hx =>
    h (θ i,x) ⟨hθ i,hx⟩)

end TruthMines.Results.SubWeyl
