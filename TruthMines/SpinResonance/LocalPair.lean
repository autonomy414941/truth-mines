module

public import TruthMines.SpinResonance.Commutator
public import TruthMines.SpinResonance.Recurrence

@[expose] public noncomputable section

namespace TruthMines.SpinResonance

open Set MeasureTheory Filter

/-- x and x+n+1 are fixed before the volume, the entire set of
conserved projections, and their locations are chosen. -/
def Forced (ω : ℤ → ℝ) (x : ℤ) (n : ℕ) : Prop :=
  ∀ N : ℕ, x + n + 1 + buffer n ≤ N → ∀ {J : Type} (L : Labels (fields N ω) J) (loc : J → ℤ),
    Leakage L loc x (n+1) ∨ Leakage L loc (x+n+1) (n+1)

variable {ω : ℤ → ℝ} {x : ℤ} {W : ℝ} {n K : ℕ}

theorem Resonance.force (h : Resonance W (readWindow n x ω)) (hW : 512 ≤ W)
    (hx : 1 ≤ x - buffer n) (hs : ∀ N, PolarizedSimple (fields N ω)) :
    Forced ω x n := by
  intro N hN J L loc
  have hS := read_window (magnon_norm N) (ω := ω) (x := x) (n := n) (H := xxz (fields N ω))
    (fun i hi => magnon_column (by linarith [hi.1]) (by linarith [hi.2]) ω)
  have he := h.distant hW hS (xxz_symm _) L.centered_compatible (magnon_norm _ _)
    (magnon_norm _ _) (L.detected (hs N) _) loc x
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc] at he
  exact he.imp (L.leakage_of_distant (hs N)) (L.leakage_of_distant (hs N))

/-- The probability for one pair, with arbitrary length extensions in
the same disorder sample. This upper bound also applies to outer measure. -/
theorem single_pair_bound (hs : 512*4^K ≤ W) (n : ℕ) (x : ℤ) (hx : 1 ≤ x - buffer n) :
    (iid W).real {ω | ¬Forced ω x n} ≤ 1 - rate W K n := by
  have hW := scale_admissible hs
  have hm := readWindow_law W n x
  apply le_trans (b := (iid W).real (readWindow n x ⁻¹' (success W K n)ᶜ))
  · apply ENNReal.toReal_mono (measure_ne_top (iid W) _) ∘ measure_mono_ae
    filter_upwards [ae_polarized (by linarith : 0 < W)] with ω hω
    exact fun hn he => hn ((success_resonant hs he).force hW hx hω)
  · rw [hm.measureReal_preimage (success_measurable W K n).compl.nullMeasurableSet,
      measureReal_compl (success_measurable W K n), probReal_univ]
    exact sub_le_sub_left (probability_lower hs n) _

/-- A nonasymptotic amplification bound in a finite prefix. -/
theorem many_pairs_bound (hs : 512*4^K ≤ W) (n m : ℕ) :
    (iid W).real {ω | ¬∃ x : ℤ, 1 ≤ x - buffer n ∧
      x + n + 1 + buffer n ≤ ((5*n+6)*m : ℕ) ∧ Forced ω x n} ≤
      Real.exp (-(m:ℝ) * rate W K n) := by
  have hW := scale_admissible hs
  apply le_trans _ (missed_probability hs n m)
  apply ENNReal.toReal_mono (measure_ne_top (iid W) _) ∘ measure_mono_ae
  filter_upwards [ae_polarized (by linarith : 0 < W)] with ω hω
  intro hn
  refine mem_univ_pi.mpr fun i hi => hn ⟨start n i.val, (start_bounds i.isLt n).1,
    (start_bounds i.isLt n).2, ?_⟩
  exact (success_resonant hs hi).force hW (start_bounds i.isLt n).1 hω

/-- A single probability-one event works for every sufficiently large
distance, for every extending volume, and for all complete bit systems. -/
theorem almost_sure_pairs (hK : 0 < K) (hs : 512*4^K ≤ W) :
    ∀ᵐ ω ∂iid W, ∀ᶠ n : ℕ in atTop, ∃ x : ℤ,
      1 ≤ x - buffer n ∧ x + n + 1 + buffer n ≤ lengthBound W K n ∧ Forced ω x n := by
  have hW := scale_admissible hs
  filter_upwards [recurring_resonance hK hs, ae_polarized (by linarith : 0 < W)] with ω hω hp
  filter_upwards [hω] with n hn
  obtain ⟨x,hx,hb,hr⟩ := hn
  exact ⟨x,hx,hb,hr.force hW hx hp⟩

end TruthMines.SpinResonance
