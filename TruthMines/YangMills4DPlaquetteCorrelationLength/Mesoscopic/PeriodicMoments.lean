module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Gluing
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.ExponentialProduct
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.SoftSource

/-!
# One-site exponential bounds with arbitrary periodic lengths

At fixed β one can make the surface-to-volume cost smaller than
the source strength by taking all periods sufficiently long. This is
used for thermodynamic limits. The even-torus estimate retains a
smaller explicit size threshold.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

namespace Cover

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

private theorem transfer_moment (hN : 1 ≤ N) {β θ H : ℝ}
    (hβ : 0 ≤ β) (hθ : 0 < θ) (hs : θ * Real.exp (2 * β) ≤ 1 / 2)
    (hL : ∀ i, 4 * (12 * β + 1) ≤ θ * (L i : ℝ)) (d : Direction)
    (hp : ∀ S : Finset (Site4D (doubled L)), wilsonExpectation N (doubled L) β
      (fun U => ∏ x ∈ S, obs β d x U) ≤ H ^ S.card)
    (x : Site4D L) :
    wilsonExpectation N L β (obs β d x) ≤ 2 * H + 2 := by
  have h2 := (compareZ hN hβ hθ.le (hs.trans (by norm_num)) d hL).2
  have h3 := source_even_bound hN hβ hθ.le hs d hp
  have h4 := (compareZ hN hβ (le_refl (0 : ℝ)) (by simp) d hL).1
  rw [card_eq, Nat.cast_mul] at h2 h3 h4
  have hn : 0 < Fintype.card Label := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  have hv : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨0⟩
  have hz : 0 < modifiedZ N L β 0 d := by
    rw [modifiedZ_zero]
    exact partitionFunction_pos _ _ _
  exact source_compare hn (by positivity) hz hθ (source_lower N L β θ d x) h2 h3 h4

/-- The side threshold on arbitrary tori may depend on β. When every side
is even, the only size requirement is that each side be at least four. -/
theorem periodic_moment (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∃ m : ℕ,
      ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], (∀ i, 4 ≤ L i) →
      ((∀ i, Even (L i)) ∨ (∀ i, m ≤ L i)) → ∀ p : Plaquette4D L,
        wilsonExpectation N L β (fun U => Real.exp (torusPlaqDefect β p U)) ≤
          C * β ^ (4 * (N ^ 2 - 1)) := by
  obtain ⟨C, hC, he⟩ := exponential_products hN
  refine ⟨2 * C + 2, by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with β h hβ
  let θ := (1 / 2 : ℝ) / Real.exp (2 * β)
  have ht : 0 < θ := by unfold θ; positivity
  have hs : θ * Real.exp (2 * β) ≤ 1 / 2 := (div_mul_cancel₀ _ (Real.exp_pos _).ne').le
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * (12 * β + 1) / θ)
  refine ⟨m + 4, ?_⟩
  intro L inst hmin hL p
  rcases hL with hev | hL
  · rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
    have hb := h L hev hmin μ ν hμν {x}
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) (pow_nonneg
      (zero_le_one.trans hβ) _))
  have hL' (i : Fin 4) : 4 * (12 * β + 1) ≤ θ * L i := by
    rw [mul_comm θ, ← div_le_iff₀ ht]
    exact hm.le.trans (by exact_mod_cast (show m ≤ L i from by have := hL i; omega))
  have h4 (i : Fin 4) : 4 ≤ doubled L i := by have := hL i; unfold doubled; omega
  have heven (i : Fin 4) : Even (doubled L i) := even_two_mul _
  rcases p with ⟨⟨x, d⟩, hd⟩
  have hpp := h (doubled L) heven h4 d.1 d.2 hd
  have hub := transfer_moment (by omega : 1 ≤ N) (zero_le_one.trans hβ)
    ht hs hL' ⟨d, hd⟩ hpp x
  refine hub.trans ?_
  linarith only [one_le_pow₀ hβ (n := 4 * (N ^ 2 - 1))]

end Cover

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
