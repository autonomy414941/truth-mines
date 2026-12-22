module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.EnergyTail
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.RateComparison
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.PeriodicMoments

/-!
# A joint mean-square approximation of scaled plaquette energies

The cost is divided by the number of observations by expressing the
conclusion as a sum bound. The same statement covers empty lists.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core

variable {N : ℕ} {L b : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {β : ℝ}
    {ι : Type} {p : ι → BoxPlaquette b}

/-- Squared Euclidean transport cost, for the coupling in the window. -/
def Window.squareCost (W : Window N L β p) (i : ι) :=
  ∫ ω, (W.actual ω i - W.free ω i) ^ 2 ∂W.P

variable [Fintype ι]

private theorem Window.sum_square (W : Window N L β p) (hN : 2 ≤ N)
    (he : Real.exp 1 < β) {A H : ℝ} (hh : 0 < H)
    (hw : ∑ i, W.cost i ≤ (Fintype.card ι : ℝ) *
      (1 / β ^ ((1 : ℝ) / 48) * (A * rate β)))
    (hm : ∀ r : Plaquette4D L, wilsonExpectation N L β
      (fun U => Real.exp (torusPlaqDefect β r U)) ≤ H * β ^ (4 * (N ^ 2 - 1))) :
    let D := N ^ 2 - 1
    (∀ i, Integrable (fun ω => (W.actual ω i - W.free ω i) ^ 2) W.P) ∧
    (∑ i, W.squareCost i) ≤ (Fintype.card ι : ℝ) *
      (squaredConstant D A H (D * majorantIntegral) * rate β ^ 2) := by
  intro D
  have hd : 1 ≤ D := by unfold D; have := Nat.pow_le_pow_left hN 2; omega
  have hk := cutoff_nonneg D he
  have hb (i : ι) := W.square_bound hN i hk hm
  refine ⟨fun i => (hb i).1, ?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity :
    0 ≤ 2 * cutoff D β)) le_rfl).trans ?_
  rw [mul_left_comm (2 * cutoff D β), ← mul_add]
  have hg : 0 ≤ D * majorantIntegral := mul_nonneg (Nat.cast_nonneg _) majorant_nonneg
  exact mul_le_mul_of_nonneg_left (cost_rate hd he A hh.le hg) (Nat.cast_nonneg _)

/-- One joint coupling to independent Maxwell colours. The mean squared
energy discrepancy per observation is O((log β)² β^(−1/24)). All-even
tori have a polynomial size threshold. General periods are allowed
above a second threshold depending on β. -/
theorem joint_square (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∃ m : ℕ,
      ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], (∀ i, 8 * tileScale β + 8 ≤ L i) →
      ((∀ i, Even (L i)) ∨ (∀ i, m ≤ L i)) →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ {ι : Type} [Fintype ι] (p : ι → BoxPlaquette b), ∃ W : Window N L β p,
        (∀ i, Integrable (fun ω => (W.actual ω i - W.free ω i) ^ 2) W.P) ∧
        (∑ i, W.squareCost i) ≤ (Fintype.card ι : ℝ) * (C * rate β ^ 2) := by
  obtain ⟨A, ha, hj⟩ := joint_curvature hN
  obtain ⟨H, hh, ht⟩ := Cover.periodic_moment hN
  let D := N ^ 2 - 1
  have hd : 1 ≤ D := by unfold D; have := Nat.pow_le_pow_left hN 2; omega
  have hg : 0 ≤ D * majorantIntegral := mul_nonneg (Nat.cast_nonneg _) majorant_nonneg
  refine ⟨_, squaredConstant_pos hd ha hh hg, ?_⟩
  filter_upwards [hj, ht] with β hβ htβ
  obtain ⟨he, _, _, h⟩ := hβ
  obtain ⟨m, hm⟩ := htβ
  refine ⟨m, ?_⟩
  intro L inst hL hp b hb ι instι p
  have h4 : ∀ i, 4 ≤ L i := fun i => by have := hL i; omega
  obtain ⟨W, hw⟩ := h L hL hb p
  exact ⟨W, W.sum_square hN he hh hw (hm L h4 hp)⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
