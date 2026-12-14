module

public import TruthMines.AngularMoments.Budget
public import TruthMines.AngularMoments.Upper
public import TruthMines.AngularMoments.Lower

/-!
# Sharp critical transport from mixed projected first distances
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

open TruthMines.SlicingSharpness (Inside)

variable {d : ℕ} {r q δ D B : ℝ} {μ : Measure (Space d)}

/-- At and above log(1/δ) the upper bound only needs the weak tail. -/
structure Admissible (μ : Measure (Space d)) (q δ B : ℝ) : Prop where
  tail : Tails μ q 1
  moment : depth δ ≤ B ∨ (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ B)

lemma Admissible.selected_bound (a : Admissible μ q δ B) :
    Available μ q D (selected δ D B) := by
  refine ⟨a.tail,?_⟩
  unfold selected
  split_ifs with h
  · exact Or.inl rfl
  exact Or.inr (a.moment.resolve_left h)

/-- The upper theorem holds for arbitrary, possibly unbounded Borel
probabilities. The matching examples can have bounded support. Both
constants are uniform over all sufficiently small angular budgets and
the entire range of the extra moment bound B. -/
theorem sharp [NeZero d] (A : Setting d r q) :
    let s := critical d r q
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {δ B : ℝ}, 0 < δ → 4*q ≤ depth δ → 1 ≤ B →
    (∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      Admissible μ q δ B → Admissible ν q δ B → mixed μ ν r ≤ δ →
      ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
        Integrable (fun z => dist z.1 z.2 ^ s) γ ∧
        ∫ z, dist z.1 z.2 ^ s ∂γ ≤ C * modulus d r q δ B) ∧
    (∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∃ R, Inside μ R ∧ Inside ν R) ∧ Tails μ q 1 ∧ Tails ν q 1 ∧
      (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ min B (depth δ)) ∧
      (Integrable (fun x => ‖x‖^q) ν ∧ ∫ x, ‖x‖^q ∂ν ≤ min B (depth δ)) ∧
      mixed μ ν r ≤ δ ∧
      ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
        Integrable (fun z => dist z.1 z.2 ^ s) γ ∧
        c * modulus d r q δ B ≤ ∫ z, dist z.1 z.2 ^ s ∂γ) := by
  intro s
  obtain ⟨C,hC,hu⟩ := upper A
  obtain ⟨c,hc,hl⟩ := lower A
  refine ⟨c,C*4,hc,by positivity,?_⟩
  intro δ B hδ hd hB
  obtain ⟨D,h⟩ := budget_exists A.low hδ (by linarith [A.tail] : 1 ≤ depth δ)
  obtain ⟨h₁,h₂⟩ := h.compare A hδ hB
  constructor
  · intro μ ν _ _ hm hn he
    obtain ⟨γ,hγ,ha,hb,hi,hg⟩ := hu (h.upper_regime hB)
      hm.selected_bound hn.selected_bound (he.trans_eq h.eq.symm)
    exact ⟨γ,hγ,ha,hb,hi,hg.trans ((mul_le_mul_of_nonneg_left h₂ hC.le).trans_eq
      (mul_assoc ..).symm)⟩
  obtain ⟨μ,ν,hm,hn,hs,ha,hb,hx,hy,he,hg⟩ := hl (h.lower_regime hB) (hd.trans h.low)
  refine ⟨μ,ν,hm,hn,hs,ha,hb,hx,hy,he.trans_eq h.eq,?_⟩
  intro γ hγ hL hR
  obtain ⟨hi,hj⟩ := hg γ hγ hL hR
  exact ⟨hi,(mul_le_mul_of_nonneg_left h₁ hc.le).trans hj⟩

end TruthMines.AngularMoments
