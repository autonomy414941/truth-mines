module

public import TruthMines.RadialProjections.Rates

/-!
# A joint witness for Zolotarev discrepancy and all transport plans
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n m p : ℕ} {h H D z b s t K : ℝ}

/-- A single test lies below the cost of *every* plan for this pair. -/
def Attains (μ ν : Measure (Space d)) (p : ℕ) (T : ℝ) :=
  ∃ f, Coordinate f p ∧ Integrable f μ ∧ Integrable f ν ∧ T ≤ gap μ ν f ∧
    ∀ γ : Measure (Space d × Space d), IsProbabilityMeasure γ → γ.fst = μ → γ.snd = ν →
      Integrable (fun z => dist z.1 z.2 ^ p) γ ∧ gap μ ν f ≤ ∫ z, dist z.1 z.2 ^ p ∂γ

lemma samples (hp : 0 < p) (hps : (p:ℝ) < s) (hH : 0 < H)
    (hf : Smooth (bell (n+2)) p H) (hb : 0 < b) (hz : 0 < z) (hu : z ≤ 1) (hD : b*z ≤ D)
    {T : ℝ} (hT : T ≤ reward (n+2) p H * (b*(s/(s-p))) * z ^ exponent (n+2) p)
    {P : Measure (Space (n+2)) → Prop}
    (hP : ∀ t : ℝ, 0 < t → t^p = b/reach (n+2) p ^ p →
      ∀ μ : Measure (Space (n+2)), IsProbabilityMeasure μ → Inside μ (reach (n+2) p) →
        P (radiate μ s t)) :
    ∃ μ ν : Measure (Space (n+2)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      P μ ∧ P ν ∧ Projected μ ν p D ∧ Attains μ ν p T := by
  let d := n+2
  have ha : 0 < reach d p := size_pos ..
  have hs := one_lt_shape hp hps
  obtain ⟨t,ht,he⟩ := dilator hp ha hb
  obtain ⟨m,hm,hl,hh⟩ := resolution hp (price_one d p) hz hu d
  have : NeZero m := ⟨hm.ne'⟩
  let h := width d p / (m:ℝ)^2
  have hw : Spacing (steps (n+2) p) m h := spacing _ hm
  let U := sample n m p h s t
  have hprob (a : Bool) : IsProbabilityMeasure (U a) := sample_prob n p h t hs a
  have hbud (a : Bool) : P (U a) := hP t ht he _ inferInstance (hw.pair_bound n p a)
  have hi (a : Bool) : Integrable (fun x => ‖x‖^p) (U a) := by
    have hj := (radiate_bound (hw.pair_bound n p a) hs ht ha (Nat.cast_nonneg p) hps).1
    simp only [Real.rpow_natCast] at hj
    exact hj
  obtain ⟨g,hg,hz',hg',hc⟩ := hw.witness ht hp hps hH hf
  have hj : Integrable g (U false) := (integrable_zero _ _ _).congr (EventuallyEq.symm (hz'.zero hp))
  exact ⟨U true,U false,hprob _,hprob _,hbud _,hbud _,
    projected_mono (hw.projected hp hps ht) ((bill_le hm hb he hl).trans hD),
    g,coordinate_of_smooth hg,hg',hj,hT.trans ((return_le hm hH hb hps he hh).trans hc),
    fun _ _ h1 h2 => hz'.plan hg hp hg' (hi true) (hi false) h1 h2⟩

end TruthMines.RadialProjections
