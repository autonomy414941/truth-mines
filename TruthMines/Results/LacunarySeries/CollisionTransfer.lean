module

public import TruthMines.Results.LacunarySeries.Clusters
public import TruthMines.Results.LacunarySeries.Transfer
public import TruthMines.Results.LacunarySeries.Spread
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# Cancellation for the Taylor coefficients of a polynomial relation

Only finitely many labels can occur in an exact representation of a
fixed weight by a bounded number of summands. We wait until the moving
window has stabilized on those labels before applying the cluster argument.
-/


@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type} [Fintype d]


open MvPolynomial

variable {s : Scale} {f : Frame S s} {b x : ℝ} {D : ℕ} {B : Multiset ℝ}

variable {ι : Type} [Fintype ι] {y : ι → ℂ} {v : ℝ → ι → s.Residue}
  {p : MvPolynomial ι PeriodComplex}

/-- The coefficient map into the residue field, through the constants. -/
def Scale.fromPeriods (s : Scale) : PeriodComplex →+* s.Residue :=
  (algebraMap ℂ s.Residue).comp (algebraMap PeriodComplex ℂ)

instance (s : Scale) : CharZero s.Residue :=
  charZero_of_injective_algebraMap (algebraMap ℂ s.Residue).injective

theorem cancellation_of_expansions (g : DiscreteProfile f.E)
    (hb : b < 0) (he : f.factor = magnitude s b) (hp : aeval y p = 0)
    (hx : ∀ a : ℝ, 0 < a → ∀ i,
      ∃ P, Expands f a 1 (y i) P ∧
        (∀ᶠ k in (atTop : Filter ℝ), constantCoeff (P k) = algebraMap ℂ s.Residue (y i)) ∧
        ∀ r ∈ f.E, ∀ᶠ k in (atTop : Filter ℝ), pderiv r (P k) = C (v r i)) :
    Cancellation f.E p.totalDegree
      (response s.fromPeriods (fun i => algebraMap ℂ s.Residue (y i)) v p) := by
  intro B hB hD hother
  let w := evaluation S f.σ
  let t := (B.sum • f.V) w
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ -w.val.weight * a < t := by
    obtain ⟨a,ha⟩ := exists_gt (max 0 (-t / w.val.weight))
    obtain ⟨ha,hb⟩ := max_lt_iff.mp ha
    rw [div_lt_iff₀ w.val.weight_pos] at hb
    exact ⟨a,ha,by nlinarith⟩
  choose P hP h₀ h₁ using hx a ha
  have hex := Expands.polynomial ha.le (fun c : PeriodComplex => Expands.period f a c.property) hP p
  rw [hp] at hex
  obtain ⟨ε,hε,hgap⟩ := g.below B.sum p.totalDegree
  have hc : 0 < f.c * ‖f.F‖ + 1 := by have := f.nonneg; positivity
  have hv := norm_pos_iff.mpr f.ne
  let δ := ε * ‖f.V‖ / (f.c * ‖f.F‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hfin := g.window (b := B.sum) hε
  have hdir : ∀ᶠ k in (atTop : Filter ℝ), ∀ r ∈ f.E ∩ Set.Icc ε B.sum, ∀ i,
      pderiv r (P i k) = C (v r i) :=
    (eventually_all_finite hfin).mpr fun r hr => eventually_all.mpr fun i => h₁ i _ hr.1
  obtain ⟨k, ⟨hk, hck⟩, hget⟩ := ((hdir.and (eventually_all.mpr h₀)).and
    (Expands.extract hδ ha' hex)).exists
  obtain ⟨d,hd,z,A,hc',hz,hi,hl,hzero⟩ := hget
  have hrw (T : Multiset ℝ) (hm : ∀ r ∈ T, r ∈ f.E) (hc : T.card ≤ p.totalDegree)
      (hs : T.sum = B.sum) :
      response s.fromPeriods (fun i => algebraMap ℂ s.Residue (y i)) v p T =
        (∑ i, (z i).symbol).coeff T.toFinsupp := by
    rw [hz]
    apply Directions.response_eq
    refine ⟨hck, fun r hr => hk _ ⟨hm r hr, ?_, (g.elem_le_sum hm hr).trans_eq hs⟩⟩
    exact (hgap T hm hc (by linarith) hs.le).2 _ hr
  rw [hrw B hB hD rfl]
  refine Piece.sole_coefficient hb he hc' hi ?_ hzero ?_
  · intro i h
    by_contra! hlt
    have hu := (hl _ h)
    have hlt' := (mul_lt_mul_iff_left₀ hv).mp (((z i).distance B.sum).trans_lt
      ((lt_div_iff₀' hc).mp hu))
    have := (hgap _ (z i).mem (hc' i) (by linarith [(abs_lt.mp hlt').1]) hlt.le).1
    exact hlt.ne this
  · intro T hm hc hs hn
    rw [← hrw T hm hc hs]
    exact hother T hm hc hs hn

end TruthMines.LacunarySeries
