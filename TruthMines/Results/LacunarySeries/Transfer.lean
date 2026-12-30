module

public import TruthMines.Results.LacunarySeries.Expansion
public import TruthMines.Results.LacunarySeries.Interpolation
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# From expansions to algebraic independence

The coefficients of a polynomial relation may themselves be values of
other series. Their expansions carry no distinguished labels. The degree
budget in the substitution is therefore the actual total degree of the
relation over this larger coefficient ring.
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

variable {s : Scale} {f : Frame S s} {a : ℝ} {D D' : ℕ} {x y : ℂ}
  {Y Z : ℝ → MvPolynomial ℝ s.Residue}


namespace Expands

variable {ι : Type} {z : ι → ℂ} {P : ι → ℝ → MvPolynomial ℝ s.Residue}

theorem pow (hx : Expands f a 1 x Y) (ha : 0 ≤ a) (n : ℕ) :
    Expands f a n (x ^ n) (fun k => Y k ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using period f a (one_mem PeriodComplex)
  | succ n ih => simpa only [pow_succ] using ih.mul hx ha

theorem prod (A : Finset ι) (D : ι → ℕ) (ha : 0 ≤ a)
    (h : ∀ i ∈ A, Expands f a (D i) (z i) (P i)) :
    Expands f a (∑ i ∈ A, D i) (∏ i ∈ A, z i) (fun k => ∏ i ∈ A, P i k) := by
  induction A using Finset.induction_on with
  | empty => simpa using period f a (one_mem PeriodComplex)
  | @insert i A hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using h.1.mul (ih h.2) ha

theorem sum (A : Finset ι) (h : ∀ i ∈ A, Expands f a D (z i) (P i)) :
    Expands f a D (∑ i ∈ A, z i) (fun k => ∑ i ∈ A, P i k) := by
  induction A using Finset.induction_on with
  | empty => simpa using (period f a (zero_mem PeriodComplex)).mono (Nat.zero_le D)
  | @insert i A hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

variable {R : Type} [CommRing R] [Algebra R ℂ]

theorem polynomial (ha : 0 ≤ a)
    (hc : ∀ c : R, Expands f a 0 (algebraMap R ℂ c) (fun _ => s.embed (algebraMap R ℂ c)))
    (hx : ∀ i, Expands f a 1 (z i) (P i)) (p : MvPolynomial ι R) :
    Expands f a p.totalDegree (aeval z p) (fun k =>
      substLabels ((algebraMap ℂ s.Residue).comp (algebraMap R ℂ)) (fun i => P i k) p) := by
  have he (m : ι →₀ ℕ) (hm : m ∈ p.support) :
      Expands f a p.totalDegree (aeval z (monomial m (p.coeff m))) (fun k =>
        substLabels ((algebraMap ℂ s.Residue).comp (algebraMap R ℂ)) (fun i => P i k)
          (monomial m (p.coeff m))) := by
    have H := (hc (p.coeff m)).mul
      (prod m.support (fun i => m i) ha (fun i _ => (hx i).pow ha (m i))) ha
    rw [zero_add] at H
    simp only [aeval_monomial, substLabels, eval₂Hom_monomial, RingHom.comp_apply]
    exact H.mono (le_totalDegree hm)
  have hc' := sum p.support he
  simp only [← map_sum, ← p.as_sum] at hc'
  exact hc'

end Expands

/-- A family with first-order expansions in an exposed direction is
algebraically independent over any ring admitting label-free expansions. -/
theorem independence_of_expansions {ι R : Type} [Fintype ι] [CommRing R] [Algebra R ℂ]
    [IsDomain R] [CharZero R] (z : ι → ℂ)
    {ord : ι → ℕ} (ho : Function.Injective ord) {ρ : ℝ} (g : Gaps f.E ρ)
    (hne : f.E.Nonempty) {M : ℝ → s.Residue}
    (hi : Set.InjOn M f.E) (ht : ∀ r ∈ f.E, Transcendental ℂ (M r))
    (hf : Function.Injective (algebraMap R ℂ))
    (hc : ∀ a : ℝ, 0 < a → ∀ c : R,
      Expands f a 0 (algebraMap R ℂ c) (fun _ => s.embed (algebraMap R ℂ c)))
    (hx : ∀ a : ℝ, 0 < a → ∀ i,
      ∃ P, Expands f a 1 (z i) P ∧
        (∀ᶠ k in (atTop : Filter ℝ),
          constantCoeff (P k) = algebraMap ℂ s.Residue (z i)) ∧
        ∀ r ∈ f.E, ∀ᶠ k in (atTop : Filter ℝ), pderiv r (P k) = C (M r ^ ord i)) :
    AlgebraicIndependent R z := by
  refine independence_of_isolated z hf ho g hne hi ht ?_
  intro p hp B hb
  let v := evaluation S f.σ
  let t := (B.sum • f.V) v
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 0 < a ∧ -v.val.weight * a < t := by
    obtain ⟨a,ha⟩ := exists_gt (max 0 (-t / v.val.weight))
    obtain ⟨ha,hb⟩ := max_lt_iff.mp ha
    rw [div_lt_iff₀ v.val.weight_pos] at hb
    exact ⟨a,ha,by nlinarith⟩
  choose P hP h₀ h₁ using hx a ha
  have he := Expands.polynomial ha.le (hc a ha) hP p
  rw [hp] at he
  have hd : ∀ᶠ k in (atTop : Filter ℝ),
      Directions (fun i => algebraMap ℂ s.Residue (z i))
        (fun r i => M r ^ ord i) B (fun i => P i k) := by
    have h : ∀ᶠ k in (atTop : Filter ℝ), ∀ r ∈ B.toFinset, ∀ i,
        pderiv r (P i k) = C (M r ^ ord i) :=
      (eventually_all_finset B.toFinset).mpr fun r hr =>
        eventually_all.mpr fun i => h₁ i r (hb.mem _ (Multiset.mem_toFinset.mp hr))
    filter_upwards [h, eventually_all.mpr h₀] with k hk hk'
    exact ⟨hk', fun r hr => hk _ (Multiset.mem_toFinset.mpr hr)⟩
  obtain ⟨k, hk, hv⟩ := (hd.and (Expands.vanishing hb ha' he)).exists
  exact ⟨_,hk,hv⟩

end TruthMines.LacunarySeries
