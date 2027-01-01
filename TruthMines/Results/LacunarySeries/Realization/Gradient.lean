module

public import TruthMines.Results.LacunarySeries.Directions
public import TruthMines.Results.LacunarySeries.Dominant
public import TruthMines.Results.LacunarySeries.Minimal
public import TruthMines.Results.LacunarySeries.Rays
public import TruthMines.Results.LacunarySeries.CollisionTransfer
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Geometry.MarkedHeights

/-!
# First variation at an isolated exponent

For a family of sums supported on a common sequence, retain the
coefficient sequences in the residue field. If the exponent at index n
is the only one at its scale, a relation forces the gradient to
annihilate the residue vector of these coefficients.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries.Realization

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.MarkedHeights

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter MvPolynomial
open scoped Classical Topology

variable {ι K : Type} [Fintype ι] [Field K] [NumberField K]
  {s : Scale} {u : ℕ → ℕ} {ρ : ℝ} {α : K} {σ : K →+* ℂ}
  {c : ι → ℕ → K} {y : ι → ℂ} {p : MvPolynomial ι PeriodComplex}

theorem first_variation (hu : Hadamard u ρ) (hα : α ≠ 0) (hz : ‖σ α‖ < 1)
    (hc : ∀ i, Small u (c i)) (hs : ∀ i, Slow s (fun n => σ (c i n)))
    (hy : ∀ i, y i = ∑' n, σ (c i n * α ^ u n))
    (h1 : 1 ∈ profile u s) (hmin : ∀ r ∈ profile u s, 1 ≤ r)
    (hi : index u s 1 =ᶠ[s.along] id) (hp : LeastRelation y p) :
    ∑ i, s.red (fun n => σ (c i n)) * algebraMap ℂ s.Residue (aeval y (pderiv i p)) = 0 := by
  obtain ⟨S,hS⟩ := exists_marks (u := fun _ : Unit => α) (fun _ => hα)
  let f : Frame S s := {
    σ := σ
    E := profile u s
    V := vector S α
    ne := by
      intro he
      have hh := vector_neg S σ hα hz
      simp [he] at hh
    F := 0
    kills := rfl
    c := 0
    nonneg := le_rfl
    factor := fun r n => σ (α ^ exponent u s r n)
    nz := fun _ _ _ => (map_ne_zero_iff σ σ.injective).mpr (pow_ne_zero _ hα)
  }
  let B : Multiset ℝ := {1}
  have hb : Isolated f.E p.totalDegree B := isolated_least (hu.gaps s) h1 hmin hp.pos
  let w := evaluation S σ
  let t := (B.sum • f.V) w
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℝ, 0 < a ∧ -w.val.weight * a < t := by
    obtain ⟨a,ha⟩ := exists_gt (max 0 (-t / w.val.weight))
    obtain ⟨ha,hb⟩ := max_lt_iff.mp ha
    rw [div_lt_iff₀ w.val.weight_pos] at hb
    exact ⟨a,ha,by nlinarith⟩
  let v (r : ℝ) (i : ι) := s.red (fun n => σ (c i (index u s r n)))
  have hv (r : ℝ) (hr : r ∈ profile u s) (i : ι) :
      Slow s (fun n => σ (c i (index u s r n))) := by
    let V := evaluation S σ
    intro b hb'
    have hh := mul_pos V.val.weight_pos (neg_pos.mpr (show b/2 < 0 by linarith))
    refine decays_of_bound (C := 1) (show b < b/2 by linarith) ?_
    filter_upwards [s.positive, ((hc i).at_label hu hr).eventually_lt_const hh] with n ht hn
    rw [one_mul]
    by_cases h : σ (c i (index u s r n)) = 0
    · rw [h,norm_zero]
      exact (Real.exp_pos _).le
    rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr h)]
    have he := (vector_le_height (c i (index u s r n)) V).trans_lt ((div_lt_iff₀ ht).mp hn)
    rw [mul_assoc] at he
    exact ((mul_lt_mul_iff_right₀ V.val.weight_pos).mp he).le
  have hx (i : ι) : ∃ P, Expands f a 1 (y i) P ∧
      (∀ᶠ k in (atTop : Filter ℝ), constantCoeff (P k) = algebraMap ℂ s.Residue (y i)) ∧
      ∀ r ∈ f.E, ∀ᶠ k in (atTop : Filter ℝ), pderiv r (P k) = C (v r i) := by
    rw [hy i]
    exact expand_factored (f := f) hu (hS ()) hz (hc i) (Set.Subset.refl _) rfl
      (fun r => v r i) (fun r hr => ⟨_,hv r hr i,rfl,fun _ => map_mul _ _ _⟩)
      (fun _ hr hn => (hn hr).elim) a
  choose P hP h₀ h₁ using hx
  have he := Expands.polynomial ha.le (fun c : PeriodComplex => Expands.period f a c.property) hP p
  rw [hp.vanishes] at he
  obtain ⟨k,⟨hck,hdk⟩,hk⟩ := (((eventually_all.mpr h₀).and
    (eventually_all.mpr fun i => h₁ i 1 h1)).and (Expands.vanishing hb ha' he)).exists
  have hd : Directions (fun i => algebraMap ℂ s.Residue (y i)) v B (fun i => P i k) := by
    refine ⟨hck,fun r hr => ?_⟩
    rw [Multiset.mem_singleton.mp hr]
    exact hdk
  let φ := (algebraMap ℂ s.Residue).comp (algebraMap PeriodComplex ℂ)
  have hy' : eval₂Hom φ (fun i => algebraMap ℂ s.Residue (y i)) =
      (algebraMap ℂ s.Residue).comp
        (aeval y : MvPolynomial ι PeriodComplex →ₐ[PeriodComplex] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [φ]
  have hev := (response_singleton φ _ v p 1).mp ((hd.response_eq φ p).trans hk)
  rw [hy'] at hev
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hev
  have hv' : s.red (fun n => σ (c i n)) = v 1 i :=
    Scale.red_congr (hs i) (hv 1 h1 i) (hi.symm.mono fun _ h => congrArg (σ ∘ c i) h)
  rw [hv']
  rfl

end TruthMines.LacunarySeries.Realization
