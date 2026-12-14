module

public import TruthMines.LacunarySeries.Series

/-!
# Symbols of Euler derivatives on and off the distinguished ray

Along the distinguished ray the common factor is the undifferentiated
summand. The extra factor from differentiation survives in the residue
field. Off that ray the entire summand dies under reduction.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open TruthMines.Core.NumberTheory
open Arith Transcendence.CurvePeriods
open Filter Real
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]

variable {u : ℕ → ℕ} {ρ : ℝ} {s : Scale} {c : ℕ → K} {α : K} {σ : K →+* ℂ}
variable {S : Marks K} {f : Frame S s} {r : ℝ}

open MvPolynomial


theorem expand_other (hu : Hadamard u ρ) (hα : Supported S α) (h : ‖f.σ α‖ < 1)
    (hc : Small u c) (hcone : ‖vector S α‖ ≤ f.c * f.F (vector S α)) (l : ℕ) (a : ℝ) :
    Expands f a 0 (moment f.σ α u c l) (fun _ => s.embed (moment f.σ α u c l)) := by
  let d := weight u c l
  obtain ⟨b,hb⟩ := (hc.weight hu l).geometric hu hα.ne h
  have hm (r : ℝ) (hr : r ∈ profile u s) :
      ∃ z : Piece f, z.t = middle hα d hr ∧ z.labels.card ≤ 0 ∧ z.symbol = 0 := by
    let t := middle hα d hr
    have hs : Fast s (t.value f.σ) := by
      have he : t.value f.σ =
          fun n => f.σ (d (index u s r n) * α ^ u (index u s r n)) :=
        funext (middle_value hα d hr f.σ)
      rw [he]
      exact hb.fast hu hr
    have hw : ‖t.w - (0 : Multiset ℝ).sum • f.V‖ ≤ f.c * f.F t.w := by
      change ‖r • vector S α - _‖ ≤ f.c * f.F (r • vector S α)
      rw [Multiset.sum_zero, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        map_smul, smul_eq_mul, mul_left_comm f.c]
      exact mul_le_mul_of_nonneg_left hcone hr.1.le
    let z : Piece f := {
      t := t
      labels := 0
      mem := by simp
      a := t.value f.σ
      slow := hs.slow
      eq := fun n => by simp [Frame.common]
      cone := hw
      visible := fun hn => (hn (Scale.red_fast hs)).elim
    }
    exact ⟨z, rfl, le_rfl, by simp [z, Piece.symbol, Scale.red_fast hs]⟩
  simpa only [Finset.sum_const_zero, add_zero, moment] using
    expand_series (L := fun _ => 0) hu hα h (hc.weight hu l) hm a

private theorem single_label (hα : Supported S α) (hr : r ∈ profile u s)
    (hE : f.E = profile u s) (hv : f.V = vector S α)
    (he : ∀ r n, f.factor r n = f.σ (c (index u s r n) * α ^ exponent u s r n))
    (l : ℕ) :
    ∃ z : Piece f, z.t = middle hα (weight u c l) hr ∧ z.labels.card ≤ 1 ∧
      z.symbol = C (residueExponent u s r ^ l) * X r := by
  let t := middle hα (weight u c l) hr
  let m := fun n => (exponent u s r n : ℂ)
  have hw : t.w = ({r} : Multiset ℝ).sum • f.V := by rw [Multiset.sum_singleton, hv]; rfl
  have he' (n : ℕ) : t.value f.σ n = (m ^ l) n * f.common {r} n := by
    rw [middle_value]
    simp only [Frame.common, Multiset.map_singleton, Multiset.prod_singleton, he,
      weight, map_mul, map_pow, map_natCast, Pi.pow_apply, m, exponent, mul_assoc]
  let z : Piece f := {
    t := t
    labels := {r}
    mem := by simpa [hE] using hr
    a := m ^ l
    slow := (slow_exponent hr).pow l
    eq := he'
    cone := by rw [hw, sub_self, norm_zero, map_smul, f.kills, smul_zero, mul_zero]
    visible := fun _ => hw
  }
  refine ⟨z, rfl, le_rfl, ?_⟩
  change monomial ({r} : Multiset ℝ).toFinsupp (s.red (m ^ l)) = _
  rw [Multiset.toFinsupp_singleton, Scale.red_pow (slow_exponent hr)]
  simpa only [pow_one, residueExponent] using (C_mul_X_pow_eq_monomial
    (a := residueExponent u s r ^ l) (s := r) (n := 1)).symm

theorem expand_distinguished (hu : Hadamard u ρ) (hα : Supported S α) (h : ‖f.σ α‖ < 1)
    (hc : Small u c) (hE : f.E = profile u s) (hv : f.V = vector S α)
    (he : ∀ r n, f.factor r n = f.σ (c (index u s r n) * α ^ exponent u s r n))
    (l : ℕ) (a : ℝ) :
    ∃ P, Expands f a 1 (moment f.σ α u c l) P ∧
      (∀ᶠ k in (atTop : Filter ℝ),
        constantCoeff (P k) = algebraMap ℂ s.Residue (moment f.σ α u c l)) ∧
      ∀ r ∈ f.E, ∀ᶠ k in (atTop : Filter ℝ),
        pderiv r (P k) = C (residueExponent u s r ^ l) := by
  refine ⟨_, expand_series hu hα h (hc.weight hu l)
    (fun _ hr => single_label hα hr hE hv he l) a, ?_, ?_⟩
  · exact .of_forall fun _ => by simp [Scale.embed, moment]
  · intro r hr
    rw [hE] at hr
    filter_upwards [(hu.gaps s).covers hr] with k hk
    simp only [Scale.embed, RingHom.comp_apply, map_add, pderiv_C, zero_add, map_sum,
      pderiv_C_mul]
    rw [Finset.sum_eq_single_of_mem r hk]
    · simp
    · intro r' _ hn
      rw [pderiv_X_of_ne hn, mul_zero]

end TruthMines.LacunarySeries
