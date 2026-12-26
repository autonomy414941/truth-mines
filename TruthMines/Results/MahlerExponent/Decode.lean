module

public import TruthMines.Results.MahlerExponent.Digits

/-!
# Recovery from two partitions and the leading coefficient
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


variable {T L : ℝ} {d k : ℕ} {p q : Polynomial ℤ}

private theorem first_trace (P : RootData d T p) (Q : RootData d T q)
    (hk : k ≤ d) (he : ∀ j < k, p.coeff (d-j) = q.coeff (d-j)) :
    ‖coeff k (powers P.z - powers Q.z)‖ * ‖(p.leadingCoeff:ℂ)‖ =
      |((p.coeff (d-k) - q.coeff (d-k) : ℤ):ℝ)| * k := by
  simpa using first_difference P Q 1 hk he

theorem trace_prefix (P : RootData d T p) (Q : RootData d T q)
    (hk : k ≤ d) (he : ∀ j < k, p.coeff (d-j) = q.coeff (d-j)) :
    ZeroBelow k (powers P.z - powers Q.z) := by
  intro j hj
  have hh := first_trace P Q (hj.le.trans hk) (fun i hi => he i (hi.trans hj))
  rw [he j hj, sub_self, Int.cast_zero, abs_zero, zero_mul] at hh
  exact norm_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (norm_ne_zero_iff.mpr (by
    exact_mod_cast P.lead)))

theorem coefficient_charge (P : RootData d T p) (Q : RootData d T q)
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hu : best L d (powers P.z) ≤ 2*T^2*L)
    (hk : k+1 ≤ d) (he : ∀ j < k+1, p.coeff (d-j) = q.coeff (d-j)) :
    |((p.coeff (d-(k+1)) - q.coeff (d-(k+1)) : ℤ):ℝ)|^2 * (k+1:ℝ) ≤
      24 * T^4 * (charge L k (powers P.z) + charge L k (powers Q.z)) := by
  have hh := discrepancy hL hT hk (trace_prefix P Q hk he) hu
  have h := mul_le_mul hh (pow_le_pow_left₀ (norm_nonneg _) P.bounded 2)
    (sq_nonneg _) ((sq_nonneg _).trans hh)
  rw [← mul_pow, first_trace P Q hk he, Nat.cast_add, Nat.cast_one] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (k+1:ℝ))
  linarith only [h]

abbrev Record (d : ℕ) := ℤ × (Fin d → ℕ) × (Fin d → ℕ)

def record (L : ℝ) (P : RootData d T p) : Record d :=
  let w (i : Fin d) := width T L (powers P.z) i
  (p.leadingCoeff, w, fun i => residue (w i) (p.coeff (d-(i.val+1))))

theorem recover (P : RootData d T p) (Q : RootData d T q)
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hu : best L d (powers P.z) ≤ 2*T^2*L)
    (hr : record L P = record L Q) : p = q := by
  by_contra hn
  obtain ⟨hl, hw, hx⟩ := (show p.leadingCoeff = q.leadingCoeff ∧
      (record L P).2.1 = (record L Q).2.1 ∧ (record L P).2.2 = (record L Q).2.2 from
    ⟨congrArg Prod.fst hr, congrArg (·.2.1) hr, congrArg (·.2.2) hr⟩)
  obtain ⟨_|k,hpos,hk,hne,he⟩ := initial_index P.degree Q.degree hl hn
  · omega
  have hew : width T L (powers P.z) k = width T L (powers Q.z) k :=
    congrFun hw ⟨k,hk⟩
  have hex : residue (width T L (powers P.z) k) (p.coeff (d-(k+1))) =
      residue (width T L (powers Q.z) k) (q.coeff (d-(k+1))) :=
    congrFun hx ⟨k,hk⟩
  rw [← hew] at hex
  have ha := width_lt T L (powers P.z) k
  have hb := width_lt T L (powers Q.z) k
  rw [← hew] at hb
  have hh := mul_le_mul_of_nonneg_right (separated hne hex)
    (by positivity : 0 ≤ (k+1:ℝ))
  linarith only [ha,hb,hh.trans (coefficient_charge P Q hT hL hu hk he)]

end TruthMines.Results.MahlerExponent
