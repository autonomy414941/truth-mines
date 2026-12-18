module

public import TruthMines.AngularLehmer.AngularGap
public import TruthMines.Core.NumberTheory.MahlerMeasure.AngularBessel
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A near inverse-square Mahler gap for sparse rational presentations
-/

@[expose] public noncomputable section

namespace TruthMines.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

open Core.NumberTheory.MahlerMeasure.LogKernel (phase)

variable {A B : Polynomial ℂ} {P Q : Polynomial ℤ}

private theorem from_roots (h0 : A.coeff 0 ≠ 0) (N : ℕ) :
    mass (Icc 1 N) (sample (angles A)) ≤ 16 * ((#A.support:ℝ) + 1)^2 := by
  let L := A.roots.toList
  let z := L.get
  have he : univ.val.map z = A.roots := by
    rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  have h : A = Polynomial.C A.leadingCoeff * ∏ i, (Polynomial.X - Polynomial.C (z i)) := by
    conv_lhs => rw [(IsAlgClosed.splits A).eq_prod_roots,← he,Multiset.map_map]
    rfl
  have hl := Polynomial.leadingCoeff_ne_zero.mpr (show A ≠ 0 by rintro rfl; simp at h0)
  have hs : #(∏ i, (Polynomial.X - Polynomial.C (z i))).support ≤ #A.support := by
    apply card_le_card
    intro i hi
    rw [Polynomial.mem_support_iff] at hi ⊢
    conv_lhs => rw [h,Polynomial.coeff_C_mul]
    exact mul_ne_zero hl hi
  have hb := Core.NumberTheory.MahlerMeasure.LogKernel.sparse_bessel (s := univ) (fun i _ => enum_ne he h0 i) hs
    (Icc 1 N) (fun _ hi => (mem_Icc.mp hi).1)
  have ha (m : ℕ) (hm : m ∈ Icc 1 N) :
      coeff m (angles A) = Core.NumberTheory.MahlerMeasure.LogKernel.moment univ (phase ∘ z) m := by
    rw [angles_enum he,powers,map_sum]
    exact sum_congr rfl fun i _ => by rw [coeff_moment,ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hm).1)]
  unfold mass sample
  refine le_trans (le_of_eq (sum_congr rfl (fun m hm => by rw [ha m hm]))) (hb.trans ?_)
  rw [mul_pow,mul_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_pos,Real.pi_lt_four]) (sq_nonneg _)

theorem sparse_energy (h : A ≠ 0) (N : ℕ) :
    mass (Icc 1 N) (sample (angles A)) ≤ 16 * ((#A.support:ℝ) + 1)^2 := by
  obtain ⟨p,hp,hs,ha,_⟩ := remove_zeros (RingHom.id _) Function.injective_id h
  simp only [Polynomial.map_id] at ha
  rw [← hs,← ha]
  exact from_roots hp N

/-- The gap parameter depends only on the combined term count of a rational
presentation. The additive constant ensures the hypothesis of
`scale_of_large` for the cutoff in the divisor estimates. -/
def budget (s : ℕ) : ℕ := 2000 + 32*(s+2)

def gapSize (s : ℕ) : ℝ :=
  1 / (80000 * (budget s:ℝ)^2 * (8*(1+Real.log (budget s)))^6)

private theorem presentation_energy (ha : A ≠ 0) (hb : B ≠ 0) (N : ℕ) :
    32 * mass (Icc 1 N) (sample (angles A - angles B)) ≤
      (budget (#A.support + #B.support) : ℝ)^2 := by
  have h (i : ℕ) (_ : i ∈ Icc 1 N) :
      sample (angles A - angles B) i ≤ sample (angles A) i + sample (angles B) i := by
    exact sample_sub ..
  have hh := combine (fun i _ => sample_nonneg _ i) h
  rw [budget]
  push_cast
  nlinarith only [hh,sparse_energy ha N,sparse_energy hb N,
    Nat.cast_nonneg (α := ℝ) (#A.support),Nat.cast_nonneg (α := ℝ) (#B.support),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (#A.support)) (Nat.cast_nonneg (α := ℝ) (#B.support))]

/-- **Sparse rational presentation theorem.** For integer polynomials of
measure `M(P) > 1` and `M(Q) = 1`, any presentation of `P/Q` as `A/B`
gives a gap of order `s⁻² (1 + log s)⁻⁶` in the total term count `s` of
`A` and `B`. No coprimality is required. Taking `Q = B = 1` gives the
bound for all sparse integer polynomials. -/
theorem sparse_presentation
    (hm : 1 < (P.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hu : (Q.map (Int.castRingHom ℂ)).mahlerMeasure = 1) (hb : B ≠ 0)
    (he : P.map (Int.castRingHom ℂ) * B = Q.map (Int.castRingHom ℂ) * A) :
    1 + gapSize (#A.support + #B.support) < (P.map (Int.castRingHom ℂ)).mahlerMeasure := by
  change 1 < (overC P).mahlerMeasure at hm
  change (overC Q).mahlerMeasure = 1 at hu
  change overC P * B = overC Q * A at he
  have hp : overC P ≠ 0 := by intro h; rw [h] at hm; norm_num at hm
  have hq : overC Q ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have ha : A ≠ 0 := right_ne_zero_of_mul (he ▸ mul_ne_zero hp hb : overC Q * A ≠ 0)
  have id : angles (overC P) - angles (overC Q) = angles A - angles B := by
    have hh := congrArg angles he
    rw [angles_mul hp hb,angles_mul hq ha] at hh
    linear_combination hh
  let k := budget (#A.support + #B.support)
  have hk : 2000 ≤ k := Nat.le_add_right ..
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hx := angular_gap hm hu hk (by rw [id]; exact presentation_energy ha hb)
  have hl := Real.log_nonneg hk'
  have hd : 0 < 80000 * (k:ℝ)^2 * (8*(1+Real.log k))^6 := by positivity
  rw [add_comm,← lt_sub_iff_add_lt,gapSize,div_lt_iff₀ hd]
  change 1 < ((overC P).mahlerMeasure-1) * (80000 * (k:ℝ)^2 * (8*(1+Real.log k))^6)
  linarith only [hx]

end TruthMines.AngularLehmer
