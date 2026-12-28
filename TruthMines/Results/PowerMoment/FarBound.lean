module

public import TruthMines.Results.PowerMoment.Local
public import TruthMines.Results.PowerMoment.Specialize

/-! # The fiber estimate for primitive triples without short relations -/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open TruthMines.Core.NumberTheory.AdelicPlaceCharges (contribution contribution_fin contribution_inf contribution_mean
  ord ord_dvd ord_nat int_le step_le_ord)
open scoped Classical
noncomputable section
namespace PowerMoment

variable {ℓ K j m d : ℕ} {β : Type} {P : Packet ℓ K j β m}

namespace Normal

variable [Fintype β]

lemma lower_mean (n : Normal P d) : HasMean n.lower (((m:ℝ)-1)*log P.group.p - loss P) := by
  have hh := (((contribution_mean P.group.p).const_mul ((m:ℝ)-1)).sub
    (hasMean_arch (P := Place ℚ) (loss P))).sub
      (hasMean_sum (s := univ) (f := fun i v => log (v.abv (n.N i)))
        (m := fun _ => 0) (fun i _ => hasMean_log _))
  unfold lower
  simpa only [abv_place,sum_const_zero,sub_zero] using hh

variable (n : Normal P d)
include n in
lemma upper (h : P.Good d) (hj : j ≤ K) :
    ((m:ℝ)-1)*log P.group.p - loss P ≤ log P.group.X := by
  choose sel hs using n.select h hj
  let g (v : Place ℚ) := log (v.abv (P.value d (sel v))) - penalty v (P.fn d (sel v))
  have hg : HasMean g (mean g) := by
    refine ⟨(light_place _).mpr ?_,rfl⟩
    exact (finiteSupport_log (P.value d) sel).sub (finiteSupport_penalty h.avail sel)
  exact (n.lower_mean.le hg hs).trans (h.upper sel)

lemma impossible (h : P.Good d) (hj : j ≤ K) : False := by
  obtain ⟨n⟩ := normalize h.weights
  have hu := n.upper h hj
  have hx : 1 < P.group.X := P.group.pos
  have hs : 0 < log P.group.X := log_pos (by exact_mod_cast hx)
  have hc : 0 < P.group.X := by omega
  have hp : (↑(K-j) + (1:ℝ)) * log P.group.X ≤ log P.group.p := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,← log_pow,← Nat.cast_pow]
    exact log_le_log (by positivity) (by exact_mod_cast P.group.large.le)
  have hm : (K:ℝ)*(Fintype.card β + (1:ℝ))+3 ≤ m := by exact_mod_cast h.many
  have ht : 1 ≤ (m : ℝ) := by linarith [show (0:ℝ) ≤ K * (Fintype.card β + (1:ℝ)) by positivity]
  have hw := (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht))
  have hl := mul_le_mul_of_nonneg_right hm hs.le
  unfold loss at hu
  rw [Nat.cast_sub hj] at hu hw
  linarith only [hu,hw,hl,hs,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hs.le]

end Normal

theorem far_bound (hℓ : 3 ≤ ℓ) (hj : j ≤ K) : PowerMoment.Few ℓ K j := by
  by_contra he
  obtain ⟨β,ht,m,d,P,hP⟩ := bad_packet hℓ he
  exact Normal.impossible hP hj

end PowerMoment
