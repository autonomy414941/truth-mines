module

public import TruthMines.Results.PowerMoment.Finite
public import TruthMines.Results.PowerMoment.Infinity

/-! # Choosing a chart at every place -/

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

def lower (n : Normal P d) (v : Place ℚ) :=
  ((m:ℝ)-1)*contribution P.group.p v - arch v (loss P) -
    ∑ i, log (v.abv (n.N i))

lemma log_value (n : Normal P d) (h : P.Good d) (v : Place ℚ) (c : Chart m) :
    log (v.abv (P.value d c)) = (∑ t, ord v (P.fn d c t)) +
      (∑ i, log (v.abv (n.z i (c.2 i)))) - ∑ i, log (v.abv (n.N i)) := by
  have hl (t) (_ : t ∈ univ) : v.abv ((P.fn d c t)⁻¹) ≠ 0 :=
    (v.abv.pos (inv_ne_zero (h.avail c t))).ne'
  have hr (i) (_ : i ∈ univ) : v.abv (P.w i (c.2 i)) ≠ 0 :=
    (v.abv.pos (h.weights.1 i _)).ne'
  rw [Packet.value,jacVal,map_mul,map_prod,map_prod,log_mul
    (prod_ne_zero_iff.mpr hl) (prod_ne_zero_iff.mpr hr),log_prod hl,log_prod hr,
    add_sub_assoc,← sum_sub_distrib]
  congr 1
  · simp [ord]
  · refine sum_congr rfl fun i _ => ?_
    rw [n.eq,map_div₀,log_div (v.abv.pos (Int.cast_ne_zero.mpr (n.nz h i _))).ne'
      (v.abv.pos (Nat.cast_ne_zero.mpr (n.pos i).ne')).ne']

lemma select (n : Normal P d) (h : P.Good d) (hj : j ≤ K) (v : Place ℚ) :
    ∃ c : Chart m, n.lower v ≤ log (v.abv (P.value d c)) - penalty v (P.fn d c) := by
  cases v with
  | inf v =>
    obtain ⟨k,hk⟩ := n.infinity hj v
    refine ⟨(false,k),?_⟩
    have hp : penalty (.inf v) (P.fn d (false,k)) = 0 := by
      unfold penalty
      split <;> rfl
    rw [lower,n.log_value h,contribution_inf,arch_eq (by simp [Place.IsInf]),hp]
    dsimp only
    linarith only [hk]
  | fin v =>
    choose k hk using n.unit v
    refine ⟨(true,k),?_⟩
    rw [show Place.fin v = v.place from rfl,lower,n.log_value h,
      contribution_fin,arch_eq_zero (by simp [Place.IsInf,FinPlace.place])]
    have ht : ∑ i, log (v.place.abv (n.z i (k i))) = 0 := by
      apply sum_eq_zero
      exact fun i _ => (congrArg log (hk i)).trans log_one
    dsimp only
    rw [ht]
    linarith only [h.finite v k]

end Normal

end PowerMoment
