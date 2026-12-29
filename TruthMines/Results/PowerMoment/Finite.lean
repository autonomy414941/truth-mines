module

public import TruthMines.Results.PowerMoment.Normalize

/-! # The common modulus pays the chart penalty only once -/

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

namespace Packet

private lemma integral (P : Packet ℓ K j β m) (v : FinPlace ℚ)
    (k : Fin m → J) (t : Idx β m d) : v.abv (P.fn d (true,k) t) ≤ 1 := by
  rcases t with t|⟨i,t⟩
  · exact TruthMines.Core.NumberTheory.AdelicPlaceCharges.nat_le v _
  · let u := pick (k i) t
    change v.abv ((P.x i u : ℚ) - P.a u) ≤ 1
    simpa only [Int.cast_sub,Int.cast_natCast] using int_le v ((P.x i u:ℤ) - P.a u)

variable [Fintype β]

lemma Good.near (h : P.Good d) (v : FinPlace ℚ) (k : Fin m → J)
    (i : Fin m) (t : Fin d) :
    ord v.place P.group.p ≤ ord v.place (P.fn d (true,k) (.inr (i,t))) := by
  let u := pick (k i) t
  have hn := h.avail (true,k) (.inr (i,t))
  change (P.x i u:ℚ) - P.a u ≠ 0 at hn
  have hh : (P.x i u:ℤ) - P.a u ≠ 0 := by exact_mod_cast hn
  have he := ord_dvd v hh (P.group.near _ (P.mem i) _ P.anchor u)
  simp only [Int.cast_natCast,Int.cast_sub] at he
  exact he

lemma Good.total (h : P.Good d) (v : FinPlace ℚ) (k : Fin m → J) :
    (m:ℝ) * ord v.place P.group.p ≤ ∑ t, ord v.place (P.fn d (true,k) t) := by
  have hd : 0 < d := by
    rcases h.weights.2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply le_add_of_nonneg_of_le (sum_nonneg fun t _ => ord_nat v (P.b t))
  rw [show (m:ℝ) * ord v.place P.group.p = ∑ _ : Fin m, ord v.place P.group.p by simp]
  refine sum_le_sum fun i _ => (h.near v k i ⟨0,hd⟩).trans ?_
  exact single_le_sum (f := fun t => ord v.place (P.fn d (true,k) (.inr (i,t))))
    (fun t _ => (ord_nat v _).trans (h.near v k i t)) (mem_univ _)

lemma Good.finite (h : P.Good d) (v : FinPlace ℚ) (k : Fin m → J) :
    ((m:ℝ)-1) * ord v.place P.group.p + penalty v.place (P.fn d (true,k)) ≤
      ∑ t, ord v.place (P.fn d (true,k) t) := by
  have he := h.total v k
  by_cases hu : v.abv P.group.p = 1
  · have ho : ord v.place P.group.p = 0 := by
      change -log (v.abv P.group.p) = 0
      rw [hu,log_one,neg_zero]
    rw [ho,mul_zero,zero_add]
    unfold penalty
    split
    · simpa only [ho,mul_zero] using he
    next ht =>
      push Not at ht
      obtain ⟨t,ht⟩ := ht
      have hl := TruthMines.Core.NumberTheory.AdelicPlaceCharges.log_step_le v (h.avail (true,k) t)
        ((P.integral v k t).lt_of_ne ht)
      rw [step_eq_log]
      apply le_trans hl
      exact single_le_sum (f := fun t => ord v.place (P.fn d (true,k) t))
        (fun u _ => neg_nonneg.mpr (log_nonpos (v.abv.nonneg _) (P.integral v k u)))
        (mem_univ t)
  have hc := step_le_ord v P.group.prime.pos hu
  unfold penalty
  split
  · linarith only [he,ord_nat v P.group.p]
  · linarith only [he,hc]

end Packet

end PowerMoment
