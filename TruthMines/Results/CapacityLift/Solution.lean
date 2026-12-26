module

public import TruthMines.Results.CapacityLift.Statement
import TruthMines.Results.CapacityLift.Join
import TruthMines.Results.CapacityLift.Certificate
import TruthMines.Results.Switching.Capacity

/-!
# Proofs for strict Mycielski increase beyond finite attainment
-/

noncomputable section

open scoped Classical
open Finset Real SimpleGraph TruthMines.Results.Switching
open TruthMines.Core.Combinatorics

namespace TruthMines.Results.CapacityLift

section

variable {V A : Type} [Fintype V] {G : SimpleGraph V} {t : ℝ} {d : ℕ} {label : V → A}

private theorem Exceeds.lt (ht : 0 ≤ t) (h : Exceeds G t) : t < orCapacity G := by
  obtain ⟨I,J,fI,fJ,nJ,w,c,sz⟩ := h
  let e := Fintype.equivFin J
  have hc : Switching.Code G (fun a i => w a (e.symm i)) := by
    intro a b ne
    obtain ⟨j,hj⟩ := c a b ne
    exact ⟨e j, by simpa using hj⟩
  have p := Fintype.card_pos (α := J)
  have he := Real.rpow_lt_rpow (pow_nonneg ht _) sz
    (by positivity : 0 < (↑(Fintype.card J) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast ht p.ne'] at he
  exact he.trans_le (lower hc p)

private theorem Approaches.le (ht : 0 < t) (h : Approaches G label d t) : t ≤ orCapacity G := by
  by_contra! hle
  obtain ⟨b,hb,hbt⟩ := exists_between (max_lt ht hle)
  have ⟨bp,lt⟩ := max_lt_iff.mp hb
  obtain ⟨I,J,fI,fJ,nJ,w,_,c,_,sz⟩ := h b bp hbt
  have ex : Exceeds G b := ⟨I,J,fI,fJ,nJ,w,c,sz⟩
  exact lt.not_ge (ex.lt bp.le).le

end

/-- The gap does not depend on the blocklength needed to approach
capacity, only on the alphabet sizes, local bound and rate. -/
public theorem strict_of_local : Claim.strict_of_local := by
  intro V A _ G t d label _ _ _ _ sep ht approx
  exact Exceeds.lt ht.le (boost ht sep approx)

/-- A finite join of OR-code alphabets always exceeds the sum of
their finite-power rates after the Mycielski construction. In
particular, strict increase holds if these rates sum to capacity. -/
public theorem join_gain : Claim.join_gain := by
  intro V A _ G d label _ _ _ _ U _ _ sep v hv sz C labels c
  have hp : 0 < ∑ a, v a := sum_pos (fun a _ => zero_lt_one.trans_le (hv a)) univ_nonempty
  have h := join_approaches sep hv sz C labels c
  exact ⟨h.le hp, strict_of_local sep hp h⟩

private theorem upper_wheel : orCapacity Wheel.graph ≤ 1 + √5 := by
  apply upper _ (by positivity)
  intro n I _ w h
  exact Wheel.bound w h

/-- A nonattained case of Question 2. Equality with any
finite-length independence root is ruled out at the power level. -/
public theorem example_5_1 : Claim.example_5_1 := by
  have pair := join_gain (U := Wheel.Msg) (d := 2) Wheel.sep Wheel.size Wheel.ge_one
    Wheel.count_msg Wheel.inner Wheel.labels Wheel.code
  rw [Wheel.sum_size] at pair
  have he := upper_wheel.antisymm pair.1
  unfold Claim.example_5_1
  rw [he]
  exact ⟨rfl, fun n hn => (Wheel.no_integer n hn _).symm, pair.2⟩

end TruthMines.Results.CapacityLift
