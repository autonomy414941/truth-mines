import TruthMines.CapacityLift.Join
import TruthMines.Switching.Capacity

/-!
# Mycielski gain from codes with bounded local blocks

We use the existing Shannon capacity of the complement and layer
numbering of the generalized Mycielski construction (parameter 1).
-/

noncomputable section

open scoped Classical
open Finset SimpleGraph TruthMines.Switching
namespace TruthMines.CapacityLift

variable {V A : Type} [Fintype V] {G : SimpleGraph V} {t : ℝ} {d : ℕ} {label : V → A}

theorem Exceeds.lt (ht : 0 ≤ t) (h : Exceeds G t) : t < orCapacity G := by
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

theorem Approaches.le (ht : 0 < t) (h : Approaches G label d t) : t ≤ orCapacity G := by
  by_contra! hle
  obtain ⟨b,hb,hbt⟩ := exists_between (max_lt ht hle)
  have ⟨bp,lt⟩ := max_lt_iff.mp hb
  obtain ⟨I,J,fI,fJ,nJ,w,_,c,_,sz⟩ := h b bp hbt
  have ex : Exceeds G b := ⟨I,J,fI,fJ,nJ,w,c,sz⟩
  exact lt.not_ge (ex.lt bp.le).le

variable [Fintype A] [Nonempty A] [Nonempty V] [NeZero d]

/-- The gap does not depend on the blocklength needed to approach
capacity, only on the alphabet sizes, local bound and rate. -/
theorem strict_of_local (sep : Separates G label) (ht : 0 < t)
    (approx : Approaches G label d t) :
    t < orCapacity (M G) :=
  Exceeds.lt ht.le (boost ht sep approx)

/-- A finite join of OR-code alphabets always exceeds the sum of
their finite-power rates after the Mycielski construction. In
particular, strict increase holds if these rates sum to capacity. -/
theorem join_gain {U : A → Type} [∀ a, Fintype (U a)] [∀ a, Nonempty (U a)]
    (sep : Separates G label) (v : A → ℝ) (hv : ∀ a, 1 ≤ v a)
    (sz : ∀ a, (Fintype.card (U a) : ℝ) = v a ^ d)
    (C : ∀ a, U a → Fin d → V) (labels : ∀ a u k, label (C a u k) = a)
    (c : ∀ a, IsCode G (C a)) :
    (∑ a, v a) ≤ orCapacity G ∧ (∑ a, v a) < orCapacity (M G) := by
  have hp : 0 < ∑ a, v a := sum_pos (fun a _ => zero_lt_one.trans_le (hv a)) univ_nonempty
  have h := join_approaches sep hv sz C labels c
  exact ⟨h.le hp, strict_of_local sep hp h⟩

end TruthMines.CapacityLift
