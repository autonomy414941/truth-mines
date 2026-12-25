module

public import TruthMines.Results.UnitLengths.Orbitals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A fixed point from a proper invariant subset

For an affine action in prime degree, any nonconstant invariant
function has a level set whose cardinal is invertible in the prime
field. Its centroid is fixed.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UnitLengths
open Equiv MulAction

variable {G X : Type*} [Group G] [MulAction G X] [Fintype X] [IsPretransitive G X]
    {p : ℕ} [hp : Fact p.Prime]

lemma fixed_of_invariant (hX : Fintype.card X = p) (h : ¬ Two G X)
    (H : Subgroup G) (f : X → ℚ) (hf : ∃ u v, f u ≠ f v)
    (hi : ∀ g ∈ H, ∀ x, f (g • x) = f x) :
    ∃ x : X, H ≤ stabilizer G x := by
  classical
  obtain ⟨e,he⟩ := affine_action G hX h
  obtain ⟨u,v,huv⟩ := hf
  let S := Finset.univ.filter fun x => f x = f u
  have mem (x : X) : x ∈ S ↔ f x = f u := by simp [S]
  have hk : (S.card : ZMod p) ≠ 0 := by
    refine fun hc => Nat.not_dvd_of_pos_of_lt (Finset.card_pos.mpr ⟨u,(mem u).mpr rfl⟩)
      ?_ ((ZMod.natCast_eq_zero_iff _ _).mp hc)
    exact lt_of_lt_of_eq (Finset.card_lt_univ_of_notMem
      (show v ∉ S from fun hv => huv ((mem v).mp hv).symm)) hX
  let t := ∑ x ∈ S, e.symm x
  refine ⟨e (t/S.card),fun g hg => ?_⟩
  obtain ⟨a,b,ha⟩ := he g
  have hh (x : X) : e.symm (g • x) = a * e.symm x + b := by
    simpa only [e.apply_symm_apply] using ha (e.symm x)
  have hc : t = a*t + S.card*b := by
    have hs : (∑ x ∈ S, e.symm (g • x)) = t := by
      refine Finset.sum_bij (fun x _ => g • x) (fun x hx => (mem _).mpr ?_)
        (fun _ _ _ _ h' => (toPerm g).injective h') ?_ (fun _ _ => rfl)
      · rw [hi g hg]; exact (mem x).mp hx
      · intro x hx
        refine ⟨g⁻¹ • x,(mem _).mpr ?_,smul_inv_smul _ _⟩
        rw [hi _ (H.inv_mem hg)]
        exact (mem x).mp hx
    simpa only [hh, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, t] using hs.symm
  apply e.symm.injective
  rw [ha,e.symm_apply_apply]
  field_simp
  exact hc.symm

end TruthMines.Results.UnitLengths
