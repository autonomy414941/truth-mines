module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixWord
public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleCode

/-! Explicit bounded packing and digit extraction. These identities
give the numeric color code computed by the actual parity-row
routine, and provide finite labels for the incidence arrays. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators

theorem radixValue_bound {q : ℕ} (_hq : 0<q) {xs : List ℕ} (hv : radixValid q xs) :
    radixValue q xs<q^xs.length := by
  induction xs with
  | nil => simp [radixValue]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := radixValid_cons.mp hv
    have hh := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (ih hxs))
    rw [Nat.mul_succ] at hh
    simp only [radixValue,List.length_cons,pow_succ]
    rw [Nat.mul_comm (q^xs.length) q]
    omega

theorem radixValue_div_mod {q : ℕ} (hq : 0<q) {xs : List ℕ} (hv : radixValid q xs)
    (i : ℕ) (hi : i<xs.length) :
    radixValue q xs/q^i%q=xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := radixValid_cons.mp hv
    cases i with
    | zero =>
      simp only [radixValue,pow_zero,Nat.div_one,List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    | succ i =>
      have hi' : i<xs.length := by simpa using hi
      rw [radixValue,pow_succ,Nat.mul_comm (q^i) q,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hx,zero_add]
      exact ih hxs i hi'

noncomputable def packBinary {d : ℕ} (f : Fin d→ZMod 2) : Fin (2^d) :=
  ⟨radixValue 2 (List.ofFn fun i => (f i).val),by
    have hv : radixValid 2 (List.ofFn fun i : Fin d => (f i).val) := by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ZMod.val_lt _
    simpa using radixValue_bound (by decide : 0<2) hv⟩

theorem packBinary_eq {d : ℕ} (f : Fin d→ZMod 2) : packBinary f=(binaryIndexEquiv d).symm f := by
  apply (binaryIndexEquiv d).injective
  rw [Equiv.apply_symm_apply]
  funext i
  change ((radixValue 2 (List.ofFn fun j : Fin d => (f j).val)/2^i.val%2 : ℕ) : ZMod 2)=f i
  have hv : radixValid 2 (List.ofFn fun j : Fin d => (f j).val) := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact ZMod.val_lt _
  rw [radixValue_div_mod (by decide) hv i.val (by simp)]
  simp

theorem radixValue_ofFn_sum {q d : ℕ} (f : Fin d→ℕ) :
    radixValue q (List.ofFn f)=∑ i : Fin d,f i*q^i.val := by
  induction d with
  | zero => simp [radixValue]
  | succ d ih =>
    rw [List.ofFn_succ,radixValue,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem explicitColor_val {Q s d : ℕ} (seed : BinaryScheduleSeed Q s d) (x : Fin d→ZMod 2) (t : Fin Q) :
    (explicitColorSchedule seed x t).val=∑ i : Fin s,(binaryDot (seed t i) x).val*2^i.val := by
  rw [explicitColorSchedule,← packBinary_eq]
  exact radixValue_ofFn_sum _

end TruthMines.Core.Complexity.SubexponentialSAT
