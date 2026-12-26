module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card

/-!
# The Frobenius obstruction to full row rank

On functions of subsets, deleting one variable is a square-zero operator. All these
operators commute, so in characteristic `p` every linear combination has zero
`p`th power. Starting at the full set, choose the last nonzero power of each
of the given operators in turn. The resulting joint kernel vector has a nonzero
entry at distance at most `r * (p - 1)` from the top. Further deletions preserve
the joint kernel and move this entry to any desired smaller cardinality.
-/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

open Finset

variable {F : Type*} [Field F] {m : ℕ}

private abbrev Coeffs (F : Type*) (m : ℕ) := Finset (Fin m) → F

/-- The transpose of multiplication by a scalar multiple of one square-zero variable. -/
private def slot (i : Fin m) (c : F) : Module.End F (Coeffs F m) where
  toFun x S := if i ∈ S then 0 else c * x (insert i S)
  map_add' x y := by ext S; by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' t x := by ext S; by_cases h : i ∈ S <;> simp [h, mul_left_comm]

private theorem slot_apply (i : Fin m) (c : F) (x : Coeffs F m) (S : Finset (Fin m)) :
    slot i c x S = if i ∈ S then 0 else c * x (insert i S) := rfl

private theorem slot_commute (i k : Fin m) (c d : F) :
    Commute (slot i c) (slot k d) := by
  change slot i c * slot k d = slot k d * slot i c
  apply LinearMap.ext
  intro x
  funext S
  change slot i c (slot k d x) S = slot k d (slot i c x) S
  simp only [slot_apply]
  by_cases hi : i ∈ S <;> by_cases hk : k ∈ S <;> by_cases hik : i = k <;>
    simp_all [Finset.insert_comm, mul_left_comm, eq_comm]

private theorem slot_sq (i : Fin m) (c : F) : slot i c ^ 2 = 0 := by
  ext x S
  simp [pow_two, Module.End.mul_apply, slot_apply]

private def lower (a : Fin m → F) : Module.End F (Coeffs F m) := ∑ i, slot i (a i)

private theorem lower_apply (a : Fin m → F) (x : Coeffs F m) (S : Finset (Fin m)) :
    lower a x S = ∑ i ∈ Finset.univ \ S, a i * x (insert i S) := by
  simp [lower, LinearMap.sum_apply, Finset.sum_apply, slot_apply, Finset.sdiff_eq_filter,
    Finset.sum_filter, ite_not]

private theorem lower_slot_commute (a : Fin m → F) (i : Fin m) (c : F) :
    Commute (lower a) (slot i c) := by
  exact Commute.sum_left _ _ _ fun k _ => slot_commute k i _ _

private theorem lower_commute (a b : Fin m → F) : Commute (lower a) (lower b) :=
  Commute.sum_right _ _ _ fun i _ => lower_slot_commute a i _

private theorem lower_pow_zero {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (a : Fin m → F) : lower a ^ p = 0 := by
  let : CharP (Module.End F (Coeffs F m)) p :=
    charP_of_injective_algebraMap' F p
  have h (S : Finset (Fin m)) : (∑ i ∈ S, slot i (a i)) ^ p = 0 := by
    induction S using Finset.induction_on with
    | empty => simp [hp.out.ne_zero]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, add_pow_char_of_commute p
        (Commute.sum_right _ _ _ fun k _ => slot_commute i k _ _), ih, add_zero]
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hp.out.two_le
      rw [hn, pow_add, slot_sq, zero_mul]
  exact h Finset.univ

private theorem last_nonzero_power (L : Module.End F (Coeffs F m)) (n : ℕ)
    (x : Coeffs F m) (hx : x ≠ 0) (hn : (L ^ (n + 1)) x = 0) :
    ∃ k ≤ n, (L ^ k) x ≠ 0 ∧ L ((L ^ k) x) = 0 := by
  induction n generalizing x with
  | zero => exact ⟨0, le_rfl, by simpa using hx, by simpa using hn⟩
  | succ n ih =>
    by_cases h : L x = 0
    · exact ⟨0, Nat.zero_le _, by simpa using hx, by simpa using h⟩
    have hn' : (L ^ (n + 1)) (L x) = 0 := by
      simpa only [pow_succ L (n + 1), Module.End.mul_apply] using hn
    obtain ⟨k, hk, hkx, hkill⟩ := ih (L x) h hn'
    exact ⟨k + 1, by omega, by simpa only [pow_succ, Module.End.mul_apply] using hkx,
      by simpa only [pow_succ, Module.End.mul_apply] using hkill⟩

private def NearTop (d : ℕ) (x : Coeffs F m) : Prop :=
  ∀ S, S.card + d < m → x S = 0

private theorem lower_nearTop (a : Fin m → F) {d : ℕ} {x : Coeffs F m} (h : NearTop d x) :
    NearTop (d + 1) (lower a x) := by
  intro S hS
  rw [lower_apply]
  apply sum_eq_zero
  intro i hi
  have hi' : i ∉ S := (mem_sdiff.mp hi).2
  rw [h (insert i S) (by rw [Finset.card_insert_of_notMem hi']; omega), mul_zero]

private theorem lower_pow_nearTop (a : Fin m → F) {d : ℕ} {x : Coeffs F m}
    (h : NearTop d x) (k : ℕ) : NearTop (d + k) ((lower a ^ k) x) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa only [pow_succ', Module.End.mul_apply, Nat.add_succ] using lower_nearTop a ih

private theorem joint_kernel_nearTop {p r : ℕ} [hp : Fact p.Prime] [CharP F p]
    (a : Fin r → Fin m → F) (J : Finset (Fin r)) :
    ∃ x : Coeffs F m, x ≠ 0 ∧ NearTop (J.card * (p - 1)) x ∧
      ∀ j ∈ J, lower (a j) x = 0 := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    let x : Coeffs F m := fun S => if S = univ then 1 else 0
    refine ⟨x, ?_, ?_, by simp⟩
    · intro h
      have := congrFun h univ
      simp [x] at this
    · intro S hS
      have hn : S ≠ univ := by
        intro heq
        simp [heq] at hS
      simp [x, hn]
  | insert j J hj ih =>
    obtain ⟨x, hx, ht, hk⟩ := ih
    let L := lower (a j)
    have hkill : (L ^ ((p - 1) + 1)) x = 0 := by
      rw [Nat.sub_add_cancel hp.out.pos, show L ^ p = 0 from lower_pow_zero (a j)]
      rfl
    obtain ⟨k, hkp, hkx, hkill'⟩ := last_nonzero_power L (p-1) x hx hkill
    refine ⟨(L ^ k) x, hkx, ?_, ?_⟩
    · intro S hS
      apply lower_pow_nearTop (a j) ht k S
      rw [card_insert_of_notMem hj, Nat.add_mul, one_mul] at hS
      omega
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hkill'
      · have hcomm := ((lower_commute (a i) (a j)).pow_right k).eq
        have h := DFunLike.congr_fun hcomm x
        simpa only [Module.End.mul_apply, hk i hi, map_zero, L] using h

private theorem joint_kernel_trim {b r : ℕ} (a : Fin r → Fin m → F) (C : Finset (Fin m))
    (x : Coeffs F m) (hx : x C ≠ 0) (hC : b ≤ C.card) (hk : ∀ j, lower (a j) x = 0) :
    ∃ (w : Coeffs F m) (D : Finset (Fin m)), D.card = b ∧ w D ≠ 0 ∧
      ∀ j, lower (a j) w = 0 := by
  induction C using Finset.induction_on generalizing x with
  | empty => exact ⟨x, ∅, by simpa using (Nat.eq_zero_of_le_zero hC).symm, hx, hk⟩
  | insert i C hi ih =>
    by_cases heq : (insert i C).card = b
    · exact ⟨x, insert i C, heq, hx, hk⟩
    have hC' : b ≤ C.card := by
      rw [card_insert_of_notMem hi] at hC heq
      omega
    apply ih (slot i 1 x) (by simpa [slot_apply, hi] using hx) hC'
    intro j
    have h := DFunLike.congr_fun (lower_slot_commute (a j) i 1).eq x
    simpa only [Module.End.mul_apply, hk j, map_zero] using h

/-- Above the Frobenius threshold, weighted inclusion columns have a common
nonzero left-kernel vector on the `b`-subsets of an `m`-element set. -/
theorem frobenius_left_kernel {b r p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (a : Fin r → Fin m → F) (hb : b ≤ m) (hgap : r * (p - 1) ≤ m - b) :
    ∃ w : Finset (Fin m) → F, (∃ C, C.card = b ∧ w C ≠ 0) ∧
      ∀ (j : Fin r) (S : Finset (Fin m)), S.card + 1 = b →
        ∑ i ∈ Finset.univ \ S, a j i * w (insert i S) = 0 := by
  classical
  obtain ⟨x, hx, ht, hk⟩ := joint_kernel_nearTop (p := p) a univ
  obtain ⟨C, hC⟩ : ∃ C, x C ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hCb : b ≤ C.card := by
    by_contra! h
    apply hC
    apply ht C
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, D, hD, hw, hkw⟩ :=
    joint_kernel_trim a C x hC hCb (fun j => hk j (mem_univ _))
  refine ⟨w, ⟨D, hD, hw⟩, fun j S _ => ?_⟩
  simpa only [lower_apply, Pi.zero_apply] using congrFun (hkw j) S

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
