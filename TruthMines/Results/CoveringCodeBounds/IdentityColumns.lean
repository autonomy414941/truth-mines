module

public import Mathlib.Algebra.BigOperators.Pi
public import TruthMines.Results.CoveringCodeBounds.SyndromeImages

/-!
# Faster syndrome rows using an identity submatrix

For a fixed support, assign coefficients to the nonidentity columns only.
Each available identity column then frees a digit of the syndrome. All
values of this digit use the same bitmap of suffixes.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds.Paired

open Syndrome

variable {p r n : ℕ}

/-- The positions agreeing with `z` outside the free digits. -/
def slice (p : ℕ) : (r : ℕ) → (Fin r → Bool) → ℕ → ℕ
  | 0, _, _ => 1
  | r + 1, free, z =>
    let stride := p ^ r
    let tail := slice p r (fun i => free i.succ) (z % stride)
    if free 0 then unionBits (List.range p) fun a => tail <<< (a * stride)
    else tail <<< (z / stride * stride)

variable [NeZero p]

private theorem slice_sound (r : ℕ) (free : Fin r → Bool) (z u : ℕ) (hz : z < p ^ r)
    (h : (slice p r free z).testBit u = true) :
    u < p ^ r ∧ ∀ i, free i = false → decodeVec p r u i = decodeVec p r z i := by
  induction r generalizing z u with
  | zero =>
    change (2 ^ 0 : ℕ).testBit u = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst u
    simp
  | succ r ih =>
    have hp := Nat.pow_pos (n := r) (Nat.pos_of_ne_zero (NeZero.ne p))
    have step (a : ℕ) (ha : a < p) (he : free 0 = false → a = z / p ^ r)
        (hs : (slice p r (fun i => free i.succ) (z % p ^ r) <<< (a * p ^ r)).testBit u = true) :
        u < p ^ (r + 1) ∧ ∀ i, free i = false →
          decodeVec p (r + 1) u i = decodeVec p (r + 1) z i := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hl, hc⟩ := ih _ _ _ (Nat.mod_lt z hp) hs.2
      let v := u - a * p ^ r
      have hu : u = a * p ^ r + v := (Nat.add_sub_of_le hs.1).symm
      rw [hu, Nat.pow_succ']
      refine ⟨mul_add_lt_mul ha hl, fun i => ?_⟩
      simp only [decodeVec, mul_add_div_of_lt (show v < p ^ r from hl),
        mul_add_mod_of_lt (show v < p ^ r from hl)]
      refine Fin.cases (fun hn => ?_) (fun j hj => ?_) i
      · simp only [Fin.cons_zero, he hn]
      · simpa only [Fin.cons_succ] using hc j hj
    rw [slice] at h
    split at h
    · rename_i hfree
      obtain ⟨a, ha, hbit⟩ := bit_union h
      exact step a (List.mem_range.mp ha) (by simp [hfree]) hbit
    · exact step _ ((Nat.div_lt_iff_lt_mul hp).2 (by rwa [← Nat.pow_succ'])) (fun _ => rfl) h

/-- In a check matrix ending in an identity block, `g i` is the position
of the `i`-th unit column and the first `k` positions are enumerated. -/
def identityRows (B : Columns p r n) (k : ℕ) (g : Fin r → Fin n) (s : List (Fin n)) : ℕ :=
  visit B (slice p r (fun i => s.contains (g i)))
    (s.filter (fun i => i.val < k)) 0

/-- It is sufficient to check the unit columns. Even if the prefix
omits other columns, every bit set by the algorithm is still realized. -/
theorem identityRows_sound (B : Columns p r n) (k : ℕ) (g : Fin r → Fin n)
    (units : ∀ i j, decodeVec p r (B.col (g i)) j = if j = i then 1 else 0)
    (s : List (Fin n)) (u : ℕ) (h : (identityRows B k g s).testBit u = true) :
    u < p ^ r ∧ ∃ z, B.syndrome z = decodeVec p r u ∧ ∀ i ∉ s, z i = 0 := by
  unfold identityRows at h
  obtain ⟨v, w, hv, hb, hw, hw0⟩ := in_image B _ _ _ h
  obtain ⟨hu, eq⟩ := slice_sound _ _ _ _ hv hb
  let d := decodeVec p r u - decodeVec p r v
  let err (i : Fin r) : Fin n → ZMod p :=
    fun a => if a = g i then d i else 0
  have act (i j : Fin r) : B.syndrome (err i) j = if j = i then d i else 0 := by
    have hc := congrFun (single_column B (g i) (d i).val) j
    simpa [err, ZMod.natCast_zmod_val, units, smul_eq_mul] using hc
  refine ⟨hu, w + ∑ i, err i, ?_, ?_⟩
  · rw [map_add, hw, map_sum]
    funext j
    simp [Finset.sum_apply, act, d]
  · intro a ha
    rw [Pi.add_apply, hw0 a (by simp [ha]), zero_add, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hgi : a = g i
    · subst a
      have he := eq i (by simp [ha])
      simp [err, d, he]
    · simp [err, hgi]

variable {q t : ℕ} [NeZero q]

/-- Column positions for the reversed identity block on the right. -/
def rightIndex (ht : t ≤ n) (i : Fin t) : Fin n := ⟨n - 1 - i.val, by omega⟩

/-- Row `a` holds the right syndromes attainable on a support that gives
left syndrome `a`. Form the product before taking the union over supports. -/
def supportRows (A : Columns p r n) (B : Columns q t n) (ht : t ≤ n)
    (supports : List (List (Fin n))) : ℕ :=
  unionBits supports fun s =>
    let row := identityRows B (n - t) (rightIndex ht) s
    visit A (fun v => row <<< (v * q ^ t)) s 0

/-- Use the two identity blocks for the size calculation. A full bitmap
certifies that the kernel covers the whole split alphabet. -/
theorem hasExactCoveringCode_of_rows (A : Columns p r n) (B : Columns q t n)
    (hr : r ≤ n) (ht : t ≤ n)
    (left : checkPlantedIdentityLeft p n r A.col hr = true)
    (right : checkPlantedIdentityRight q n t B.col ht = true)
    (R : ℕ) (supports : List (List (Fin n)))
    (short : supports.all (fun s => decide (s.length ≤ R)) = true)
    (full : supportRows A B ht supports = 2 ^ (p ^ r * q ^ t) - 1) :
    HasExactCoveringCode (p * q) n R (p ^ (n - r) * q ^ (n - t)) := by
  refine ⟨_, card_splitKernelWordCode A.col B.col hr ht left right, ?_⟩
  have units (i j : Fin t) :
      decodeVec q t (B.col (rightIndex ht i)) j = if j = i then 1 else 0 := by
    have hi := List.all_eq_true.mp right i (List.mem_finRange i)
    simp only [eq_comm (a := j)]
    exact of_decide_eq_true (List.all_eq_true.mp hi j (List.mem_finRange j))
  intro x
  let z := wordEquivSplit p q n x
  let π := splitSyndromeHom p q n r t A.col B.col
  let y := π z
  let u := encodeVec y.1 * q ^ t + encodeVec y.2
  have bit : (supportRows A B ht supports).testBit u = true := by
    rw [full, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (mul_add_lt_mul (encodeVec_lt y.1) (encodeVec_lt y.2))
  unfold supportRows at bit
  obtain ⟨s, hs, hrect⟩ := bit_union bit
  obtain ⟨a, l, _, ha, hl, hl0⟩ := in_image A _ s u hrect
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ha
  let b := u - a * q ^ t
  obtain ⟨hb, w, hw, hw0⟩ := identityRows_sound B _ _ units s b ha.2
  have hu : a * q ^ t + b = u := Nat.add_sub_of_le ha.1
  have ea : a = encodeVec y.1 := by
    rw [← mul_add_div_of_lt (u := a) hb, hu]
    exact mul_add_div_of_lt (encodeVec_lt y.2)
  have eb : b = encodeVec y.2 := by
    rw [← mul_add_mod_of_lt (u := a) hb, hu]
    exact mul_add_mod_of_lt (encodeVec_lt y.2)
  rw [ea, decodeVec_encodeVec] at hl
  rw [eb, decodeVec_encodeVec] at hw
  let δ : SplitSpace p q n := fun i => (l i, w i)
  have hδ : π δ = π z := Prod.ext hl hw
  refine ⟨(wordEquivSplit p q n).symm (z - δ), ?_, ?_⟩
  · simp only [splitKernelWordCode, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply]
    change π (z - δ) = 0
    rw [map_sub, hδ, sub_self]
  · rw [hammingDist_eq_splitHammingDist, Equiv.apply_symm_apply]
    have hlen := of_decide_eq_true (List.all_eq_true.mp short s hs)
    refine (Finset.card_le_card ?_).trans ((List.toFinset_card_le s).trans hlen)
    intro i hi
    by_contra hn
    have zero : δ i = 0 := Prod.ext (hl0 i (by simpa using hn)) (hw0 i (by simpa using hn))
    apply (Finset.mem_filter.mp hi).2
    rw [Pi.sub_apply, zero, sub_zero]

end TruthMines.Results.CoveringCodeBounds.Paired
