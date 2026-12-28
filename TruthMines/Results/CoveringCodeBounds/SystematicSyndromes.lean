module

public import Mathlib.Data.Fintype.Fin
public import TruthMines.Results.CoveringCodeBounds.SyndromeImages

/-!
# Covering codes from a systematic matrix

For the code of pairs `(x, H x)`, a received word `(u, v)` has syndrome
`v - H u`. Changing `u` to `u + w` spends at most the size of the chosen
support of `w`. The remaining budget may change arbitrary symbols in
the second block. Thus each `H w` contributes a Hamming ball of syndromes.

Pack the balls as natural numbers, indexed by big-endian base-`p` syndromes.
For each digit one shift places the slice matching the center. All the
other slices can reuse a single ball of radius one less.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds.Systematic

open Syndrome

variable {p n r : ℕ}

/-- A bitmap of the radius-`b` ball around the `r`-digit center `z`. -/
def ball (p : ℕ) : (r b z : ℕ) → ℕ
  | 0, _, _ => 1
  | _ + 1, 0, z => 2 ^ z
  | r + 1, b + 1, z =>
    let stride := p ^ r
    let tail := z % stride
    let same := ball p r (b + 1) tail
    let smaller := ball p r b tail
    (same <<< (z / stride * stride)) |||
      unionBits (List.range p) fun a => smaller <<< (a * stride)

variable [NeZero p]

private theorem ball_sound (r b z u : ℕ) (hz : z < p ^ r)
    (h : (ball p r b z).testBit u = true) :
    u < p ^ r ∧
    (Finset.univ.filter fun i => decodeVec p r u i ≠ decodeVec p r z i).card ≤ b := by
  induction r generalizing b z u with
  | zero =>
    change (2 ^ 0 : ℕ).testBit u = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst u
    simp
  | succ r ih =>
    cases b with
    | zero =>
      rw [ball, Nat.testBit_two_pow, decide_eq_true_eq] at h
      subst u
      simp [hz]
    | succ b =>
      have hp := Nat.pow_pos (n := r) (Nat.pos_of_ne_zero (NeZero.ne p))
      have step (a k : ℕ) (ha : a < p) (hk : k ≤ b ∨ (a = z / p ^ r ∧ k ≤ b + 1))
          (hs : (ball p r k (z % p ^ r) <<< (a * p ^ r)).testBit u = true) :
          u < p ^ (r + 1) ∧ (Finset.univ.filter fun i =>
            decodeVec p (r + 1) u i ≠ decodeVec p (r + 1) z i).card ≤ b + 1 := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨hl, hc⟩ := ih k _ _ (Nat.mod_lt z hp) hs.2
        let v := u - a * p ^ r
        have hu : u = a * p ^ r + v := (Nat.add_sub_of_le hs.1).symm
        rw [hu, Nat.pow_succ']
        refine ⟨mul_add_lt_mul ha hl, ?_⟩
        rw [Fin.card_filter_univ_succ]
        simp only [decodeVec, mul_add_div_of_lt (show v < p ^ r from hl),
          mul_add_mod_of_lt (show v < p ^ r from hl), Fin.cons_zero, Fin.cons_succ]
        rcases hk with hsmall | ⟨he, hlarge⟩
        · split
          · exact Nat.succ_le_succ (hc.trans hsmall)
          · exact hc.trans (Nat.le_succ_of_le hsmall)
        · rw [he, ite_eq_right (by simp)]
          exact hc.trans hlarge
      rw [ball, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hs | hs
      · exact step _ _ ((Nat.div_lt_iff_lt_mul hp).2 (by rwa [← Nat.pow_succ'])) (.inr ⟨rfl, le_rfl⟩) hs
      · obtain ⟨a, ha, hbit⟩ := bit_union hs
        exact step _ _ (List.mem_range.mp ha) (.inl le_rfl) hbit

/-- All syndromes certified using the listed supports in the information block. -/
def bitmap (H : Columns p r n) (R : ℕ) (supports : List (List (Fin n))) : ℕ :=
  unionBits supports fun s =>
    visit H (ball p r (R - s.length)) s 0

/-- The codeword with information symbols `x` followed by their syndrome. -/
def word (H : Columns p r n) (x : Fin n → ZMod p) : Word p (n + r) :=
  Fin.addCases (fun i => (ZMod.finEquiv p).symm (x i))
    (fun j => (ZMod.finEquiv p).symm (H.syndrome x j))

theorem card_words (H : Columns p r n) :
    (Finset.univ.image (word H)).card = p ^ n := by
  have inj : Function.Injective (word H) := by
    intro x y he
    funext i
    exact (ZMod.finEquiv p).symm.injective (by simpa [word] using congrFun he (i.castAdd r))
  simp [Finset.card_image_of_injective _ inj, ZMod.card]

/-- A full bitmap certifies coverage by the specified systematic code. -/
theorem cover_of_bitmap (H : Columns p r n) (R : ℕ)
    (supports : List (List (Fin n)))
    (short : supports.all (fun s => decide (s.length ≤ R)) = true)
    (full : bitmap H R supports = 2 ^ (p ^ r) - 1) :
    IsCoveringCode R (Finset.univ.image (word H)) := by
  let e := (ZMod.finEquiv p).symm
  intro x
  let u := fun i : Fin n => e.symm (x (i.castAdd r))
  let v := fun j : Fin r => e.symm (x (j.natAdd n))
  let y := v - H.syndrome u
  have bit : (bitmap H R supports).testBit (encodeVec y) = true := by
    rw [full, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (encodeVec_lt y)
  unfold bitmap at bit
  obtain ⟨s, hs, hbit⟩ := bit_union bit
  obtain ⟨z, w, hz, hb, hw, hw0⟩ := in_image H _ s _ hbit
  have hc := (ball_sound _ _ _ _ hz hb).2
  rw [decodeVec_encodeVec, ← hw] at hc
  refine ⟨word H (u + w), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  have hx : x = Fin.addCases (fun i => e (u i)) (fun j => e (v j)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [u, v]
  unfold word
  rw [hx, hammingDist_addCases, map_add]
  have hlen := of_decide_eq_true (List.all_eq_true.mp short s hs)
  refine (Nat.add_le_add (b := s.length) (d := R - s.length) ?_ ?_).trans
    (Nat.le_of_eq (Nat.add_sub_of_le hlen))
  · apply le_trans _ (List.toFinset_card_le s)
    apply Finset.card_le_card
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (by simp [e, hw0 i (by simpa using hn)])
  · apply le_trans _ hc
    apply Finset.card_le_card
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => (Finset.mem_filter.mp hj).2 ?_⟩
    change v j - H.syndrome u j = H.syndrome w j at he
    exact congrArg e ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

end TruthMines.Results.CoveringCodeBounds.Systematic
