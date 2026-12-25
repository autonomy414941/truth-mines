module

public import Mathlib.FieldTheory.Finite.Basic
public import TruthMines.Results.MolsSmallOrderBounds.RelativeDifferenceDevelopment

/-!
# Signed relative difference matrices

For a prime `q = 3 mod 4`, put `m = (q - 1) / 2`. Label column `i` by `a i : ZMod q`.
Orient a pair towards `i` when `((a i)^2 - (a j)^2)^m = 1`. Then the quadratic
character of the difference of the **signed** labels depends only on the sign at
`i`. Thus each pair of columns need only recover a row from its coarse difference
and one bit, supplied by the endpoint of the oriented edge.

The construction uses `2h` seed rows, then scales their signed labels by the
nonzero squares. The existing relative difference matrix theorem translates
the rows and fills the holes with an array of order `h + 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MolsSmallOrderBounds.Signed

variable {q m : ℕ} [Fact (Nat.Prime q)]

/-- A column can distinguish every collision in the difference with another
column using its own bit. Either or both endpoints may have this property. -/
def Separates {I R K : Type*} [Sub K] (H : I → R → K) (bit : I → R → Bool)
    (i j : I) : Prop :=
  Function.Injective fun r => (H i r - H j r, bit i r)

def signed (b : Bool) (x : ZMod q) : ZMod q := if b then -x else x

private lemma unit_power (hm : 2 * m = q - 1) {x : ZMod q} (hx : x ≠ 0) :
    (x ^ 2) ^ m = 1 := by
  rw [← pow_mul, hm, ZMod.pow_card_sub_one_eq_one hx]

private lemma equal_powers (hm : 2 * m = q - 1) (ho : Odd m)
    {x y : ZMod q} (h : (x ^ 2 - y ^ 2) ^ m = 1) :
    x - y ≠ 0 ∧ (x + y) ^ m = (x - y) ^ m := by
  rw [sq_sub_sq, mul_pow] at h
  have hn : x - y ≠ 0 := by
    intro he
    rw [he, zero_pow ho.pos.ne', mul_zero] at h
    exact zero_ne_one h
  refine ⟨hn, mul_right_cancel₀ (pow_ne_zero m hn) ?_⟩
  rw [h, ← mul_pow, ← sq, unit_power hm hn]

/-- At the head of a directed edge the first bit determines the character
of the signed difference independently of the second bit. -/
theorem signed_difference_power (hm : 2 * m = q - 1) (ho : Odd m)
    {x y : ZMod q} (h : (x ^ 2 - y ^ 2) ^ m = 1) (b c : Bool) :
    (signed b x - signed c y) ^ m = signed b ((x - y) ^ m) := by
  have hxy := (equal_powers hm ho h).2
  cases b <;> cases c <;> simp only [signed, Bool.false_eq_true, ↓reduceIte]
  · rw [sub_neg_eq_add, hxy]
  · rw [← neg_add', ho.neg_pow, hxy]
  · rw [neg_sub_neg, ← neg_sub, ho.neg_pow]

private lemma signed_inj (hq : 2 < q) {x : ZMod q} (hx : x ≠ 0) :
    Function.Injective fun b => signed b x := by
  have hne : -x ≠ x := by
    intro he
    have hu : (-1 : ZMod q) = 1 := mul_right_cancel₀ hx (by rwa [neg_one_mul, one_mul])
    have := ZMod.neg_one_eq_one_iff.mp hu
    omega
  intro b c he
  cases b <;> cases c
  · rfl
  · exact (hne he.symm).elim
  · exact (hne he).elim
  · rfl

/-- Representatives of the nonzero squares, without multiplicity. -/
def scale (t : Fin m) : ZMod q := ((t.val + 1 : ℕ) : ZMod q) ^ 2

private lemma cast_pos {n : ℕ} (h : 0 < n) (hlt : n < q) : (n : ZMod q) ≠ 0 := by
  intro he
  have hv := ZMod.val_natCast_of_lt hlt
  rw [he, ZMod.val_zero] at hv
  omega

lemma scale_power (hm : 2 * m = q - 1) (t : Fin m) :
    (scale t : ZMod q) ^ m = 1 :=
  unit_power hm (cast_pos (by omega) (by omega))

lemma scale_inj (hm : 2 * m = q - 1) :
    Function.Injective (scale (q := q) (m := m)) := by
  intro s t he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · have hval := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  · have hsum : ((s.val + 1 + (t.val + 1) : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add, add_eq_zero_iff_eq_neg]
      exact he
    exact (cast_pos (by omega) (by omega) hsum).elim

section Development

variable {I R K : Type*} [AddCommGroup K]
    (H : I → R → K) (bit : I → R → Bool) (a : I → ZMod q)

/-- Row `(r,t)` scales the fine coordinates of row `r` by square `t`. -/
def entry (p : R × Fin m) (i : I) : K × ZMod q :=
  (H i p.1, scale p.2 * signed (bit i p.1) (a i))

omit [AddCommGroup K] in
private lemma fine_power (hm : 2 * m = q - 1) (ho : Odd m)
    {i j : I} (h : (a i ^ 2 - a j ^ 2) ^ m = 1) (p : R × Fin m) :
    ((entry H bit a p i).2 - (entry H bit a p j).2) ^ m =
      signed (bit i p.1) ((a i - a j) ^ m) := by
  dsimp only [entry]
  rw [← mul_sub, mul_pow, scale_power hm, one_mul, signed_difference_power hm ho h]

private lemma edge (hm : 2 * m = q - 1) (ho : Odd m) {i j : I}
    (h : (a i ^ 2 - a j ^ 2) ^ m = 1) (hs : Separates H bit i j) :
    (∀ p : R × Fin m, (entry H bit a p i).2 - (entry H bit a p j).2 ≠ 0) ∧
    Function.Injective (fun p : R × Fin m => entry H bit a p i - entry H bit a p j) := by
  have hp := (Fact.out : Nat.Prime q).two_le
  have hmpos := ho.pos
  have hn := pow_ne_zero m (equal_powers hm ho h).1
  have hnz : ∀ p : R × Fin m, (entry H bit a p i).2 - (entry H bit a p j).2 ≠ 0 := by
    intro p he
    have hf := fine_power H bit a hm ho h p
    rw [he, zero_pow ho.pos.ne'] at hf
    unfold signed at hf
    split at hf
    · exact hn (neg_eq_zero.mp hf.symm)
    · exact hn hf.symm
  refine ⟨hnz, ?_⟩
  rintro ⟨r,s⟩ ⟨u,t⟩ he
  have hc : H i r - H j r = H i u - H j u := congrArg Prod.fst he
  have hf : (entry H bit a (r,s) i).2 - (entry H bit a (r,s) j).2 =
      (entry H bit a (u,t) i).2 - (entry H bit a (u,t) j).2 := congrArg Prod.snd he
  have hb := congrArg (fun x => x ^ m) hf
  rw [fine_power H bit a hm ho h, fine_power H bit a hm ho h] at hb
  have hr : r = u := hs (Prod.ext hc (signed_inj (by omega) hn hb))
  subst u
  have hd := hnz (r,s)
  dsimp only [entry] at hd hf
  rw [← mul_sub] at hd
  rw [← mul_sub, ← mul_sub] at hf
  have hst := scale_inj hm (mul_right_cancel₀ (right_ne_zero_of_mul hd) hf)
  exact Prod.ext rfl hst

/-- Construction from a cover of the pairs by directed edges. -/
theorem lower_bound {h k : ℕ} [Fintype K] [Fintype R]
    {β : Type*} [Fintype β] [DecidableEq β]
    (coarse : Fin (k + 2) → R → K) (signs : Fin (k + 2) → R → Bool)
    (labels : Fin (k + 2) → ZMod q)
    (hm : 2 * m = q - 1) (ho : Odd m)
    (eK : K ≃ Fin h) (hh : 1 ≤ h) (hR : Fintype.card R = 2 * h)
    (cover : ∀ i j, i ≠ j →
      ((labels i ^ 2 - labels j ^ 2) ^ m = 1 ∧ Separates coarse signs i j) ∨
      ((labels j ^ 2 - labels i ^ 2) ^ m = 1 ∧ Separates coarse signs j i))
    (hole : OrthogonalArray β (h + 1) (k + 2)) (r₀ : β)
    (hz : ∀ c, hole.entry r₀ c = 0) : k ≤ maxMOLS (h * q + 1) := by
  have hq := (Fact.out : Nat.Prime q).two_le
  have hr : Fintype.card (R × Fin m) = h * (q - 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, hR, ← hm]
    ring
  let D := entry (m := m) coarse signs labels
  have good : ∀ i j, i ≠ j →
      (∀ p, (D p j).2 - (D p i).2 ≠ 0) ∧
      Function.Injective (fun p => D p j - D p i) := by
    intro i j hij
    rcases cover j i hij.symm with ⟨hc,hs⟩ | ⟨hc,hs⟩
    · exact edge coarse signs labels hm ho hc hs
    · obtain ⟨hn,hi⟩ := edge coarse signs labels hm ho hc hs
      refine ⟨fun p he => hn p (sub_eq_zero.mpr (sub_eq_zero.mp he).symm), ?_⟩
      intro p t he
      apply hi
      simpa only [neg_sub, D] using congrArg Neg.neg he
  let eF := Fintype.equivFinOfCardEq (ZMod.card q)
  let A := rdmPuncturedHoleOA (by omega) eK eF hr D
    (fun i j hij => (good i j hij).1) (fun i j hij => (good i j hij).2) hole r₀ hz
  exact A.le_maxMOLS (by have := Nat.mul_le_mul hh hq; omega)

end Development
end TruthMines.Results.MolsSmallOrderBounds.Signed
