import TruthMines.FanSubfieldObstruction.GlynnPackedPencil
import TruthMines.FanSubfieldObstruction.GlynnFastWords

/-!
# Split-row certificates by integer matrix multiplication

Each column of a row occupies a base-4096 digit. Even before reduction
modulo three, a sum of 210 complex products has digits at most 2520.
Consequently one integer row sum computes all 77 columns without carries.
-/

namespace TruthMines.FanSubfieldObstruction.GlynnFast

open Finset Matrix GlynnPacked GlynnBoundary

set_option maxRecDepth 100000
set_option maxHeartbeats 200000

private def pack (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + base * pack base n (fun i => f (i+1))

private def word (r i : Nat → Nat) :=
  pack 4096 77 r + radix * pack 4096 77 i

private def realAt (v : Row 77) (k : Nat) := (read v (Fin.ofNat 77 k)).re.val

private def imagAt (v : Row 77) (k : Nat) := (read v (Fin.ofNat 77 k)).im.val

private def reTerm (d r i : Nat) := (d%3)*r + (2*(d/3%3))*i

private def imTerm (d r i : Nat) := (d%3)*i + (d/3%3)*r

private def value (r i : Nat) : F9 := ⟨r,i⟩

private theorem pack_congr (b n : Nat) (f g : Nat → Nat) (he : ∀ k < n, f k = g k) :
    pack b n f = pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [he 0 (by omega), ih _ (fun j => g (j+1)) (fun j hj => he _ (by omega))]

private theorem pack_lt {b : Nat} (_hb : 0 < b) (n : Nat) (f : Nat → Nat)
    (h : ∀ j < n, f j < b) : pack b n f < b^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have hh := ih (fun j => f (j+1)) (fun j hj => h _ (by omega))
    have hh' := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hh)
    rw [Nat.mul_succ] at hh'
    have hf := h 0 (by omega)
    simp only [pack, pow_succ']
    omega

private theorem pack_digit {b : Nat} (hb : 0 < b) (n : Nat) (f : Nat → Nat)
    (h : ∀ j < n, f j < b) (i : Nat) (hi : i < n) :
    (pack b n f / b^i) % b = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [pack,Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, pack, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => h _ (by omega)) i (by omega)

private theorem pack_add (b n : Nat) (f g : Nat → Nat) :
    pack b n (fun j => f j + g j) = pack b n f + pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack, ih, Nat.mul_add]
    omega

private theorem pack_mul (a b n : Nat) (f : Nat → Nat) :
    pack b n (fun j => a*f j) = a * pack b n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack, ih, Nat.mul_add]; ring

private theorem mul_word (d : Nat) (r i : Nat → Nat) (hr : ∀ j < 77, r j < 4096) :
    mulWord d (word r i) =
      word (fun k => reTerm d (r k) (i k)) (fun k => imTerm d (r k) (i k)) := by
  have hh : pack 4096 77 r < radix := pack_lt (by decide) _ _ hr
  have hp : 0 < radix := by decide
  simp only [mulWord, word, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hh, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh, reTerm, imTerm, pack_add, pack_mul]
  ring

private theorem word_add (a b c d : Nat → Nat) :
    word a b + word c d = word (fun j=> a j+c j) (fun j=> b j+d j) := by
  simp only [word, pack_add]
  ring

private theorem pack_zero (b n : Nat) : pack b n (fun _ => 0) = 0 := by
  induction n <;> simp [pack, *]

private theorem pack_snoc (b n : Nat) (f : Nat → Nat) :
    pack b (n+1) f = pack b n f + f n * b^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    change f 0 + b * pack b (n+1) (fun j => f (j+1)) =
      f 0 + b * pack b n (fun j => f (j+1)) + f (n+1) * b^(n+1)
    rw [ih, pow_succ]
    ring

private theorem bitsWord_eq (w : Nat) (f : Nat → Nat) (n : Nat) :
    bitsWord w f n = pack (2^w) n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bitsWord, ih, pack_snoc, Nat.shiftLeft_eq, pow_mul]

private theorem plane_eq (p : Planes 77) :
    planeWord p = pack 4096 77 (fun j => (trit p (Fin.ofNat 77 j)).val) := by
  unfold planeWord
  rw [bitsWord_eq]
  apply pack_congr
  intro j hj
  simp only [trit, BitVec.getLsbD, Fin.ofNat, Nat.mod_eq_of_lt hj]
  split <;> rename_i he
  · rfl
  · split <;> rfl

private theorem encode_eq (v : Row 77) : encode v = word (realAt v) (imagAt v) := by
  rw [encode, plane_eq, plane_eq]
  rfl

private theorem product_word (n c : Nat) (M : Nat → Nat) (A : Nat → Row 77)
    (h : ∀ j < n, M j = encode (A j)) :
    product c M n = word
      (fun k => ∑ j ∈ range n, reTerm (entry c j) (realAt (A j) k) (imagAt (A j) k))
      (fun k => ∑ j ∈ range n, imTerm (entry c j) (realAt (A j) k) (imagAt (A j) k)) := by
  induction n with
  | zero => simp [product,word,pack_zero]
  | succ n ih =>
    have ih' := ih (fun j hj => h j (by omega))
    have hm := mul_word (entry c n) (realAt (A n)) (imagAt (A n)) (fun j _ => by
      have := ((read (A n) (Fin.ofNat 77 j)).re).isLt
      change _ < 3 at this
      exact lt_trans this (by decide))
    simp only [product, sum_range_succ]
    split_ifs with hd
    · simp [hd, reTerm, imTerm, ih']
    · rw [ih', h n (by omega), encode_eq, hm, word_add]

private theorem lane_eq (x j : Nat) : lane x j = (x / 4096^j) % 4096 := by
  rw [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

attribute [local irreducible] pack word compressed small encode product mulWord

private theorem small_pack (r : Nat → Nat) (hr : ∀ j < 77, r j < 4096) :
    small (pack 4096 77 r) = pack 4 77 (fun j => r j % 3) := by
  rw [small,bitsWord_eq]
  apply pack_congr
  intro j hj
  rw [lane_eq,pack_digit (by decide) _ _ hr j hj]

private theorem compressed_word (r i : Nat → Nat)
    (hr : ∀ j < 77, r j < 4096) (hi : ∀ j < 77, i j < 4096) :
    compressed (word r i) = (pack 4 77 (fun j => r j % 3),pack 4 77 (fun j => i j % 3)) := by
  have hp : pack 4096 77 r < radix := pack_lt (by decide : 0 < 4096) _ _ hr
  rw [compressed,word,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp,
    Nat.add_mul_div_left _ _ (by decide : 0 < radix), Nat.div_eq_of_lt hp, zero_add,
    small_pack _ hr,small_pack _ hi]

private theorem value_terms (d r i : Nat) :
    value (reTerm d r i) (imTerm d r i) = coeff d * value r i := by
  apply F9.ext
  · change ((reTerm d r i : Nat) : ZMod 3) = _ - _
    simp only [reTerm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,coeff,value]
    have he : (2 : ZMod 3) = -1 := by decide
    rw [he]
    ring
  · change ((imTerm d r i : Nat) : ZMod 3) = _ + _
    simp [imTerm, coeff, value]

private theorem value_sum {α : Type*} (S : Finset α) (r i : α → Nat) :
    value (∑ j ∈ S, r j) (∑ j ∈ S, i j) = ∑ j ∈ S, value (r j) (i j) := by
  classical
  induction S using Finset.induction with
  | empty => simp [value]; rfl
  | insert j S hj ih =>
    simp only [sum_insert hj, ← ih]
    apply F9.ext <;> simp [value]

private theorem recover (r i u v : Nat → Nat) (hr : ∀ k < 77, r k < 4096)
    (hi : ∀ k < 77, i k < 4096) (hu : ∀ k < 77, u k < 4096) (hv : ∀ k < 77, v k < 4096)
    (h : compressed (word r i) = compressed (word u v)) (k : Fin 77) :
    value (r k.val) (i k.val) = value (u k.val) (v k.val) := by
  rw [compressed_word _ _ hr hi, compressed_word _ _ hu hv] at h
  have same (f g : Nat → Nat)
      (e : pack 4 77 (fun j => f j % 3) = pack 4 77 (fun j => g j % 3)) :
      (f k.val : ZMod 3) = g k.val := by
    have hh := congrArg (fun x => (x / 4^k.val) % 4) e
    change (pack 4 77 _ / 4^k.val) % 4 = (pack 4 77 _ / 4^k.val) % 4 at hh
    have bd (w : Nat → Nat) (j : Nat) (_ : j < 77) : w j % 3 < 4 :=
      lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    rw [pack_digit (by decide) _ _ (bd f) _ k.isLt, pack_digit (by decide) _ _ (bd g) _ k.isLt] at hh
    simpa only [ZMod.natCast_mod] using congrArg (fun t : Nat => (t : ZMod 3)) hh
  exact F9.ext (same r u (congrArg Prod.fst h)) (same i v (congrArg Prod.snd h))

private theorem term_bounds (d r i : Nat) (hr : r ≤ 2) (hi : i ≤ 2) :
    reTerm d r i ≤ 12 ∧ imTerm d r i ≤ 12 := by
  have ha : d%3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  have hb : d/3%3 ≤ 2 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  constructor
  · exact Nat.add_le_add (Nat.mul_le_mul ha hr)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hi)
  · exact (Nat.add_le_add (Nat.mul_le_mul ha hi) (Nat.mul_le_mul hb hr)).trans (by decide)

private theorem bounded (v : Row 77) (j : Nat) :
    realAt v j ≤ 2 ∧ imagAt v j ≤ 2 :=
  ⟨Nat.lt_succ_iff.mp (read v (Fin.ofNat 77 j)).re.isLt,
   Nat.lt_succ_iff.mp (read v (Fin.ofNat 77 j)).im.isLt⟩

private theorem real_value (v : Row 77) (k : Fin 77) :
    value (realAt v k.val) (imagAt v k.val) = read v k := by
  apply F9.ext <;> simp [value,realAt,imagAt]

/-- Recover a finite-field row product from its checked packed integer equality. -/
theorem checked_product {n : Nat} [NeZero n] (hn : n ≤ 341) (c : Nat)
    (M : Nat → Nat) (A : Fin n → Row 77) (hA : ∀ j : Fin n, M j.val = encode (A j))
    (d : Nat) (y : Row 77) (h : checkRow n c M d (encode y)) (k : Fin 77) :
    ∑ j : Fin n, coeff (entry c j.val) * read (A j) k = coeff d * read y k := by
  let R (j : Nat) := A (Fin.ofNat n j)
  have hR (j : Nat) (hj : j < n) : M j = encode (R j) := by
    have he : Fin.ofNat n j = ⟨j,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    change M j = encode (A (Fin.ofNat n j))
    rw [he]
    exact hA ⟨j,hj⟩
  change compressed (product c M n) = compressed (mulWord d (encode y)) at h
  rw [product_word n c M R hR, encode_eq, mul_word _ _ _ (fun j _ => by
    have := (bounded y j).1
    omega)] at h
  have bd (f : Nat → Nat) (hf : ∀ j, f j ≤ 12) : ∑ j ∈ range n, f j < 4096 := by
    calc ∑ j ∈ range n, f j ≤ ∑ _j ∈ range n, 12 := sum_le_sum (fun j _ => hf j)
         _ < 4096 := by simp; omega
  have ht (e : Nat) (v : Row 77) (j : Nat) :=
    term_bounds e _ _ (bounded v j).1 (bounded v j).2
  have eq := recover _ _ _ _
    (fun j _ => bd _ (fun s => (ht (entry c s) (R s) j).1))
    (fun j _ => bd _ (fun s => (ht (entry c s) (R s) j).2))
    (fun j _ => lt_of_le_of_lt (ht d y j).1 (by decide))
    (fun j _ => lt_of_le_of_lt (ht d y j).2 (by decide)) h k
  simp only [value_sum,value_terms,real_value] at eq
  rw [← Fin.sum_univ_eq_sum_range] at eq
  simpa [R, Fin.ofNat_eq_cast] using eq

private theorem unit_encode : ∀ j, unitWord j = encode (packedUnit j) := by decide +kernel

private theorem unit_read (j k : Fin 77) :
    read (packedUnit j) k = (1 : Matrix (Fin 77) (Fin 77) F9) j k := by
  rw [Matrix.one_apply]
  revert j k
  decide +kernel

private def coefficientMatrix {n : Nat} (v : Nat → Nat) : Matrix (Fin 77) (Fin n) F9 :=
  Matrix.of (fun j s => coeff (entry (v j.val) s.val))

private def rowMatrix (Q : Fin 77 → Row 77) : Matrix (Fin 77) (Fin 77) F9 :=
  Matrix.of (fun j k => read (Q j) k)

/-- Construct the split certificate from checked integer row products. -/
def split (a b : Fin 10 → F9) (A B : Fin 210 → Row 77) (Q : Fin 77 → Row 77)
    (wideA wideB wideQ P undo left right : Nat → Nat)
    (hA : ∀ s k, read (A s) k = mixed a s k) (hB : ∀ s k, read (B s) k = mixed b s k)
    (wA : ∀ s : Fin 210, wideA s.val = encode (A s))
    (wB : ∀ s : Fin 210, wideB s.val = encode (B s))
    (wQ : ∀ j : Fin 77, wideQ j.val = encode (Q j))
    (hL : ∀ j : Fin 77, checkRow 210 (P j.val) wideA (left j.val) (wideQ j.val))
    (hR : ∀ j : Fin 77, checkRow 210 (P j.val) wideB (right j.val) (wideQ j.val))
    (hI : ∀ j : Fin 77, checkRow 77 (undo j.val) wideQ 1 (unitWord j))
    (hn : ∀ j : Fin 77, coeff (left j.val) ≠ 0 ∨ coeff (right j.val) ≠ 0) :
    SplitRowCertificate (mixed a) (mixed b) where
  combine := coefficientMatrix P
  rows := rowMatrix Q
  left := fun j => coeff (left j.val)
  right := fun j => coeff (right j.val)
  left_eq := by
    apply Matrix.ext
    intro j k
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    simpa only [coefficientMatrix, rowMatrix, Matrix.of_apply, hA] using checked_product (by decide) (P j.val) wideA A wA (left j.val) (Q j)
      (wQ j ▸ hL j) k
  right_eq := by
    apply Matrix.ext
    intro j k
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    simpa only [coefficientMatrix, rowMatrix, Matrix.of_apply, hB] using checked_product (by decide) (P j.val) wideB B wB (right j.val) (Q j)
      (wQ j ▸ hR j) k
  nonzero := hn
  independent := Matrix.det_ne_zero_of_left_inverse
    (B := coefficientMatrix undo) (by
      apply Matrix.ext
      intro j k
      rw [Matrix.mul_apply]
      simpa only [coefficientMatrix, rowMatrix, Matrix.of_apply, show coeff 1 = 1 by decide, one_mul, unit_read] using checked_product (by decide)
        (undo j.val) wideQ Q wQ 1 (packedUnit j) (unit_encode j ▸ hI j) k)

end TruthMines.FanSubfieldObstruction.GlynnFast
