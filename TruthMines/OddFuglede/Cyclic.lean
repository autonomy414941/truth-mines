module

public import TruthMines.OddFuglede.Reduction

/-!
# Finite cyclic groups with the standard Fourier pairing
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

/-- Complex characters on the cyclic group, with frequencies in the same group. -/
def IsSpectralPair (S T : Finset (ZMod N)) : Prop :=
  S.Nonempty ∧ S.card = T.card ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∑ t ∈ T, Complex.exp (2 * Real.pi * Complex.I * (((x-y)*t).val : ℂ) / N) = 0

/-- Unique additive factorization. -/
def Tiles (S D : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, ∃! q : S × D, q.1.val + q.2.val = x

def labels (S : Finset (ZMod N)) (x : S) : ℤ := x.val.cast

def residues (N : ℕ) {I : Type} [Fintype I] (A : I → ℤ) : Finset (ZMod N) :=
  univ.image fun i => (A i : ZMod N)

lemma val_exp [NeZero N] (x : ZMod N) (a : ℤ) (he : (a : ZMod N) = x) :
    Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / N) =
      Complex.exp (2 * Real.pi * Complex.I / N) ^ a := by
  have hz := Complex.isPrimitiveRoot_exp N (NeZero.ne _)
  have hc : ((x.val : ℤ) : ZMod N) = (a : ZMod N) := by
    simp [he]
  rw [← phase_eq hz (NeZero.ne _) ((same_iff _ _ _).mpr hc), ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma IsSpectralPair.labels_spec [NeZero N] {S T : Finset (ZMod N)}
    (h : IsSpectralPair S T) : Spectral N (labels S) (labels T) := by
  refine ⟨by simpa using h.2.1, ?_⟩
  intro i j ne
  have he := h.2.2 i.val i.property j.val j.property (fun e => ne (Subtype.ext e))
  rw [← he, ← sum_coe_sort T]
  refine sum_congr rfl fun t _ => ?_
  rw [val_exp _ ((labels S i - labels S j) * labels T t) (by simp [labels]),
    ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

omit [Fintype I] in
lemma Sep.distinct (h : Sep N A) : Injective fun i => (A i : ZMod N) :=
  fun _ _ he => h ((same_iff _ _ _).mpr he)

lemma Sep.count (h : Sep N A) : (residues N A).card = Fintype.card I := by
  rw [residues, card_image_of_injective _ h.distinct, card_univ]

lemma Pair.cyclic [NeZero N] (h : Pair ℂ N A B) (ha : Sep N A) (hb : Sep N B) :
    IsSpectralPair (residues N A) (residues N B) := by
  have hc := cast_ne h.size
  refine ⟨card_pos.mp (by rw [ha.count, h.card]; omega),
    by rw [ha.count, hb.count, h.card], ?_⟩
  intro x hx y hy ne
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  rw [residues, sum_image hb.distinct.injOn]
  rw [← h.rows _ (Complex.isPrimitiveRoot_exp _ h.pos.ne') i j (fun e => ne (by rw [e]))]
  exact sum_congr rfl fun t _ => val_exp _ _ (by push_cast; rfl)

lemma Complete.bij [NeZero N] (h : Complete N A D) :
    Bijective (fun q : I × L => (A q.1 : ZMod N) + D q.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_prod, ZMod.card, h.size]⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ (he : (A i : ZMod N) + D x = A j + D y)
  have hh : (N : ℤ) ∣ A i - A j + (D x - D y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination he
  exact Prod.ext (h.sep hh).1 (h.sep hh).2

lemma Complete.tiles [NeZero N] {S : Finset (ZMod N)}
    (h : Complete N (labels S) D) : Tiles S (residues N D) := by
  intro z
  obtain ⟨⟨a, i⟩, e, uniq⟩ := h.bij.existsUnique z
  let d : residues N D := ⟨(D i : ZMod N), mem_image_of_mem _ (mem_univ i)⟩
  refine ⟨(a, d), ?_, ?_⟩
  · simpa [labels, d] using e
  rintro ⟨b, ⟨y, hy⟩⟩ ey
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have e' := uniq (b,j) (by simpa [labels] using ey)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  rfl

end TruthMines.OddFuglede
