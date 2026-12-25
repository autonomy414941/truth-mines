module

public import TruthMines.Results.AffineInvariance.Patches
public import TruthMines.Results.AffineInvariance.DivisorBox
public import Mathlib.Data.ZMod.ValMinAbs

/-! # A family of affine maps with signed divisor slopes -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset ZMod
open scoped Classical

variable {p K Q : ℕ} [Fact p.Prime]

def signed (s : Bool) (n : ℕ) : ℤ := if s then n else -(n : ℤ)

@[simp] lemma signed_natAbs (s : Bool) (n : ℕ) : (signed s n).natAbs = n := by
  cases s <;> simp [signed]

lemma signed_repr (a : ℤ) : ∃ s : Bool, signed s a.natAbs = a := by
  rcases Int.natAbs_eq_iff.mp (rfl : a.natAbs = a.natAbs) with h | h
  · exact ⟨true, h.symm⟩
  · exact ⟨false, h.symm⟩

lemma small_repr {a : ZMod p} (h : small K a) :
    ∃ n : ℤ, n.natAbs ≤ K ∧ a = n := by
  obtain ⟨n, hn, h | h⟩ := h
  · exact ⟨n, by simpa, by simpa using h⟩
  · exact ⟨-(n : ℤ), by simpa, by simpa using h⟩

abbrev Index := (Bool × ℕ) × ℤ

def encode (p : ℕ) (u : Index) : ZMod p × ZMod p :=
  (signed u.1.1 u.1.2, u.2)

def shifts (Q : ℕ) := Ico (0 : ℤ) (↑(Q ^ 3 : ℕ))

def indices (Q : ℕ) := ((univ : Finset Bool) ×ˢ Q.divisors) ×ˢ shifts Q

def maps (p Q : ℕ) : Family p := (indices Q).image (encode p)

lemma decode {n : ℤ} (h : 2 * n.natAbs < p) :
    (n : ZMod p).valMinAbs = n := by
  refine (valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
  have he : |n * 2| < (p : ℤ) := by
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), ← Int.natCast_natAbs]
    exact_mod_cast (by omega : n.natAbs * 2 < p)
  exact ⟨(abs_lt.mp he).1, (abs_lt.mp he).2.le⟩

lemma slope_decode (hs : 2 * Q < p) (s : Bool) {m : ℕ} (hm : m ∈ Q.divisors) :
    (signed s m : ZMod p).valMinAbs = signed s m := by
  apply decode
  rw [signed_natAbs]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.divisor_le hm)) hs

lemma maps_valid (hs : 2 * Q < p) : valid (maps p Q) := by
  intro f hf
  obtain ⟨⟨⟨s,m⟩,j⟩, h, rfl⟩ := mem_image.mp hf
  have hm := (mem_product.mp (mem_product.mp h).1).2
  have hd := slope_decode hs s hm
  intro he
  change (signed s m : ZMod p) = 0 at he
  rw [he, valMinAbs_zero] at hd
  have := congrArg Int.natAbs hd
  rw [signed_natAbs] at this
  exact (Nat.pos_of_mem_divisors hm).ne' this.symm

lemma encode_inj (hs : 2 * Q < p) (hj : 2 * Q ^ 3 < p) :
    Set.InjOn (encode p) (indices Q) := by
  have hoff {j : ℤ} (h : j ∈ shifts Q) : (j : ZMod p).valMinAbs = j := by
    obtain ⟨h0,h1⟩ := mem_Ico.mp h
    apply decode
    omega
  rintro ⟨⟨s,m⟩,i⟩ hi ⟨⟨u,n⟩,j⟩ hj' he
  obtain ⟨hm,hi⟩ := mem_product.mp hi
  obtain ⟨hn,hj'⟩ := mem_product.mp hj'
  have hm' := (mem_product.mp hm).2
  have hn' := (mem_product.mp hn).2
  have h₁ : (signed s m : ZMod p) = signed u n := congrArg Prod.fst he
  have h₂ : (i : ZMod p) = j := congrArg Prod.snd he
  have h₃ := congrArg ZMod.valMinAbs h₁
  have h₄ := congrArg ZMod.valMinAbs h₂
  rw [slope_decode hs s hm', slope_decode hs u hn'] at h₃
  rw [hoff hi, hoff hj'] at h₄
  have hmn := congrArg Int.natAbs h₃
  rw [signed_natAbs, signed_natAbs] at hmn
  dsimp only at hmn h₄ h₃ hm'
  subst n j
  have hpos := Nat.pos_of_mem_divisors hm'
  have hsu : s = u := by
    cases s <;> cases u <;> simp [signed] at h₃ ⊢ <;> omega
  rw [hsu]

lemma maps_card (hs : 2 * Q < p) (hj : 2 * Q ^ 3 < p) :
    (maps p Q).card = 2 * Q.divisors.card * Q ^ 3 := by
  rw [maps, card_image_of_injOn (encode_inj hs hj)]
  simp only [indices, shifts, card_product, card_univ, Fintype.card_bool,
    Int.card_Ico, sub_zero, Int.toNat_natCast]

lemma mem_maps {d j : ℤ} (hd : d.natAbs ∈ Q.divisors) (hj : j ∈ shifts Q) :
    ((d : ZMod p), (j : ZMod p)) ∈ maps p Q := by
  obtain ⟨s,hs⟩ := signed_repr d
  exact mem_image.mpr ⟨((s,d.natAbs),j), mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,hd⟩,hj⟩,
    by simp [encode, hs]⟩

end TruthMines.Results.AffineInvariance
