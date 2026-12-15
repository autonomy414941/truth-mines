import TruthMines.CubicSurfaces.Primes

/-! # Collision estimates for simultaneous modular restrictions -/

open Finset
open scoped Classical
noncomputable section
namespace CubicSurfaces

/-- A rational label `u / w` and an additional factor `v` to be
kept invertible in the chosen classes. -/
structure Label where
  u : ℤ
  w : ℤ
  v : ℤ

namespace Label

def det (a b : Label) : ℤ := a.u * b.w - b.u * a.w

def guard (a : Label) : ℤ := a.w * a.v

def residue (a : Label) (p : ℕ) := ((a.u : ZMod p) * (a.w : ZMod p)⁻¹).val

def admits (a : Label) (q : ℕ × ℕ) := ¬ (q.1 : ℤ) ∣ a.guard ∧ a.residue q.1 = q.2

variable {a b : Label} {p i X k Q : ℕ} {t : Finset ℕ}

lemma admits_det (hp : p.Prime) (ha : a.admits (p,i)) (hb : b.admits (p,i)) :
    (p : ℤ) ∣ a.det b := by
  have : Fact p.Prime := ⟨hp⟩
  have hw {c : Label} (hc : c.admits (p,i)) : (c.w : ZMod p) ≠ 0 := by
    exact fun h => hc.1 (dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) _)
  have e : a.residue p = b.residue p := ha.2.trans hb.2.symm
  have h := congrArg (fun x : ℕ => (x : ZMod p)) e
  simp only [residue, ZMod.natCast_zmod_val, ← div_eq_mul_inv] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, det, Int.cast_sub,Int.cast_mul,Int.cast_mul,
    sub_eq_zero]
  exact (div_eq_div_iff (hw ha) (hw hb)).mp h

lemma same_index {q r : ℕ × ℕ} (hq : a.admits q) (hr : a.admits r)
    (e : q.1 = r.1) : q = r :=
  Prod.ext e (hq.2.symm.trans ((congrArg (residue a) e).trans hr.2))

lemma classes_le (a : Label) (t : Finset ℕ) (Q : ℕ) :
    #{q ∈ t ×ˢ range Q | a.admits q} ≤ #t := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  exact fun _ h _ h' => same_index (mem_filter.mp h).2 (mem_filter.mp h').2

lemma classes_ge (hX : 1 < X) (ht : ∀ p ∈ t, p.Prime ∧ X ≤ p ∧ p ≤ Q)
    (hm : 2*k ≤ #t) (ha : a.guard ≠ 0) (hd : a.guard.natAbs ≤ X^k) :
    #t ≤ 2 * #{q ∈ t ×ˢ range Q | a.admits q} := by
  let s := t.filter (fun p : ℕ => (p : ℤ) ∣ a.guard)
  have hs : #s ≤ k := by
    apply large_divisors hX ha hd
    intro p hp
    obtain ⟨hpt,hg⟩ := mem_filter.mp hp
    exact ⟨(ht p hpt).1,(ht p hpt).2.1,hg⟩
  have hi : #(t \ s) ≤ #{q ∈ t ×ˢ range Q | a.admits q} := by
    refine card_le_card_of_injOn (fun p => (p,a.residue p)) ?_
      (fun _ _ _ _ e => congrArg Prod.fst e)
    intro p h
    obtain ⟨hpt,hps⟩ := mem_sdiff.mp h
    obtain ⟨hp,_,hq⟩ := ht p hpt
    have : NeZero p := ⟨hp.ne_zero⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hpt,mem_range.mpr
      ((ZMod.val_lt _).trans_le hq)⟩,fun e => hps (mem_filter.mpr ⟨hpt,e⟩),rfl⟩
  have : #t ≤ #(t \ s) + #s := card_le_card_sdiff_add_card
  omega

lemma common_classes (hX : 1 < X) (ht : ∀ p ∈ t, p.Prime ∧ X ≤ p ∧ p ≤ Q)
    (ha : a.det b ≠ 0) (hd : (a.det b).natAbs ≤ X^k) :
    #{q ∈ t ×ˢ range Q | a.admits q ∧ b.admits q} ≤ k := by
  let s := t.filter fun p : ℕ => (p : ℤ) ∣ a.det b
  have hs : #s ≤ k := by
    apply large_divisors hX ha hd
    intro p hp
    obtain ⟨hpt,hg⟩ := mem_filter.mp hp
    exact ⟨(ht p hpt).1,(ht p hpt).2.1,hg⟩
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) hs
  · rintro ⟨p,i⟩ h
    obtain ⟨hbi,h1,h2⟩ := mem_filter.mp h
    have hpt := (mem_product.mp hbi).1
    exact mem_filter.mpr ⟨hpt,admits_det (ht p hpt).1 h1 h2⟩
  · exact fun _ h _ h' => same_index (mem_filter.mp h).2.1 (mem_filter.mp h').2.1

end Label

end CubicSurfaces
