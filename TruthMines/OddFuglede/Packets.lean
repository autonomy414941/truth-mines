module

public import TruthMines.OddFuglede.Dichotomy

/-!
# Indexing complete prime cycles by the shorter residues
-/

@[expose] public noncomputable section

namespace TruthMines.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] [IsAlgClosed K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

abbrev packet (m : ℕ) {J : Type} (B : J → ℤ) := ↥(Set.range fun j => (B j : ZMod m))

def slot (m : ℕ) {J : Type} (B : J → ℤ) (j : J) : packet m B := ⟨_, j, rfl⟩

def short (m : ℕ) {J : Type} (B : J → ℤ) (x : packet m B) : ℤ := x.val.cast

lemma same_iff (m : ℕ) (a b : ℤ) : (m : ℤ) ∣ a - b ↔ (a : ZMod m) = (b : ZMod m) :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub b a m).symm.trans eq_comm

omit [Fintype J] in
lemma short_cast (x : packet m B) : (short m B x : ZMod m) = x.val :=
  ZMod.intCast_zmod_cast _

omit [Fintype J] in
lemma into_slot (m : ℕ) (B : J → ℤ) (j : J) : (m : ℤ) ∣ B j - short m B (slot m B j) := by
  rw [same_iff, short_cast]
  rfl

omit [Fintype J] in
lemma short_sep (m : ℕ) (B : J → ℤ) : Sep m (short m B) := by
  intro i j h
  rw [same_iff, short_cast, short_cast] at h
  exact Subtype.ext h

lemma cast_sep (p : ℕ) : Sep p (fun u : ZMod p => (u.cast : ℤ)) := by
  intro i j h
  rwa [same_iff, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at h

omit [Fintype J] in
lemma Cycles.shift (h : Cycles p m B) (x : packet m B) (t : ZMod p) :
    ∃ k, ((p*m : ℕ) : ℤ) ∣ B k - (short m B x + (t.cast : ℤ)*m) := by
  obtain ⟨j, hj⟩ := x.property
  have hd : (m : ℤ) ∣ B j - short m B x := by rw [same_iff, short_cast]; exact hj
  obtain ⟨u, hu⟩ := hd
  obtain ⟨k, hk⟩ := h j (t.cast - u)
  refine ⟨k, ?_⟩
  convert hk using 1
  linear_combination hu

omit [Fintype J] in
lemma Cycles.index (h : Cycles p m B) (hm : m ≠ 0) (hs : Sep (p*m) B) :
    ∃ f : packet m B × ZMod p ≃ J, ∀ x t,
      ((p*m : ℕ) : ℤ) ∣ B (f (x,t)) - (short m B x + (t.cast : ℤ)*m) := by
  choose g hg using h.shift
  let f (z : packet m B × ZMod p) := g z.1 z.2
  have sub (j : J) (x : packet m B) (t : ZMod p)
      (he : ((p*m : ℕ) : ℤ) ∣ B j - (short m B x + (t.cast : ℤ)*m)) :
      slot m B j = x := by
    have d := dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left m p)) he
    have hd : (m : ℤ) ∣ B j - short m B x := by
      convert dvd_add d (dvd_mul_left (m : ℤ) (t.cast : ℤ)) using 1
      ring
    rw [same_iff, short_cast] at hd
    exact Subtype.ext hd
  have hf : Bijective f := by
    constructor
    · rintro ⟨x, t⟩ ⟨y, u⟩ (e : g x t = g y u)
      have hd := hg x t
      rw [e] at hd
      have ex := (sub _ x t hd).symm.trans (sub _ _ _ (hg y u))
      subst y
      have hv : ((p*m : ℕ) : ℤ) ∣ (t.cast - u.cast : ℤ)*m := by
        convert dvd_sub (hg x u) hd using 1
        ring
      rw [Nat.cast_mul, mul_comm, mul_comm _ (m : ℤ)] at hv
      have ht := cast_sep p (i := t) (j := u) (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hm) hv)
      rw [ht]
    · intro j
      obtain ⟨v, hv⟩ := into_slot m B j
      let t := (v : ZMod p)
      have he : (p : ℤ) ∣ v - (t.cast : ℤ) := by rw [same_iff, ZMod.intCast_zmod_cast]
      obtain ⟨u, hu⟩ := he
      refine ⟨(slot m B j, t), hs ?_⟩
      change ((p*m : ℕ) : ℤ) ∣ B (g _ _) - B j
      obtain ⟨w, hw⟩ := hg (slot m B j) t
      refine ⟨w-u, ?_⟩
      push_cast at hw ⊢
      linear_combination hw - hv - (m : ℤ) * hu
  exact ⟨Equiv.ofBijective f hf, hg⟩

lemma Cycles.count [NeZero p] (h : Cycles p m B) (hm : m ≠ 0) (hs : Sep (p*m) B) :
    Fintype.card J = Fintype.card (packet m B) * p := by
  obtain ⟨f, _⟩ := h.index hm hs
  simpa only [Fintype.card_prod, ZMod.card] using (Fintype.card_congr f).symm

end TruthMines.OddFuglede
