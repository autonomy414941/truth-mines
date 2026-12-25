module

public import TruthMines.Results.SevenQuadratics.Overlap

/-!
# Incompatible dilations force a small frequency projection

Cancel the first coordinate in an integral linear combination of two
diagonal images. The second coordinate survives by the separation test.
-/

@[expose] public section

open Finset
open scoped Classical Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K M : ℕ} [NeZero q] {U V' W : Plane ℤ}

def cross (U V' : Plane ℤ) := V'.1 * U.2 - U.1 * V'.2

def vertical (U V' : Plane ℤ) (z : ZMod q) : Plane (ZMod q) :=
  (0, (cross U V' : ZMod q) * z)

omit [NeZero q] in
lemma vertical_eq (x : Plane (ZMod q)) :
    vertical U V' x.2 = V'.1 • dil U x + (-U.1) • dil V' x := by
  ext <;> simp [vertical, dil, cross, zsmul_eq_mul] <;> ring

def combined (U V' : Plane ℤ) (A : Finset (Plane (ZMod q))) :=
  A.image (dil U) ∪ A.image (dil V') ∪ {0}

def lengthBound (M : ℕ) := M+M+1

omit [NeZero q] in
lemma vertical_member (hU : Bounded U M) (hV : Bounded V' M)
    {A : Finset (Plane (ZMod q))} {v : ZMod q} (hv : v ∈ A.image Prod.snd)
    {y : Plane (ZMod q)} (hy : y ∈ A) :
    let B := combined U V' A
    let n := lengthBound M
    vertical U V' v + dil U y ∈ n • B - n • B := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  let B := combined U V' A
  have hz : (0 : Plane (ZMod q)) ∈ B := mem_union_right _ (mem_singleton_self _)
  have hu {a} (ha : a ∈ A) : dil U a ∈ B :=
    mem_union_left _ (mem_union_left _ (mem_image_of_mem _ ha))
  have hv : dil V' x ∈ B := mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx))
  have hy' : dil U y ∈ (1:ℕ) • B - (1:ℕ) • B := by
    simpa using sub_mem_sub (hu hy) hz
  dsimp only
  rw [vertical_eq]
  exact add_diffs (add_diffs (zsmul_mem_diff (hu hx) hz hV.fst_le)
    (zsmul_mem_diff hv hz (show (-U.1).natAbs ≤ M by simpa using hU.fst_le))) hy'

lemma vertical_fiber (hU : Bounded U M) (hV : Bounded V' M)
    (hn : cross U V' ≠ 0) {A : Finset (Plane (ZMod q))} (ha : Thin A K)
    {s : Finset (ZMod q × Plane (ZMod q))}
    (hs : ∀ p ∈ s, p.2 ∈ A) (z : Plane (ZMod q))
    (he : ∀ p ∈ s, vertical U V' p.1 + dil U p.2 = z) :
    #s ≤ (2*M^2) * (K * M) := by
  have hy : #(s.image Prod.snd) ≤ K * M := by
    let T := (s.image Prod.snd).image Prod.fst
    have hh : #T ≤ M := by
      refine le_trans (count_int_mul hU.fst ?_) hU.fst_le
      intro x hx y hy
      obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb'
      simpa only [Prod.fst_add, vertical, zero_add, dil] using
        congrArg Prod.fst ((he p hp).trans (he w hw).symm)
    refine le_trans ?_ (Nat.mul_le_mul_left _ hh)
    apply count Prod.fst (fun a ha ↦ mem_image_of_mem _ ha)
    intro w _ u hu hf
    apply le_trans _ (ha w)
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨?_,hf x hx⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hu hx)
    exact hs p hp
  have hh : (cross U V').natAbs ≤ 2*M^2 := by
    apply le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_mul, two_mul, sq]
    exact Nat.add_le_add (Nat.mul_le_mul hV.fst_le hU.snd_le)
      (Nat.mul_le_mul hU.fst_le hV.snd_le)
  refine le_trans ?_ (Nat.mul_le_mul hh hy)
  apply count Prod.snd (fun p hp ↦ mem_image_of_mem _ hp)
  intro w _ u hsub hu
  refine le_trans (count_inj Prod.fst (t := u.image Prod.fst)
    (fun p hp ↦ mem_image_of_mem _ hp) (fun p hp a ha' h ↦
      Prod.ext h ((hu p hp).trans (hu a ha').symm))) ?_
  apply count_int_mul hn
  intro r hr t ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  obtain ⟨a,ha',rfl⟩ := mem_image.mp ht
  have h := (he p (hsub hp)).trans (he a (hsub ha')).symm
  rw [hu p hp,hu a ha'] at h
  exact congrArg Prod.snd (add_right_cancel h)

omit [NeZero q] in
lemma combined_size {A B : Finset (Plane (ZMod q))}
    (hk : 2 ≤ K) (hb : #B ≤ K*q) (hbl : q ≤ K^5 * #B)
    (hu : #(A.image (dil U) + B) ≤ K^87 * q)
    (hv : #(A.image (dil V') + B) ≤ K^87 * q) :
    #(B + combined U V' A) ≤ K^94 * #B := by
  rw [combined, add_union, add_union, add_comm B (A.image (dil U)),
    add_comm B (A.image (dil V'))]
  have h3 : 3 ≤ K ^ 2 := (by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left hk _)
  have h87 : K ≤ K ^ 87 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (#(A.image (dil U)+B) + #(A.image (dil V')+B)) + #(B + {0}) :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ (K^87*q + K^87*q) + K^87*q := by
      rw [card_add_singleton]
      exact Nat.add_le_add (Nat.add_le_add hu hv) (hb.trans (Nat.mul_le_mul_right _ h87))
    _ = 3 * K^87*q := by ring
    _ ≤ K^2 * K^87 * (K^5 * #B) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) hbl
    _ = _ := by ring

def freqExp (M : ℕ) := 94 * (lengthBound M + lengthBound M) + 10

lemma frequency_bound (hk : 2 ≤ K) (hm : M ≤ K^2)
    (hU : Bounded U M) (hV : Bounded V' M) (hn : cross U V' ≠ 0)
    {A B : Finset (Plane (ZMod q))} (ha : Thin A K) (hal : q ≤ K * #A)
    (hb : #B ≤ K*q) (hbl : q ≤ K^5 * #B)
    (hu : #(A.image (dil U) + B) ≤ K^87 * q)
    (hv : #(A.image (dil V') + B) ≤ K^87 * q) :
    #(A.image Prod.snd) ≤ K ^ freqExp M := by
  let n := lengthBound M
  let T := n • combined U V' A - n • combined U V' A
  have hb' : B.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((NeZero.pos q).trans_le hbl))
  have ht : #T ≤ (K^94)^(n+n) * (K*q) :=
    (pluennecke_add hb' (combined_size hk hb hbl hu hv) n n).trans
      (Nat.mul_le_mul_left _ hb)
  have hc : #(A.image Prod.snd ×ˢ A) ≤ (2*M^2)*(K*M) * #T := by
    apply count (s := A.image Prod.snd ×ˢ A) (t := T)
      (fun p ↦ vertical U V' p.1 + dil U p.2)
      (fun p hp ↦ vertical_member hU hV (mem_product.mp hp).1 (mem_product.mp hp).2)
    exact fun z _ _ h he ↦ vertical_fiber hU hV hn ha
      (fun _ hp ↦ (mem_product.mp (h hp)).2) z he
  rw [card_product] at hc
  apply Nat.le_of_mul_le_mul_right _ (NeZero.pos q)
  calc
    _ ≤ #(A.image Prod.snd) * (K * #A) := Nat.mul_le_mul_left _ hal
    _ = K * (#(A.image Prod.snd) * #A) := by ring
    _ ≤ K * ((2*M^2)*(K*M) * #T) := Nat.mul_le_mul_left _ hc
    _ ≤ K * ((K*(K^2)^2)*(K*K^2) * ((K^94)^(n+n) * (K*q))) := by gcongr
    _ = K ^ freqExp M * q := by
      unfold freqExp
      rw [pow_add K (94 * (n+n)) 10, pow_mul K 94 (n+n)]
      ring

end TruthMines.Results.SevenQuadratics
