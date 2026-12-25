module

public import TruthMines.Results.ShortLaw.Mismatch

/-!
# Every sufficiently dense set of unblocked positions meets a charged endpoint
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {D n a M K P : ℕ} {w : Tape} {E R : Finset ℕ}
    {A B : Finset Span} {S : Span}

def Width (D P : ℕ) (S : Span) :=
  0 < S.lo ∧ S.lo < S.hi/4 ∧ joint P D S.lo < S.hi/4

def outer (w : Tape) (n D P : ℕ) (S : Span) :=
  periodic w n (joint P D S.lo) (S.hi/4)

theorem capture (hm : Market w n a K M R A B) (hg : Width D P S) (hu : S.hi ≤ M)
    (hs : E ⊆ range (n+1)) (h : n+1 < D*(E \ scarce w M E).card) (hb : block D S.lo ≤ n+1)
    (hr : ∀ i ∈ E, Ready n a M R (rest n R A) A S i)
    (he : ∀ i ∈ E, i ∉ outer w n D P S) :
    ∃ x ∈ E, x ∈ haze 1 B S := by
  obtain ⟨x,hx,y,hy,hxy,hyx,hk⟩ := near_match w (sdiff_subset.trans hs) h hb
  obtain ⟨hx,_⟩ := mem_sdiff.mp hx
  obtain ⟨hy,ht'⟩ := mem_sdiff.mp hy
  have hd : y-x ∣ joint P D S.lo := dvd_mul_of_dvd_right
    (Nat.dvd_factorial (by omega) hyx) _
  obtain ⟨hpos,hl,hp⟩ := hg
  have h1 := (hr x hx).left
  have h2 := (hr x hx).right
  have h3 := (hr y hy).left
  have h4 := (hr y hy).right
  obtain ⟨b,f,hb,hf,hf',ht⟩ := mismatch hp hxy hd (by omega) (by omega) (he x hx) hl hk
  let J := piece x b f
  have hj : Within 0 (n+1) J := by dsimp [Within,J,piece]; omega
  have hj' : S.lo ≤ J.pts.card ∧ J.pts.card ≤ S.hi := by
    rw [show J.pts.card = b+f+1 from piece_size (by omega)]; omega
  refine ⟨x,hx,marked hm hj hj'.1 hj'.2 hu ?_ (piece_mem ..)⟩
  intro U hU
  obtain ⟨z,hz,hk,hz'⟩ := fresh_key hy ht' U hU
  have hz1 := (hr z hz).left
  have hz2 := (hr z hz).right
  have hg' := (ht.transfer h3 hz1 (by omega) (by omega) hk).copy
    (by omega) (by omega) (by omega : x+f<n) (by omega) (by omega)
  have heq : (piece z b f).pts.card = J.pts.card := hg'.size
  refine ⟨piece z b f, (hr z hz).useful (piece_mem ..) hg' (by omega) (by omega) hu,?_⟩
  exact disjoint_left.mpr fun i hi => hz' i (by
    have := Span.close (piece_mem ..) hi
    unfold Close at *; omega)

theorem one_scale {Q : ℕ} (hm : Market w n (2*D) K M (periodic w n P Q) A B)
    (hg : Width D P S) (hu : S.hi ≤ M) (hb : block D S.lo ≤ n+1)
    (hz : D*((haze (4*(2*D)) A S).card + (haze 1 B S).card) ≤ n+1)
    (hf : P+D*(2*(2*M+1)) ≤ Q)
    (ht : D*(2*(2*M+1)) ≤ n+1) (hs : D*(types M * need M) ≤ n+1)
    (hp : D*(outer w n D P S \ periodic w n P Q).card ≤ n+1) :
    D*(rest n (periodic w n P Q) A).card ≤ 7*(n+1) := by
  classical
  let R := periodic w n P Q
  let G := rest n R A
  obtain ⟨V,hv,hv'⟩ := cover_sparse n (2*D) G
  let X := V ∪ trim n M ∪ front (runs w n P Q) M ∪ (outer w n D P S \ R) ∪
    haze (4*(2*D)) A S ∪ haze 1 B S
  let E := G \ X
  have hh (i : ℕ) (hi : i ∈ E) : i ∈ G ∧ i ∉ V ∧ i ∉ trim n M ∧
      i ∉ front (runs w n P Q) M ∧ i ∉ outer w n D P S ∧
      i ∉ haze (4*(2*D)) A S ∧ i ∉ haze 1 B S := by
    obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
    have hr : i ∉ R := fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)
    simp only [X,mem_union,not_or] at hx
    exact ⟨hi,hx.1.1.1.1.1,hx.1.1.1.1.2,hx.1.1.1.2,(fun h => hx.1.1.2 (mem_sdiff.mpr ⟨h,hr⟩)),hx.1.2,hx.2⟩
  have he : D*(E \ scarce w M E).card ≤ n+1 := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := capture hm hg hu (sdiff_subset.trans sdiff_subset) h hb
      (fun i hi => by
        obtain ⟨hf,h1,h2,h3,_,h4,_⟩ := hh i hi
        exact ready hf h2 h3 (hv' _ hf h1) h4)
      (fun i hi => (hh i hi).2.2.2.2.1)
    exact (hh x hx).2.2.2.2.2.2 hx'
  have hc : D*E.card ≤ 2*(n+1) := by
    have hh := Nat.mul_le_mul_left D (card_le_card
      (show E ⊆ (E \ scarce w M E) ∪ scarce w M E from by
        intro i hi; by_cases h : i ∈ scarce w M E <;> simp [hi,h]))
    have hl := hh.trans (Nat.mul_le_mul_left _ (card_union_le _ _))
    rw [mul_add] at hl
    have hu := (Nat.mul_le_mul_left D (scarce_card (w := w) (E := E) (M := M))).trans hs
    omega
  have ht' := (Nat.mul_le_mul_left D (trim_card n M)).trans ht
  have hf' := front_card (w := w) (n := n) hf
  have hx : X.card ≤ V.card + (trim n M).card + (front (runs w n P Q) M).card +
      (outer w n D P S \ R).card + (haze (4*(2*D)) A S).card + (haze 1 B S).card := by
    unfold X
    repeat first | exact card_union_le _ _ | apply (card_union_le _ _).trans; apply Nat.add_le_add_right
  have hx' := Nat.mul_le_mul_left D hx
  have ht'' : G.card ≤ E.card + X.card := union_est (show G ⊆ E ∪ X by
    intro i hi
    by_cases h : i ∈ X <;> simp [E,h,hi])
  have hg' := Nat.mul_le_mul_left D ht''
  simp only [mul_add] at hx' hg' hz
  rw [mul_assoc] at hv
  change D*G.card ≤ _
  change D*(outer w n D P S \ R).card ≤ _ at hp
  omega

end TruthMines.Results.ShortLaw
