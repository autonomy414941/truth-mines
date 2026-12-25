module

public import TruthMines.Results.ShortLaw.Density

/-!
# Summing the cost of the same endpoint over many length ranges
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {T A B : Finset Span} {I J S : Span} {b n i : ℕ}

structure Separated (T : Finset Span) : Prop where
  good : ∀ S ∈ T, 0 < S.lo ∧ S.lo ≤ S.hi
  space : ∀ I ∈ T, ∀ J ∈ T, I ≠ J → 2*I.hi < J.lo ∨ 2*J.hi < I.lo

theorem Separated.sub (h : Separated T) (g : A ⊆ T) : Separated A :=
  ⟨fun S hs => h.good S (g hs),fun I hi J hj => h.space I (g hi) J (g hj)⟩

theorem Separated.total {T : Finset Span} {b : ℕ} (h : Separated T) (hu : ∀ S ∈ T, S.hi ≤ b) :
    ∑ S ∈ T, S.hi ≤ 2*b := by
  by_cases ht : T.Nonempty
  · obtain ⟨S,hs,hmax⟩ := exists_max_image T Span.hi ht
    let V := T.erase S
    have hh : V.card < T.card := card_erase_lt_of_mem hs
    have he (I : Span) (hi : I ∈ V) : I.hi ≤ b/2 := by
      obtain ⟨hne,hI⟩ := mem_erase.mp hi
      have := hmax I hI
      have := h.good I hI
      have := h.good S hs
      have := h.space I hI S hs hne
      have := hu S hs
      omega
    have hg := (h.sub (show V ⊆ T from erase_subset _ _)).total he
    rw [← add_sum_erase T _ hs]
    change S.hi + ∑ I ∈ V, I.hi ≤ _
    have := hu S hs; omega
  simp [not_nonempty_iff_eq_empty.mp ht]
termination_by T.card

def shadow (b : ℕ) (I S : Span) : Finset ℕ :=
  if S.lo ≤ b*I.pts.card then
    I.endset.biUnion (ball (min S.hi (b*I.pts.card))) else ∅

def haze (b : ℕ) (A : Finset Span) (S : Span) :=
  A.biUnion fun I => shadow b I S

theorem in_shadow (h1 : S.lo ≤ J.pts.card) (h2 : J.pts.card ≤ S.hi)
    (hi : i ∈ J.pts) (h3 : J.pts.card ≤ b*I.pts.card)
    (h4 : ∃ t ∈ I.endset, t ∈ J.pts) : i ∈ shadow b I S := by
  obtain ⟨t,ht,ht'⟩ := h4
  have hh := Span.close ht' hi
  unfold Close at hh
  rw [shadow,ite_eq_left (h1.trans h3)]
  exact mem_biUnion.mpr ⟨t,ht,mem_ball.mpr (by unfold Close; omega)⟩

theorem shadow_bound (h : Separated T) (I : Span) (b : ℕ) :
    ∑ S ∈ T, (shadow b I S).card ≤ 12*(b*I.pts.card) := by
  let c := b*I.pts.card
  let V := T.filter fun S => S.lo ≤ c
  have hv : V ⊆ T := filter_subset ..
  have hv' : ∑ S ∈ T, (shadow b I S).card = ∑ S ∈ V, (shadow b I S).card := by
    symm
    apply sum_subset hv
    intro S hs hn
    have : ¬ S.lo ≤ c := fun le => hn (mem_filter.mpr ⟨hs,le⟩)
    rw [shadow,ite_eq_right this,card_empty]
  rw [hv']
  have hu (S : Span) (hs : S ∈ V) :
      (shadow b I S).card ≤ 6*min S.hi c := by
    obtain ⟨hg,hl⟩ := mem_filter.mp hs
    have := h.good S hg
    rw [shadow,ite_eq_left hl]
    refine (count_union _ _ (fun x _ => ball_card _ x)).trans ?_
    have he := Nat.mul_le_mul_right (2*min S.hi c+1) I.ends_card
    change I.endset.card * (2*min S.hi c+1) ≤ _
    omega
  apply (sum_le_sum hu).trans
  rw [← mul_sum]
  by_cases hn : V.Nonempty
  · obtain ⟨S,hs,hm⟩ := exists_max_image V Span.hi hn
    have hh (J : Span) (hj : J ∈ V.erase S) : J.hi ≤ c/2 := by
      obtain ⟨hne,hJ⟩ := mem_erase.mp hj
      have := hm J hJ
      have := h.good J (hv hJ)
      have := h.space J (hv hJ) S (hv hs) hne
      have := (mem_filter.mp hs).2
      omega
    have hsum := ((h.sub hv).sub (erase_subset S V)).total hh
    have hh' : ∑ J ∈ V.erase S, min J.hi c ≤ 2*(c/2) :=
      (sum_le_sum (fun J (_ : J ∈ V.erase S) => min_le_left J.hi c)).trans hsum
    rw [← add_sum_erase V _ hs]
    change 6*(min S.hi c + _) ≤ 12*c
    omega
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem haze_sum (h : Separated T) (A : Finset Span) (b : ℕ) :
    ∑ S ∈ T, (haze b A S).card ≤ 12*b * ∑ I ∈ A, I.pts.card := by
  apply (sum_le_sum (fun S (_ : S ∈ T) => show (haze b A S).card ≤
    ∑ I ∈ A, (shadow b I S).card from card_biUnion_le)).trans
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun I _ => (shadow_bound h I b).trans_eq (mul_assoc ..).symm

theorem gained {E : Finset ℕ} {a : ℕ} (h : i ∉ bulk A) (he : Thick n a E i)
    (hx : i ∉ haze (4*a) A S) (hi : i ∈ J.pts) (hj : J.hi ≤ n)
    (h1 : S.lo ≤ J.pts.card) (h2 : J.pts.card ≤ S.hi) :
    Gain A E a J := by
  refine ⟨he J hj hi,?_⟩
  intro I hI j hj hj'
  by_contra! hlt
  have hh : i ∉ I.pts := fun hn => h (mem_biUnion.mpr ⟨I,hI,hn⟩)
  exact hx (mem_biUnion.mpr ⟨I,hI,in_shadow h1 h2 hi hlt.le (Span.off_end hi hh hj' hj)⟩)

theorem marked {a K M : ℕ} {w : Tape} {R : Finset ℕ}
    (h : Market w n a K M R A B) (hd : Within 0 (n+1) J)
    (h1 : S.lo ≤ J.pts.card) (h2 : J.pts.card ≤ S.hi) (hM : S.hi ≤ M)
    (hu : Available w n a (2*M) R A J) (hi : i ∈ J.pts) : i ∈ haze 1 B S := by
  obtain ⟨L,hl,hk,t,ht,hg⟩ := h.catchMatch J hd (h2.trans hM) hu
  have := hd.2.1
  have hm : t ∈ J.pts := by simp [Span.endset] at ht; rw [Span.mem]; omega
  exact mem_biUnion.mpr ⟨L,hl,in_shadow h1 h2 hi (by simpa using hk) ⟨_,hg,hm⟩⟩

def trials (D a K : ℕ) := D*(12*(4*a)+12*1*(8*a*K))+1

theorem clear_scale {a K M c D : ℕ} {w : Tape} {R : Finset ℕ}
    (h : Best w n K R A c) (hb : Market w n a K M R A B)
    (ht : Separated T) (hk : T.card = trials D a K) :
    ∃ S ∈ T, D*((haze (4*a) A S).card + (haze 1 B S).card) ≤ n+1 := by
  have h1 := (haze_sum ht A (4*a)).trans (Nat.mul_le_mul_left _
    (h.apart.sum_le (fun I hi => (h.out I hi).2.2.le)))
  have h2 := (haze_sum ht B 1).trans (Nat.mul_le_mul_left _ hb.size)
  by_contra! hn
  have hu := cnt T (fun S => D*((haze (4*a) A S).card + (haze 1 B S).card))
    (b := n+1) (fun S hs => (hn S hs).le)
  rw [← mul_sum,sum_add_distrib,hk] at hu
  have hg := hu.trans (Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2))
  unfold trials at hg
  nlinarith only [hg]

end TruthMines.Results.ShortLaw
