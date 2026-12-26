module

public import TruthMines.Results.ShortLaw.Orders

/-!
# Greedy selection of disjoint endpoints and global price bound
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {w : Tape} {n a r c K d M : ℕ} {R : Finset ℕ} {A B : Finset Span}

theorem greedy (F : Span → Finset ℕ) (B : Finset Span) (h : ∀ I ∈ B, (F I).Nonempty) :
    ∃ S ⊆ B, (∀ ⦃I⦄, I ∈ S → ∀ ⦃J⦄, J ∈ S → ∀ ⦃i⦄, i ∈ F I → i ∈ F J → I = J) ∧
      ∀ I ∈ B, ∃ J ∈ S, I.pts.card ≤ J.pts.card ∧ ∃ x ∈ F I, x ∈ F J := by
  by_cases he : B.Nonempty
  · obtain ⟨I,hI,hmax⟩ := exists_max_image B (fun J => J.pts.card) he
    let T := B.filter fun J => Disjoint (F J) (F I)
    have hT : T ⊆ B := filter_subset _ _
    have hni : I ∉ T := by
      obtain ⟨x,hx⟩ := h I hI
      exact fun he => disjoint_left.mp (mem_filter.mp he).2 hx hx
    have hlt : T.card < B.card := card_lt_card ⟨hT,fun hn => hni (hn hI)⟩
    obtain ⟨S,hs,h1,h2⟩ := greedy F T (fun J hj => h J (hT hj))
    refine ⟨insert I S,insert_subset hI (hs.trans hT),?_,?_⟩
    · intro J hj L hl x hx hy
      rcases mem_insert.mp hj with rfl|hj <;> rcases mem_insert.mp hl with he|hl
      · exact he.symm
      · exact (disjoint_left.mp (mem_filter.mp (hs hl)).2 hy hx).elim
      · subst L; exact (disjoint_left.mp (mem_filter.mp (hs hj)).2 hx hy).elim
      · exact h1 hj hl hx hy
    intro J hj
    by_cases hd : Disjoint (F J) (F I)
    · obtain ⟨L,hl,hk⟩ := h2 J (mem_filter.mpr ⟨hj,hd⟩)
      exact ⟨L,mem_insert_of_mem hl,hk⟩
    exact ⟨I,mem_insert_self ..,hmax J hj,not_disjoint_iff.mp hd⟩
  rw [not_nonempty_iff_eq_empty.mp he]
  exact ⟨∅,by simp⟩
termination_by B.card

theorem Best.global_bound (h : Best w n K R A c) (hw : Reduced w n) (ha : 0 < a)
    (hm : 0 < M) (hm' : M ≤ n+1)
    (hb : UniqueEnds B) (hd : ∀ J ∈ B, Within 0 (n+1) J ∧ J.pts.card ≤ M)
    (hu : ∀ J ∈ B, Available w n a (2*M) R A J) :
    ∑ J ∈ B, J.pts.card ≤ 8*a*K*(n+1) := by
  let f (J : Span) := J.lo / M
  have hf : ∀ J ∈ B, f J ∈ range (n/M+1) := by
    intro J hj
    obtain ⟨⟨_,h1,h2⟩,_⟩ := hd J hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : J.lo ≤ n)))
  rw [← sum_fiberwise_of_maps_to hf]
  have hb' (i : ℕ) (_hi : i ∈ range (n/M+1)) :
      ∑ J ∈ B with f J = i, J.pts.card ≤ 2*a*K*(2*M) := by
    apply h.local_bound hw ha (hb.sub (filter_subset _ B)) (d := i*M) _ (fun J hj =>
      hu J (mem_filter.mp hj).1)
    intro J hj
    obtain ⟨hz,rfl⟩ := mem_filter.mp hj
    obtain ⟨⟨_,h1,h2⟩,h3⟩ := hd J hz
    rw [Span.pts,Nat.card_Icc] at h3
    have hh := Nat.mod_add_div J.lo M
    have ht := Nat.mod_lt J.lo hm
    unfold Within f
    rw [mul_comm (J.lo / M)]
    omega
  apply (sum_le_sum hb').trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
  have hh : (n/M+1)*M ≤ 2*(n+1) := by rw [add_mul,one_mul]; have := Nat.div_mul_le_self n M; omega
  exact le_trans (le_of_eq (show _ = 4*a*K*((n/M+1)*M) by ring))
    ((Nat.mul_le_mul_left _ hh).trans_eq (by ring))

structure Market (w : Tape) (n a K M : ℕ) (R : Finset ℕ) (A B : Finset Span) : Prop where
  size : ∑ J ∈ B, J.pts.card ≤ 8*a*K*(n+1)
  catchMatch : ∀ J : Span, Within 0 (n+1) J → J.pts.card ≤ M →
    Available w n a (2*M) R A J →
    ∃ L ∈ B, J.pts.card ≤ L.pts.card ∧ ∃ x ∈ J.endset, x ∈ L.endset

theorem market (h : Best w n K R A c) (hw : Reduced w n) (ha : 0 < a)
    (hm : 0 < M) (hm' : M ≤ n+1) : ∃ B, Market w n a K M R A B := by
  classical
  let V := (Span.box n).filter fun J => Within 0 (n+1) J ∧ J.pts.card ≤ M ∧
    Available w n a (2*M) R A J
  obtain ⟨B,hb,h1,h2⟩ := greedy Span.endset V (fun I _ => ⟨I.lo,by simp [Span.endset]⟩)
  refine ⟨B,h.global_bound hw ha hm hm' h1 (fun I hi => ?_)
    (fun I hi => (mem_filter.mp (hb hi)).2.2.2),?_⟩
  · obtain ⟨_,hI,hg,_⟩ := mem_filter.mp (hb hi)
    exact ⟨hI,hg⟩
  intro J hj hx hy
  exact h2 _ (mem_filter.mpr ⟨Span.mem_box.mpr (by unfold Within at hj; omega),hj,hx,hy⟩)

end TruthMines.Results.ShortLaw
