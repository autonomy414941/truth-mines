module

public import TruthMines.Results.CoveringCodeBounds.OrthogonalArray

/-!
# Necessity of two orthogonal arrays for equality in the rounded covering bound

Write `n-1 = b+p`, `q = a*b+(a+1)*p` with `b > 0`. The bound of Haas,
Quistorff and Schlage-Puchta is `a²b+(a+1)²p`. At equality, each column
has exactly `ab` cells of size `a` and the rest have size `a+1`. The two
families cannot meet and both satisfy the uniform rigidity criterion.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.CoveringCodeBounds

variable {q n a b p : ℕ}

theorem dist_le_sub_two_iff (hn : 2 ≤ n) (x y : Word q n) :
    hammingDist x y ≤ n-2 ↔ ∃ i j, i ≠ j ∧ x i = y i ∧ x j = y j := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = y i)
  rw [card_univ, Fintype.card_fin] at h
  change _ + hammingDist x y = n at h
  rw [show hammingDist x y ≤ n-2 ↔ 1 < #(univ.filter fun i => x i = y i) by omega,
    one_lt_card]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,j,hj,ne⟩
    exact ⟨i,j,ne,hi,hj⟩
  · rintro ⟨i,j,ne,hi,hj⟩
    exact ⟨i,hi,j,hj,ne⟩

namespace Partitions

variable {Ω : Type*} [Fintype Ω] (f : Fin n → Ω → Fin q)

private theorem total_size (i) :
    ∑ x, #(cell f i x) = Fintype.card Ω := by
  simpa [cell] using sum_card_fiberwise_eq_card_filter univ univ (f i)

private theorem weight_floor (hn : n = b+p+1) (hq : q = a*b+(a+1)*p) (i) :
    a*(a+1)*(#(univ : Finset (Fin n))-1) + (a*a*b+(a+1)*(a+1)*p) ≤
      weight a f (fun _ => univ) i + Fintype.card Ω := by
  have e : a*(a+1)*(#(univ : Finset (Fin n))-1) + (a*a*b+(a+1)*(a+1)*p) =
      ∑ _ : Fin q, (2*a+1) := by
    rw [sum_const, smul_eq_mul, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin, hn, hq, Nat.add_sub_cancel]
    ring
  rw [e, ← total_size f i, weight, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by omega

def small (a : ℕ) (i) := univ.filter fun x => #(cell f i x) = a

private theorem adjusted_sum (a : ℕ) (i) :
    (∑ x, (#(cell f i x) + if #(cell f i x) = a then 1 else 0)) =
      Fintype.card Ω + #(small f a i) := by
  rw [sum_add_distrib, total_size, ← sum_filter]
  simp [small]

/-- Equality forces each uniform subfamily to stall at its own threshold. -/
theorem split_at_bound (ha : 0 < a) (hb : 0 < b)
    (hn : n = b+p+1) (hq : q = a*b+(a+1)*p)
    (hcard : Fintype.card Ω ≤ a*a*b+(a+1)*(a+1)*p)
    (hbad : ¬ Transversal f univ (fun _ => univ)) :
    Stalled f univ (small f a) a b ∧
      Stalled f univ (fun i => univ \ small f a i) (a+1) p := by
  have : Nonempty (Fin q) := ⟨⟨0, by have := Nat.mul_pos ha hb; omega⟩⟩
  have hw (i) (_ : i ∈ (univ : Finset (Fin n))) :
      a*(a+1)*(#(univ : Finset (Fin n))-1) ≤ weight a f (fun _ => univ) i := by
    have := weight_floor f hn hq i
    omega
  have hmin (i) (x) := min_size ha hw hbad (mem_univ i) (mem_univ x)
  have lower (i) (x) (_ : x ∈ (univ : Finset (Fin q))) :
      a+1 ≤ #(cell f i x) + if #(cell f i x) = a then 1 else 0 := by
    have := hmin i x
    split <;> omega
  have total : (∑ _ : Fin q, (a+1)) = a*a*b+(a+1)*(a+1)*p + a*b := by
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, hq]
    ring
  have hs : Stalled f univ (small f a) a b := by
    refine ⟨ha, by simp [hn], ?_, ?_, ?_⟩
    · intro i _
      have h := sum_le_sum (lower i)
      rw [total, adjusted_sum] at h
      omega
    · exact fun _ _ _ hx => (mem_filter.mp hx).2
    · intro T ht hc h
      apply hbad
      refine extend_small ha hw ht ?_ (fun i _ x _ => hmin i x) h
      intro j hj
      have hp := card_pos.mpr (show (univ \ T).Nonempty from ⟨j,hj⟩)
      rw [card_sdiff_of_subset ht, card_univ, Fintype.card_fin, hc, hn] at hp ⊢
      rw [card_univ, Fintype.card_fin, hq, show b+p+1-(b+1) = p by omega]
      have hp' : (p-1).succ = p := by omega
      have e : (a+1)*(p-1) + (a+1) = (a+1)*p := by rw [← Nat.mul_succ, hp']
      rw [Nat.mul_succ a b]
      omega
  refine ⟨hs, Nat.succ_pos _, by simp [hn], ?_, ?_, ?_⟩
  · intro i hi
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      hs.exact_count _ hi, hq]
    omega
  · intro i hi x hx
    have ne : #(cell f i x) ≠ a :=
      fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hm := hmin i x
    by_contra e
    have h := sum_lt_sum (lower i) ⟨x, mem_univ _, by simp only [ne, ↓reduceIte]; omega⟩
    rw [total, adjusted_sum, hs.exact_count _ hi] at h
    omega
  · intro T ht hc h
    obtain ⟨y,hy,sep⟩ := h
    obtain ⟨z,hz,sep'⟩ := hs.pick (show univ \ T ⊆ univ from subset_univ _) (by
      rw [card_sdiff_of_subset ht, card_univ, Fintype.card_fin, hc, hn]; omega)
    have mixed (i) (hi : i ∉ T) (j) (hj : j ∈ T) (ne : i ≠ j) (w)
        (e : f i w = z i) : f j w ≠ y j :=
      fun d => (mem_sdiff.mp (hy j hj)).2
        ((hs.no_loss (mem_univ _) (mem_univ _) ne
          (hz i (mem_sdiff.mpr ⟨mem_univ _,hi⟩))).1 (mem_hits.mpr ⟨w,e,d⟩))
    apply hbad
    refine ⟨fun i => if i ∈ T then y i else z i, fun _ _ => mem_univ _, ?_⟩
    intro i hi j hj ne w
    by_cases h : i ∈ T <;> by_cases k : j ∈ T <;> simp only [h, k, ↓reduceIte]
    · exact sep i h j k ne w
    · exact fun e d => mixed j k i h ne.symm w d e
    · exact mixed i h j k ne w
    · exact sep' i (mem_sdiff.mpr ⟨hi,h⟩) j (mem_sdiff.mpr ⟨hj,k⟩) ne w

end Partitions

open Partitions

private theorem no_transversal {C : Finset (Word q n)} (hn : 2 ≤ n)
    (H : IsCoveringCode (n-2) C) :
    ¬ Transversal (fun i (w : C) => w.val i) univ (fun _ => univ) := by
  rintro ⟨y,_,sep⟩
  obtain ⟨c,hc,hd⟩ := H y
  obtain ⟨i,j,ne,hi,hj⟩ := (dist_le_sub_two_iff hn y c).mp hd
  exact sep i (mem_univ _) j (mem_univ _) ne ⟨c,hc⟩ hi.symm hj.symm

/-- The rounded partition bound for radius `n-2`. -/
theorem rounded_lower (ha : 0 < a) (hb : 0 < b) (hn : n = b+p+1)
    (hq : q = a*b+(a+1)*p) {C : Finset (Word q n)} (H : IsCoveringCode (n-2) C) :
    a*a*b+(a+1)*(a+1)*p ≤ #C := by
  have : Nonempty (Fin q) := ⟨⟨0, by have := Nat.mul_pos ha hb; omega⟩⟩
  by_contra! h
  let f (i) (w : C) := w.val i
  have hw (i) (_ : i ∈ (univ : Finset (Fin n))) :
      a*(a+1)*(#(univ : Finset (Fin n))-1) < weight a f (fun _ => univ) i := by
    have e := Partitions.weight_floor f hn hq i
    rw [Fintype.card_coe] at e
    omega
  exact no_transversal (by omega) H (complete ha (fun i hi => (hw i hi).le) (.inl hw))

theorem arrays_of_rounded_bound (ha : 0 < a) (hb : 0 < b) (hn : n = b+p+1)
    (hn' : 3 ≤ n) (hq : q = a*b+(a+1)*p)
    (H : HasCoveringBound q n (n-2) (a*a*b+(a+1)*(a+1)*p)) :
    HasOA n a ∧ (0 < p → HasOA n (a+1)) := by
  obtain ⟨C,hcard,hcov⟩ := H
  obtain ⟨hs,hl⟩ := split_at_bound _ ha hb hn hq (by rw [Fintype.card_coe]; exact hcard)
    (no_transversal (by omega) hcov)
  exact ⟨hs.hasOA hb hn', fun hp => hl.hasOA hp hn'⟩

end TruthMines.Results.CoveringCodeBounds
