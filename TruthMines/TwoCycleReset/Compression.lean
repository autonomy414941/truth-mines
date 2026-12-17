import TruthMines.TwoCycleReset.Rendezvous
import TruthMines.CernyCubicResetBound.PinFranklAndAvoiding

/-!
# Compressing an arbitrary large subset

First let the distinguished letter move the set onto the cycles.
If no collision occurred, at least half the points now lie on one
cycle. Build a fiber on that specific cycle, and rotate to make two
of the points enter it.
-/

open Finset TruthMines.Core.Automata TruthMines.CernyCubicResetBound

namespace TruthMines.TwoCycleReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {S X Y : Finset Q} {m n K D E L : ℕ}

lemma rotate (H : Cycle A c X) {w : List α} {y : Q}
    (h : #X < #(S ∩ X) * #(X ∩ A.preimage {y} w)) :
    ∃ z, z.length ≤ Fintype.card Q + w.length ∧ #(A.image S z) < #S := by
  let T := S ∩ X
  let F := A.preimage {y} w
  let R (i : ℕ) := T.filter (fun x => turn A c x i ∈ F)
  have he : ∑ i ∈ range #X, #(R i) = #T * #(X ∩ F) := by
    have hc (i : ℕ) : #(R i) = ∑ x ∈ T, if turn A c x i ∈ F then (1:ℕ) else 0 := by
      rw [← sum_filter]; simp [R]
    simp_rw [hc]
    rw [sum_comm]
    have hb (x) (hx : x ∈ T) :
        (∑ i ∈ range #X, if turn A c x i ∈ F then (1:ℕ) else 0) = #(X ∩ F) := by
      have hh := H.sum_turn (mem_inter.mp hx).2 (fun z => if z ∈ F then (1:ℕ) else 0)
      rw [hh,← sum_filter,filter_mem_eq_inter]
      simp
    rw [sum_congr rfl hb,sum_const,nsmul_eq_mul,Nat.cast_id]
  have hw : ∃ i ∈ range #X, 1 < #(R i) := by
    by_contra! hle
    have hh := sum_le_sum hle
    rw [he,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
    exact h.not_ge hh
  obtain ⟨i,hi,hu⟩ := hw
  refine ⟨List.replicate i c ++ w,?_,?_⟩
  · rw [List.length_append,List.length_replicate]
    exact Nat.add_le_add_right ((mem_range.mp hi).le.trans (card_le_univ _)) _
  by_contra! hle
  have hinj := card_image_iff.mp (le_antisymm (A.card_image_le S _) hle)
  apply hu.not_ge
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨hx',hx''⟩ := mem_filter.mp hx
  obtain ⟨hz',hz''⟩ := mem_filter.mp hz
  have he₁ := mem_singleton.mp (A.mem_preimage.mp hx'')
  have he₂ := mem_singleton.mp (A.mem_preimage.mp hz'')
  apply hinj (mem_inter.mp hx').1 (mem_inter.mp hz').1
  simp only [Automaton.eval_append]
  exact he₁.trans he₂.symm

private lemma target {a b t : ℕ} (ht : m ≤ 2*t) (hm : 3 ≤ m) (ha : t ≤ a)
    (han : a ≤ n) (hbn : b ≤ n) (hk : 2*n ≤ K*m) :
    ∃ s, a < t*(s+1) ∧ s ≤ K ∧ s < a ∧ s*b ≤ K*a := by
  let s := a/t
  have hp : 0 < t := by omega
  have hs : s*t ≤ a := Nat.div_mul_le_self a t
  have hs' : s*m ≤ 2*a := by linarith only [hs,Nat.mul_le_mul_left s ht]
  refine ⟨s, Nat.lt_mul_div_succ a hp,?_,?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right (by omega) (by omega : 0 < m)
  · by_contra! hh
    linarith only [Nat.mul_le_mul hh hm,hs',show 0<a by omega]
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m)
    linarith only [Nat.mul_le_mul_right b hs',Nat.mul_le_mul_left a hk,Nat.mul_le_mul_left a hbn]

private lemma Cycle.compress (H : Cycle A c X)
    (hp : (∀ x, turn A c x (Fintype.card Q) ∈ X) ∨ ∃ Y, Pair A c X Y)
    (hc : A.IsStronglyConnected) (hs : A.IsSynchronizing)
    (hd : Scale (Fintype.card Q) D E L) (ht : #S ≤ 2 * #(S ∩ X))
    (hm : 3 ≤ #S) (hk : 2 * Fintype.card Q ≤ K * #S) (hD : 2*K ≤ D) :
    ∃ z, z.length ≤ Fintype.card Q + 4 * Fintype.card Q * blocks K D ∧
      #(A.image S z) < #S := by
  have hsub : #(S ∩ X) ≤ #X := card_le_card inter_subset_right
  obtain ⟨s,h₁,h₂,h₃,h₄⟩ := target ht hm hsub (card_le_univ _) le_rfl hk
  have hr : ∃ (w : List α) (y : Q), w.length ≤ 4 * Fintype.card Q * blocks K D ∧
      s < #(X ∩ A.preimage {y} w) := by
    rcases hp with h|⟨Y,h⟩
    · obtain ⟨w,y,hw,he⟩ := H.rendezvous h hs h₃
      have hb : s ≤ blocks K D := by
        unfold blocks
        have := Nat.le_mul_of_pos_right (8 * (K+1)^2) hd.dpos
        nlinarith
      exact ⟨w,y,hw.trans (Nat.mul_le_mul_left _ hb),he⟩
    exact h.rendezvous hs hc hd h₂ h₃ ((Nat.mul_le_mul_left s (card_le_univ Y)).trans h₄) hD
  obtain ⟨w,y,hw,he⟩ := hr
  obtain ⟨z,hz,hz'⟩ := rotate H (w := w) (y := y) (S := S)
    (h₁.trans_le (Nat.mul_le_mul_left _ he))
  exact ⟨z,hz.trans (Nat.add_le_add_left hw _),hz'⟩

private lemma on_cycles [Nonempty Q] (H : AtMostTwoCycles A c)
    (hc : A.IsStronglyConnected) (hs : A.IsSynchronizing)
    (hd : Scale (Fintype.card Q) D E L) (hm : 3 ≤ #S)
    (hk : 2 * Fintype.card Q ≤ K * #S) (hD : 2*K ≤ D) :
    ∃ z, z.length ≤ 2 * Fintype.card Q + 4 * Fintype.card Q * blocks K D ∧
      #(A.image S z) < #S := by
  let w := List.replicate (Fintype.card Q) c
  let T := A.image S w
  have hw : w.length = Fintype.card Q := List.length_replicate ..
  by_cases hh : #T < #S
  · exact ⟨w,by omega,hh⟩
  have he : #T = #S := le_antisymm (A.card_image_le _ _) (by omega)
  rw [← he] at hm hk
  have hin (U : Finset Q) (h : ∀ x, turn A c x (Fintype.card Q) ∈ U) : T ⊆ U := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := A.mem_image.mp hx
    exact h y
  have h : ∃ z, z.length ≤ Fintype.card Q + 4 * Fintype.card Q * blocks K D ∧
      #(A.image T z) < #T := by
    rcases H.split with ⟨X,hx,h⟩ | ⟨X,Y,hx,hy,hxy,h⟩
    · have hT := hin X h
      exact hx.compress (Or.inl h) hc hs hd (by rw [inter_eq_left.mpr hT]; omega) hm hk hD
    have hP : Pair A c X Y := ⟨hx,hy,hxy,h⟩
    have he' : #T ≤ #(T ∩ X) + #(T ∩ Y) := by
      have : T ⊆ (T ∩ X) ∪ (T ∩ Y) := by
        rw [← inter_union_distrib_left]
        exact subset_inter (Subset.refl _) (hin _ h)
      exact (card_le_card this).trans (card_union_le _ _)
    rcases le_total #(T ∩ Y) #(T ∩ X) with hle|hle
    · exact hx.compress (.inr ⟨Y,hP⟩) hc hs hd (by omega) hm hk hD
    exact hy.compress (.inr ⟨X,hP.flip⟩) hc hs hd (by omega) hm hk hD
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨w++z,by rw [List.length_append]; omega,by rw [Automaton.image_append,← he]; exact hz'⟩


lemma cheap_pair [Nonempty Q] (hs : A.IsSynchronizing) (hm : 2 ≤ #S) :
    ∃ z, z.length ≤ Fintype.card Q ^ 2 ∧ #(A.image S z) < #S := by
  let r := Fintype.card Q - #S
  have hn := card_le_univ S
  have hr : r + 2 ≤ Fintype.card Q := by unfold r; omega
  obtain ⟨w,hw,he⟩ := A.exists_compression_le_choose hs (r := r)
    (by omega) S (by unfold r; omega)
  have hc : (r+2).choose 2 ≤ Fintype.card Q ^ 2 := by
    have := Nat.mul_le_mul hr (by omega : r+2-1 ≤ Fintype.card Q)
    rw [sq]; have := two_mul_choose_two (r+2); omega
  exact ⟨w,hw.trans hc,by unfold r at he; omega⟩

private lemma small (hn : 0 < n) (hd : n ≤ D*D)
    (h : D*m ≤ 6*n) : m^2 ≤ 36*n := by
  apply Nat.le_of_mul_le_mul_left _ hn
  have h₁ := Nat.mul_le_mul_right (m^2) hd
  have h₂ := Nat.mul_le_mul h h
  linarith only [h₁,h₂]

private lemma cost (hm : m ≤ n) (hk : (K+1)*m ≤ 4*n) (hd : 0 < D) :
    m^2 * (2*n + 4*n*blocks K D) ≤ 514 * n^3 * D := by
  have h₁ := Nat.mul_le_mul_right n (Nat.mul_le_mul hm hm)
  have h₂ := Nat.mul_le_mul_right (n*D) (Nat.mul_le_mul hk hk)
  have h₃ : n^3 ≤ n^3*D := Nat.le_mul_of_pos_right _ hd
  unfold blocks
  linarith only [h₁,h₂,h₃]

/-- A uniform inverse-square bound in the cardinality of the set being
compressed. For small sets we retain the ordinary pair bound as well. -/
theorem compress [Nonempty Q] (H : AtMostTwoCycles A c) (hc : A.IsStronglyConnected)
    (hs : A.IsSynchronizing) (hd : Scale (Fintype.card Q) D E L) (hm : 2 ≤ #S) :
    ∃ z, z.length ≤ Fintype.card Q ^ 2 ∧
      #S ^ 2 * z.length ≤ 514 * Fintype.card Q ^ 3 * D ∧ #(A.image S z) < #S := by
  let n := Fintype.card Q
  obtain ⟨w,hw,he⟩ := cheap_pair hs hm
  let K := 2*n / #S + 1
  have h₁ : 2*n < K * #S := by
    rw [mul_comm K]; exact Nat.lt_mul_div_succ (2*n) (by omega : 0 < #S)
  have h₂ : K * #S ≤ 3*n := by
    have := card_le_univ S
    unfold K
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (2*n) #S
    unfold n at *
    omega
  have h₃ : (K+1) * #S ≤ 4*n := by
    have hh : #S ≤ n := card_le_univ _
    rw [Nat.succ_mul]; omega
  by_cases hg : 3 ≤ #S ∧ 2*K ≤ D
  · obtain ⟨v,hv,he'⟩ := on_cycles H hc hs hd hg.1 h₁.le hg.2
    have hv' := (Nat.mul_le_mul_left (#S^2) hv).trans (cost (card_le_univ _) h₃ hd.dpos)
    rcases le_total v.length w.length with hl|hl
    · exact ⟨v,hl.trans hw,hv',he'⟩
    exact ⟨w,hw,(Nat.mul_le_mul_left _ hl).trans hv',he⟩
  have hm' : (#S)^2 ≤ 36*n := by
    by_cases h : 3 ≤ #S
    · apply small Fintype.card_pos hd.square
      have h' : D ≤ 2*K := by omega
      linarith only [Nat.mul_le_mul_right #S h',h₂]
    · have h' : 0 < n := Fintype.card_pos
      rw [show #S=2 by omega]; omega
  have h₄ : n^3 ≤ n^3*D := Nat.le_mul_of_pos_right _ hd.dpos
  refine ⟨w,hw,?_,he⟩
  change _ ≤ 514 * n ^ 3 * D
  linarith only [Nat.mul_le_mul hm' hw,h₄,Nat.zero_le (n^3*D)]

end TruthMines.TwoCycleReset
