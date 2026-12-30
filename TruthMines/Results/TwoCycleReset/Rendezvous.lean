module

public import TruthMines.Results.TwoCycleReset.Growth
public import TruthMines.Results.TwoCycleReset.Averages

/-!
# Rendezvous from a specified cycle

Apply the profile bounds to actual fibers. When a letter has two
cycles, we can insist on many preimages from the chosen cycle even
if the other cycle also has linear size. The one-cycle case uses
ordinary extension on that cycle.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

open TruthMines.Core.Automata.LetterCycles

namespace TruthMines.Results.TwoCycleReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {X Y F : Finset Q} {N M K D E L s : ℕ}

def attained (A : Automaton Q α) (X Y : Finset Q) (t i j : ℕ) :=
  ∃ (w : List α) (y : Q), w.length ≤ 4 * Fintype.card Q * t ∧
    #(X ∩ A.preimage {y} w) = i ∧ #(Y ∩ A.preimage {y} w) = j

lemma Pair.profiles (P : Pair A c X Y) {u v} (B : Balance A c X Y N M u v)
    (hs : A.IsSynchronizing) : Profiles (Fintype.card Q) #X #Y N M (attained A X Y) := by
  refine ⟨card_pos.mpr P.left.nonempty,card_pos.mpr P.right.nonempty,
    card_le_univ _,card_le_univ _,B.mpos,B.bound,?_,?_,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := P.left.nonempty
    have hh : A.preimage {x} [] = {x} := by ext; simp
    have hy := disjoint_left.mp P.sep hx
    refine ⟨[],x,by simp,?_⟩
    simp [hh,hx,hy]
  · rintro t t' _ _ ht ⟨w,y,hw,hi,hj⟩
    exact ⟨w,y,hw.trans (Nat.mul_le_mul_left _ ht),hi,hj⟩
  · rintro _ _ _ ⟨w,y,_,_,rfl⟩
    exact card_le_card inter_subset_left
  · rintro t _ _ ⟨w,y,hw,rfl,rfl⟩ h₁ h₂
    obtain ⟨z,hz,h⟩ := P.improve B hs h₁ h₂
    unfold value at h
    refine ⟨_,_,⟨z++w,y,?_,rfl,rfl⟩,?_⟩
    · rw [List.length_append,Nat.mul_succ]; omega
    · rwa [Automaton.preimage_append]
  · rintro t _ _ ⟨w,y,hw,rfl,rfl⟩ p q d h
    apply P.mean B _ p q d
    intro z hz
    exact h _ _ ⟨z++w,y,by rw [List.length_append,Nat.mul_succ]; omega,
      by rw [Automaton.preimage_append],by rw [Automaton.preimage_append]⟩

theorem Pair.rendezvous (P : Pair A c X Y) (hs : A.IsSynchronizing)
    (hc : A.IsStronglyConnected) (H : Scale (Fintype.card Q) D E L)
    (h₁ : s ≤ K) (h₂ : s < #X) (hk : s * #Y ≤ K * #X) (hd : 2*K ≤ D) :
    ∃ (w : List α) (y : Q), w.length ≤ 4 * Fintype.card Q * blocks K D ∧
      s < #(X ∩ A.preimage {y} w) := by
  obtain ⟨N,M,u,v,B⟩ := P.balance hc
  obtain ⟨i,j,⟨w,y,hw,hi,_⟩,h⟩ := (P.profiles B hs).grow H h₁ h₂ hk hd
  exact ⟨w,y,hw,by omega⟩

private lemma cycle_improve (H : Cycle A c X) (h : ∀ x, turn A c x (Fintype.card Q) ∈ X)
    (hs : A.IsSynchronizing) (hF : 0 < #(X ∩ F)) (hx : #(X ∩ F) < #X) :
    ∃ z : List α, z.length ≤ 4 * Fintype.card Q ∧
      #(X ∩ F) < #(X ∩ A.preimage F z) := by
  by_contra! hno
  have hp := card_pos.mpr H.nonempty
  have hn := card_le_univ X
  apply variation_suffix (F := F) (X := X) (Y := ∅) (N := 1) (M := 0)
    hs hF (by simpa [score] using hx) c
  intro u hu
  simp only [score,one_mul,zero_mul,add_zero]
  let g (i : ℕ) := (#(X ∩ A.preimage F (block Q c u (i,0))) : ℚ)
  have he : ∑ i ∈ range #X, g i = ∑ _ ∈ range #X, (#(X ∩ F) : ℚ) := by
    unfold g
    simp_rw [card_meet,Automaton.mem_preimage,eval_block]
    rw [sum_comm]
    have H₁ (x : Q) : (∑ i ∈ range #X, if turn A c (land A c u x) (i+0) ∈ F
        then (1:ℚ) else 0) = #X * density X F :=
      H.indicator (h (A.eval x u)) F 0
    simp_rw [H₁]
    rw [← card_meet]
    simp only [sum_const,nsmul_eq_mul,card_range,density]
    field_simp
  have hle (i : ℕ) (hi : i ∈ range #X) : g i ≤ #(X ∩ F) := by
    unfold g
    apply Nat.cast_le.mpr
    apply hno
    simp only [block,List.length_append,List.length_replicate]
    rw [mem_range] at hi
    omega
  have hh := (sum_eq_sum_iff_of_le hle).mp he 0 (mem_range.mpr hp)
  unfold g at hh
  exact_mod_cast hh

lemma cycle_rendezvous (H : Cycle A c X) (h : ∀ x, turn A c x (Fintype.card Q) ∈ X)
    (hs : A.IsSynchronizing) (hx : s < #X) :
    ∃ (w : List α) (y : Q), w.length ≤ 4 * Fintype.card Q * s ∧
      s < #(X ∩ A.preimage {y} w) := by
  induction s with
  | zero =>
    obtain ⟨x,hx⟩ := H.nonempty
    exact ⟨[],x,by simp,card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,by simp⟩⟩⟩
  | succ s ih =>
    obtain ⟨w,y,hw,he⟩ := ih (by omega)
    rw [Nat.mul_succ]
    by_cases h' : s+1 < #(X ∩ A.preimage {y} w)
    · exact ⟨w,y,by omega,h'⟩
    obtain ⟨z,hz,he'⟩ := cycle_improve H (F := A.preimage {y} w) h hs (by omega) (by omega)
    exact ⟨z++w,y,by rw [List.length_append]; omega,by rw [Automaton.preimage_append]; omega⟩

end TruthMines.Results.TwoCycleReset
