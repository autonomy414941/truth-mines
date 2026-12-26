module

public import TruthMines.Results.BoundedCycleReset.Strict
public import TruthMines.Results.BoundedCycleReset.Process

/-!
# Attainable profiles of fibers

The stationary score of a profile is n times an integer divided by
the total integer weight. All short word lengths are measured in
blocks, with the identity always permitted.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Results.TwoCycleReset

namespace TruthMines.Results.BoundedCycleReset

variable {Q α ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] {A : Automaton Q α}
    {c : α} {X : ι → Finset Q} {U : Finset (List ℕ)} {m B Z : ℕ} {u : Fin m → List α}
    {p : ι → ℚ} {z : ι → ℕ}

def Hit (A : Automaton Q α) (X : ι → Finset Q) (t : ℕ) (x : ι → ℕ) :=
  ∃ (v : List α) (y : Q), v.length ≤ width Q ι * t ∧ x = counts X (A.preimage {y} v)

lemma Hit.prepend {t : ℕ} {v : List α} (hv : v.length ≤ width Q ι * t) (y : Q)
    (w : List α) (hw : w.length ≤ width Q ι) :
    Hit A X (t+1) (counts X (A.preimage (A.preimage {y} v) w)) := by
  refine ⟨w++v,y,?_,by rw [Automaton.preimage_append]⟩
  rw [List.length_append,mul_add,mul_one]
  omega

omit [DecidableEq Q] in
lemma Decomposition.integral (H : Decomposition A c X) (hz : 0 < Z)
    (hp : ∀ i, p i = (z i:ℚ) * #(X i) / Z) (x : ι → ℕ) :
    (Z:ℚ) * test p (scaled X x) = ((∑ i, Fintype.card Q * z i * x i : ℕ):ℚ) := by
  simp only [test,mul_sum,Nat.cast_sum,Nat.cast_mul]
  apply sum_congr rfl
  intro i _
  have hi : (0:ℚ) < #(X i) := by exact_mod_cast H.length_pos i
  rw [hp,scaled]
  field_simp

lemma Decomposition.start [Nonempty ι] (H : Decomposition A c X) (hp : ∀ i, 0 < p i) :
    ∃ x, Hit A X 0 x ∧ 0 < test p (scaled X x) ∧ ∀ i, x i ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨y,hy⟩ := (H.cycle i).nonempty
  have he : A.preimage {y} [] = {y} := by ext; simp
  refine ⟨counts X {y},⟨[],y,by simp,by rw [he]⟩,?_,?_⟩
  · have hn (j) : 0 ≤ scaled X (counts X {y}) j :=
      (Nat.cast_nonneg _).trans (H.scaled_bounds {y} j).1
    have hc : 0 < counts X {y} i := card_pos.mpr
      ⟨y,mem_inter.mpr ⟨hy,mem_singleton_self _⟩⟩
    have hd : 0 < scaled X (counts X {y}) i :=
      lt_of_lt_of_le (by exact_mod_cast hc) (H.scaled_bounds {y} i).1
    exact (mul_pos (hp i) hd).trans_le (test_single (fun j => (hp j).le) hn i)
  intro j
  exact (card_le_card inter_subset_right).trans (by simp)

theorem Decomposition.process [Nonempty ι] (H : Decomposition A c X)
    (G : Grid A c X U) (S : Spanning A c X u) (hm : 0 < m)
    (C : Chain (trans A c X u) p B) (hz : 0 < Z)
    (hp : ∀ i, p i = (z i:ℚ) * #(X i) / Z) (hs : A.IsSynchronizing) :
    Process (Hit A X) (scaled X) (trans A c X u) p B Z (Fintype.card Q) := by
  refine ⟨C,hz,H.start C.prob,?_,?_,?_,?_⟩
  · rintro t t' x ht ⟨v,y,hv,hx⟩
    exact ⟨v,y,hv.trans (Nat.mul_le_mul_left _ ht),hx⟩
  · rintro t x ⟨v,y,hv,rfl⟩ i
    exact H.scaled_bounds _ _
  · rintro t x ⟨v,y,hv,rfl⟩ hx hd
    let F := A.preimage {y} v
    obtain ⟨w,hw,he⟩ := G.improve H S hm C hs F hx hd
    refine ⟨_,Hit.prepend hv y w hw,?_⟩
    have hh := mul_lt_mul_of_pos_left he (by positivity : (0:ℚ) < Z)
    rw [H.integral hz hp,H.integral hz hp] at hh
    rw [mul_sub,H.integral hz hp,H.integral hz hp,le_sub_iff_add_le,add_comm]
    unfold F at hh
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hh :
      ∑ i, Fintype.card Q*z i*counts X (A.preimage {y} v) i <
        ∑ i, Fintype.card Q*z i*counts X (A.preimage (A.preimage {y} v) w) i)
  rintro t x ⟨v,y,hv,rfl⟩ p' b hh
  exact G.average H S hm _ p' b (fun w hw => hh _ (Hit.prepend hv y w hw))

end TruthMines.Results.BoundedCycleReset
