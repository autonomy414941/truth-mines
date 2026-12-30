module

public import TruthMines.Results.BoundedCycleReset.Rotations
public import TruthMines.Results.BoundedCycleReset.Spanning
public import TruthMines.Results.BoundedCycleReset.Kernel

/-!
# The mean profile under a block

For each short word we have a row-stochastic matrix given by the
numbers of transitions divided by the sizes of the source cycles.
Acting on scaled densities gives exactly the rotation average.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.LetterCycles

namespace TruthMines.Results.BoundedCycleReset

variable {Q α ι : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {c : α} {X : ι → Finset Q} {U : Finset (List ℕ)} {m : ℕ} {u : Fin m → List α}

def counts (X : ι → Finset Q) (F : Finset Q) (i : ι) := #(X i ∩ F)

def scaled (X : ι → Finset Q) (x : ι → ℕ) (i : ι) : ℚ :=
  (Fintype.card Q:ℚ) * x i / #(X i)

def trans (A : Automaton Q α) (c : α) (X : ι → Finset Q) (u : Fin m → List α)
    (i j : ι) : ℚ := (total A c X u i j : ℚ) / (m * (#(X i):ℚ))

def row (A : Automaton Q α) (c : α) (X : ι → Finset Q) (w : List α)
    (i j : ι) : ℚ := (flow A c (X i) (X j) w : ℚ) / #(X i)

omit [DecidableEq Q] in
lemma Decomposition.length_pos (H : Decomposition A c X) (i) : 0 < #(X i) :=
  card_pos.mpr (H.cycle i).nonempty

lemma Decomposition.scaled_bounds (H : Decomposition A c X) (F) (i) :
    (counts X F i:ℚ) ≤ scaled X (counts X F) i ∧
      scaled X (counts X F) i ≤ Fintype.card Q := by
  have hp : (0:ℚ) < #(X i) := by exact_mod_cast H.length_pos i
  have hs : counts X F i ≤ #(X i) := card_le_card inter_subset_left
  rw [scaled,le_div_iff₀ hp,div_le_iff₀ hp,mul_comm (counts X F i:ℚ)]
  constructor
  · exact_mod_cast Nat.mul_le_mul_right (counts X F i) (card_le_univ (X i))
  exact_mod_cast Nat.mul_le_mul_left (Fintype.card Q) hs

variable [Fintype ι]

lemma Decomposition.partition (H : Decomposition A c X) (w : List α) (x : Q)
    (v : ι → ℚ) {j} (hj : land A c w x ∈ X j) :
    ∑ i, (if land A c w x ∈ X i then v i else 0) = v j := by
  rw [sum_eq_single j,ite_eq_left hj]
  · intro i _ hi
    exact ite_eq_right (fun h => disjoint_left.mp (H.sep _ _ hi) h hj)
  simp

private lemma split_flow (A : Automaton Q α) (c : α) (X : ι → Finset Q)
    (w : List α) (i) (v : ι → ℚ) :
    (∑ j, (flow A c (X i) (X j) w:ℚ) * v j) =
      ∑ x ∈ X i, ∑ j, if land A c w x ∈ X j then v j else 0 := by
  rw [sum_comm (s := X i)]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma Decomposition.flow_sum (H : Decomposition A c X) (w : List α) (i) :
    ∑ j, flow A c (X i) (X j) w = #(X i) := by
  have he (x : Q) (_ : x ∈ X i) :
      ∑ j, (if land A c w x ∈ X j then (1:ℚ) else 0) = 1 := by
    obtain ⟨j,hj⟩ := H.cover (A.eval x w)
    exact H.partition w x (fun _ => 1) (j := j) hj
  have hu := split_flow A c X w i (fun _ => 1)
  rw [sum_congr rfl he] at hu
  simp only [mul_one,sum_const,nsmul_eq_mul] at hu
  exact_mod_cast hu

lemma Decomposition.total_sum (H : Decomposition A c X) (u : Fin m → List α) (i) :
    ∑ j, total A c X u i j = m * #(X i) := by
  unfold total
  rw [sum_comm]
  simp [H.flow_sum]

lemma Grid.count_sum (G : Grid A c X U) (H : Decomposition A c X)
    (w : List α) (F : Finset Q) (i) :
    (∑ t ∈ U, (counts X (A.preimage F (segment Q c w t)) i:ℚ)) =
      #U * ∑ j, (flow A c (X i) (X j) w:ℚ) * density (X j) F := by
  simp only [counts,card_meet,Automaton.mem_preimage,segment_eval]
  rw [sum_comm,split_flow A c X w i (fun j => density (X j) F),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨j,hj⟩ := H.cover (A.eval x w)
  rw [H.partition w x (fun j => density (X j) F) (j := j) hj]
  exact G.uniform j _ hj F

lemma Grid.scaled_sum (G : Grid A c X U) (H : Decomposition A c X)
    (w : List α) (F : Finset Q) (i) :
    (∑ t ∈ U, scaled X (counts X (A.preimage F (segment Q c w t))) i) =
      #U * mean (row A c X w) (scaled X (counts X F)) i := by
  simp only [scaled,div_eq_mul_inv,← sum_mul,← mul_sum]
  rw [G.count_sum H]
  simp only [mean,row,density,scaled,counts,div_eq_mul_inv,mul_sum,sum_mul]
  apply sum_congr rfl
  intros
  ring

lemma Grid.test_sum (G : Grid A c X U) (H : Decomposition A c X)
    (w : List α) (F : Finset Q) (p : ι → ℚ) :
    (∑ t ∈ U, test p (scaled X (counts X (A.preimage F (segment Q c w t))))) =
      #U * test p (mean (row A c X w) (scaled X (counts X F))) := by
  unfold test
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,G.scaled_sum H,mul_left_comm]


lemma basis_sum (A : Automaton Q α) (c : α) (X : ι → Finset Q)
    (u : Fin m → List α) (hm : 0 < m) (p d : ι → ℚ) :
    (∑ b, test p (mean (row A c X (u b)) d)) =
      m * test p (mean (trans A c X u) d) := by
  have hm' : (0:ℚ) < m := by positivity
  unfold test
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,mul_left_comm]
  congr 1
  unfold mean
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [row,trans,total,Nat.cast_sum,← sum_mul,total_div]
  rw [← mul_assoc,mul_comm (m:ℚ) (#(X i):ℚ),← div_div, mul_div_cancel₀ _ hm'.ne']

/-- The expected change in a weighted sum is linear in the short
transition matrix, including its constant term via the row sums. -/
def gain (X : ι → Finset Q) (p d : ι → ℚ) (M : ι × ι → ℚ) :=
  ∑ i, p i * ∑ j, M (i,j) / #(X i) * (d j - d i)

lemma Decomposition.gain_eq (H : Decomposition A c X) (p d : ι → ℚ) (v : List α) :
    gain X p d (matrix A c X v) = test p (mean (row A c X v) d) - test p d := by
  rw [test,test,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hp : (0:ℚ) < #(X i) := by exact_mod_cast H.length_pos i
  have hs : ∑ j, row A c X v i j = 1 := by
    unfold row
    rw [total_div,div_eq_iff hp.ne',one_mul]
    exact_mod_cast H.flow_sum v i
  change p i * (∑ j, row A c X v i j * (d j - d i)) = _
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul,mean]

lemma Spanning.equal (S : Spanning A c X u) (H : Decomposition A c X)
    (p d : ι → ℚ) (he : ∀ b, test p (mean (row A c X (u b)) d) = test p d)
    (w : List α) (hw : w.length ≤ Fintype.card Q) :
    test p (mean (row A c X w) d) = test p d := by
  rw [← sub_eq_zero,← H.gain_eq]
  refine S.zero (gain X p d) ?_ ?_ ?_ ?_ w hw
  · simp [gain]
  · intro v z
    simp [gain,add_div,add_mul,mul_add,sum_add_distrib]
  · intro r v
    simp only [gain,Pi.smul_apply,smul_eq_mul,mul_div_assoc,mul_assoc,← mul_sum]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  intro b
  rw [H.gain_eq,he,sub_self]

end TruthMines.Results.BoundedCycleReset
