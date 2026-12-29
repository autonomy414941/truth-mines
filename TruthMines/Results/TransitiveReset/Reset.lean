module

public import TruthMines.Results.TransitiveReset.Placement
public import TruthMines.Results.TransitiveReset.Fiber
public import TruthMines.Core.Automata.Compression

/-!
# Subcubic synchronization for transitive permutation groups

For any positive m the threshold is at most 3n³/m as soon as n
exceeds a constant depending only on m and m(d+3)^(2m) ≤ n, where
every letter has defect at most d. Thus the bound is o(n³) in any
family of subpolynomial defect. No bound on a group diameter is
assumed.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Results.TransitiveReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q] {A : Automaton Q α}
    {d m : ℕ}

private lemma dense (h : Transitive A) (hm : 0 < m)
    (hn : threshold (2*m) m ≤ Fintype.card Q)
    {w : List α} {y : Q} (hw : m*w.length ≤ Fintype.card Q^2)
    (hy : 2*m ≤ #(A.preimage {y} w))
    (S : Finset Q) (hS : Fintype.card Q ≤ m*#S) :
    ∃ z, m*z.length ≤ 2*Fintype.card Q^2 ∧ #(A.image S z) < #S := by
  obtain ⟨F,hF,hc⟩ := exists_subset_card_eq hy
  rw [← hc] at hn
  obtain ⟨u,hu,he⟩ := placement (S := S) (backward_perm A) h.backwards hm hn
    (by rw [hc,mul_assoc]; exact Nat.mul_le_mul_left 2 hS)
  refine ⟨u.reverse.map Subtype.val ++ w,?_,?_⟩
  · rw [List.length_append,List.length_map,List.length_reverse,mul_add]
    omega
  by_contra! hle
  have hinj := card_image_iff.mp (le_antisymm (A.card_image_le S _) hle)
  have he' : #((backward A).image F u ∩ S) ≤ 1 := by
    have hh (x : Q) (hx : x ∈ (backward A).image F u) :
        A.eval x (u.reverse.map Subtype.val ++ w) = y := by
      obtain ⟨v,hv,rfl⟩ := (backward A).mem_image.mp hx
      rw [Automaton.eval_append,undo]
      exact mem_singleton.mp (A.mem_preimage.mp (hF hv))
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨hx',hx''⟩ := mem_inter.mp hx
    obtain ⟨hz',hz''⟩ := mem_inter.mp hz
    exact hinj hx'' hz'' ((hh x hx').trans (hh z hz').symm)
  omega

private lemma finish (hs : A.IsSynchronizing)
    (hc : ∀ S : Finset Q, Fintype.card Q ≤ m*#S →
      ∃ z, m*z.length ≤ 2*Fintype.card Q^2 ∧ #(A.image S z) < #S) (S : Finset Q) :
    ∃ w, m*w.length ≤ (2*#S + min (m*#S) (Fintype.card Q))*Fintype.card Q^2 ∧
      #(A.image S w) ≤ 1 := by
  by_cases h : 2 ≤ #S
  · have step : ∃ (u : List α) (c : ℕ), m*u.length ≤ c*Fintype.card Q^2 ∧
        #(A.image S u) < #S ∧
        c + (2*#(A.image S u) + min (m*#(A.image S u)) (Fintype.card Q)) ≤
          2*#S + min (m*#S) (Fintype.card Q) := by
      rcases le_total (Fintype.card Q) (m*#S) with hle|hle
      · obtain ⟨u,hu,hz⟩ := hc S hle
        exact ⟨u,2,hu,hz,by omega⟩
      obtain ⟨u,hu,hz⟩ := A.exists_compression_le_sq hs h
      refine ⟨u,m,Nat.mul_le_mul_left _ hu,hz,?_⟩
      have hh := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hz)
      rw [Nat.mul_succ] at hh
      omega
    obtain ⟨u,c,hu,hz,hc'⟩ := step
    obtain ⟨v,hv,hv'⟩ := finish hs hc (A.image S u)
    refine ⟨u++v,?_,by rwa [Automaton.image_append]⟩
    rw [List.length_append,mul_add]
    refine (Nat.add_le_add hu hv).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ hc'
  exact ⟨[],by simp,by simpa using Nat.le_of_lt_succ (lt_of_not_ge h)⟩
termination_by #S

lemma reset_of_fiber (h : Transitive A) (hs : A.IsSynchronizing)
    (hm : 0 < m) (hn : threshold (2*m) m ≤ Fintype.card Q)
    {w : List α} {y : Q} (hw : m*w.length ≤ Fintype.card Q^2)
    (hy : 2*m ≤ #(A.preimage {y} w)) :
    m*A.resetThreshold ≤ 3*Fintype.card Q^3 := by
  obtain ⟨u,hu,hz⟩ := finish hs (dense h hm hn hw hy) univ
  rw [card_univ] at hu
  refine (Nat.mul_le_mul_left m (A.resetThreshold_le_of_card_image_le_one hz)).trans
    (hu.trans ?_)
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add_left (min_le_right ..) _)).trans ?_
  exact le_of_eq (by ring)

/-- A finite form of the subcubic bound with subpolynomial defect. -/
theorem transitive_reset_bound_proof (A : Automaton Q α)
    (h : Transitive A) (hs : A.IsSynchronizing) (hd : Defect A d)
    (hm : 0 < m) (hn : threshold (2*m) m ≤ Fintype.card Q)
    (hb : m*(d+3)^(2*m) ≤ Fintype.card Q) :
    m*A.resetThreshold ≤ 3*Fintype.card Q^3 := by
  obtain ⟨w,y,hw,_,hy⟩ := fiber h hs hd ((Nat.le_mul_of_pos_left _ hm).trans hb)
  refine reset_of_fiber h hs hm hn ?_ ((Nat.le_succ _).trans hy)
  refine (Nat.mul_le_mul_left m hw).trans ?_
  rw [mul_left_comm,sq]
  exact Nat.mul_le_mul_left _ hb

end TruthMines.Results.TransitiveReset
