module

public import TruthMines.Results.OrbitReset.Antichain
public import TruthMines.Results.OrbitReset.Transport

/-!
# Comparable preimage profiles

Before the first crossing of a size threshold, one more inverse
letter increases size by at most a fixed factor. If a short word
produces a very large preimage, these crossings give two comparable
profiles in a bounded window. Positive color weights forbid that.

It follows that the equations already hold with no size restriction
on words of length up to the number of states. Linear span extends
them to all words, contradicting synchronization.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Results.OrbitReset

variable {Q α : Type*} {r b d B : ℕ} {o : Q → Fin r} {F : Finset Q}
    {h : Fin r → ℚ} {z : ℚ}

def profile (o : Q → Fin r) (I : Finset Q) : Counts r :=
  fun i => #(I.filter fun x => o x = i)

lemma size_profile (o : Q → Fin r) (I : Finset Q) : size (profile o I) = #I :=
  (card_eq_sum_card_fiberwise (f := o) (s := I) (t := univ) (fun _ _ => mem_univ _)).symm

private lemma cost (o : Q → Fin r) (I : Finset Q) (h : Fin r → ℚ) :
    ∑ x ∈ I, h (o x) = ∑ i, (profile o I i:ℚ)*h i := by
  rw [← sum_fiberwise I o]
  apply sum_congr rfl
  intro i _
  have he (x) (hx : x ∈ I.filter fun x => o x = i) : h (o x) = h i :=
    congrArg h (mem_filter.mp hx).2
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  rfl

private lemma increase (hh : ∀ i, 0 ≤ h i) (hp : ∀ x, 0 < h (o x))
    {I J : Finset Q} (hle : profile o I ≤ profile o J)
    (hlt : size (profile o I) < size (profile o J)) :
    ∑ x ∈ I, h (o x) < ∑ x ∈ J, h (o x) := by
  rw [cost,cost]
  refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hle i)) (hh i)) ?_
  obtain ⟨i,hi,hu⟩ := exists_lt_of_sum_lt hlt
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hu)
  exact ⟨i,hi,mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hu)
    (by rw [← (mem_filter.mp hx).2]; exact hp _)⟩

variable [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

private lemma cross (hd : BoundedFibers A d) {m : ℕ} (hF : #F ≤ m)
    (w : List α) (hw : m < #(A.preimage F w)) :
    ∃ v : List α, v.length ≤ w.length ∧ m < #(A.preimage F v) ∧ #(A.preimage F v) ≤ d*m := by
  induction w with
  | nil => rw [Automaton.preimage_nil] at hw; exact (hw.not_ge hF).elim
  | cons a w ih =>
    rcases lt_or_ge m #(A.preimage F w) with hl|hl
    · obtain ⟨v,hv,he⟩ := ih hl
      exact ⟨v,hv.trans (Nat.le_succ _),he⟩
    refine ⟨_,le_rfl,hw,?_⟩
    rw [show A.preimage F (a::w) = A.preimage (A.preimage F w) [a] by ext; simp]
    exact (hd.expand a _).trans (Nat.mul_le_mul_left d hl)

def Gap (r d b B : ℕ) : Prop :=
  ∀ P : Set (Counts r),
    (∀ m, b ≤ m → m ≤ B → ∃ x ∈ P, m < size x ∧ size x ≤ d*m) →
    ∃ x ∈ P, ∃ y ∈ P, x ≤ y ∧ size x < size y

private lemma bounded (hd : BoundedFibers A d) (hF : #F ≤ b) (hg : Gap r d b B)
    (hh : ∀ i, 0 ≤ h i) (hp : ∀ x, 0 < h (o x))
    (ht : Tests A F o h z (Fintype.card Q) (d*B))
    (w : List α) (hw : w.length ≤ Fintype.card Q) : #(A.preimage F w) ≤ B := by
  let P := {x | ∃ v : List α, v.length ≤ Fintype.card Q ∧
    #(A.preimage F v) ≤ d*B ∧ profile o (A.preimage F v) = x}
  by_contra! hlarge
  have he (m : ℕ) (hm : b ≤ m) (hm' : m ≤ B) :
      ∃ x ∈ P, m < size x ∧ size x ≤ d*m := by
    obtain ⟨v,hv,hv',hu⟩ := cross hd (hF.trans hm) w (hm'.trans_lt hlarge)
    refine ⟨_,⟨v,hv.trans hw,hu.trans (Nat.mul_le_mul_left _ hm'),rfl⟩,?_⟩
    rw [size_profile]
    exact ⟨hv',hu⟩
  obtain ⟨_,⟨u,hu,hu',rfl⟩,_,⟨v,hv,hv',rfl⟩,hle,hlt⟩ := hg P he
  have hi := increase hh hp hle hlt
  rw [ht u hu hu',ht v hv hv'] at hi
  exact lt_irrefl _ hi

theorem Tests.impossible (ho : Classifies (forward A) o) (hc : A.IsStronglyConnected)
    (hs : A.IsSynchronizing) (hd : BoundedFibers A d) (hd' : 0 < d)
    (hF : #F ≤ b) (hn : b < Fintype.card Q) (hB : b ≤ B) (hg : Gap r d b B)
    (ht : Tests A F o h z (Fintype.card Q + r*(Fintype.card Q+1)) (d^r*(d*B)))
    (hz : 0 < z) (hh : ∀ i, 0 ≤ h i) : False := by
  have hu : B ≤ d*B := Nat.le_mul_of_pos_left _ hd'
  obtain ⟨g,t,hpos,hnn,hg',he⟩ := ht.positive ho hc hd hd' ((hF.trans hB).trans hu) hz hh
  have short (w : List α) (hw : w.length ≤ Fintype.card Q) :
      ∑ x ∈ A.preimage F w, g (o x) = t :=
    he w hw ((bounded hd hF hg hnn hg' he w hw).trans hu)
  have hy : ∃ y, y ∉ F := by
    by_contra! h
    rw [eq_univ_of_forall h,card_univ] at hF
    exact hn.not_ge hF
  obtain ⟨y,hy⟩ := hy
  obtain ⟨u,x,hu⟩ := hs
  obtain ⟨v,hv⟩ := hc x y
  have hempty : A.preimage F (u++v) = ∅ := by ext; simp [hu,hv,hy]
  have hw := A.sum_preimage_eq_of_short (fun x => g (o x)) F short (u++v)
  rw [hempty,sum_empty] at hw
  exact hpos.ne hw

end TruthMines.Results.OrbitReset
