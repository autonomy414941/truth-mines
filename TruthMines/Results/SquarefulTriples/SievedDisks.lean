module

public import TruthMines.Results.SquarefulTriples.DiskDoubling

/-!
# Inclusion-exclusion for complements of lattice conditions

Each additional forbidden subgroup costs at most a factor two in
the discrepancy and incurs no dependence on its index.
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples.Grid

def Exclusion (P : Dir → Prop) : Prop :=
  ∃ M : AddSubgroup Dir, Full M ∧ ∀ w, P w ↔ w ∉ M

namespace Quad

variable {L : AddSubgroup Dir} {q : Quad} {t s X : ℝ} {S : Finset ℕ} {P : ℕ → Dir → Prop}

def sieve (q : Quad) (L : AddSubgroup Dir) (t X : ℝ) (P : ℕ → Dir → Prop) (S : Finset ℕ) :=
  {w ∈ q.disk L t X | ∀ p ∈ S, P p w}

lemma sieve_diff (p : ℕ) {M : AddSubgroup Dir} (hm : ∀ w, P p w ↔ w ∉ M) :
    q.sieve L t X P (insert p S) = q.sieve L t X P S \ q.sieve (L ⊓ M) t X P S := by
  ext w
  simp only [sieve,disk,Set.mem_ofPred,Finset.forall_mem_insert,Set.mem_sdiff,AddSubgroup.mem_inf,hm]
  tauto

lemma sieve_card (p : ℕ) {M : AddSubgroup Dir} (hm : ∀ w, P p w ↔ w ∉ M)
    (h : Full L) (ht : 0 < t) (hs : 0 < s) (hX : 0 ≤ X) (hmin : q.Short t s) :
    ((q.sieve L t X P (insert p S)).ncard : ℝ) =
    (q.sieve L t X P S).ncard - ((q.sieve (L ⊓ M) t X P S).ncard : ℝ) := by
  have hf : (q.sieve L t X P S).Finite :=
    (disk_finite h ht hs hX hmin).subset fun _ hw => hw.1
  have hi : q.sieve (L ⊓ M) t X P S ⊆ q.sieve L t X P S :=
    fun _ hw => ⟨⟨hw.1.1.1,hw.1.2⟩,hw.2⟩
  rw [sieve_diff p hm,eq_sub_iff_add_eq,← Nat.cast_add,Set.ncard_sdiff_add_ncard_of_subset hi hf]

theorem sieve_doubling (h : Full L) (ht : 0 < t) (hs : 0 < s) (hX : 0 ≤ X)
    (hmin : q.Short t s) (hp : ∀ p ∈ S, Exclusion (P p)) :
    |((q.sieve L t (2*X) P S).ncard : ℝ) - 4*(q.sieve L t X P S).ncard| ≤
      2^(#S) * (24*(X/s)+3) := by
  induction S using Finset.induction_on generalizing L with
  | empty => simpa [sieve] using doubling h ht hs hX hmin
  | @insert p S hn ih =>
    obtain ⟨M,hm,he⟩ := hp p (mem_insert_self _ _)
    have hh : ∀ r ∈ S, Exclusion (P r) := fun r hr => hp r (mem_insert_of_mem hr)
    have h₁ := ih h hh
    have h₂ := ih (h.inf hm) hh
    rw [sieve_card p he h ht hs (show 0 ≤ 2*X by positivity) hmin,
      sieve_card p he h ht hs hX hmin,card_insert_of_notMem hn,pow_succ]
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith

end Quad
end SquarefulTriples.Grid
