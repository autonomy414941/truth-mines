module

public import TruthMines.Results.ShortLaw.Obstruction

/-!
# Choosing all length ranges by a finite recursion
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

/-- Each new test uses longer windows than the previous one, with room
for a threshold F coming from the next density level. -/
def horizon (D P : ℕ) (F : ℕ → ℕ) (m : ℕ) :=
  1 + m + block D m + joint P D m + F (joint P D m)

def roof (D P : ℕ) (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => 4*horizon D P F (2*roof D P F t+1)

theorem ladder (D P : ℕ) (F : ℕ → ℕ) (t : ℕ) :
    0 < roof D P F t ∧
    ∃ T : Finset Span, T.card = t ∧ Separated T ∧
    ∀ S ∈ T, Width D P S ∧ S.hi ≤ roof D P F t ∧ block D S.lo ≤ roof D P F t ∧
      F (joint P D S.lo) ≤ S.hi/4 := by
  induction t with
  | zero =>
    exact ⟨by simp [roof],∅,by simp,⟨by simp,by simp⟩,by simp⟩
  | succ t ih =>
    obtain ⟨hh,T,ht,hs,hb⟩ := ih
    let m := 2*roof D P F t+1
    let S : Span := ⟨m,roof D P F (t+1)⟩
    have hl : S.lo = 2*roof D P F t+1 := rfl
    have hr : S.hi = 4*horizon D P F S.lo := rfl
    have hu : S.hi = roof D P F (t+1) := rfl
    have hi : S.hi/4 = horizon D P F S.lo := by omega
    unfold horizon at hr hi
    have hn : S ∉ T := by
      intro h
      have := (hb _ h).2.1
      omega
    have he (I : Span) (hI : I ∈ T) : 2*I.hi < S.lo := by
      have := (hb _ hI).2.1
      omega
    refine ⟨by omega,insert S T,by rw [card_insert_of_notMem hn,ht],⟨?_,?_⟩,?_⟩
    · intro I hI
      rcases mem_insert.mp hI with rfl|hI
      · omega
      exact hs.good I hI
    · intro I hI J hJ hne
      rcases mem_insert.mp hI with hI|hI <;> rcases mem_insert.mp hJ with hJ|hJ
      · exact (hne (hI.trans hJ.symm)).elim
      · rw [hI]; exact .inr (he _ hJ)
      · rw [hJ]; exact .inl (he _ hI)
      exact hs.space I hI J hJ hne
    intro I hI
    rcases mem_insert.mp hI with hI|hI
    · rw [hI]; unfold Width; omega
    obtain ⟨h1,h2,h3,h4⟩ := hb I hI
    exact ⟨h1,by omega,by omega,h4⟩

def threshold (D K : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, P => budget (roof D P (threshold D K t) (trials D (2*D) K)) D K P

theorem tests (D K P t : ℕ) :
    ∃ T M, Test D K P M T ∧ budget M D K P = threshold D K (t+1) P ∧
      ∀ S ∈ T, threshold D K t (joint P D S.lo) ≤ S.hi/4 := by
  obtain ⟨hh,T,ht,hs,hb⟩ := ladder D P (threshold D K t) (trials D (2*D) K)
  exact ⟨T,_,⟨ht,hs,hh,fun I hi => (hb I hi).1,
    fun I hi => ⟨(hb I hi).2.1,(hb I hi).2.2.1⟩⟩,by rw [threshold],
    fun I hi => (hb I hi).2.2.2⟩

end TruthMines.Results.ShortLaw
