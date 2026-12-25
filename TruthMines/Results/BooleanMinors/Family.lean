module

public import TruthMines.Results.BooleanMinors.Readout

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors

abbrev Family (d k : ℕ) := ∀ n : ℕ, Run d k n
abbrev Space (d : ℕ) := ∀ n : ℕ, Domain d n → Bit
abbrev Test (d : ℕ) := Poly (Space d) (d+1)
abbrev Moves (d : ℕ) := Equiv.Perm (Test d)

open Filter

variable {d k : ℕ}

namespace Family

variable (R : Family d k)

def topTest : Test d :=
  ⟨fun x => lim (fun n => (R n).f (x n)),
    low_limit (fun n (x : Space d) => (R n).f (x n)) (fun n => (R n).low.map (fun x : Space d => x n) (by intros; rfl))⟩

def A (i : ℕ) : Space d := fun n => ((R n).st i).flip
def B (i : ℕ) : Space d := fun n => (R n).r i

def engine : Alphabet (Moves d) where
  a := (shift R.A).perm (d+1)
  b := (shift R.B).perm (d+1)
  depth := d
  period := by
    intro g hg
    have he : ∃ t : Tri (Space d), g = t.perm (d+1) := by
      induction hg with
      | one =>
        exact ⟨(shift R.A).it 0, by rw [Tri.perm_it,pow_zero]⟩
      | a => exact ⟨_,rfl⟩
      | b => exact ⟨_,rfl⟩
      | mul _ _ ih ih' =>
        obtain ⟨s,rfl⟩ := ih
        obtain ⟨t,rfl⟩ := ih'
        exact ⟨s.seq t,(s.perm_seq _ _).symm⟩
    obtain ⟨t,rfl⟩ := he
    exact t.order _

def out (w : Moves d) := (w R.topTest).val 0

theorem a_eval (h : Test d) (x : Space d) :
    (R.engine.a h).val x = lim (fun i => h.val (x + R.A i)) := rfl
theorem b_eval (h : Test d) (x : Space d) :
    (R.engine.b h).val x = lim (fun i => h.val (x + R.B i)) := rfl

theorem cons {m : Moves d} (hm : R.engine.W m) (P : Moves d → Prop) (h0 : P 1)
    (ha : ∀ w, P w → P (R.engine.a * w))
    (hb : ∀ w, P w → P (R.engine.b * w)) : P m := by
  have hw (g : Moves d) (hg : R.engine.W g) : ∀ w, P w → P (g*w) := by
    induction hg with
    | one => simp
    | a => exact ha
    | b => exact hb
    | mul _ _ ih jh => intro w h; rw [mul_assoc]; exact ih _ (jh _ h)
  simpa using hw m hm 1 h0

end Family

end TruthMines.Results.BooleanMinors
