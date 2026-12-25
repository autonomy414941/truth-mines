-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Gap

/-!
# Parallel access to a row of questions

The final test on the answer row may itself use one signed question.
The proof with NP as final test also works for an existentially guessed
certificate depending on the entire row.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

variable {B T F : Lang X}

theorem NP.branch (b : P A X B) (t : NP A X T) (f : NP A X F) :
    NP A X (fun n x => if B n x then T n x else F n x) := by
  refine ((b.np.both t).either (b.neg.np.both f)).congr ?_
  intro n x
  by_cases e : B n x <;> simp [e]

theorem One.select (b : P A X B) (t : One A X T) (f : One A X F) :
    One A X (fun n x => if B n x then T n x else F n x) := by
  obtain ⟨s,q,hs,hq,e⟩ := t
  obtain ⟨u,v,hu,hv,d⟩ := f
  refine ⟨_,_,b.branch hs hu,NP.branch b hq hv,fun n x => ?_⟩
  by_cases y : B n x <;> simp [y,e,d]

theorem One.branch (h : TwoToOne A) (b : One A X B) (t : One A X T) (f : One A X F) :
    One A X (fun n x => if B n x then T n x else F n x) := by
  obtain ⟨s,q,hs,hq,e⟩ := b
  refine (h.branch hq (One.select hs f t) (One.select hs t f)).congr ?_
  intro n x
  by_cases y : s n x <;> by_cases z : q n x <;> simp [e,y,z]

theorem One.xor (h : TwoToOne A) (t : One A X T) (f : One A X F) :
    One A X (fun n x => (T n x ↔ ¬F n x)) := by
  refine (One.branch h t f.neg f).congr ?_
  intro n x
  by_cases y : T n x <;> simp [y,compl]

def row (Q : Lang (X ⊗ₛ .idx p)) : Map X (bits p) := fun n x i => Q n (x,i)

/-- A parallel NP call followed by an NP test compresses to one query. -/
theorem parallel_np (h : TwoToOne A) {Q : Lang (X ⊗ₛ .idx p)}
    (q : NP A _ Q) {G : Lang (X ⊗ₛ bits p)} (g : NP A _ G) :
    One A X (fun n x => G n (x,row Q n x)) := by
  obtain ⟨d⟩ := decoder h q q
  let U := X ⊗ₛ bits p
  let D := U ⊗ₛ .idx p
  let I := X ⊗ₛ .idx p
  let j : Map D I := fun _ u => (u.1.1,u.2)
  have hj : Poly A D I j := .pair (.fst (.fst .arg)) (.snd .arg)
  have read : P A D (fun _ u => u.1.2 u.2) := .get (.snd (.fst .arg)) (.snd .arg)
  let V : Lang U := fun n u => ∀ i : Ix p n,
      @ite Prop (u.2 i) (Classical.propDecidable _) (Q n (u.1,i)) (d.refute n (u.1,i))
  have hv : NP A U V := (NP.branch read (q.comp hj) (d.short.comp hj)).all
  have eq (n) (x : El X n) (a : Tape p n) (ha : V n (x,a)) : a = row Q n x := by
    funext i
    apply propext
    change a i ↔ Q n (x,i)
    have b : if a i then Q n (x,i) else d.refute n (x,i) := ha i
    by_cases w : a i
    · exact iff_of_true w (by simpa [w] using b)
    · exact iff_of_false w (d.sound n _ (by simpa [w] using b))
  let S : Map X (bits p) := fun n x i => ∃ j : Ix p n, d.useOn n ((x,j),(x,i))
  have hs : Poly A X (bits p) S := by
    have z : Poly A (I ⊗ₛ .idx p) I (fun _ y => (y.1.1,y.2)) :=
      .pair (.fst (.fst .arg)) (.snd .arg)
    exact .vec (.any (d.fast.comp (.pair z (.fst .arg))))
  refine (h.branch hv.ex (hv.both g).ex.one (g.comp (.pair .arg hs)).one).congr ?_
  intro n x
  by_cases e : project V n x
  · rw [ite_eq_left e]
    constructor
    · rintro ⟨a,t,y⟩
      exact (eq n x a t) ▸ y
    · intro y
      obtain ⟨a,t⟩ := e
      exact ⟨a,t,by rw [eq n x a t]; exact y⟩
  · rw [ite_eq_right e]
    have miss : ∃ i : Ix p n, ¬Q n (x,i) ∧ ¬d.refute n (x,i) := by
      by_contra! u
      refine e ⟨row Q n x,fun i => ?_⟩
      change if Q n (x,i) then Q n (x,i) else d.refute n (x,i)
      split
      · assumption
      · exact u i (by assumption)
    obtain ⟨i,hi,ri⟩ := miss
    have w : S n x = row Q n x := by
      funext j
      exact propext ⟨fun ⟨_,t⟩ => d.checked _ _ _ t,
        fun y => ⟨i,(d.exactOn _ _ hi ri _).mpr y⟩⟩
    exact iff_of_eq (congrArg (fun t => G n (x,t)) w)

theorem parallel (h : TwoToOne A) {Q : Lang (X ⊗ₛ .idx p)}
    (q : One A _ Q) {G : Lang (X ⊗ₛ bits p)} (g : One A _ G) :
    One A X (fun n x => G n (x,row Q n x)) := by
  obtain ⟨s,k,hs,hk,e⟩ := q
  let D := X ⊗ₛ bits p
  let f : Map D (bits p) := fun n u i => s n (u.1,i) ↔ ¬u.2 i
  have hf : Poly A D (bits p) f := .vec
    ((hs.comp (.pair (.fst (.fst .arg)) (.snd .arg))).iff
      (.neg (.get (.snd (.fst .arg)) (.snd .arg))))
  obtain ⟨a,b,ha,hb,w⟩ := g.comp (.pair (.fst .arg) hf)
  refine (One.xor h (parallel_np h hk ha.np) (parallel_np h hk hb)).congr ?_
  intro n x
  have eq : f n (x,row k n x) = row Q n x :=
    funext fun i => propext (e n (x,i)).symm
  exact (w n (x,row k n x)).symm.trans (iff_of_eq (congrArg (fun t => G n (x,t)) eq))

end
end TruthMines.Results.OneQuery
