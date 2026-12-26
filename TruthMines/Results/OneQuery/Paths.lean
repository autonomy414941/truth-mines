-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Logic

/-!
# Adaptive questions and witness recovery

A path is a polynomial row of answers. At position i the next question
can inspect precisely the preceding answer bits. The semantics and the
prefix invariant do not need an efficiency assumption.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

def Ask (X : Shape) (p : Bound) := X ⊗ₛ .idx p ⊗ₛ bits p

def cut {m : ℕ} (a : Fin m → Prop) (i : Fin m) : Fin m → Prop :=
  fun j => j.val < i.val ∧ a j

def prompt {n : ℕ} (x : El X n) (a : Tape p n) (i : Ix p n) : El (Ask X p) n :=
  (x,i,cut a i)

def step {m : ℕ} (f : Fin m → (Fin m → Prop) → Prop)
    (i : Fin m) (a : Fin m → Prop) (j : Fin m) : Prop :=
  @ite Prop (j = i) (Classical.propDecidable _) (f i a) (a j)

def path {m : ℕ} (f : Fin m → (Fin m → Prop) → Prop) : Fin m → Prop :=
  run (fun _ => False) (step f)

private theorem path_partial {m : ℕ} (f : Fin m → (Fin m → Prop) → Prop)
    (k : ℕ) (hk : k ≤ m) :
    let a := drive (fun _ => False) (step f) k
    (∀ i : Fin m, i.val < k → (a i ↔ f i (cut a i))) ∧
    (∀ i : Fin m, k ≤ i.val → ¬a i) := by
  induction k with
  | zero =>
    refine ⟨fun i hi => ?_, fun _ _ h => h⟩
    omega
  | succ k ih =>
    let i : Fin m := ⟨k,hk⟩
    let a := drive (fun _ => False) (step f) k
    let b := step f i a
    have prev := ih (Nat.le_of_succ_le hk)
    have same (j : Fin m) (h : j ≠ i) : b j = a j := by simp [b,step,h]
    have eq (j : Fin m) (h : j.val ≤ k) : cut b j = cut a j := by
      funext u
      by_cases hu : u.val < j.val
      · have ne : u ≠ i := by intro e; subst u; exact Nat.not_lt.mpr h hu
        simp [cut,hu,same _ ne]
      · simp [cut,hu]
    have last : cut a i = a := by
      funext j
      by_cases hj : j.val < k
      · exact propext (and_iff_right hj)
      · have hw : ¬ a j := prev.2 j (Nat.le_of_not_gt hj)
        simp [cut,hw]
    rw [drive, dite_eq_left (show k < m from hk)]
    change (∀ j : Fin m, j.val < k+1 → (b j ↔ f j (cut b j))) ∧
      (∀ j : Fin m, k+1 ≤ j.val → ¬b j)
    constructor
    · intro j hj
      rw [eq j (Nat.le_of_lt_succ hj)]
      by_cases h : j = i
      · subst j
        rw [last]
        simp [b,step]
      · rw [same _ h]
        apply prev.1
        have : j.val ≠ k := fun e => h (Fin.ext e)
        omega
    · intro j hj
      have ne : j ≠ i := fun e => by subst j; simp [i] at hj; omega
      rw [same _ ne]
      exact prev.2 j (by omega)

theorem path_eq {m : ℕ} (f : Fin m → (Fin m → Prop) → Prop) (i : Fin m) :
    path f i ↔ f i (cut (path f) i) := (path_partial f m le_rfl).1 i i.isLt

def answers (F : Lang (Ask X p)) : Map X (bits p) :=
  fun n x => path (m := p.val n) (fun i a => F n (x,i,a))

theorem answers_eq (F : Lang (Ask X p)) (n) (x : El X n) (i : Ix p n) :
    answers F n x i ↔ F n (prompt x (answers F n x) i) :=
  path_eq (fun i a => F n (x,i,a)) i

theorem Poly.answers {F : Lang (Ask X p)} (h : P A (Ask X p) F) :
    Poly A X (bits p) (answers F) := by
  let U := Ask X p
  let f : Map (U ⊗ₛ .idx p) .bit := fun n t => step (fun i a => F n (t.1.1,i,a))
    t.1.2.1 t.1.2.2 t.2
  have h0 : P A (U ⊗ₛ .idx p) f := by
    exact .branch (.eq (.snd .arg) (.fst (.snd (.fst .arg)))) h.lift
      (.get (.snd (.snd (.fst .arg))) (.snd .arg))
  have h1 : Poly A X (bits p) (fun _ _ _ => False) := .vec (.lit False)
  exact .loop h1 (.vec h0)

theorem Poly.cut {u : Map X (bits p)} {v : Map X (.idx p)}
    (hu : Poly A X (bits p) u) (hv : Poly A X (.idx p) v) :
    Poly A X (bits p) (fun n t => cut (u n t) (v n t)) :=
  .vec (.both (.lt (.snd .arg) hv.lift) (.get hu.lift (.snd .arg)))

theorem Poly.prompt {u : Map Z X} {v : Map Z (bits p)} {i : Map Z (.idx p)}
    (hu : Poly A Z X u) (hv : Poly A Z (bits p) v) (hi : Poly A Z (.idx p) i) :
    Poly A Z (Ask X p) (fun n t => prompt (u n t) (v n t) (i n t)) :=
  .pair hu (.pair hi (hv.cut hi))

/-- Each NP test may use an ordinary fixed polynomial row of bits. -/
theorem NP.bits {K : Lang X} (h : NP A X K) :
    ∃ q, ∃ v : Lang (X ⊗ₛ OneQuery.bits q), P A (X ⊗ₛ OneQuery.bits q) v ∧ K = project v := by
  obtain ⟨Y,t,ht,rfl⟩ := h
  refine ⟨Y.width, _, ht.comp (.pair (.fst .arg) (.decode Y (.snd .arg))), ?_⟩
  funext n x
  apply propext
  exact ⟨fun ⟨w,e⟩ => ⟨pack Y n w, by simpa using e⟩, fun ⟨_,e⟩ => ⟨_,e⟩⟩

/-- Ask whether the prefix can be extended with the current bit set. -/
def extend (v : Lang (X ⊗ₛ bits p)) : Lang (Ask X p) := fun n t =>
  ∃ w : Tape p n, v n (t.1,w) ∧ w t.2.1 ∧ cut w t.2.1 = cut t.2.2 t.2.1

theorem Poly.extend {v : Lang (X ⊗ₛ bits p)} (h : P A (X ⊗ₛ bits p) v) :
    NP A (Ask X p) (extend v) := by
  let Y := Ask X p ⊗ₛ bits p
  have a : Poly A Y (.idx p) (fun _ t => t.1.2.1) := .fst (.snd (.fst .arg))
  have b : Poly A Y (bits p) (fun _ t => t.2) := .snd .arg
  have c : Poly A Y (bits p) (fun _ t => t.1.2.2) := .snd (.snd (.fst .arg))
  exact ⟨bits p, _, .both (h.comp (.pair (.fst (.fst .arg)) b))
    (.both (.get b a) (.eq (b.cut a) (c.cut a))), rfl⟩

theorem cut_agree {m : ℕ} {a b : Fin m → Prop} {i : Fin m} :
    cut a i = cut b i ↔ ∀ j : Fin m, j.val < i.val → a j = b j := by
  constructor
  · intro h j hj
    simpa [cut,hj] using congrFun h j
  · intro h
    funext j
    by_cases e : j.val < i.val
    · simp [cut,e,h j e]
    · simp [cut,e]

@[simp] theorem cut_cut {m : ℕ} (a : Fin m → Prop) (i : Fin m) :
    cut (cut a i) i = cut a i := cut_agree.mpr fun _ hj => by simp [cut,hj]

theorem recover {v : Lang (X ⊗ₛ bits p)} {n} {x : El X n} {a : Tape p n}
    (h : project v n x) (e : ∀ i : Ix p n, a i ↔ extend v n (prompt x a i)) :
    v n (x,a) := by
  have inv (k : ℕ) (hk : k ≤ p.val n) :
      ∃ w : Tape p n, v n (x,w) ∧ ∀ j : Ix p n, j.val < k → w j = a j := by
    induction k with
    | zero =>
      obtain ⟨w,hw⟩ := h
      exact ⟨w,hw,fun j hj => by omega⟩
    | succ k ih =>
      let i : Ix p n := ⟨k,hk⟩
      have he : a i ↔ ∃ w : Tape p n, v n (x,w) ∧ w i ∧
          ∀ j : Ix p n, j.val < i.val → w j = a j := by
        have u := e i
        simp only [extend,prompt,cut_cut] at u
        simpa only [cut_agree] using u
      have ne (j : Ix p n) (hj : j.val < k+1) (hj' : j ≠ i) : j.val < k := by
        have : j.val ≠ k := fun ej => hj' (Fin.ext ej)
        omega
      by_cases b : a i
      · obtain ⟨w,t,u,r⟩ := he.mp b
        refine ⟨w,t,fun j hj => ?_⟩
        by_cases z : j = i
        · subst j; exact propext (iff_of_true u b)
        · exact r j (ne j hj z)
      · obtain ⟨w,t,r⟩ := ih (Nat.le_of_succ_le hk)
        have u : ¬w i := fun d => b (he.mpr ⟨w,t,d,r⟩)
        refine ⟨w,t,fun j hj => ?_⟩
        by_cases z : j = i
        · subst j; exact propext (iff_of_false u b)
        · exact r j (ne j hj z)
  obtain ⟨w,t,u⟩ := inv _ le_rfl
  rw [← show w = a from funext fun i => u i i.isLt]
  exact t

end
end TruthMines.Results.OneQuery
