module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-!
# Perfect exchanges and public branching

Everything here compiles to the fixed-length feedback tree for
Blackwell's binary multiplying channel. Local data can be retained
across stages. A public word can select the continuation protocol.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

open scoped Classical

variable {A B C D X Y : Type} {k l m n : ℕ}

/-- Exact mutual exchange of two private messages from the same alphabet. -/
def Exact (A : Type) (n : ℕ) :=
  Talk n (fun _ b : A ↦ b) (fun a _ : A ↦ a)

/-- Exact mutual exchange on all pairs satisfying a promise. -/
def On (E : A → A → Prop) (n : ℕ) :=
  ∃ f g : A → A → A, Talk n f g ∧ ∀ a b, E a b → f a b = b ∧ g a b = a

theorem Exact.of_on (h : On (fun _ _ : A ↦ True) n) : Exact A n := by
  obtain ⟨f,g,ht,he⟩ := h
  have hf : f = fun _ b ↦ b := funext fun a ↦ funext fun b ↦ (he a b trivial).1
  have hg : g = fun a _ ↦ a := funext fun a ↦ funext fun b ↦ (he a b trivial).2
  rwa [hf,hg] at ht

theorem Exact.copy (h : Exact A k) (p : X → A) (q : Y → A) :
    Talk k (fun x y ↦ (x,q y)) (fun x y ↦ (y,p x)) :=
  (Talk.pre h p q).post Prod.mk Prod.mk

theorem Exact.repeat (h : Exact A k) (n : ℕ) : Exact (Word A n) (n*k) := by
  induction n with
  | zero =>
    rw [zero_mul]
    unfold Exact
    convert Talk.done (id : Word A 0 → _) (id : Word A 0 → _) using 1
  | succ n ih =>
    let f := fun a : Word A (n+1) ↦ Fin.tail (α := fun _ ↦ A) a
    have hh := (Talk.pre ih f f).parallel
      (Talk.pre h (fun a : Word A (n+1) ↦ a 0) (fun a : Word A (n+1) ↦ a 0))
    let join := fun z : Word A n × A ↦ Fin.cons (α := fun _ ↦ A) z.2 z.1
    rw [Nat.succ_mul]
    simpa only [Exact,join,f,Fin.cons_self_tail] using hh.post (fun _ ↦ join) (fun _ ↦ join)

theorem Exact.relabel [Nonempty B] (h : Exact A n) (u : B ↪ A) : Exact B n := by
  let v := Function.invFun u
  have hv : ∀ b, v (u b) = b := Function.leftInverse_invFun u.injective
  simpa only [Exact,hv] using (Talk.pre h u u).post (fun _ ↦ v) (fun _ ↦ v)

theorem Exact.bits (n : ℕ) : Exact (Word Bool n) (2*n) := by
  let yes := fun _ : Word Bool n ↦ fun _ : Fin n ↦ true
  have hh := (talk_word n id yes).parallel (talk_word n yes id)
  rw [two_mul]
  simpa [Exact,yes] using hh.post (fun _ z ↦ z.2) (fun _ z ↦ z.1)

theorem Exact.small [Fintype A] [Nonempty A] (h : Fintype.card A ≤ 2^n) : Exact A (2*n) := by
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Word Bool n)
    (by simpa [Word] using h)
  exact (Exact.bits n).relabel u

/-- Pad an adaptive protocol with unused channel uses. -/
theorem Talk.extend {f : A → B → C} {g : A → B → D} (h : Talk k f g) (hk : k ≤ n) :
    Talk n f g := by
  induction hk with
  | refl => exact h
  | step _ ih => exact .send (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ f) (fun _ ↦ g) (fun _ ↦ ih)

theorem On.mono {E : A → A → Prop} (h : On E k) (hk : k ≤ n) : On E n := by
  obtain ⟨f,g,ht,he⟩ := h
  exact ⟨f,g,Talk.extend ht hk,he⟩

/-- A vacuous promise can be met in any fixed number of channel uses. -/
theorem On.empty {E : A → A → Prop} (h : ∀ a b, ¬ E a b) : On E n :=
  ⟨_,_,Talk.extend (Talk.done (id : A → _) id) (Nat.zero_le _),fun a b he ↦ (h a b he).elim⟩

/-- Announce a public binary AND word and select a fixed-length continuation. -/
theorem Talk.cascade (u v : A → Word Bool n) (f g : Word Bool n → A → A → B)
    (h : ∀ w, Talk k (f w) (g w)) :
    Talk (n+k) (fun a b ↦ f (fun i ↦ u a i && v b i) a b) (fun a b ↦ g (fun i ↦ u a i && v b i) a b) := by
  induction n with
  | zero =>
    rw [zero_add]
    let w : Word Bool 0 := Fin.elim0
    simp only [show ∀ a b, (fun i ↦ u a i && v b i) = w from fun _ _ ↦ Subsingleton.elim ..]
    exact h w
  | succ n ih =>
    let w (s : Bool) (a b : A) := Fin.cons (α := fun _ ↦ Bool) s
      (fun i : Fin n ↦ u a i.succ && v b i.succ)
    have ht (s : Bool) :
        Talk (n+k) (fun a b ↦ f (w s a b) a b) (fun a b ↦ g (w s a b) a b) :=
      ih (fun a i ↦ u a i.succ) (fun b i ↦ v b i.succ)
        (fun z ↦ f (Fin.cons (α := fun _ ↦ Bool) s z))
        (fun z ↦ g (Fin.cons (α := fun _ ↦ Bool) s z)) (fun _ ↦ h _)
    have he (a b : A) : w (u a 0 && v b 0) a b = (fun i ↦ u a i && v b i) := by
      funext i
      cases i using Fin.cases <;> simp [w]
    rw [Nat.succ_add]
    simpa only [he] using Talk.send (fun a ↦ u a 0) (fun b ↦ v b 0)
      (fun s a b ↦ f (w s a b) a b) (fun s a b ↦ g (w s a b) a b) ht

end TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
