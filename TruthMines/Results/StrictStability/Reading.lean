module

public import TruthMines.Results.StrictStability.Probes
public import TruthMines.Results.StrictStability.Folding

/-!
Finite-precision semantics for a word at a specified displacement from
the singularity. An interval beginning at offset x reads at x+1,x+2,…
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def Sees (n : ℕ) (b : ℕ → Bool) (x : Z) (a : Bool) :=
  ∀ ⦃j : ℕ⦄, j < n → ∀ ⦃e⦄, Dir j e x → a = (b j ^^ e)

def Spells (n : ℕ) (b : ℕ → Bool) : Z → Word → Prop
  | _, [] => True
  | x, a::w => Sees n b (x+1) a ∧ Spells n b (x+1) w

def Legal (n : ℕ) (w : Word) := ∃ x b, Spells n b x w

variable {n : ℕ} {b : ℕ → Bool} {x : Z} {v w : Word} {a e : Bool}

theorem spells_append (n : ℕ) (b : ℕ → Bool) (x : Z) (v w : Word) :
    Spells n b x (v++w) ↔ Spells n b x v ∧ Spells n b (x+v.length) w := by
  induction v generalizing x with
  | nil => simp [Spells]
  | cons a v ih =>
    rw [List.cons_append,Spells,ih,Spells,and_assoc,List.length_cons,Nat.cast_succ]
    rw [show x+1+v.length = x+(v.length+1) by ring]

theorem Legal.sub (h : Legal n (v++w)) : Legal n v ∧ Legal n w := by
  obtain ⟨x,b,h⟩ := h
  obtain ⟨h₁,h₂⟩ := (spells_append _ _ _ _ _).mp h
  exact ⟨⟨_,_,h₁⟩,⟨_,_,h₂⟩⟩

theorem legal_nil (n : ℕ) : Legal n [] := ⟨0,fun _ => false,trivial⟩

theorem legal_zero (w : Word) : Legal 0 w := by
  have he (v : Word) (x : Z) : Spells 0 (fun _ => false) x v := by
    induction v generalizing x with
    | nil => trivial
    | cons a t ih => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,ih _⟩
  exact ⟨0,_,he w 0⟩

theorem shift_parity (x : Z) : (∃ y, x = 2*y) ∨ ∃ y, x+1 = 2*y := by
  obtain ⟨y,hy⟩ := Near.appr 1 x
  have hh := x.appr_lt 1
  norm_num at hy hh
  generalize he : x.appr 1 = k at hy hh
  interval_cases k
  · left; exact ⟨y,by simpa using hy⟩
  right
  exact ⟨y+1,by push_cast at hy; linear_combination hy⟩

theorem odd_dir (x : Z) : ∃ e, Dir 0 e (2*x+1) := by
  rcases shift_parity x with ⟨t,ht⟩|⟨t,ht⟩
  · exact ⟨false,t,by simp; linear_combination 2*ht⟩
  · exact ⟨true,t,by simp; linear_combination 2*ht⟩

theorem odd_next (h : Dir 0 e (2*x+1)) : Dir 0 (!e) (2*(x+1)+1) := by
  obtain ⟨t,ht⟩ := h.form
  cases e
  · exact ⟨t+1,by simp at ht ⊢; linear_combination ht⟩
  exact ⟨t,by simp at ht ⊢; linear_combination ht⟩

theorem sees_double : Sees (n+1) b (2*x) a ↔ Sees n (fun j => b (j+1)) x a := by
  constructor
  · intro h j hj e he
    apply h (show j+1 < n+1 by omega)
    obtain ⟨t,ht⟩ := he.form
    rw [ht,show (2:Z) * (2^j * (sgn e + 4*t)) = 2^(j+1) * (sgn e + 4*t) by ring]
    exact Dir.of_form _ _ _
  · intro h j hj e he
    cases j with
    | zero =>
      exact (he.strict (Near.zero.mpr (by simp))).elim
    | succ j =>
      apply h (show j < n by omega)
      obtain ⟨t,ht⟩ := he.form
      rw [pow_succ',mul_assoc] at ht
      rw [mul_left_cancel₀ (by norm_num : (2:Z) ≠ 0) ht]
      exact Dir.of_form _ _ _

theorem sees_odd (h : Dir 0 e (2*x+1)) :
    Sees (n+1) b (2*x+1) a ↔ a = (b 0 ^^ e) := by
  refine ⟨fun hh => hh (Nat.succ_pos _) h,?_⟩
  intro hh j _ f hf
  obtain ⟨rfl,rfl⟩ := h.unique hf
  exact hh

theorem spells_pad (h : Dir 0 e (2*x+1)) (ha : a = (b 0 ^^ e))
    (v : Word) (hv : Spells n (fun j => b (j+1)) x v) :
    Spells (n+1) b (2*x) (pad a v) := by
  induction v generalizing x a e with
  | nil => trivial
  | cons i v ih =>
    rw [pad,Spells,Spells,show (2:Z)*x+1+1 = 2*(x+1) by ring,sees_double]
    exact ⟨(sees_odd h).mpr ha,hv.1,ih (odd_next h) (by simp [ha]) hv.2⟩

theorem Legal.pad (h : Legal n v) (a : Bool) : Legal (n+1) (pad a v) := by
  obtain ⟨x,b,h⟩ := h
  obtain ⟨e,he⟩ := odd_dir x
  let c : ℕ → Bool := fun i => match i with
    | 0 => a ^^ e
    | j+1 => b j
  exact ⟨2*x,c,spells_pad he (b := c) (by simp [c]) v h⟩

theorem spells_unpad (h : Dir 0 e (2*x+1)) (ha : a = (b 0 ^^ e))
    (w : Word) (hw : Even w.length) (hh : Spells (n+1) b (2*x) w) :
    ∃ v, w = pad a v ∧ Spells n (fun j => b (j+1)) x v := by
  induction w using blocks.induct generalizing x a e with
  | case1 i j w ih =>
    rw [Spells,Spells,show (2:Z)*x+1+1 = 2*(x+1) by ring,sees_double] at hh
    have hi := ((sees_odd h).mp hh.1).trans ha.symm
    obtain ⟨v,hv,ht⟩ := ih (x := x+1) (a := !a) (odd_next h) (by simp [ha])
      (by simpa [Nat.even_add_one] using hw) hh.2.2
    exact ⟨j::v,by rw [pad,hi,hv],hh.2.1,ht⟩
  | case2 w hn =>
    match w with
    | [] => exact ⟨[],rfl,trivial⟩
    | [a] => simp at hw
    | i::j::w => exact (hn i j w rfl).elim

end TruthMines.Results.StrictStability
