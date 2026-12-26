module

public import TruthMines.Results.TwoShot.Traverse

/-!
# One election round and its timing guarantee
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

abbrev All {D : Type} (L : Log P T) (R : Tag P → Prop)
    (x : P → Program P T D) (a b : P → ℕ) (d : P → D) :=
  Batch L Set.univ R x a b d

def From (a b : P → ℕ) (x y : P → P) : Prop :=
  ∀ p, ∃ q, a q ≤ b p ∧ y p = x q

def Aligned (a b : P → ℕ) (l : List P) (y : P → P) : Prop :=
  ∀ e ∈ l, ∀ p, b p ≤ a e → ∃ z, ∀ q, y q = z

def decode (p : P) : Data P T → P
  | .name q => q
  | _ => p

noncomputable def heard (e : P) (B : Board P T) (d : Data P T) : Data P T :=
  if h : ∃ q, q ≠ e ∧ (B (q,.notice e)).2 ≠ .blank then
    (B (h.choose,.notice e)).2 else d

/-- All eligible callers agree. The excluded process adopts their choice
if any has announced it, and otherwise retains its own estimate. -/
noncomputable def exchange (e p x : P) : Program P T P :=
  (choose e (.vote e) (.name x)).bind fun d =>
    (publish p (.notice e) d).bind fun _ =>
      look.bind fun B => .done (decode p (if p = e then heard e B (.name x) else d))

def exchangeTags (e : P) (t : Tag P) : Prop :=
  Only (.vote e) t ∨ (Only (.notice e) t ∨ (False ∨ False))

theorem exchange_cost (e p x : P) : Budget (T := T) (exchangeTags e) 3 0 (exchange e p x) :=
  (vote_cost _ _ _).bind fun _ => (pub_cost _ _ _).bind fun _ =>
    look_cost.bind fun _ => ret_cost _

variable {e : P} {x y : P → P} {u t s : P → ℕ} {d : P → Data P T}

theorem hear_name (post : Posted L Set.univ (.notice e) d t)
    (hs : s e ≤ L.len)
    (vote : Vote Set.univ e (fun p => .name (x p)) d u) :
    (heard e (L.mem (s e)).regs (.name (x e)) = .name (x e) ∧
       ∀ p, p ≠ e → s e ≤ t p) ∨
    ∃ q, q ≠ e ∧ t q < s e ∧ heard e (L.mem (s e)).regs (.name (x e)) = d q := by
  unfold heard
  split
  next h =>
    right
    obtain ⟨he,hq⟩ := h.choose_spec
    refine ⟨h.choose,he,?_⟩
    rw [post _ _ hs] at hq ⊢
    split at hq
    next ht => exact ⟨ht.2,ite_eq_left ht⟩
    next => contradiction
  next h =>
    refine .inl ⟨rfl,?_⟩
    intro p hp
    by_contra! hlt
    obtain ⟨q,_,_,_,hq⟩ := vote.source p trivial hp
    exact h ⟨p,hp,by rw [post _ _ hs,ite_eq_left ⟨trivial,hlt⟩,hq]; simp⟩

theorem exchange_spec {e : P} (hL : Start L)
    (h : All L (exchangeTags e) (fun p => exchange e p (x p)) a b y) :
    From a b x y ∧ Aligned a b [e] y := by
  let : Nonempty (Data P T) := ⟨.blank⟩
  let : Nonempty (Board P T) := ⟨fun _ => (.object,.blank)⟩
  unfold All exchangeTags exchange at h
  obtain ⟨d,k,h₁,h⟩ := h.split (fun _ => (vote_cost _ _ _).uses)
    (fun _ _ => ((pub_cost _ _ _).bind fun _ => look_cost.bind fun _ => ret_cost _).uses)
    (by simp [Only])
  obtain ⟨_,m,h₂,h⟩ := h.split (fun _ => (pub_cost _ _ _).uses)
    (fun _ _ => (look_cost.bind fun _ => ret_cost _).uses) (by simp)
  obtain ⟨B,n,h₃,h⟩ := h.split (fun _ => look_cost.uses)
    (fun _ _ => trivial) (by simp)
  obtain ⟨u,hu,vote⟩ := voting hL h₁
  obtain ⟨t,ht,post⟩ := publishing hL h₂
  obtain ⟨s,hs,hB⟩ := looking h₃
  have H (p : P) : a p ≤ u p ∧ u p < t p ∧ t p < s p ∧ s p < b p := by
    have hu := hu.time p trivial
    have ht := ht.time p trivial
    have hs := hs.time p trivial
    have hb := h.le (p := p) trivial
    omega
  have ret (p : P) : y p =
      decode p (if p = e then heard e (L.mem (s p)).regs (.name (x p)) else d p) := by
    rw [← hB p trivial]
    exact (h.run p trivial).ret.1.symm
  have result (p : P) (hp : p ≠ e) : ∃ q, a q ≤ t p ∧ d p = .name (x q) := by
    obtain ⟨q,_,_,huq,hq⟩ := vote.source p trivial hp
    have hq' := H q
    have hp' := H p
    exact ⟨q,by omega,hq⟩
  rcases hear_name post (hs.len e trivial).le vote with ⟨drop,hno⟩ | ⟨i,hi,lt,take⟩
  · constructor
    · intro p
      by_cases he : p = e
      · subst p
        have h := H e
        exact ⟨e,by omega,by rw [ret,ite_eq_left rfl,drop]; rfl⟩
      · obtain ⟨q,hq,eq⟩ := result p he
        have h := H p
        exact ⟨q,by omega,by rw [ret,ite_eq_right he,eq]; rfl⟩
    · rintro w hw p hp
      have hew : w = e := List.mem_singleton.mp hw
      subst w
      have ha := H e
      have hb := H p
      by_cases he : p = e
      · subst p; omega
      · have := hno p he
        omega
  · obtain ⟨q,hq,eq⟩ := result i hi
    have same (p : P) : y p = x q := by
      by_cases he : p = e
      · subst p; rw [ret,ite_eq_left rfl,take,eq]; rfl
      · rw [ret,ite_eq_right he,vote.same p trivial he i trivial hi,eq]; rfl
    refine ⟨?_,fun _ _ _ _ => ⟨_,same⟩⟩
    intro p
    have hp := H p
    by_cases he : p = e
    · subst p; exact ⟨q,by omega,same e⟩
    obtain ⟨r,hr,er⟩ := result p he
    exact ⟨r,by omega,by rw [ret,ite_eq_right he,er]; rfl⟩

end Wire

end TruthMines.Results.TwoShot
