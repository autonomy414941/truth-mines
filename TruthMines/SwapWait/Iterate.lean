module

public import TruthMines.SwapWait.Walk

/-!
# Transport into the terminal part of the execution complex
-/

@[expose] public section

namespace TruthMines.SwapWait

open Finset Function
open SetAgreement (Box Chain unitTerm boundary)
open SetAgreement.Space (Ch On pt bind twice cancel cancel_left cancel_right
  pt_bind add_bind zero_bind sum_bind sum_eval bind_bind)

variable {X Y Z : Type}

variable {P A S D W : Type} [Fintype P] [DecidableEq P] [DecidableEq A]
  {k : ℕ}

variable {M : Protocol P A S D W} {i j : P} {U T : View P A S D W}
  {F : Frame X (History P A S D W)} {x : X}

abbrev Property (P A S D W : Type) := View P A S D W → Prop

def Refines (T U : View P A S D W) := ∀ y ∈ T, ∃ x ∈ U, x.input = y.input

def Attain (F : Frame X (History P A S D W)) (M : Protocol P A S D W)
    (k : ℕ) (Q : Property P A S D W) : Prop :=
  ∃ (Y : Type) (G : Frame Y (History P A S D W)) (f : X → Ch Y), Sound G M ∧
    ∀ x, F.good x → F.dim x ≤ k →
      On (fun y => G.good y ∧ G.dim y = F.dim x ∧ Refines (G.view y) (F.view x) ∧
        Q (G.view y)) (f x) ∧
      bind (f x) G.bd = bind (F.bd x) f ∧
      f x (fun y => aug (G.dim y)) = aug (F.dim x)

variable {Q R : Property P A S D W}

omit [Fintype P] in
theorem Attain.mono (h : Attain F M k Q)
    (e : ∀ U : View P A S D W, U.Nonempty → Sparse U (2*k) → (∀ a ∈ U, M.Reach a) → Q U → R U) :
    Attain F M k R := by
  obtain ⟨Y,G,f,g,h⟩ := h
  refine ⟨Y,G,f,g,fun x hx d => ⟨(h x hx d).1.mono ?_,(h x hx d).2⟩⟩
  rintro y ⟨hy,eq,sub,q⟩
  obtain ⟨ne,r,I,J,b,j,l⟩ := g y hy
  exact ⟨hy,eq,sub,e _ ne ⟨I,J,by omega,j,l⟩ r q⟩

omit [Fintype P] in
theorem Attain.advance (h : Attain F M k Q) (i : P)
    (e : ∀ U T, Pass M i U T → Q U → R T) : Attain F M k R := by
  obtain ⟨Y,G,f,g,h⟩ := h
  let L := extend G M i
  let p := G.move (Go M i)
  refine ⟨Layer Y,L,fun x => bind (f x) p,g.extend i,?_⟩
  intro x hx d
  obtain ⟨hs,hb,ha⟩ := h x hx d
  refine ⟨hs.subst ?_,?_,?_⟩
  · rintro y ⟨hy,dim,sub,q⟩
    refine (G.support _ (stable M i) hy).mono ?_
    intro z hz
    obtain ⟨ok,eq⟩ := G.checked _ hy hz
    have mv := pass hz
    refine ⟨ok,eq.trans dim,?_,e _ _ mv q⟩
    intro b hb'
    obtain ⟨a,ma,rfl|⟨_,rfl⟩⟩ := mv b hb'
    · rw [M.input]; exact sub a ma
    exact sub _ ma
  · rw [bind_bind]
    refine Eq.trans (hs.cong (G := fun y => bind (G.bd y) p)
      fun _ hy => G.commute _ hy.1) ?_
    rw [← bind_bind,hb]; rfl
  change f x (fun y => G.move (Go M i) y (fun z => aug (G.degree z))) = _
  refine Eq.trans ?_ ha
  have congrTest {Z : Type} {B : Z → Prop} {c : Ch Z} (onC : On B c)
      (u v : Z → ZMod 2) (eq : ∀ z, B z → u z = v z) : c u = c v := by
    induction onC with
    | zero => rfl
    | atom hz => exact eq _ hz
    | add _ _ u v => exact congrArg₂ (· + ·) u v
  exact congrTest hs _ _ (fun y hy => G.aug_move _ hy.1)

def Pending (M : Protocol P A S D W) (t : ℕ) (w : List P) (U : View P A S D W) :=
  Done M U ∨ Late U (t+1) ∨ (Late U t ∧ ∃ i ∈ w, Go M i U)

omit [Fintype P] in
theorem finish {t : ℕ} (w : List P) (h : Attain F M k (Pending M t w)) :
    Attain F M k (fun U => Done M U ∨ Late U (t+1)) := by
  induction w with
  | nil => exact h.mono (fun _ _ _ _ he => by simpa [Pending] using he)
  | cons i w ih =>
    apply ih
    refine h.advance i ?_
    rintro U T mv (hd|late|⟨late,j,hj,g⟩)
    · exact .inl (mv.done hd)
    · exact .inr (.inl (mv.late late))
    by_cases e : j = i
    · subst j; exact .inr (.inl (mv.gain late g))
    exact .inr (.inr ⟨mv.late late,j,(List.mem_cons.mp hj).resolve_left e,mv.away e g⟩)

theorem terminal (h : Sound F M) (size : 2*k < Fintype.card P) (bound : M.Bounded) :
    Attain F M k (Done M) := by
  have repeatPass (t : ℕ) : Attain F M k (fun U => Done M U ∨ Late U t) := by
    induction t with
    | zero =>
      exact ⟨X,F,pt,h,fun x hx _ => ⟨.atom ⟨hx,rfl,fun y hy => ⟨y,hy,rfl⟩,
        .inr (fun _ _ => Nat.zero_le _)⟩,rfl,rfl⟩⟩
    | succ t ih =>
      apply finish univ.toList
      refine ih.mono ?_
      rintro U _ s _ (d|l)
      · exact .inl d
      rcases available (M := M) s size with hd|⟨i,g⟩
      · exact .inl hd
      exact .inr (.inr ⟨l,i,by simp,g⟩)
  obtain ⟨N,hN⟩ := bound
  refine (repeatPass (N+1)).mono ?_
  rintro U ⟨a,ha⟩ _ r (d|l)
  · exact d
  exact ((Nat.not_succ_le_self N) ((l a ha).trans (hN a (r a ha)))).elim

end TruthMines.SwapWait
