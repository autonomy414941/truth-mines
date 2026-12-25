module

public import TruthMines.Results.StrictStability.ManyWires

/-! Completing a path to packets. Every unobserved letter can be filled
from its wire's clock. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def segment {S : Type} (f : ℕ → S) : ℕ → List S
  | 0 => []
  | n+1 => segment f n ++ [f (n+1)]

@[simp] theorem segment_length {S : Type} (f : ℕ → S) (n : ℕ) :
    (segment f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [segment,ih]

theorem fill (b : ℕ → Bool) (x : Z) (n : ℕ) :
    ∃ w : List.Vector Bool n, ∀ k, Spells k b x w.val := by
  induction n generalizing x with
  | zero => exact ⟨⟨[],rfl⟩,fun _ => trivial⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := Clock.At.exists ⟨0,b⟩ (x+1)
    obtain ⟨w,hw⟩ := ih (x+1)
    refine ⟨⟨a::w.val,by simp [w.property]⟩,fun k => ⟨?_,hw k⟩⟩
    exact fun _ _ _ h => ha (by simpa using h)

variable {E I U : Type} {D : Device E I} {M r : ℕ} {e : ℕ → E}

theorem segment_time (p : ℕ → Packet D) (i : I) (n : ℕ) :
    (tape D (segment p n) i).length = time (fun t => D.speed (p t).1 i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [time,segment,ih]

theorem finish_segment (p : ℕ → Packet D) (d : Bool) (n : ℕ) :
    finish D d (segment p (n+1)) = D.dst (p (n+1)).1 := by
  rw [segment,finish_append]
  rfl

theorem Path.play (h : Path D M r e) (p : ℕ → Packet D) (hp : ∀ t, (p t).1 = e t)
    (n : ℕ) : Walk D M r (D.src (e 1)) (segment p n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [segment,walk_append,segment_length,Walk,Walk,hp]
    refine ⟨ih,⟨?_,?_⟩,trivial⟩
    · cases n with
      | zero => rfl
      | succ n => rw [finish_segment,hp]; exact h.glue _ (by omega)
    rw [Nat.add_assoc]
    exact h.edge _ (by omega)

theorem Path.packets (h : Path D M r e) :
    ∃ p : ℕ → Packet D, (∀ t, (p t).1 = e t) ∧ ∀ n i k, Legal k (tape D (segment p n) i) := by
  choose A ha using h.clocks
  let x := fun i n => coord (fun t => D.speed (e t) i) n - (A i).origin
  choose f hf using fun t i => fill (A i).bit (x i (t-1)) (D.speed (e t) i - 1)
  let p := fun t => (⟨e t,f t⟩ : Packet D)
  refine ⟨p,fun _ => rfl,fun n i k => ⟨x i 0,(A i).bit,?_⟩⟩
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [segment,tape_append,spells_append,segment_time]
    refine ⟨ih,?_⟩
    have he : x i 0 + (time (fun t => D.speed (p t).1 i) n:Z) = x i n := by
      unfold x
      rw [coord_zero]
      unfold coord p
      abel
    rw [he,tape_cons,tape_nil,List.append_nil,portion,spells_append]
    refine ⟨hf (n+1) i k,?_,trivial⟩
    intro j _ b hb
    refine ha i (n+1) (by omega) (j := j) (e := b) ?_
    rw [coord_succ]
    have hn : ((p (n+1)).2 i).val.length + 1 = D.speed (e (n+1)) i := by
      rw [((p (n+1)).2 i).property]
      change D.speed (e (n+1)) i - 1 + 1 = _
      have := D.positive (e (n+1)) i
      omega
    rw [←hn,Nat.cast_succ]
    convert hb using 1
    unfold x
    abel

variable [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

theorem runs_not_decay (A : ClockMatrix U) (hm : 0 < M) (h : D.Runs M) :
    ¬ Decays (switches D A M) := by
  obtain ⟨r,e,h⟩ := h
  obtain ⟨p,hp,hl⟩ := h.packets
  intro hd
  obtain ⟨N,hN⟩ := hd (threshold I A) (Real.exp_pos _)
  have hn : segment p (N+1) ≠ [] := List.length_pos_iff.mp (by simp)
  obtain ⟨x,y,hxy⟩ := payload_witness D A _ hn (hl _)
  obtain ⟨i,j,hij⟩ := entry_of_walk D A M hm _ _ _ (h.play p hp (N+1)) x y
  have hh := hN (segment p (N+1)) (by simp) i j
  rw [hij] at hh
  exact hh.not_ge hxy

end TruthMines.Results.StrictStability
