import TruthMines.ParityPolicy.Prune

/-!
A deterministic vanishing test on the binary residue space. At each
length store a spanning set of reachable states, with a polynomial word
lifting each state. Bilinearity lets us extend only these representatives
by the letters of one basis.
-/

open Matrix Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι]

def extendWords (S : Submodule Bit (Vec ι)) [Module.Finite Bit S] (xs : List (Word ι)) :=
  (alphabet S).flatMap fun u => xs.map (u :: ·)

omit [Fintype ι] [DecidableEq ι] in
theorem extend_size (S : Submodule Bit (Vec ι)) [Module.Finite Bit S] (xs : List (Word ι)) :
    (extendWords S xs).length = (alphabet S).length * xs.length := by
  unfold extendWords
  induction alphabet S with
  | nil => simp
  | cons u us ih => simp [ih, add_mul, add_comm]

namespace Tables

variable (T : Tables ι J τ) (S : Submodule Bit (Vec ι)) [Module.Finite Bit S]

def frontier : ℕ → List (Word ι)
  | 0 => [[]]
  | m+1 => prune T.state (extendWords S (frontier m))

theorem frontier_spec {l : Word ι} {m : ℕ} (h : l ∈ T.frontier S m) :
    l.length = m ∧ ∀ u ∈ l, u ∈ S := by
  induction m generalizing l with
  | zero =>
    simp [frontier] at h
    simp [h]
  | succ m ih =>
    rw [frontier] at h
    obtain ⟨u,hu,hl⟩ := List.mem_flatMap.mp (prune_mem h)
    obtain ⟨l,hl',rfl⟩ := List.mem_map.mp hl
    obtain ⟨he,hk⟩ := ih hl'
    have hu' : u ∈ S := by
      rw [← alphabet_span S]
      exact gen_mem id hu
    exact ⟨by simp [he],fun v hv => (List.mem_cons.mp hv).elim
      (fun hv => hv.symm ▸ hu') (hk v)⟩

private theorem next_span {u : Vec ι} {l : Word ι} {xs : List (Word ι)}
    (hu : u ∈ S) (hl : T.state l ∈ generated T.state xs) :
    T.state (u::l) ∈ generated T.state (extendWords S xs) := by
  let U := generated T.state (extendWords S xs)
  have he : generated id (alphabet S) ≤ U.comap (T.direction (T.state l)) := by
    apply gen_le
    intro v hv
    have hm : generated T.state xs ≤ U.comap (T.transition v) := by
      apply gen_le
      intro w hw
      change T.state (v :: w) ∈ U
      exact gen_mem _ (List.mem_flatMap.mpr ⟨_,hv,List.mem_map.mpr ⟨_,hw,rfl⟩⟩)
    exact hm hl
  rw [alphabet_span] at he
  exact he hu

theorem frontier_span {l : Word ι} (h : ∀ u ∈ l, u ∈ S) :
    T.state l ∈ generated T.state (T.frontier S l.length) := by
  induction l with
  | nil => exact gen_mem _ List.mem_cons_self
  | cons u l ih =>
    rw [List.length_cons,frontier]
    exact prune_span _ _ (next_span T S (h u List.mem_cons_self)
      (ih fun v hv => h v (List.mem_cons_of_mem u hv)))

variable [Fintype J] [Fintype τ] [DecidableEq τ]

def width (J τ : Type) [Fintype J] [Fintype τ] :=
  Fintype.card J * 2 ^ Fintype.card τ

theorem frontier_length (m : ℕ) :
    (T.frontier S m).length ≤ width J τ + 1 := by
  cases m with
  | zero => simp [frontier]
  | succ m =>
    rw [frontier]
    refine (prune_length _ _).trans ?_
    rw [finrank_pi,Fintype.card_prod,Fintype.card_fun,show Fintype.card Bit = 2 from ZMod.card 2]
    exact Nat.le_succ _

theorem candidate_bound (A : Matrix ι ι Poly) (e m : ℕ) :
    (extendWords (solutions A e) (T.frontier (solutions A e) m)).length ≤
      Fintype.card ι * e * (width J τ + 1) := by
  rw [extend_size]
  exact Nat.mul_le_mul (alphabet_size _ _) (frontier_length _ _ _)

end Tables

end

end TruthMines.ParityPolicy
