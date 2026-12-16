module

public import TruthMines.SwapWait.Initial

/-!
# Wait-free k-set agreement requires at most 2k participants

The objects support only Swap. There is no restriction on the
number of addresses. The result uses the bounded execution form
of deterministic wait-freedom on a finite input alphabet.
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

variable [Fintype D] [LinearOrder D]

theorem lower (hs : M.Safe k) (live : M.Bounded) (many : k < Fintype.card D) :
    Fintype.card P ≤ 2*k := by
  classical
  by_contra! big
  obtain ⟨Y,G,f,g,h⟩ := terminal (sound M) big live
  let ok (B : Box P D) := Box.full B ∧ Box.dim B ≤ k
  let out (B : Box P D) (O : Finset D) :=
    if ok B then f B (fun y => label G M y O) else 0
  have supp {B : Box P D} {O : Finset D} (ne : out B O ≠ 0) :
      Box.full B ∧ O.card ≤ k ∧ ∀ d ∈ O, ∃ i, d ∈ B i := by
    have hb : ok B := by by_contra v; simp [out,v] at ne
    rw [show out B O = _ from ite_eq_left hb] at ne
    obtain ⟨y,⟨hy,_,ref,hd⟩,hne⟩ := witness (h B hb.1 hb.2).1 ne
    obtain ⟨a,ha,all⟩ := joint g hy hd hne
    obtain ⟨_,⟨u,hu,rfl⟩,eq⟩ := ref a ha
    obtain ⟨card,valid⟩ := hs a ((g y hy).2.1 a ha) O all
    refine ⟨hb.1,card,fun d hd' => ?_⟩
    obtain ⟨i,hi⟩ := valid d hd'
    rw [← eq] at hi
    exact ⟨i,hi ▸ hu i⟩
  apply many.not_ge
  apply SetAgreement.BoxLabeling.bound (g := out)
  refine ⟨supp,?_⟩
  intro B R full size
  have hb : ok B := ⟨full,size⟩
  obtain ⟨sub,bd,augEq⟩ := h B full size
  have eq : out B = fun O => f B (fun y => label G M y O) := by
    funext O; exact ite_eq_left hb
  have unit : f B (fun y => unitTerm (G.dim y) R) = unitTerm (Box.dim B) R := by
    by_cases hr : R = ∅
    · subst R
      have he (d : ℕ) : unitTerm d (∅ : Finset D) = aug d := by simp [unitTerm,aug]
      simp only [he]
      exact augEq
    simp only [unitTerm,hr,and_false,ite_false]
    exact congrFun (sub.vanish (F := fun _ => (0 : Ch Y)) (fun _ _ => rfl)) (fun _ => 0)
  rw [eq,read_bd (M := M) (F := G) (sub.mono (fun _ a => ⟨a.1,a.2.2.2⟩)) R,
    unit,bd,← Box.to_boxFaces (fun C => out C R) (fun _ e => (supp e).1)]
  refine congrArg (unitTerm (Box.dim B) R + ·) ?_
  simp only [boxes,sum_bind,pt_bind,sum_eval]
  refine sum_congr rfl fun a ha => ?_
  have dim := Box.dim_cut ha
  have ok' : ok (Box.cut B a) := ⟨Box.full.cut full ha,by omega⟩
  exact (ite_eq_left ok').symm

end TruthMines.SwapWait
