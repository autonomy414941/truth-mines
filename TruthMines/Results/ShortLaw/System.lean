module

public import TruthMines.Results.ShortLaw.Pins

/-!
# The placement of vertices on the long runs
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

structure Wheels (w : Tape) (n P : ℕ) (A : Finset Span) where
  q : Span → ℕ
  good : ∀ ⦃I⦄, I ∈ A → Run w n P I
  fits : ∀ ⦃I⦄, I ∈ A → Fits P I (q I)

variable {P n i j x k q z : ℕ} {I J : Span} {w : Tape} {A : Finset Span}

namespace Wheels
variable (D : Wheels w n P A)

def v (i : ℕ) : Pin :=
  if h : i ∈ bulk A then
    let I := (mem_biUnion.mp h).choose
    tag w P (D.q I) I i
  else root i

theorem agree (h : I ∈ A) (hi : i ∈ I.pts) : D.v i = tag w P (D.q I) I i := by
  have ha : i ∈ bulk A := mem_biUnion.mpr ⟨I,h,hi⟩
  rw [v,dite_eq_left ha]
  let J := (mem_biUnion.mp ha).choose
  change tag w P (D.q J) J i = _
  obtain ⟨g,hj⟩ : J ∈ A ∧ i ∈ J.pts := (mem_biUnion.mp ha).choose_spec
  by_cases he : I = J
  · rw [he]
  have h1 := (D.good h).overlap (D.good g)
  simp only [Span.mem] at hi hj
  by_cases hb : I.lo + P ≤ J.hi
  · have := mt (h1 hb) he
    rw [(D.fits g).start _ hj.1 (by omega),(D.fits h).finish _ hi.2 (by omega)]
  rw [(D.fits g).finish _ hj.2 (by omega),(D.fits h).start _ hi.1 (by omega)]

theorem clean (h : i ∉ bulk A) : D.v i = root i := by simp [v,h]

theorem ends (hn : 0 < n) : D.v 0 ≠ D.v n := by
  have hl : D.v 0 = root 0 := by
    by_cases h : 0 ∈ bulk A
    · obtain ⟨I,g,hi⟩ := mem_biUnion.mp h
      rw [D.agree g hi]
      exact (D.fits g).start _ (Span.mem.mp hi).1 (by omega)
    exact D.clean h
  have hr : D.v n = root n := by
    by_cases h : n ∈ bulk A
    · obtain ⟨I,g,hi⟩ := mem_biUnion.mp h
      rw [D.agree g hi]
      exact (D.fits g).finish _ (Span.mem.mp hi).2 ((D.good g).1.trans (by omega))
    exact D.clean h
  rw [hl,hr]; simp [root,hn.ne]

theorem fixed {I : Span} (h : I ∈ A) (hi : i ∈ I.pts) (hee : D.v i = root x) :
    x ∈ I.pts ∧ ph I (D.q I) i = ph I (D.q I) x := by
  rw [D.agree h hi] at hee
  have H := D.fits h
  have hl := H.long
  have hs := H.left
  have hr := H.right
  have hu : ph I (D.q I) i < D.q I := Nat.mod_lt _ H.qpos
  simp only [Span.mem] at hi ⊢
  unfold tag paint root at hee
  dsimp only at hee
  split at hee
  · simp only [Pin.tree.injEq] at hee
    rw [← hee.1]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    conv_rhs => unfold ph
    rw [Nat.add_sub_cancel_left,Nat.mod_mod]
    rfl
  split at hee
  · rename_i he
    simp only [Pin.tree.injEq] at hee
    rw [← hee.1]
    exact ⟨⟨by omega,by omega⟩,(H.end_phase hi.1 hi.2 he.1 he.2).symm⟩
  split at hee
  · have := congrArg List.length (Pin.tree.inj hee).2
    rw [ray_len,List.length_nil] at this; omega
  split at hee
  · have := congrArg List.length (Pin.tree.inj hee).2
    rw [ray_len,List.length_nil] at this; omega
  contradiction

theorem plain (hi : i ∉ bulk A) (h : D.v j = D.v i) : j = i := by
  rw [D.clean hi] at h
  by_cases hj : j ∈ bulk A
  · obtain ⟨I,hI,hj⟩ := mem_biUnion.mp hj
    exact (hi (mem_biUnion.mpr ⟨I,hI,(D.fixed hI hj h).1⟩)).elim
  rw [D.clean hj] at h
  exact (Pin.tree.inj h).1

theorem same {I : Span} (h : I ∈ A) (hi : i ∈ I.pts) (hj : j ∈ I.pts)
    (e : ph I (D.q I) i = ph I (D.q I) j) : D.v i = D.v j := by
  rw [D.agree h hi,D.agree h hj,tag,tag,e]

theorem step_mod (_h : I ∈ A) (hi : I.lo ≤ i) (hj : I.lo ≤ j) :
    ph I (D.q I) i = ph I (D.q I) j ↔
      ph I (D.q I) (i+1) = ph I (D.q I) (j+1) := by
  unfold ph
  rw [show i+1-I.lo = i-I.lo+1 by omega,show j+1-I.lo=j-I.lo+1 by omega]
  exact ⟨fun e => Nat.ModEq.add_right 1 e, Nat.ModEq.add_right_cancel' 1⟩
end Wheels
end TruthMines.Results.ShortLaw
