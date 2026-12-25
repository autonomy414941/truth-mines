module

public import TruthMines.Results.ShortLaw.Patterns

/-!
# A nearby repetition either separates on both sides or gives a long period
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

def periodic (w : Tape) (n P Q : ℕ) := bulk (runs w n P Q)

variable {D m M n x y j P Q d L : ℕ} {w : Tape} {E : Finset ℕ} {I : Span}

theorem mem_periodic (h : Flat w d I) (hd : d ∣ P) (hl : P < Q) (hg : Q ≤ I.len)
    (hn : I.hi ≤ n) (hx : x ∈ I.pts) : x ∈ periodic w n P Q := by
  unfold Span.len at hg
  obtain ⟨J,hJ,h1,h2⟩ := extend_run (h.multiple hd) hn (by omega)
  rw [Span.mem] at hx
  exact mem_biUnion.mpr ⟨J,in_runs.mpr ⟨hJ,by unfold Span.len; omega⟩,Span.mem.mpr (by omega)⟩

structure MatchAt (w : Tape) (x y b f : ℕ) : Prop where
  start : w (x-b-1) ≠ w (y-b-1)
  finish : w (x+f) ≠ w (y+f)
  left : ∀ i, i < b → w (x-i-1) = w (y-i-1)
  right : ∀ i, i < f → w (x+i) = w (y+i)

theorem mismatch (hp : P < L) (hx : x < y) (hd : y-x ∣ P)
    (hl : L < x) (hr : y+L < n) (ho : x ∉ periodic w n P L)
    (hm : m < L) (he : key w m x = key w m y) :
    ∃ b f, b < L ∧ f < L ∧ m ≤ f ∧ MatchAt w x y b f := by
  classical
  have west : ∃ i, i < L ∧ w (x-i-1) ≠ w (y-i-1) := by
    by_contra! h
    apply ho
    apply mem_periodic (I := ⟨x-L,y⟩) _ hd hp (by simp [Span.len]; omega) (by simp; omega)
      (by simp; omega)
    intro i hi hj
    dsimp only at hi hj
    have hh := h (x-i-1) (by omega)
    rwa [show x-(x-i-1)-1=i by omega,show y-(x-i-1)-1=i+(y-x) by omega] at hh
  have east : ∃ i, i < L ∧ w (x+i) ≠ w (y+i) := by
    by_contra! h
    apply ho
    apply mem_periodic (I := ⟨x,y+L⟩) _ hd hp (by simp [Span.len]; omega) (by simp; omega)
      (by simp; omega)
    intro i hi hj
    dsimp only at hi hj
    have hh := h (i-x) (by omega)
    rwa [show x+(i-x)=i by omega,show y+(i-x)=i+(y-x) by omega] at hh
  obtain ⟨hb,hb'⟩ := Nat.find_spec west
  obtain ⟨hf,hf'⟩ := Nat.find_spec east
  have hm' : m ≤ Nat.find east := by
    by_contra! hy
    exact hf' (key_right (by omega) (by omega) he hy.le)
  exact ⟨_,_,hb,hf,hm',hb',hf',
    fun i hi => Classical.byContradiction fun h => Nat.find_min west hi ⟨hi.trans hb,h⟩,
    fun i hi => Classical.byContradiction fun h => Nat.find_min east hi ⟨hi.trans hf,h⟩⟩

theorem MatchAt.transfer {b f z : ℕ} (h : MatchAt w x y b f)
    (hy : M < y) (hz : M < z) (hb : b < M) (hf : f < M)
    (he : key w M z = key w M y) : MatchAt w x z b f := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Nat.sub_sub z, key_left hz.le hy.le he (by omega : b+1 ≤ M),← Nat.sub_sub]
    exact h.start
  · rw [key_right hz.le hy.le he hf.le]; exact h.finish
  · intro i hi
    rw [Nat.sub_sub z,key_left hz.le hy.le he (by omega : i+1 ≤ M),← Nat.sub_sub]
    exact h.left _ hi
  intro i hi
  rw [key_right hz.le hy.le he (by omega : i ≤ M)]
  exact h.right _ hi

def piece (x b f : ℕ) : Span := ⟨x-b,x+f⟩

theorem piece_mem (x b f : ℕ) : x ∈ (piece x b f).pts := Span.mem.mpr (by simp [piece])

theorem piece_size {b f : ℕ} (hx : b ≤ x) : (piece x b f).pts.card = b+f+1 := by
  rw [Span.pts,Nat.card_Icc]; dsimp [piece]; omega

theorem MatchAt.copy {b f : ℕ} (h : MatchAt w x y b f)
    (hb : b < x) (hb' : b < y) (hf : x+f < n) (hf' : y+f < n) (hp : 0 < f) :
    Copy w n (piece y b f) (piece x b f) := by
  refine ⟨by dsimp [piece]; omega,by dsimp [piece]; omega,by dsimp [piece,Span.len]; omega,
    ?_,h.start.symm,h.finish.symm⟩
  intro i hi hj
  dsimp [piece,shift] at *
  by_cases ht : i < y
  · have hh := h.left (y-i-1) (by omega)
    rw [show y-(y-i-1)-1=i by omega,
      show x-(y-i-1)-1=x-b+(i-(y-b)) by omega] at hh
    exact hh.symm
  have hh := h.right (i-y) (by omega)
  rw [show y+(i-y)=i by omega,show x+(i-y)=x-b+(i-(y-b)) by omega] at hh
  exact hh.symm

end TruthMines.Results.ShortLaw
