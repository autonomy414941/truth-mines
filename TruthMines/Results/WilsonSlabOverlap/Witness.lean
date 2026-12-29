module

public import TruthMines.Results.WilsonSlabOverlap.Branch
public import TruthMines.Results.WilsonSlabOverlap.Grid

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

abbrev Fork := Bool × Split

def cost : ℝ := Nat.card Fork

def Fork.mark (v : Fork) (b : Bool) : Mark := if b then v.2.1.1 else v.2.1.2

theorem fork_inhabited : Nonempty Fork :=
  ⟨(true,⟨((0,0),(16,0)),Or.inl (by decide)⟩)⟩

def stride (k : ℕ) : ℕ := 64^k

theorem stride_pos (k : ℕ) : 0 < stride k := by unfold stride; positivity

theorem stride_next (k : ℕ) : stride (k+1) = 64*stride k := pow_succ' _ _

variable {n : ℕ}

def distant (o : Plane) (k : ℕ) (z w : Site n) := 5*stride k ≤ width o z w

def child (o : Plane) (k : ℕ) (z : Site n) (v : Fork) (b : Bool) :=
  grid o z v.1 (stride k) (v.mark b).1 (v.mark b).2

theorem distant_irrefl (o : Plane) (k : ℕ) (z : Site n) : ¬distant o k z z := by
  simp only [distant,width_self]
  have := stride_pos k
  omega

theorem siblings [NeZero n] (o : Plane) (k : ℕ) (hn : 8*stride (k+1) ≤ n)
    (z : Site n) (v : Fork) (b c : Bool) (h : b ≠ c) :
    distant o k (child o k z v b) (child o k z v c) := by
  rw [stride_next] at hn
  have hs := split_far o z v.1 (m:=stride k) (by omega) v.2.2
  have hh := le_trans (show 5*stride k ≤ 16*stride k by omega) hs
  unfold distant
  cases b <;> cases c <;> first | contradiction | exact hh | exact hh.trans_eq (width_symm ..)

theorem cousins [NeZero n] (o : Plane) (k : ℕ) (z w : Site n)
    (h : distant o (k+1) z w) (v v' : Fork) (b b' : Bool) :
    distant o k (child o k z v b) (child o k w v' b') := by
  let x := child o k z v b
  let y := child o k w v' b'
  have hx : width o z x ≤ 96*stride k := mark_near o z v.1 _ (v.mark b)
  have hy : width o w y ≤ 96*stride k := mark_near o w v'.1 _ (v'.mark b')
  rw [width_symm] at hy
  have h₁ := width_tri o z x w
  have h₂ := width_tri o x y w
  rw [distant,stride_next] at h
  change 5*stride k ≤ width o x y
  omega

/-- A nested majority rule, with the sign at zero fixed already at level zero. -/
def label (o : Plane) (f : Site n → Bool) : ℕ → Site n → Bool
  | 0 => f
  | k+1 => fun z => diagonal (fun i j =>
      label o f k (grid o z true (stride k) i j)) 0

theorem label_step (o : Plane) (f : Site n → Bool) (k : ℕ) (z : Site n) (s : Bool)
    (i : ℕ) :
    label o f (k+1) (reach z (o.dir s) (i*stride k)) =
      diagonal (fun a b => label o f k (grid o z s (stride k) a b)) i := by
  simp only [label,diagonal,zero_add]
  have h₀ := grid_step o z s (stride k) i 0
  rw [Nat.add_zero] at h₀
  rw [h₀,grid_step,grid_step]

def mismatch (o : Plane) (k : ℕ) (z : Site n) (f : Site n → Bool) :=
  ∃ s, label o f k z ≠ label o f k (reach z (o.dir s) (stride k))

theorem witness (o : Plane) (k : ℕ) (z : Site n) (f : Site n → Bool)
    (h : mismatch o (k+1) z f) :
    ∃ v : Fork, ∀ b, mismatch o k (child o k z v b) f := by
  obtain ⟨s,hs⟩ := h
  let g (i j : ℕ) := label o f k (grid o z s (stride k) i j)
  have hg : diagonal g 0 ≠ diagonal g 64 := by
    unfold g
    rw [← label_step,← label_step,zero_mul,reach_zero,← stride_next]
    exact hs
  obtain ⟨p,hp,hp'⟩ := two_paths g hg
  have hh (a : Mark) (ha : jump g a.1 a.2) :
      mismatch o k (grid o z s (stride k) a.1 a.2) f := by
    rcases ha with ha|ha
    · refine ⟨s,?_⟩
      rwa [← grid_x]
    · refine ⟨!s,?_⟩
      rwa [← grid_y]
  refine ⟨(s,p),fun b => ?_⟩
  cases b
  · exact hh p.1.2 hp'
  · exact hh p.1.1 hp

end TruthMines.Results.WilsonSlabOverlap
