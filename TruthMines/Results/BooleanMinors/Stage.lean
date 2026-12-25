module

public import TruthMines.Results.BooleanMinors.Packing

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors
open scoped Classical
open Finset
variable {I J : Type} {d : ℕ}

variable {b : ℕ} {f : Op I}

structure Stage (f : Op I) (b : ℕ) where
  height : ℕ
  p : I → Option (Tree b height)
  hit : Hit f b height p
  past : Finset (I → Bit)

namespace Stage
variable (s : Stage f b)
def inside (x : I → Bit) := ∃ y, put s.p y 0 = x
def flip : I → Bit := put s.p (fun _ => 1) 0

def extend (r : I → Bit) : Finset (I → Bit) :=
  s.past ∪ ((s.past.image (· + s.flip)) ∪ (s.past.image (· + r)))

theorem size (r : I → Bit) : (s.extend r).card ≤ 3 * s.past.card := by
  unfold extend
  refine (card_union_le _ _).trans ?_
  have h := card_union_le (s.past.image (· + s.flip)) (s.past.image (· + r))
  have a : (s.past.image (· + s.flip)).card ≤ s.past.card := card_image_le
  have c : (s.past.image (· + r)).card ≤ s.past.card := card_image_le
  omega

theorem read (x : I → Bit) (hx : s.inside x) :
    f (x + s.flip) = f (x + 1) := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨g,_,hg⟩ := s.hit
  have hu : ∀ a : Bit, f (put s.p (y + 1) a) = g (y+1) := hg _
  refine Eq.trans (Eq.trans (congrArg f ?_) (hu 0)) (Eq.trans (hu 1).symm (congrArg f ?_))
  · ext i; simp only [flip,put,Pi.add_apply]; cases s.p i <;> simp
  · ext i; simp only [put,Pi.add_apply,Pi.one_apply]; cases s.p i <;> simp

theorem nil : s.inside 0 := by
  refine ⟨0,?_⟩
  ext i; simp only [put]; cases s.p i <;> rfl

theorem add {x y : I → Bit} (hx : s.inside x) (hy : s.inside y) : s.inside (x+y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  refine ⟨u+v,?_⟩; ext i; simp only [put,Pi.add_apply]; cases s.p i <;> simp

theorem mem {x : I → Bit} (hx : s.inside x) (i : I) (hi : x i ≠ 0) : s.flip i = 1 := by
  obtain ⟨u,rfl⟩ := hx
  simp only [flip,put] at *
  cases he : s.p i <;> simp_all

structure Next (r : I → Bit) (t : Stage f b) : Prop where
  drop : t.height + 1 = s.height
  history : t.past = s.extend r
  shrink : ∀ x, t.inside x → s.inside x
  pulse : s.inside r
  spare : ∀ x, t.inside x → ∀ i, x i ≠ 0 → r i = 0
  matchRead : ∀ z ∈ s.past, f (z + s.flip) = f (z + r)

theorem pulse_exists (hd : Low (d+1) f) :
    ∃ y, (∀ z ∈ s.past, f (z+s.flip) = f (z+put s.p y 0)) ∧
      (supp y).card ≤ 1 + s.past.card * (d+1) := by
  classical
  let F (z : s.past) := fun y => f (put s.p y 0 + z.val)
  have he (z) : Low (d+1) (F z) := by
    refine (hd.shift _).map (fun y => put s.p y 0) ?_
    intro x y; ext i; simp only [put,Pi.add_apply]; cases s.p i <;> simp
  obtain ⟨y,hy,hs⟩ := squeeze F he (fun _ => 1)
  exact ⟨y,fun z hz => by simpa [F,flip,add_comm z] using (hy ⟨z,hz⟩).symm, by simpa using hs⟩

end Stage

end TruthMines.Results.BooleanMinors
