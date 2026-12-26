module

public import TruthMines.Results.AmpleObstruction.Forcing
public import TruthMines.Results.AmpleObstruction.JointAmple

/-!
# The two forced values disagree

Lift a mask in one copy by including the entire first triple of the
other copy and excluding its entire second triple. At the initial
mask the two lifts are identical, including the central coordinate.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

def raised (a : Bool) (s : Row Point) : Row Site
  | none => s none
  | some (b, p, j) => if b = a then s (some (p, j)) else !p

@[simp] theorem raised_embed (a : Bool) (s : Row Point) (i : Point) :
    raised a s (embed a i) = s i := by
  rcases i with _ | ⟨p, j⟩ <;> simp [raised, embed]

@[simp] theorem raised_other (a : Bool) (s : Row Point) (p : Bool) (j : Fin 3) :
    raised a s (embed (!a) (some (p, j))) = !p := by
  cases a <;> simp [raised, embed]

@[simp] theorem part_raised (a : Bool) (s : Row Point) :
    part (raised a s) a = s := funext (raised_embed _ _)

theorem lift_gap (a : Bool) {s : Row Point} (hs : Gap secondClassᶜ firstClass s) :
    Gap outer inner (raised a s) := by
  constructor
  · obtain ⟨x, hx⟩ := second_ample.compl.realize hs.1
    apply Cube.sh (x := putRow a x (fun _ => false))
    intro y hy hf
    have hz : ¬Live (readRow y (!a)) true := by
      rintro ⟨j, hj⟩
      have he := read_off hy (!a) (some (true, j)) (by simp [part])
      simp [hj] at he
    exact hx (readRow y a) (by simpa only [part_raised, read_put] using read_off hy a)
      (hf.2 a hz).1
  · intro ht
    apply hs.2
    intro x
    obtain ⟨y, hy, he⟩ := ht (putRow a x (fun _ => false))
    have hz : ¬Live (readRow y (!a)) false := by
      rintro ⟨j, hj⟩
      have hh := read_on he (!a) (some (false, j)) (by simp [part])
      simp [hj] at hh
    exact ⟨_, (hy.2 a hz).1, by simpa only [part_raised, read_put] using read_on he a⟩

private theorem project_absence {C : Family Point} {p a : Bool}
    (hl : ∀ y ∈ C, Live y p) (x : Row Site) (s : Row Point)
    (hn : ∀ z, (∀ i, raised a s i = (!p) → x i = z i) → z ∉ joint p C)
    (y : Row Point) (he : ∀ i, s i = (!p) → readRow x a i = y i) : y ∉ C := by
  intro hy
  let w : Row Point
    | none => false
    | some (q, j) => if q = p then readRow x (!a) (some (q, j)) else false
  let z := putRow a y w
  have hread : readRow z a = y := read_put _ _ _
  have hz : z ∈ joint p C := by
    refine joint_of_row (a := a) hl (by rwa [hread]) ?_
    rintro ⟨j, hj⟩
    cases p <;> simp [z, w] at hj
  apply hn z _ hz
  have same (i : Point) (hi : raised a s (embed a i) = !p) :
      x (embed a i) = z (embed a i) := by
    rw [← read_equal, hread]
    exact he i (by simpa using hi)
  rintro (_ | ⟨b, q, j⟩) hi
  · exact same none hi
  · rcases bool_cases a b with rfl | rfl
    · exact same (some (q, j)) hi
    · change raised a s (embed (!a) (some (q, j))) = !p at hi
      have hp : q = p := by simpa using hi
      subst q
      have hh : readRow x (!a) (some (p, j)) = readRow z (!a) (some (p, j)) := by
        simp [z, w]
      exact (read_equal _ _ _ _).mp hh

theorem projected {f : Row Site → Row Site} (h : Relative outer inner f) (a : Bool) :
    Relative secondClassᶜ firstClass (fun s => readRow (f (raised a s)) a) := by
  constructor
  · intro s hs
    exact project_absence (a := a) (p := true) (fun _ => second_live)
      (f (raised a s)) s (h.cube _ (lift_gap a hs))
  · intro s hs
    exact project_absence (a := a) (p := false) (fun _ => first_live)
      (f (raised a s)) s (h.miss _ (lift_gap a hs))
  · intro s t hs ht i hi he
    rw [Ne, read_equal]
    refine h.edge _ _ (lift_gap a hs) (lift_gap a ht) (embed a i) (by simpa using hi) ?_
    have atCopy (j : Point) (hj : embed a j ≠ embed a i) :
        raised a s (embed a j) = raised a t (embed a j) := by
      simpa using he j (fun e => hj (congrArg (embed a) e))
    rintro (_ | ⟨b, q, j⟩) hj
    · exact atCopy none hj
    · rcases bool_cases a b with rfl | rfl
      · exact atCopy (some (q, j)) hj
      · exact (raised_other _ _ _ _).trans (raised_other _ _ _ _).symm

theorem same_mask : raised false (word 7) = raised true (word 7) := by
  funext i
  rcases i with _ | ⟨b, q, j⟩
  · rfl
  · cases b <;> cases q <;> fin_cases j <;> decide

theorem no_relative (f : Row Site → Row Site) : ¬Relative outer inner f := by
  intro h
  have h₀ := forced (projected h false)
  have h₁ := forced (projected h true)
  rw [same_mask] at h₀
  simp [readRow, embed] at h₀ h₁
  exact Bool.noConfusion (h₀.symm.trans h₁)

end TruthMines.Results.AmpleObstruction
