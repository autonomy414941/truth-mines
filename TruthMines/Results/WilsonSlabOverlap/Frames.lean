module

public import TruthMines.Results.WilsonSlabOverlap.Probe
public import TruthMines.Results.WilsonSlabOverlap.ScoreTest

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

/-- Traverse either path, and mark either its first or its second link. -/
abbrev Position := Bool × Bool

def Plane.dir (o : Plane) (s : Bool) := if s then o.a else o.c

theorem Plane.dir_pos (o : Plane) (s : Bool) : 0 < o.dir s := by
  cases s
  · exact o.hc
  · exact o.ha

theorem Plane.dir_ne (o : Plane) (s : Bool) : o.dir s ≠ o.dir (!s) := by
  cases s
  · exact o.hac.ne'
  · exact o.hac.ne

theorem Plane.normal (o : Plane) (s : Bool) : o.d ≠ o.dir s := by
  cases s
  · exact o.hdc
  · exact o.hda

variable {n N : ℕ}

def top (o : Plane) (z : Site n) (v : Position) (i : Tests N) : Edge n :=
  let x := sample o z i
  if v.2 then upper (shiftSite x (o.dir v.1)) (o.dir (!v.1)) else upper x (o.dir v.1)

def frame (o : Plane) (z : Site n) (v : Position) (N : ℕ) (U : Field n) (i : Tests N) :=
  let Q := line U (shiftSite z 0) o.d (height i)
  if v.2 then Q * U (upper (sample o z i) (o.dir v.1)) else Q

theorem top_d (o : Plane) (z : Site n) (v : Position) (i : Tests N) :
    (top o z v i).1 o.d = sample o z i o.d := by
  rcases v with ⟨s,_|_⟩ <;> simp [top,upper,shift_other _ o.hd.ne,shift_other _ (o.normal s).symm]

theorem top_time (o : Plane) (z : Site n) (v : Position) (i : Tests N) :
    (top o z v i).1 0 = z 0 + 1 := by
  rcases v with ⟨s,_|_⟩ <;> simp [top,upper,shift_at,shift_other _ (o.dir_pos s).ne']

theorem top_width [NeZero n] (o : Plane) (z : Site n) (v : Position) (i : Tests N) :
    width o z (top o z v i).1 ≤ 1 := by
  rcases v with ⟨s,_|_⟩
  · simp [top,upper,width_upper]
  · simp only [top,↓reduceIte,upper,width_upper]
    exact (width_shift o z _ _).trans (by simp)

theorem top_normal (o : Plane) (z : Site n) (v : Position) (i : Tests N) :
    o.d ≠ (top o z v i).2 := by
  rcases v with ⟨s,_|_⟩
  · exact o.normal s
  · exact o.normal (!s)

theorem continuous_frame (o : Plane) (z : Site n) (v : Position) (N : ℕ) :
    Continuous (frame o z v N) := by
  refine continuous_pi fun i => ?_
  rcases v with ⟨s,_|_⟩
  · exact continuous_line _ _ _
  · exact (continuous_line _ _ _).mul (continuous_apply _)

variable [NeZero n]

theorem off_top (hn : 2 ≤ n) (o : Plane) (z : Site n) (v : Position)
    (U W : Field n) (h : Off (Finset.univ.image (top o z v : Tests N → Edge n)) U W) :
    frame o z v N U = frame o z v N W ∧ probe o z N U = probe o z N W := by
  constructor
  · funext i
    have hl : line U (shiftSite z 0) o.d (height i) =
        line W (shiftSite z 0) o.d (height i) := by
      refine line_congr fun l _ => h _ ?_
      intro he
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
      exact top_normal o z v j (congrArg Prod.snd hj.symm)
    rcases v with ⟨s,_|_⟩
    · exact hl
    · apply congrArg₂ (· * ·) hl
      apply h
      intro he
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
      exact o.dir_ne s (congrArg Prod.snd hj.symm)
  · refine probe_congr o z fun x hx _ a => h _ ?_
    intro he
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    have h₀ := top_time o z v j
    rw [hj] at h₀
    change x 0 = z 0 + 1 at h₀
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    rw [hx,eq_comm,add_eq_left] at h₀
    exact one_ne_zero h₀

end TruthMines.Results.WilsonSlabOverlap
