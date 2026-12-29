module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Results.RadoBoundedness.CubicTorusGeometry

/-!
# Excluding lattice points from monochromatic sums

For each triple of cells of the same colour, the two coordinate projections
leave at most three choices for each coordinate of a candidate lattice point.
The other nine projections exclude every candidate. Degenerate cells allow
any term to vanish when the equation is reduced at its minimum valuation.
-/

public section

set_option autoImplicit false

namespace TruthMines.RadoBoundedness.CubicTorus

private def lo (i j k : ℕ) (d : Fin 11) : ℤ :=
  lower i (direction d) false + lower j (direction d) false + lower k (direction d) true

private def hi (i j k : ℕ) (d : Fin 11) : ℤ :=
  upper i (direction d) false + upper j (direction d) false + upper k (direction d) true

private def candidate (i j k : ℕ) (axis : Fin 11) (v : Fin 3) : ℤ :=
  lo i j k axis / 42 + v.val + 1

private def meets (i j k : ℕ) (s t : ℤ) : Prop :=
  ∀ d : Fin 11, lo i j k d < 42 * dot (direction d) (s,t) ∧
    42 * dot (direction d) (s,t) < hi i j k d

private theorem widths :
    ∀ c : Fin 9, ∀ u v w : Fin 4,
      let i := slot c u
      let j := slot c v
      let k := slot c w
      hi i j k 0 - lo i j k 0 ≤ 126 ∧ hi i j k 1 - lo i j k 1 ≤ 126 := by
  intro c
  fin_cases c <;> decide

private def meetsBool (i j k : ℕ) (s t : ℤ) : Bool :=
  (List.finRange 11).all fun d =>
    let v := 42 * dot (direction d) (s, t)
    decide (lo i j k d < v ∧ v < hi i j k d)

private def checkNoCandidateAt (c : Fin 9) : Bool :=
  let r4 := List.finRange 4
  let r3 := List.finRange 3
  r4.all fun u => r4.all fun v => r4.all fun w =>
    let i := slot c u
    let j := slot c v
    let k := slot c w
    let x0 := lo i j k 0 / 42 + 1
    let y0 := lo i j k 1 / 42 + 1
    r3.all fun s => r3.all fun t => !meetsBool i j k (x0 + s.val) (y0 + t.val)

private theorem checkNoCandidate_eq_true : (List.finRange 9).all checkNoCandidateAt = true := by
  decide +kernel

private theorem no_candidate :
    ∀ c : Fin 9, ∀ u v w : Fin 4, ∀ s t : Fin 3,
      let i := slot c u
      let j := slot c v
      let k := slot c w
      ¬ meets i j k (candidate i j k 0 s) (candidate i j k 1 t) := by
  intro c u v w s t
  dsimp only
  intro hm
  have hc := List.all_eq_true.mp checkNoCandidate_eq_true c (List.mem_finRange c)
  simp only [checkNoCandidateAt, List.all_eq_true, Bool.not_eq_true'] at hc
  have hfalse := hc u (List.mem_finRange u) v (List.mem_finRange v) w (List.mem_finRange w)
    s (List.mem_finRange s) t (List.mem_finRange t)
  have htrue : meetsBool (slot c u) (slot c v) (slot c w)
      (lo (slot c u) (slot c v) (slot c w) 0 / 42 + 1 + s.val)
      (lo (slot c u) (slot c v) (slot c w) 1 / 42 + 1 + t.val) = true := by
    simp only [meetsBool, List.all_eq_true, decide_eq_true_eq]
    intro d _
    have hd := hm d
    have hx : candidate (slot c u) (slot c v) (slot c w) 0 s =
        lo (slot c u) (slot c v) (slot c w) 0 / 42 + 1 + s.val := by
      dsimp [candidate]; ring
    have hy : candidate (slot c u) (slot c v) (slot c w) 1 t =
        lo (slot c u) (slot c v) (slot c w) 1 / 42 + 1 + t.val := by
      dsimp [candidate]; ring
    rw [hx, hy] at hd
    exact hd
  exact Bool.noConfusion (htrue.symm.trans hfalse)

private theorem candidate_of_range {i j k : ℕ} {a : Fin 11} {x : ℤ}
    (h : lo i j k a < 42*x ∧ 42*x < hi i j k a)
    (hw : hi i j k a - lo i j k a ≤ 126) :
    ∃ s : Fin 3, x = candidate i j k a s := by
  let v := x - lo i j k a / 42 - 1
  have hv : 0 ≤ v ∧ v < 3 := by dsimp [v]; omega
  refine ⟨⟨v.toNat, by omega⟩, ?_⟩
  simp only [candidate, Int.toNat_of_nonneg hv.1]
  dsimp [v]
  ring

/-- Three lifted cells of one colour cannot give the rotation equation, even
if one or two of the cells stand for zero. -/
theorem excludes (c : Fin 9) (u v w : Fin 4) {p : ℤ} (hp : 0 < p)
    {X Y Z : Point} (hX : Slabs (slot c u) p X) (hY : Slabs (slot c v) p Y)
    (hZ : Slabs (slot c w) p Z) (hn : slot c u ≠ 24 ∨ slot c v ≠ 24 ∨ slot c w ≠ 24)
    {s t : ℤ} (hs : X.1 + Y.1 - Z.2 = p*s)
    (ht : X.2 + Y.2 + Z.1 + Z.2 = p*t) : False := by
  let i := slot c u
  let j := slot c v
  let k := slot c w
  have hn' : i ≠ 24 ∨ j ≠ 24 ∨ k ≠ 24 := hn
  have margin : (0 : ℤ) < (if i = 24 then 0 else 1) +
      (if j = 24 then 0 else 1) + (if k = 24 then 0 else 1) := by
    split_ifs <;> omega
  have hm : meets i j k s t := by
    intro d
    obtain ⟨lx, ux⟩ := hX d false
    obtain ⟨ly, uy⟩ := hY d false
    obtain ⟨lz, uz⟩ := hZ d true
    change lower i _ false*p + _ ≤ _ at lx
    change lower j _ false*p + _ ≤ _ at ly
    change lower k _ true*p + _ ≤ _ at lz
    change _ ≤ upper i _ false*p - _ at ux
    change _ ≤ upper j _ false*p - _ at uy
    change _ ≤ upper k _ true*p - _ at uz
    have eq : project (direction d) false X + project (direction d) false Y +
        project (direction d) true Z = dot (direction d) (s,t)*p := by
      dsimp [project, dot]
      linear_combination (direction d).1 * hs + (direction d).2 * ht
    constructor
    · apply (Int.mul_lt_mul_right hp).mp
      dsimp [lo]
      rw [add_mul, add_mul]
      linarith only [lx,ly,lz,margin,eq]
    · apply (Int.mul_lt_mul_right hp).mp
      dsimp [hi]
      rw [add_mul, add_mul]
      linarith only [ux,uy,uz,margin,eq]
  have ⟨aw,bw⟩ := widths c u v w
  have a := hm 0
  have b := hm 1
  simp only [show direction 0 = (1,0) by rfl, dot, one_mul, zero_mul, add_zero] at a
  simp only [show direction 1 = (0,1) by rfl, dot, one_mul, zero_mul, zero_add] at b
  obtain ⟨s',rfl⟩ := candidate_of_range a aw
  obtain ⟨t',rfl⟩ := candidate_of_range b bw
  exact no_candidate c u v w s' t' hm

end TruthMines.RadoBoundedness.CubicTorus
