module

public import TruthMines.OddRotation.Positive

/-!
# Two positive triples through an arbitrary target period
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

def middle (a b s t : ℝ) : Submodule ℝ V := triple 0 0 s ⊓ triple a b t

theorem middle_dim {a b : ℝ} (s t : ℝ) (h : a ^ 2 + b ^ 2 ≠ 0) :
    finrank ℝ (middle a b s t) = 2 := by
  let f := (height 0 0 s).prod (height a b t)
  have hs : Function.Surjective f := by
    rintro ⟨c, d⟩
    let u := (c - d) / (a ^ 2 + b ^ 2)
    refine ⟨![a * u, b * u, 0, c], Prod.ext ?_ ?_⟩
    · change c - (0 * (a * u) + 0 * (b * u) + s * 0) = c
      ring
    · change c - (a * (a * u) + b * (b * u) + t * 0) = d
      have he : (a ^ 2 + b ^ 2) * u = c - d := mul_div_cancel₀ _ h
      linear_combination -he
  have e := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective _ hs, finrank_top, finrank_prod, finrank_self,
    full_dim] at e
  have he : LinearMap.ker f = middle a b s t := by
    ext x
    rw [middle, Submodule.mem_inf, triple, triple, LinearMap.mem_ker,
      LinearMap.mem_ker, LinearMap.mem_ker]
    simp [f]
  rw [he] at e
  omega

theorem axis_positive {s : ℝ} (h : s ^ 2 < 1) :
    positiveSpace (triple 0 0 s) 3 := by
  exact triple_pos (by simpa using h)

theorem middle_pos {a b s : ℝ} (hs : s ^ 2 < 1) (h : a ^ 2 + b ^ 2 ≠ 0) (t : ℝ) :
    positiveSpace (middle a b s t) 2 := by
  exact ⟨middle_dim s t h, fun x hx => (axis_positive hs).2 x hx.1⟩

def xAxis : V := ![1, 0, 0, 0]
def yAxis : V := ![0, 1, 0, 0]
def extra (s : ℝ) : V := ![0, 0, 1, s]

theorem expand {x : V} {s : ℝ} (hx : x ∈ triple 0 0 s) :
    x = x 0 • xAxis + x 1 • yAxis + x 2 • extra s := by
  have h : x 3 = s * x 2 := by simpa using mem_triple.mp hx
  ext i
  fin_cases i <;> simp [xAxis, yAxis, extra, h, mul_comm]

def shared (a b : ℝ) : V := b • xAxis - a • yAxis

def tilted (a b s t : ℝ) : V :=
  (a ^ 2 + b ^ 2) • extra s + (s - t) • (a • xAxis + b • yAxis)

theorem shared_mem (a b s t : ℝ) : shared a b ∈ middle a b s t := by
  simp [shared, middle, xAxis, yAxis]
  ring

theorem tilted_mem (a b s t : ℝ) : tilted a b s t ∈ middle a b s t := by
  simp [tilted, middle, xAxis, yAxis, extra]
  constructor <;> ring

end

end TruthMines.OddRotation
