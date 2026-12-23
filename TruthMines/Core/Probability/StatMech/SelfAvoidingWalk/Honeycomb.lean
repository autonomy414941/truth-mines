module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.PathTurning

/-!
# The honeycomb lattice

The vertices of the honeycomb lattice are the integer points `(x, y, z)` with `x + y + z ∈ {0, 1}`,
and the three neighbours of a vertex are given by a change of one coordinate, by `1` if the sum is
`0` and by `-1` if the sum is `1`. The edges thus have labels in `Fin 3`.

The projection of `ℤ³` along `(1, 1, 1)` is the embedding of the lattice in the plane. It is
injective, and two vertices are adjacent if and only if their distance is `1`
(`honeycomb_adj_iff_dist`). The file also has the facts on the plane that the theorem of turning
tangents needs: edges without a common vertex are separated, and the angles between edges.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.SelfAvoidingWalk

open Complex Real

/-- A vertex of the honeycomb lattice. -/
@[ext]
structure HoneycombVertex where
  /-- The first coordinate. -/
  x : ℤ
  /-- The second coordinate. -/
  y : ℤ
  /-- The third coordinate. -/
  z : ℤ
  /-- The sum of the coordinates is `0` or `1`. -/
  sum_eq : x + y + z = 0 ∨ x + y + z = 1
deriving DecidableEq

namespace HoneycombVertex

/-- The neighbour of `v` along the edge with label `i`. -/
def step (i : Fin 3) (v : HoneycombVertex) : HoneycombVertex :=
  match i with
  | 0 => ⟨v.x + (1 - 2 * (v.x + v.y + v.z)), v.y, v.z, by have := v.sum_eq; omega⟩
  | 1 => ⟨v.x, v.y + (1 - 2 * (v.x + v.y + v.z)), v.z, by have := v.sum_eq; omega⟩
  | 2 => ⟨v.x, v.y, v.z + (1 - 2 * (v.x + v.y + v.z)), by have := v.sum_eq; omega⟩

theorem step_step (i : Fin 3) (v : HoneycombVertex) : step i (step i v) = v := by
  have := v.sum_eq
  fin_cases i <;> ext <;> simp only [step] <;> omega

theorem step_left_injective {i j : Fin 3} {v : HoneycombVertex} (h : step i v = step j v) :
    i = j := by
  have := v.sum_eq
  fin_cases i <;> fin_cases j <;> simp only [step, HoneycombVertex.mk.injEq] at h <;>
    first | rfl | (exfalso; omega)

theorem step_ne (i : Fin 3) (v : HoneycombVertex) : step i v ≠ v := by
  have := v.sum_eq
  intro h
  fin_cases i <;> simp only [step, HoneycombVertex.ext_iff] at h <;> omega

/-- The point of the plane for a vertex: `x + y ω + z ω²` with `ω = exp (2 π i / 3)`. -/
noncomputable def toPlane (v : HoneycombVertex) : ℂ :=
  ⟨v.x - (v.y + v.z) / 2, √3 / 2 * (v.y - v.z)⟩

/-- A linear form with integer coefficients of sum zero is a scalar product in the plane. -/
theorem exists_planeDot (a b c : ℤ) (h : a + b + c = 0) :
    ∃ u, ∀ v w : HoneycombVertex, planeDot u (w.toPlane - v.toPlane) =
      ((a * (w.x - v.x) + b * (w.y - v.y) + c * (w.z - v.z) : ℤ) : ℝ) := by
  have h' : (a : ℝ) = -b - c := by
    have : a = -b - c := by omega
    rw [this]; push_cast; ring
  refine ⟨⟨a, (b - c) / √3⟩, fun v w ↦ ?_⟩
  simp only [planeDot, toPlane, sub_re, sub_im]
  push_cast
  rw [h']
  field_simp
  ring

end HoneycombVertex

open HoneycombVertex

/-- The honeycomb lattice. -/
def honeycomb : SimpleGraph HoneycombVertex where
  Adj v w := ∃ i, w = step i v
  symm := ⟨fun v w ⟨i, h⟩ ↦ ⟨i, by rw [h, step_step]⟩⟩
  loopless := ⟨fun v ⟨i, h⟩ ↦ step_ne i v h.symm⟩

theorem honeycomb_adj {v w : HoneycombVertex} : honeycomb.Adj v w ↔ ∃ i, w = step i v := Iff.rfl

theorem normSq_toPlane_sub (v w : HoneycombVertex) :
    2 * normSq (w.toPlane - v.toPlane) =
      (((w.x - v.x - (w.y - v.y)) ^ 2 + (w.y - v.y - (w.z - v.z)) ^ 2 +
        (w.z - v.z - (w.x - v.x)) ^ 2 : ℤ) : ℝ) := by
  simp only [normSq_apply, toPlane, sub_re, sub_im]
  push_cast
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  linear_combination (1 / 2 : ℝ) * ((w.y : ℝ) - v.y - (w.z - v.z)) ^ 2 * this

theorem HoneycombVertex.toPlane_injective : Function.Injective toPlane := by
  intro v w h
  have h₁ := normSq_toPlane_sub w v
  rw [h, sub_self, map_zero, mul_zero] at h₁
  have h₂ := Int.cast_eq_zero.1 h₁.symm
  have h₃ := v.sum_eq
  have h₄ := w.sum_eq
  have h₅ : v.x - w.x - (v.y - w.y) = 0 := by nlinarith
  have h₆ : v.y - w.y - (v.z - w.z) = 0 := by nlinarith
  ext <;> omega

/-- Two vertices of the honeycomb lattice are adjacent if and only if their distance is `1`. -/
theorem honeycomb_adj_iff_dist {v w : HoneycombVertex} :
    honeycomb.Adj v w ↔ dist v.toPlane w.toPlane = 1 := by
  have h₁ := normSq_toPlane_sub v w
  have h₃ := v.sum_eq
  have h₄ := w.sum_eq
  rw [dist_comm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq,
    one_pow]
  constructor
  · rintro ⟨i, rfl⟩
    have h₂ : ((step i v).x - v.x - ((step i v).y - v.y)) ^ 2 +
        ((step i v).y - v.y - ((step i v).z - v.z)) ^ 2 +
        ((step i v).z - v.z - ((step i v).x - v.x)) ^ 2 = 2 := by
      rcases h₃ with h₃ | h₃ <;> fin_cases i <;> simp [step, h₃]
    rw [h₂] at h₁
    push_cast at h₁
    linarith
  · intro h
    rw [h] at h₁
    have h₂ : (w.x - v.x - (w.y - v.y)) ^ 2 + (w.y - v.y - (w.z - v.z)) ^ 2 +
        (w.z - v.z - (w.x - v.x)) ^ 2 = 2 := by exact_mod_cast h₁.symm.trans (mul_one 2)
    obtain ⟨p, hp⟩ : ∃ p, p = w.x - v.x - (w.y - v.y) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = w.y - v.y - (w.z - v.z) := ⟨_, rfl⟩
    have hr : w.z - v.z - (w.x - v.x) = -p - q := by omega
    rw [← hp, ← hq, hr] at h₂
    have hp₁ : p ≤ 1 := by nlinarith [sq_nonneg (p + 2 * q)]
    have hp₂ : -1 ≤ p := by nlinarith [sq_nonneg (p + 2 * q)]
    have hq₁ : q ≤ 1 := by nlinarith [sq_nonneg (q + 2 * p)]
    have hq₂ : -1 ≤ q := by nlinarith [sq_nonneg (q + 2 * p)]
    have key : (w.y = v.y ∧ w.z = v.z) ∨ (w.x = v.x ∧ w.z = v.z) ∨ (w.x = v.x ∧ w.y = v.y) := by
      interval_cases p <;> interval_cases q <;> simp at h₂ <;> omega
    have hne : w ≠ v := by rintro rfl; simp at h
    have hne' : ¬ (w.x = v.x ∧ w.y = v.y ∧ w.z = v.z) := fun h ↦
      hne (HoneycombVertex.ext h.1 h.2.1 h.2.2)
    rcases key with h | h | h
    · refine ⟨0, HoneycombVertex.ext ?_ ?_ ?_⟩ <;> simp only [step] <;> omega
    · refine ⟨1, HoneycombVertex.ext ?_ ?_ ?_⟩ <;> simp only [step] <;> omega
    · refine ⟨2, HoneycombVertex.ext ?_ ?_ ?_⟩ <;> simp only [step] <;> omega

/-! ### Separation of edges -/

/-- The coordinate with index `i` of the vector `(a, b, c)`. -/
def coord {α : Type*} (a b c : α) (i : Fin 3) : α :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c

/-- The value of a linear form at a vertex. -/
def HoneycombVertex.form (a b c : ℤ) (v : HoneycombVertex) : ℤ := a * v.x + b * v.y + c * v.z

theorem HoneycombVertex.step_eq_of_sum_eq_zero {v : HoneycombVertex} (h : v.x + v.y + v.z = 0)
    (i : Fin 3) : (step i v).x = v.x + coord 1 0 0 i ∧ (step i v).y = v.y + coord 0 1 0 i ∧
      (step i v).z = v.z + coord 0 0 1 i := by
  fin_cases i <;> simp [step, coord, h]

theorem HoneycombVertex.step_eq_of_sum_eq_one {v : HoneycombVertex} (h : v.x + v.y + v.z = 1)
    (i : Fin 3) : (step i v).x = v.x - coord 1 0 0 i ∧ (step i v).y = v.y - coord 0 1 0 i ∧
      (step i v).z = v.z - coord 0 0 1 i := by
  fin_cases i <;> simp [step, coord, h] <;> ring

/-- The sum of the coordinates changes between `0` and `1` along an edge. -/
theorem HoneycombVertex.sum_step (i : Fin 3) (v : HoneycombVertex) :
    (step i v).x + (step i v).y + (step i v).z = 1 - (v.x + v.y + v.z) := by
  fin_cases i <;> simp only [step] <;> ring

theorem HoneycombVertex.form_step_of_sum_eq_zero {v : HoneycombVertex} (h : v.x + v.y + v.z = 0)
    (a b c : ℤ) (i : Fin 3) : (step i v).form a b c = v.form a b c + coord a b c i := by
  fin_cases i <;> simp [step, coord, form, h] <;> ring

theorem HoneycombVertex.form_step_of_sum_eq_one {v : HoneycombVertex} (h : v.x + v.y + v.z = 1)
    (a b c : ℤ) (i : Fin 3) : (step i v).form a b c = v.form a b c - coord a b c i := by
  fin_cases i <;> simp [step, coord, form, h] <;> ring

theorem Separated.swap_left {a b c d : ℂ} (h : Separated a b c d) : Separated b a c d :=
  let ⟨u, h₁, h₂, h₃, h₄⟩ := h
  ⟨u, h₃, h₄, h₁, h₂⟩

theorem Separated.swap_right {a b c d : ℂ} (h : Separated a b c d) : Separated a b d c :=
  let ⟨u, h₁, h₂, h₃, h₄⟩ := h
  ⟨u, h₂, h₁, h₄, h₃⟩

theorem separated_of_form {p q r s : HoneycombVertex} {a b c : ℤ} (h : a + b + c = 0)
    (h₁ : p.form a b c < r.form a b c) (h₂ : p.form a b c < s.form a b c)
    (h₃ : q.form a b c < r.form a b c) (h₄ : q.form a b c < s.form a b c) :
    Separated p.toPlane q.toPlane r.toPlane s.toPlane := by
  obtain ⟨u, hu⟩ := exists_planeDot a b c h
  have key {v w : HoneycombVertex} (h : v.form a b c < w.form a b c) :
      0 < planeDot u (w.toPlane - v.toPlane) := by
    rw [hu, Int.cast_pos]
    simp only [form] at h
    linarith
  exact ⟨u, key h₁, key h₂, key h₃, key h₄⟩

/-- The linear forms `x - y` and `2 x - y - z`, up to permutations and signs. -/
theorem exists_form (P : ℤ → ℤ → ℤ → Prop)
    (h : P 1 (-1) 0 ∨ P 1 0 (-1) ∨ P 0 1 (-1) ∨ P (-1) 1 0 ∨ P (-1) 0 1 ∨ P 0 (-1) 1 ∨
      P 2 (-1) (-1) ∨ P (-1) 2 (-1) ∨ P (-1) (-1) 2 ∨ P (-2) 1 1 ∨ P 1 (-2) 1 ∨ P 1 1 (-2)) :
    ∃ a b c : ℤ, a + b + c = 0 ∧ P a b c := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> exact ⟨_, _, _, rfl, h⟩

theorem exists_form_edges (i j : Fin 3) {x y z : ℤ} (h : x + y + z = 0)
    (h₀ : ¬ (x = 0 ∧ y = 0 ∧ z = 0))
    (h₁ : ¬ (x + coord 1 0 0 j = coord 1 0 0 i ∧ y + coord 0 1 0 j = coord 0 1 0 i ∧
      z + coord 0 0 1 j = coord 0 0 1 i)) :
    ∃ a b c : ℤ, a + b + c = 0 ∧
      0 < a * x + b * y + c * z + min 0 (coord a b c j) - max 0 (coord a b c i) := by
  apply exists_form
  fin_cases i <;> fin_cases j <;> simp only [coord] at * <;> omega

theorem exists_form_chord_zero {i j : Fin 3} (hij : i ≠ j) (k : Fin 3) {x y z : ℤ}
    (h : x + y + z = 0)
    (h₀ : ¬ (x + coord 1 0 0 k = coord 1 0 0 i ∧ y + coord 0 1 0 k = coord 0 1 0 i ∧
      z + coord 0 0 1 k = coord 0 0 1 i))
    (h₁ : ¬ (x + coord 1 0 0 k = coord 1 0 0 j ∧ y + coord 0 1 0 k = coord 0 1 0 j ∧
      z + coord 0 0 1 k = coord 0 0 1 j)) :
    ∃ a b c : ℤ, a + b + c = 0 ∧ 0 < a * x + b * y + c * z + min 0 (coord a b c k) -
      max (coord a b c i) (coord a b c j) := by
  apply exists_form
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | fin_cases k <;> simp only [coord] at * <;> omega

theorem exists_form_chord_one {i j : Fin 3} (hij : i ≠ j) (k : Fin 3) {x y z : ℤ}
    (h : x + y + z = -1)
    (h₀ : ¬ (x = -coord 1 0 0 i ∧ y = -coord 0 1 0 i ∧ z = -coord 0 0 1 i))
    (h₁ : ¬ (x = -coord 1 0 0 j ∧ y = -coord 0 1 0 j ∧ z = -coord 0 0 1 j)) :
    ∃ a b c : ℤ, a + b + c = 0 ∧ 0 < a * x + b * y + c * z + min 0 (coord a b c k) +
      min (coord a b c i) (coord a b c j) := by
  apply exists_form
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | fin_cases k <;> simp only [coord] at * <;> omega

/-- Two edges without a common vertex are separated. -/
theorem separated_edges {v w : HoneycombVertex} {i j : Fin 3} (h₁ : w ≠ v) (h₂ : w ≠ step i v)
    (h₃ : step j w ≠ v) (h₄ : step j w ≠ step i v) :
    Separated v.toPlane (step i v).toPlane w.toPlane (step j w).toPlane := by
  wlog hv : v.x + v.y + v.z = 0 generalizing v
  · have := this (v := step i v) h₂ (by rwa [step_step]) h₄ (by rwa [step_step])
      (by rw [sum_step]; have := v.sum_eq; omega)
    rw [step_step] at this
    exact this.swap_left
  wlog hw : w.x + w.y + w.z = 0 generalizing w
  · have := this (w := step j w) h₃ h₄ (by rwa [step_step]) (by rwa [step_step])
      (by rw [sum_step]; have := w.sum_eq; omega)
    rw [step_step] at this
    exact this.swap_right
  have hi := step_eq_of_sum_eq_zero hv i
  have hj := step_eq_of_sum_eq_zero hw j
  rw [Ne, HoneycombVertex.ext_iff] at h₁ h₄
  rw [hi.1, hi.2.1, hi.2.2, hj.1, hj.2.1, hj.2.2] at h₄
  obtain ⟨a, b, c, habc, h⟩ := exists_form_edges i j (x := w.x - v.x) (y := w.y - v.y)
    (z := w.z - v.z) (by linarith) (fun ⟨p, q, r⟩ ↦ h₁ ⟨by linarith, by linarith, by linarith⟩)
    (fun ⟨p, q, r⟩ ↦ h₄ ⟨by linarith, by linarith, by linarith⟩)
  have h' : a * (w.x - v.x) + b * (w.y - v.y) + c * (w.z - v.z) = w.form a b c - v.form a b c := by
    simp only [form]; ring
  rw [h'] at h
  clear h₁ h₂ h₃ h₄ hi hj h'
  refine separated_of_form habc ?_ ?_ ?_ ?_ <;>
    (try simp only [form_step_of_sum_eq_zero hv, form_step_of_sum_eq_zero hw]) <;> omega

/-- The segment between two neighbours of a vertex is separated from the edges which do not contain
one of the two neighbours. -/
theorem separated_chord {v w : HoneycombVertex} {i j k : Fin 3} (hij : i ≠ j) (h₁ : w ≠ step i v)
    (h₂ : w ≠ step j v) (h₃ : step k w ≠ step i v) (h₄ : step k w ≠ step j v) :
    Separated (step i v).toPlane (step j v).toPlane w.toPlane (step k w).toPlane := by
  wlog hw : w.x + w.y + w.z = 0 generalizing w
  · have := this (w := step k w) h₃ h₄ (by rwa [step_step]) (by rwa [step_step])
      (by rw [sum_step]; have := w.sum_eq; omega)
    rw [step_step] at this
    exact this.swap_right
  have hk := step_eq_of_sum_eq_zero hw k
  rw [Ne, HoneycombVertex.ext_iff] at h₁ h₂ h₃ h₄
  have h' (a b c : ℤ) : a * (w.x - v.x) + b * (w.y - v.y) + c * (w.z - v.z) =
      w.form a b c - v.form a b c := by
    simp only [form]; ring
  rcases v.sum_eq with hv | hv
  · have hi := step_eq_of_sum_eq_zero hv i
    have hj := step_eq_of_sum_eq_zero hv j
    rw [hi.1, hi.2.1, hi.2.2, hk.1, hk.2.1, hk.2.2] at h₃
    rw [hj.1, hj.2.1, hj.2.2, hk.1, hk.2.1, hk.2.2] at h₄
    obtain ⟨a, b, c, habc, h⟩ := exists_form_chord_zero hij k (x := w.x - v.x) (y := w.y - v.y)
      (z := w.z - v.z) (by linarith)
      (fun ⟨p, q, r⟩ ↦ h₃ ⟨by linarith, by linarith, by linarith⟩)
      (fun ⟨p, q, r⟩ ↦ h₄ ⟨by linarith, by linarith, by linarith⟩)
    rw [h'] at h
    clear h₁ h₂ h₃ h₄ hi hj hk h'
    refine separated_of_form habc ?_ ?_ ?_ ?_ <;>
      simp only [form_step_of_sum_eq_zero hv, form_step_of_sum_eq_zero hw] <;> omega
  · have hi := step_eq_of_sum_eq_one hv i
    have hj := step_eq_of_sum_eq_one hv j
    rw [hi.1, hi.2.1, hi.2.2] at h₁
    rw [hj.1, hj.2.1, hj.2.2] at h₂
    obtain ⟨a, b, c, habc, h⟩ := exists_form_chord_one hij k (x := w.x - v.x) (y := w.y - v.y)
      (z := w.z - v.z) (by linarith)
      (fun ⟨p, q, r⟩ ↦ h₁ ⟨by linarith, by linarith, by linarith⟩)
      (fun ⟨p, q, r⟩ ↦ h₂ ⟨by linarith, by linarith, by linarith⟩)
    rw [h'] at h
    clear h₁ h₂ h₃ h₄ hi hj hk h'
    refine separated_of_form habc ?_ ?_ ?_ ?_ <;>
      simp only [form_step_of_sum_eq_one hv, form_step_of_sum_eq_zero hw] <;> omega

/-! ### Angles between edges -/

/-- The direction of an edge with label `i`, from its end with coordinate sum `0`. -/
noncomputable def edgeDir (i : Fin 3) : ℂ :=
  ⟨coord 1 (-1 / 2) (-1 / 2) i, coord 0 (√3 / 2) (-(√3 / 2)) i⟩

/-- The turn between an edge with label `i` and a following edge with label `j ≠ i`, in units of
`π / 3`. For `i = j` the value is `0`, by convention. -/
def labelTurn (i j : Fin 3) : ℤ := if j = i + 1 then -1 else if i = j + 1 then 1 else 0

theorem labelTurn_comm (i j : Fin 3) : labelTurn j i = -labelTurn i j := by
  revert i j; decide

theorem HoneycombVertex.toPlane_step_sub (i : Fin 3) (v : HoneycombVertex) :
    (step i v).toPlane - v.toPlane = edgeDir i ∧ v.x + v.y + v.z = 0 ∨
      (step i v).toPlane - v.toPlane = -edgeDir i ∧ v.x + v.y + v.z = 1 := by
  rcases v.sum_eq with h | h
  · refine .inl ⟨?_, h⟩
    fin_cases i <;> apply Complex.ext <;> simp [toPlane, step, edgeDir, coord, h] <;> ring
  · refine .inr ⟨?_, h⟩
    fin_cases i <;> apply Complex.ext <;> simp [toPlane, step, edgeDir, coord, h] <;> ring

theorem edgeDir_ne_zero (i : Fin 3) : edgeDir i ≠ 0 := by
  intro h
  have := congrArg re h
  fin_cases i <;> simp [edgeDir, coord] at this

theorem turnAngle_eq_of_mul {z w : ℂ} {t : ℝ} (hz : z ≠ 0) (ht : t ∈ Set.Ioc (-π) π)
    (h : w = z * ⟨Real.cos t, Real.sin t⟩) : turnAngle z w = t := by
  have : (⟨Real.cos t, Real.sin t⟩ : ℂ) = Complex.cos t + Complex.sin t * I := by
    apply Complex.ext <;> simp [← ofReal_cos, ← ofReal_sin]
  rw [turnAngle, h, mul_div_cancel_left₀ _ hz, this, arg_cos_add_sin_mul_I ht]

theorem turnAngle_neg_neg (z w : ℂ) : turnAngle (-z) (-w) = turnAngle z w := by
  rw [turnAngle, turnAngle, neg_div_neg_eq]

theorem turnAngle_edgeDir {i j : Fin 3} (h : i ≠ j) :
    turnAngle (edgeDir i) (edgeDir j) = -(2 * labelTurn i j) * (π / 3) := by
  have hc : Real.cos (2 * (π / 3)) = -1 / 2 := by rw [Real.cos_two_mul, Real.cos_pi_div_three]; ring
  have hs : Real.sin (2 * (π / 3)) = √3 / 2 := by
    rw [Real.sin_two_mul, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have h₃ := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hπ := Real.pi_pos
  refine turnAngle_eq_of_mul (edgeDir_ne_zero i) ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [labelTurn] at h ⊢ <;> constructor <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [labelTurn] at h ⊢ <;> apply Complex.ext <;>
      simp [edgeDir, coord, hc, hs] <;> linarith

theorem turnAngle_edgeDir_neg {i j : Fin 3} (h : i ≠ j) :
    turnAngle (edgeDir i) (-edgeDir j) = labelTurn i j * (π / 3) := by
  have h₃ := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hπ := Real.pi_pos
  refine turnAngle_eq_of_mul (edgeDir_ne_zero i) ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [labelTurn] at h ⊢ <;> constructor <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [labelTurn] at h ⊢ <;> apply Complex.ext <;>
      simp only [edgeDir, coord, neg_mul, one_mul, neg_re, neg_im, mul_re, mul_im] <;> linarith

/-- The turning angle at `v` of a path that comes along the edge `i` and goes on along the edge
`j`. -/
theorem turnAngle_step {i j : Fin 3} (h : i ≠ j) (v : HoneycombVertex) :
    turnAngle (v.toPlane - (step i v).toPlane) ((step j v).toPlane - v.toPlane) =
      labelTurn i j * (π / 3) := by
  rw [← turnAngle_edgeDir_neg h, ← neg_sub (step i v).toPlane]
  rcases v.toPlane_step_sub i with ⟨hi, hv⟩ | ⟨hi, hv⟩ <;>
    rcases v.toPlane_step_sub j with ⟨hj, hv'⟩ | ⟨hj, hv'⟩ <;> try omega
  · rw [hi, hj, ← turnAngle_neg_neg, neg_neg]
  · rw [hi, hj, neg_neg]

/-- The turning of a closed path that leaves `v` along the edge `i` and comes back along the edge
`j`, as given by `turning_loop`. -/
theorem turnAngle_loop {i j : Fin 3} (h : i ≠ j) (v : HoneycombVertex) :
    2 * turnAngle ((step i v).toPlane - v.toPlane) ((step j v).toPlane - v.toPlane) +
        turnAngle ((step j v).toPlane - v.toPlane) (v.toPlane - (step i v).toPlane) =
      -(5 * labelTurn i j) * (π / 3) := by
  have h₁ := turnAngle_edgeDir h
  have h₂ := turnAngle_edgeDir_neg h.symm
  rw [labelTurn_comm] at h₂
  push_cast at h₂
  rw [← neg_sub (step i v).toPlane]
  rcases v.toPlane_step_sub i with ⟨hi, hv⟩ | ⟨hi, hv⟩ <;>
    rcases v.toPlane_step_sub j with ⟨hj, hv'⟩ | ⟨hj, hv'⟩ <;> try omega
  · rw [hi, hj, h₁, h₂]; ring
  · rw [hi, hj, turnAngle_neg_neg, turnAngle_neg_neg, h₁, h₂]; ring

/-- Two different edges at a vertex are not opposite. -/
theorem corner_step {i j : Fin 3} (h : i ≠ j) (v : HoneycombVertex) :
    Corner (step i v).toPlane v.toPlane (step j v).toPlane := by
  have key (a b c : ℤ) (habc : a + b + c = 0) (h₁ : (step i v).form a b c < v.form a b c)
      (h₂ : v.form a b c < (step j v).form a b c) :
      Corner (step i v).toPlane v.toPlane (step j v).toPlane := by
    obtain ⟨u, hu⟩ := exists_planeDot a b c habc
    refine ⟨u, ?_, ?_⟩ <;> rw [hu, Int.cast_pos] <;> simp only [form] at h₁ h₂ <;> linarith
  rcases v.sum_eq with hv | hv
  · refine key (coord 1 0 0 j - coord 1 0 0 i) (coord 0 1 0 j - coord 0 1 0 i)
      (coord 0 0 1 j - coord 0 0 1 i) ?_ ?_ ?_ <;>
    (try simp only [form_step_of_sum_eq_zero hv]) <;> fin_cases i <;> fin_cases j <;>
      simp [coord] at h ⊢
  · refine key (coord 1 0 0 i - coord 1 0 0 j) (coord 0 1 0 i - coord 0 1 0 j)
      (coord 0 0 1 i - coord 0 0 1 j) ?_ ?_ ?_ <;>
    (try simp only [form_step_of_sum_eq_one hv]) <;> fin_cases i <;> fin_cases j <;>
      simp [coord] at h ⊢

/-- The scalar product with the direction of the edge `i` at `v`. -/
theorem planeDot_step (i : Fin 3) (v w : HoneycombVertex) :
    2 * planeDot ((step i v).toPlane - v.toPlane) (w.toPlane - v.toPlane) =
      (((1 - 2 * (v.x + v.y + v.z)) * (3 * coord (w.x - v.x) (w.y - v.y) (w.z - v.z) i -
        (w.x + w.y + w.z - (v.x + v.y + v.z))) : ℤ) : ℝ) := by
  have h₃ := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases i <;> simp only [planeDot, toPlane, step, coord, sub_re, sub_im] <;> push_cast
  · ring
  · linear_combination ((1 - 2 * ((v.x : ℝ) + v.y + v.z)) * (w.y - w.z - (v.y - v.z)) / 2) * h₃
  · linear_combination (-(1 - 2 * ((v.x : ℝ) + v.y + v.z)) * (w.y - w.z - (v.y - v.z)) / 2) * h₃

end TruthMines.Core.Probability.StatMech.SelfAvoidingWalk
