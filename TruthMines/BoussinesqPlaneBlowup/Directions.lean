import TruthMines.BoussinesqPlaneBlowup.NewtonLimit

/-!
# Coordinate directions and repeated derivatives

The labels have two slow directions `ax 0`, `ax 1` and the phase direction `ax 2`. The gradient of a
wave of frequency `N` with label covector `n` uses the directions `waveDir N n i = ax i + N n_i ax 2`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {B B₁ B₂ : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Shift B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [Shift B₂]

/-- The coordinate directions of `(a₁, a₂, z)`. -/
def ax (i : Fin 3) : Shifts := if i = 0 then (1, 0, 0) else if i = 1 then (0, 1, 0) else (0, 0, 1)

/-- The directions of the full gradient of a wave. -/
def waveDir (N : ℝ) (n : Fin 2 → ℝ) (i : Fin 2) : Shifts :=
  if i = 0 then (1, 0, N * n 0) else (0, 1, N * n 1)

/-- Repeated derivatives along the coordinate directions. -/
noncomputable def dirs (w : List (Fin 3)) (x : B) : B := w.foldr (fun i y => dir (ax i) y) x

/-- Independence of the phase. -/
def Flat (x : B) : Prop := ∀ s : ℝ, shift (0, 0, s) x = x

theorem nnnorm_ax_le (i : Fin 3) : ‖ax i‖₊ ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  fin_cases i <;> simp [ax, Prod.norm_def]

@[simp] theorem dirs_nil (x : B) : dirs [] x = x := rfl

@[simp] theorem dirs_cons (i : Fin 3) (w : List (Fin 3)) (x : B) :
    dirs (i :: w) x = dir (ax i) (dirs w x) := rfl

theorem dirs_append (w w' : List (Fin 3)) (x : B) : dirs (w ++ w') x = dirs w (dirs w' x) := by
  rw [dirs, dirs, dirs, List.foldr_append]

theorem IsSmooth.dirs {x : B} (hx : IsSmooth x) (w : List (Fin 3)) : IsSmooth (dirs w x) := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact ih.dir _

theorem dirs_add {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) (w : List (Fin 3)) :
    dirs w (x + y) = dirs w x + dirs w y := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [dirs_cons, ih, dir_add (hx.dirs w) (hy.dirs w)]; rfl

theorem dirs_sub {x y : B} (hx : IsSmooth x) (hy : IsSmooth y) (w : List (Fin 3)) :
    dirs w (x - y) = dirs w x - dirs w y := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [dirs_cons, ih, dir_sub (hx.dirs w) (hy.dirs w)]; rfl

theorem dirs_smul (c : ℝ) {x : B} (hx : IsSmooth x) (w : List (Fin 3)) :
    dirs w (c • x) = c • dirs w x := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [dirs_cons, ih, dir_smul c (hx.dirs w)]; rfl

theorem dirs_map (L : B₁ →L[ℝ] B₂) (hL : ∀ v x, L (shift v x) = shift v (L x)) {x : B₁}
    (hx : IsSmooth x) (w : List (Fin 3)) : dirs w (L x) = L (dirs w x) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [dirs_cons, ih, dir_map L hL (hx.dirs w)]; rfl

theorem dirs_dir {x : B} (hx : IsSmooth x) (e : Shifts) (w : List (Fin 3)) :
    dirs w (dir e x) = dir e (dirs w x) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [dirs_cons, ih, dir_comm (hx.dirs w)]; rfl

theorem dir_waveDir (N : ℝ) (n : Fin 2 → ℝ) (i : Fin 2) (x : B) :
    dir (waveDir N n i) x = dir (ax i.castSucc) x + (N * n i) • dir (ax 2) x := by
  have h : waveDir N n i = ax i.castSucc + (N * n i) • ax 2 := by
    fin_cases i <;> simp [waveDir, ax]
  rw [h, dir_add_left, dir_smul_left]

/-- Repeated derivatives are bounded by the analytic norm. -/
theorem anorm_dirs_le {ρ' σ : ℝ≥0} (hσ : 0 < σ) {x : B} (hx : IsSmooth x) (w : List (Fin 3)) :
    anorm ρ' (dirs w x) ≤ ((σ⁻¹ ^ w.length : ℝ≥0) : ℝ≥0∞) * anorm (ρ' + w.length * σ) x := by
  induction w generalizing ρ' with
  | nil => simp
  | cons i w ih =>
    have h1 : anorm ρ' (dir (ax i) (dirs w x)) ≤
        ((σ⁻¹ : ℝ≥0) : ℝ≥0∞) * anorm (ρ' + σ) (dirs w x) := by
      refine (anorm_dir_le hσ le_rfl (hx.dirs w) (ax i)).trans ?_
      gcongr
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (nnnorm_ax_le i)
    refine h1.trans ?_
    calc _ ≤ ((σ⁻¹ : ℝ≥0) : ℝ≥0∞) * (((σ⁻¹ ^ w.length : ℝ≥0) : ℝ≥0∞) *
          anorm (ρ' + σ + w.length * σ) x) := by gcongr; exact ih
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.coe_mul, List.length_cons, pow_succ']
        congr 2
        push_cast; ring

theorem Flat.dir_ax_two {x : B} (hx : Flat x) : dir (ax 2) x = 0 := by
  by_cases hd : DifferentiableAt ℝ (orb x) 0
  · have h1 : HasDerivAt (fun s : ℝ => orb x (s • ax 2)) (fderiv ℝ (orb x) 0 (ax 2)) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => s • ax 2) ((1 : ℝ) • ax 2) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (ax 2)
      have h3 : HasFDerivAt (orb x) (fderiv ℝ (orb x) 0) ((0 : ℝ) • ax 2) := by
        rw [zero_smul]; exact hd.hasFDerivAt
      have h4 := h3.comp_hasDerivAt (0 : ℝ) h2
      rwa [one_smul] at h4
    have h2 : (fun s : ℝ => orb x (s • ax 2)) = fun _ => x := funext fun s => by
      have h3 : s • ax 2 = (0, 0, s) := by simp [ax]
      rw [h3]; exact hx s
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  · rw [dir, fderiv_zero_of_not_differentiableAt hd]; rfl

theorem Flat.dir_waveDir {x : B} (hx : Flat x) (N : ℝ) (n : Fin 2 → ℝ) (i : Fin 2) :
    dir (waveDir N n i) x = dir (ax i.castSucc) x := by
  rw [BoussinesqPlaneBlowup.dir_waveDir, hx.dir_ax_two, smul_zero, add_zero]

theorem Flat.dir {x : B} (hx : Flat x) (hs : IsSmooth x) (e : Shifts) : Flat (dir e x) := by
  intro s
  have h := dir_map ((shift (0, 0, s) : B →ₗᵢ[ℝ] B).toContinuousLinearMap) (fun v y => by
    change shift (0, 0, s) (shift v y) = shift v (shift (0, 0, s) y)
    rw [← shift_add, ← shift_add, add_comm]) hs e
  change BoussinesqPlaneBlowup.dir e (shift (0, 0, s) x) = shift (0, 0, s) (BoussinesqPlaneBlowup.dir e x) at h
  rw [← h, hx s]

theorem Flat.map {x : B₁} (hx : Flat x) (L : B₁ →L[ℝ] B₂)
    (hL : ∀ v x, L (shift v x) = shift v (L x)) : Flat (L x) := fun s => by
  rw [← hL, hx s]

theorem Flat.add {x y : B} (hx : Flat x) (hy : Flat y) : Flat (x + y) := fun s => by
  rw [map_add, hx s, hy s]

theorem Flat.sub {x y : B} (hx : Flat x) (hy : Flat y) : Flat (x - y) := fun s => by
  rw [map_sub, hx s, hy s]

theorem Flat.smul {x : B} (hx : Flat x) (c : ℝ) : Flat (c • x) := fun s => by
  rw [map_smul, hx s]

end TruthMines.BoussinesqPlaneBlowup
