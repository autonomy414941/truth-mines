module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exterior 4D Asymptotic Decay, Odd-Harmonic Barriers, and Interpolation

This module provides the analytic engine for §10.2 of the 5D vacuum black-lens
asymptotic flatness reduction:
1. Smooth exterior decay `DecayInf` on `ℝ⁴` measured in coordinate partial
   derivatives `partialIter` with respect to the Euclidean radius `rad4`.
2. Explicit 4D odd-harmonic barrier `Z m * rad4 Z ^ (-(b + 1))` with exact
   Laplacian `-(b + 1) * (3 - b) * Z m * rad4 Z ^ (-(b + 3))` (`0 < b < 3`),
   and the pointwise maximum principle on compact half-annuli, yielding the
   sharp C⁰ decay bound `odd_laplacian_decay_C0`.
3. 1D Lagrange-Taylor interpolation (`interp_first_deriv`) lifting C⁰ decay and
   ambient `O_∞(r^{-α})` bounds to `O_∞(r^{-b'})` for every `b' < b` by
   induction on derivative order.
4. The combined exterior Poisson decay bootstrap `odd_laplacian_decayInf` and
   algebra closure properties of `DecayInf`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics

noncomputable section

open Set Filter Topology Polynomial
open scoped ContDiff BigOperators

/-- Four-dimensional spatial coordinates `Z = (Z₁, Z₂, Z₃, Z₄)`. -/
abbrev Vec4 := Fin 4 → ℝ

/-- Standard basis vector in `ℝ⁴`. -/
def e4 (i : Fin 4) : Vec4 := Pi.single i 1

/-- Euclidean norm `l(Z) = √(∑ Zᵢ²)` on `ℝ⁴`. -/
def rad4 (Z : Vec4) : ℝ := Real.sqrt (∑ i : Fin 4, (Z i) ^ 2)

/-- Open exterior region `{Z ∈ ℝ⁴ | R₀ < rad4 Z}`. -/
def ext4 (R₀ : ℝ) : Set Vec4 := {Z | R₀ < rad4 Z}

/-- Coordinate sign-flip reflection `Zₘ ↦ -Zₘ` in `ℝ⁴`. -/
def reflect4 (m : Fin 4) (Z : Vec4) : Vec4 := fun i => if i = m then -Z i else Z i

/-- Coordinate partial derivative along `e4 i`. -/
def D4 (i : Fin 4) (f : Vec4 → ℝ) (Z : Vec4) : ℝ := fderiv ℝ f Z (e4 i)

/-- Iterated coordinate partial derivative along a list of directions. -/
def partialIter : List (Fin 4) → (Vec4 → ℝ) → Vec4 → ℝ
  | [], f => f
  | i :: is, f => D4 i (partialIter is f)

/-- Four-dimensional Euclidean Laplacian `Δ u = ∑ᵢ ∂ᵢ² u`. -/
def lap4 (f : Vec4 → ℝ) (Z : Vec4) : ℝ := ∑ i : Fin 4, D4 i (D4 i f) Z

/-- Pointwise C⁰ exterior decay `|f(Z)| ≤ C l(Z)^{-α}` on `ext4 R₀`. -/
def DecayC0 (f : Vec4 → ℝ) (R₀ α : ℝ) : Prop :=
  ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z → |f Z| ≤ C * (rad4 Z) ^ (-α)

/-- Smooth exterior decay `O_∞(l^{-α})`: `f` is smooth on `ext4 R₀` and every
iterated coordinate partial derivative of order `|L|` decays like `l^{-α - |L|}`. -/
def DecayInf (f : Vec4 → ℝ) (R₀ α : ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (ext4 R₀) ∧
  ∀ L : List (Fin 4), ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z →
    |partialIter L f Z| ≤ C * (rad4 Z) ^ (-α - (L.length : ℝ))

/-! ## Basic properties of `rad4`, `ext4`, and `reflect4` -/

theorem rad4_nonneg (Z : Vec4) : 0 ≤ rad4 Z := Real.sqrt_nonneg _

theorem rad4_sq (Z : Vec4) : (rad4 Z) ^ 2 = ∑ i : Fin 4, (Z i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem sq_le_rad4_sq (Z : Vec4) (i : Fin 4) : (Z i) ^ 2 ≤ (rad4 Z) ^ 2 := by
  rw [rad4_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (Z j)) (Finset.mem_univ i)

theorem abs_le_rad4 (Z : Vec4) (i : Fin 4) : |Z i| ≤ rad4 Z := by
  have h1 := sq_le_rad4_sq Z i
  have h2 := rad4_nonneg Z
  nlinarith [sq_abs (Z i)]

theorem norm_le_rad4 (Z : Vec4) : ‖Z‖ ≤ rad4 Z := by
  rw [pi_norm_le_iff_of_nonneg (rad4_nonneg Z)]
  intro i
  simpa [Real.norm_eq_abs] using abs_le_rad4 Z i

theorem rad4_le_two_norm (Z : Vec4) : rad4 Z ≤ 2 * ‖Z‖ := by
  have hsum : ∑ i : Fin 4, (Z i) ^ 2 ≤ 4 * ‖Z‖ ^ 2 := by
    have h1 : ∀ i : Fin 4, (Z i) ^ 2 ≤ ‖Z‖ ^ 2 := fun i => by
      have hi : |Z i| ≤ ‖Z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm Z i
      calc (Z i) ^ 2 = |Z i| ^ 2 := (sq_abs (Z i)).symm
        _ ≤ ‖Z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
    calc ∑ i : Fin 4, (Z i) ^ 2 ≤ ∑ _i : Fin 4, ‖Z‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = 4 * ‖Z‖ ^ 2 := by simp
  have h2 : 0 ≤ 2 * ‖Z‖ := by positivity
  rw [rad4]
  exact Real.sqrt_le_iff.mpr ⟨h2, by nlinarith⟩

theorem rad4_add_le (X Y : Vec4) : rad4 (X + Y) ≤ rad4 X + rad4 Y := by
  have hcs : ∑ i : Fin 4, X i * Y i ≤ rad4 X * rad4 Y := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ X Y
    simpa [rad4] using h
  have hsq : (rad4 (X + Y)) ^ 2 ≤ (rad4 X + rad4 Y) ^ 2 := by
    rw [rad4_sq, add_sq, rad4_sq, rad4_sq]
    have hexp : ∑ i : Fin 4, ((X + Y) i) ^ 2 =
        (∑ i : Fin 4, (X i) ^ 2) + 2 * (∑ i : Fin 4, X i * Y i) + ∑ i : Fin 4, (Y i) ^ 2 := by
      simp_rw [Pi.add_apply, add_sq, Finset.sum_add_distrib]
      have hmid : ∑ i : Fin 4, 2 * X i * Y i = 2 * ∑ i : Fin 4, X i * Y i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmid]
    rw [hexp]
    linarith
  nlinarith [rad4_nonneg (X + Y), rad4_nonneg X, rad4_nonneg Y]

theorem rad4_sub_ge (X Y : Vec4) : rad4 X - rad4 Y ≤ rad4 (X + Y) := by
  have h := rad4_add_le (X + Y) (-Y)
  have heq : X + Y + -Y = X := by abel
  have hneg : rad4 (-Y) = rad4 Y := by simp [rad4]
  rw [heq, hneg] at h
  linarith

theorem rad4_smul (c : ℝ) (Z : Vec4) : rad4 (c • Z) = |c| * rad4 Z := by
  unfold rad4
  have h : ∑ i : Fin 4, (c * Z i) ^ 2 = c ^ 2 * ∑ i : Fin 4, (Z i) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem rad4_e4 (i : Fin 4) : rad4 (e4 i) = 1 := by
  unfold rad4 e4
  have h : ∑ j : Fin 4, ((Pi.single i (1 : ℝ) : Vec4) j) ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, Real.sqrt_one]

@[fun_prop]
theorem continuous_rad4 : Continuous rad4 := by
  unfold rad4
  fun_prop

theorem isOpen_ext4 (R₀ : ℝ) : IsOpen (ext4 R₀) :=
  isOpen_lt continuous_const continuous_rad4

theorem rad4_reflect4 (m : Fin 4) (Z : Vec4) : rad4 (reflect4 m Z) = rad4 Z := by
  unfold rad4 reflect4
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem reflect4_invol (m : Fin 4) (Z : Vec4) : reflect4 m (reflect4 m Z) = Z := by
  ext i
  simp only [reflect4]
  split_ifs <;> ring

theorem reflect4_eq_self_of_zero {m : Fin 4} {Z : Vec4} (h : Z m = 0) :
    reflect4 m Z = Z := by
  ext i
  simp only [reflect4]
  split_ifs with hi
  · subst hi; simp [h]
  · rfl

theorem odd_zero_on_plane {u : Vec4 → ℝ} {m : Fin 4} {R₀ : ℝ}
    (hodd : ∀ Z, R₀ < rad4 Z → u (reflect4 m Z) = -u Z)
    {Z : Vec4} (hR : R₀ < rad4 Z) (hz : Z m = 0) : u Z = 0 := by
  have h := hodd Z hR
  rw [reflect4_eq_self_of_zero hz] at h
  linarith

/-! ## Coordinate derivative calculus on open sets -/

theorem hasDerivAt_line_of_differentiableAt {f : Vec4 → ℝ} {Z : Vec4} (i : Fin 4)
    (hf : DifferentiableAt ℝ f Z) :
    HasDerivAt (fun t : ℝ => f (Z + t • e4 i)) (D4 i f Z) 0 := by
  have hline : HasDerivAt (fun t : ℝ => Z + t • e4 i) (e4 i) (0 : ℝ) := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).smul_const (e4 i)).const_add Z
  have hZ0 : Z + (0 : ℝ) • e4 i = Z := by simp
  have hf0 : HasFDerivAt f (fderiv ℝ f Z) (Z + (0 : ℝ) • e4 i) := hZ0.symm ▸ hf.hasFDerivAt
  simpa [D4] using! hf0.comp_hasDerivAt (0 : ℝ) hline

theorem D4_eq_deriv_line {f : Vec4 → ℝ} {Z : Vec4} (i : Fin 4)
    (hf : DifferentiableAt ℝ f Z) :
    D4 i f Z = deriv (fun t : ℝ => f (Z + t • e4 i)) 0 :=
  (hasDerivAt_line_of_differentiableAt i hf).deriv.symm

theorem hasDerivAt_line_at {f : Vec4 → ℝ} {Z : Vec4} {t : ℝ} (i : Fin 4)
    (hf : DifferentiableAt ℝ f (Z + t • e4 i)) :
    HasDerivAt (fun s : ℝ => f (Z + s • e4 i)) (D4 i f (Z + t • e4 i)) t := by
  have hline : HasDerivAt (fun s : ℝ => Z + s • e4 i) (e4 i) t := by
    simpa using! ((hasDerivAt_id' t).smul_const (e4 i)).const_add Z
  exact hf.hasFDerivAt.comp_hasDerivAt t hline

theorem contDiffOn_D4 {f : Vec4 → ℝ} {s : Set Vec4} {n : WithTop ℕ∞}
    (hs : IsOpen s) (hf : ContDiffOn ℝ (n + 1) f s) (i : Fin 4) :
    ContDiffOn ℝ n (D4 i f) s := by
  have hfd : ContDiffOn ℝ n (fderiv ℝ f) s :=
    (hf.fderivWithin hs.uniqueDiffOn le_rfl).congr fun x hx => (fderivWithin_of_isOpen hs hx).symm
  exact (ContinuousLinearMap.apply ℝ ℝ (e4 i)).contDiff.comp_contDiffOn hfd

theorem contDiffOn_D4_one {f : Vec4 → ℝ} {s : Set Vec4}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) (i : Fin 4) :
    ContDiffOn ℝ 1 (D4 i f) s :=
  contDiffOn_D4 (n := 1) hs (by simpa [show (1 + 1 : WithTop ℕ∞) = 2 by rfl] using hf) i

theorem contDiffOn_D4_top {f : Vec4 → ℝ} {s : Set Vec4}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (i : Fin 4) :
    ContDiffOn ℝ ∞ (D4 i f) s :=
  contDiffOn_D4 hs (by simpa using hf) i

theorem contDiffOn_partialIter {f : Vec4 → ℝ} {s : Set Vec4}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    ∀ L : List (Fin 4), ContDiffOn ℝ ∞ (partialIter L f) s
  | [] => hf
  | i :: is => contDiffOn_D4_top hs (contDiffOn_partialIter hs hf is) i

theorem D4_congr_open {f g : Vec4 → ℝ} {s : Set Vec4} {Z : Vec4} (i : Fin 4)
    (hs : IsOpen s) (hZ : Z ∈ s) (hfg : ∀ x ∈ s, f x = g x) :
    D4 i f Z = D4 i g Z := by
  have heq : f =ᶠ[𝓝 Z] g := Filter.mem_of_superset (hs.mem_nhds hZ) hfg
  simp [D4, heq.fderiv_eq]

theorem partialIter_congr_open {f g : Vec4 → ℝ} {s : Set Vec4}
    (hs : IsOpen s) (hfg : ∀ x ∈ s, f x = g x) :
    ∀ L : List (Fin 4), ∀ Z ∈ s, partialIter L f Z = partialIter L g Z
  | [], Z, hZ => hfg Z hZ
  | i :: is, _, hZ => D4_congr_open i hs hZ (partialIter_congr_open hs hfg is)

theorem partialIter_append (L1 L2 : List (Fin 4)) (f : Vec4 → ℝ) :
    partialIter (L1 ++ L2) f = partialIter L1 (partialIter L2 f) := by
  induction L1 with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, partialIter, ih]

theorem D4_add {f g : Vec4 → ℝ} {Z : Vec4} (i : Fin 4)
    (hf : DifferentiableAt ℝ f Z) (hg : DifferentiableAt ℝ g Z) :
    D4 i (fun x => f x + g x) Z = D4 i f Z + D4 i g Z := by
  simp [D4, fderiv_fun_add hf hg]

theorem D4_sub {f g : Vec4 → ℝ} {Z : Vec4} (i : Fin 4)
    (hf : DifferentiableAt ℝ f Z) (hg : DifferentiableAt ℝ g Z) :
    D4 i (fun x => f x - g x) Z = D4 i f Z - D4 i g Z := by
  simp [D4, fderiv_fun_sub hf hg]

theorem D4_neg {f : Vec4 → ℝ} {Z : Vec4} (i : Fin 4) :
    D4 i (fun x => -f x) Z = -D4 i f Z := by
  simp [D4, fderiv_fun_neg]

theorem D4_const_mul {f : Vec4 → ℝ} {Z : Vec4} (c : ℝ) (i : Fin 4)
    (hf : DifferentiableAt ℝ f Z) :
    D4 i (fun x => c * f x) Z = c * D4 i f Z := by
  simp [D4, fderiv_const_mul hf]

theorem D4_mul {f g : Vec4 → ℝ} {Z : Vec4} (i : Fin 4)
    (hf : DifferentiableAt ℝ f Z) (hg : DifferentiableAt ℝ g Z) :
    D4 i (fun x => f x * g x) Z = D4 i f Z * g Z + f Z * D4 i g Z := by
  have h : HasDerivAt (fun t : ℝ => f (Z + t • e4 i) * g (Z + t • e4 i))
      (D4 i f Z * g Z + f Z * D4 i g Z) 0 := by
    simpa only [zero_smul, add_zero] using!
      (hasDerivAt_line_of_differentiableAt i hf).fun_mul (hasDerivAt_line_of_differentiableAt i hg)
  have h2 := hasDerivAt_line_of_differentiableAt i (hf.mul hg)
  exact h2.unique h

theorem D4_inv {f : Vec4 → ℝ} {Z : Vec4} (i : Fin 4)
    (hf : DifferentiableAt ℝ f Z) (hne : f Z ≠ 0) :
    D4 i (fun x => (f x)⁻¹) Z = -(D4 i f Z * ((f Z)⁻¹ * (f Z)⁻¹)) := by
  have hne0 : f (Z + (0 : ℝ) • e4 i) ≠ 0 := by simpa using hne
  have h : HasDerivAt (fun t : ℝ => (f (Z + t • e4 i))⁻¹) (-D4 i f Z / (f Z) ^ 2) 0 := by
    simpa only [zero_smul, add_zero] using! (hasDerivAt_line_of_differentiableAt i hf).inv hne0
  have h2 : HasDerivAt (fun t : ℝ => (f (Z + t • e4 i))⁻¹) (D4 i (fun x => (f x)⁻¹) Z) 0 :=
    hasDerivAt_line_of_differentiableAt i (hf.inv hne)
  rw [h2.unique h]
  field_simp

theorem D4_const (c : ℝ) (i : Fin 4) (Z : Vec4) : D4 i (fun _ => c) Z = 0 := by
  simp [D4]

theorem D4_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Vec4 → ℝ) {Z : Vec4} (i : Fin 4)
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) Z) :
    D4 i (fun x => ∑ a ∈ s, f a x) Z = ∑ a ∈ s, D4 i (f a) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D4]
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) Z := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun x => ∑ b ∈ s, f b x) Z :=
      DifferentiableAt.fun_sum fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]
    rw [D4_add i hfa hfs, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

theorem lap4_add {f g : Vec4 → ℝ} {Z : Vec4}
    (hf : ContDiffAt ℝ 2 f Z) (hg : ContDiffAt ℝ 2 g Z) :
    lap4 (fun x => f x + g x) Z = lap4 f Z + lap4 g Z := by
  unfold lap4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hopen : ∃ U, IsOpen U ∧ Z ∈ U ∧ ContDiffOn ℝ 2 f U ∧ ContDiffOn ℝ 2 g U := by
    obtain ⟨U1, hU1, h1⟩ := hf.contDiffOn le_rfl (by simp)
    obtain ⟨U2, hU2, h2⟩ := hg.contDiffOn le_rfl (by simp)
    obtain ⟨V1, hV1s, hV1o, hZV1⟩ := mem_nhds_iff.mp hU1
    obtain ⟨V2, hV2s, hV2o, hZV2⟩ := mem_nhds_iff.mp hU2
    exact ⟨V1 ∩ V2, hV1o.inter hV2o, ⟨hZV1, hZV2⟩,
      h1.mono (inter_subset_left.trans hV1s), h2.mono (inter_subset_right.trans hV2s)⟩
  obtain ⟨U, hUo, hZU, hfU, hgU⟩ := hopen
  have heq : D4 i (fun x => f x + g x) =ᶠ[𝓝 Z] fun x => D4 i f x + D4 i g x := by
    filter_upwards [hUo.mem_nhds hZU] with x hx
    exact D4_add i (hfU.differentiableOn (by decide) x hx |>.differentiableAt (hUo.mem_nhds hx))
      (hgU.differentiableOn (by decide) x hx |>.differentiableAt (hUo.mem_nhds hx))
  have hdf : DifferentiableAt ℝ (D4 i f) Z :=
    ((contDiffOn_D4_one hUo hfU i).differentiableOn (by decide) Z hZU).differentiableAt
      (hUo.mem_nhds hZU)
  have hdg : DifferentiableAt ℝ (D4 i g) Z :=
    ((contDiffOn_D4_one hUo hgU i).differentiableOn (by decide) Z hZU).differentiableAt
      (hUo.mem_nhds hZU)
  rw [D4, heq.fderiv_eq]
  exact D4_add i hdf hdg

theorem lap4_sub {f g : Vec4 → ℝ} {Z : Vec4}
    (hf : ContDiffAt ℝ 2 f Z) (hg : ContDiffAt ℝ 2 g Z) :
    lap4 (fun x => f x - g x) Z = lap4 f Z - lap4 g Z := by
  have h1 := lap4_add hf hg.neg
  have hneg : lap4 (fun x => -g x) Z = -lap4 g Z := by
    unfold lap4
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : D4 i (fun x => -g x) = fun x => -D4 i g x := by ext x; exact D4_neg i
    rw [heq, D4_neg]
  simpa [sub_eq_add_neg, hneg] using h1

theorem lap4_const_add {f : Vec4 → ℝ} {Z : Vec4} (c : ℝ) (hf : ContDiffAt ℝ 2 f Z) :
    lap4 (fun x => f x + c) Z = lap4 f Z := by
  have h := lap4_add hf (contDiffAt_const (c := c))
  have hc : lap4 (fun _ => c) Z = 0 := by
    unfold lap4
    refine Finset.sum_eq_zero fun i _ => ?_
    have heq : D4 i (fun _ => c) = fun _ => 0 := by ext x; exact D4_const c i x
    rw [heq, D4_const]
  rw [h, hc, add_zero]

theorem lap4_const_mul {f : Vec4 → ℝ} {Z : Vec4} (c : ℝ) (hf : ContDiffAt ℝ 2 f Z) :
    lap4 (fun x => c * f x) Z = c * lap4 f Z := by
  unfold lap4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVs, hVo, hZV⟩ := mem_nhds_iff.mp hU
  have hfV := hfU.mono hVs
  have heq : D4 i (fun x => c * f x) =ᶠ[𝓝 Z] fun x => c * D4 i f x := by
    filter_upwards [hVo.mem_nhds hZV] with x hx
    exact D4_const_mul c i ((hfV.differentiableOn (by decide) x hx).differentiableAt (hVo.mem_nhds hx))
  have hdf : DifferentiableAt ℝ (D4 i f) Z :=
    ((contDiffOn_D4_one hVo hfV i).differentiableOn (by decide) Z hZV).differentiableAt
      (hVo.mem_nhds hZV)
  rw [D4, heq.fderiv_eq]
  exact D4_const_mul c i hdf

theorem differentiableAt_coord (m : Fin 4) (Z : Vec4) :
    DifferentiableAt ℝ (fun x : Vec4 => x m) Z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).differentiableAt

theorem contDiff_coord (m : Fin 4) : ContDiff ℝ ∞ (fun x : Vec4 => x m) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).contDiff

theorem D4_reflect4 {u : Vec4 → ℝ} {m i : Fin 4} {Z : Vec4}
    (hu : DifferentiableAt ℝ u (reflect4 m Z)) :
    D4 i (fun x => u (reflect4 m x)) Z = (if i = m then -1 else 1) * D4 i u (reflect4 m Z) := by
  have hdiff : DifferentiableAt ℝ (fun x => u (reflect4 m x)) Z := by
    have href : DifferentiableAt ℝ (reflect4 m) Z := by
      refine differentiableAt_pi.mpr fun j => ?_
      change DifferentiableAt ℝ (fun x : Vec4 => if j = m then -x j else x j) Z
      split_ifs
      · exact (differentiableAt_coord j Z).neg
      · exact differentiableAt_coord j Z
    exact hu.comp Z href
  rw [D4_eq_deriv_line i hdiff]
  have hline : (fun t : ℝ => u (reflect4 m (Z + t • e4 i))) =
      fun t => u (reflect4 m Z + ((if i = m then (-1 : ℝ) else 1) * t) • e4 i) := by
    ext t; congr 1; ext j
    simp only [reflect4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e4]
    by_cases hjm : j = m
    · subst hjm
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [Pi.single_eq_of_ne hji]
    · by_cases hji : j = i
      · subst hji; simp [hjm]
      · simp [hjm, Pi.single_eq_of_ne hji]
  rw [hline]
  let sgn : ℝ := if i = m then -1 else 1
  have h1 : HasDerivAt (fun t : ℝ => sgn * t) sgn (0 : ℝ) := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).const_mul sgn
  have h0 : HasDerivAt (fun r : ℝ => u (reflect4 m Z + r • e4 i)) (D4 i u (reflect4 m Z))
      (sgn * (0 : ℝ)) := by
    simpa only [mul_zero] using hasDerivAt_line_of_differentiableAt i hu
  have h2 : HasDerivAt (fun t : ℝ => u (reflect4 m Z + (sgn * t) • e4 i))
      (D4 i u (reflect4 m Z) * sgn) (0 : ℝ) := h0.comp (0 : ℝ) h1
  rw [h2.deriv, mul_comm]

theorem lap4_odd_of_odd {u : Vec4 → ℝ} {m : Fin 4} {R₀ : ℝ}
    (hdiff : ContDiffOn ℝ 2 u (ext4 R₀))
    (hodd : ∀ Z, R₀ < rad4 Z → u (reflect4 m Z) = -u Z)
    {Z : Vec4} (hZ : R₀ < rad4 Z) :
    lap4 u (reflect4 m Z) = -lap4 u Z := by
  have hopen := isOpen_ext4 R₀
  unfold lap4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hD1 : ∀ x ∈ ext4 R₀, D4 i u (reflect4 m x) = -(if i = m then -1 else 1) * D4 i u x := by
    intro x hx
    have hrx : reflect4 m x ∈ ext4 R₀ := by change R₀ < rad4 _; rw [rad4_reflect4]; exact hx
    have hux : DifferentiableAt ℝ u (reflect4 m x) :=
      (hdiff.differentiableOn (by decide) _ hrx).differentiableAt (hopen.mem_nhds hrx)
    have hcongr : D4 i (fun y => u (reflect4 m y)) x = D4 i (fun y => -u y) x :=
      D4_congr_open i hopen hx fun y hy => hodd y hy
    rw [D4_reflect4 hux, D4_neg] at hcongr
    split_ifs at hcongr ⊢ <;> linarith
  have hrx : reflect4 m Z ∈ ext4 R₀ := by change R₀ < rad4 _; rw [rad4_reflect4]; exact hZ
  have hdu_diff : DifferentiableAt ℝ (D4 i u) (reflect4 m Z) :=
    ((contDiffOn_D4_one hopen hdiff i).differentiableOn (by decide) _
      hrx).differentiableAt (hopen.mem_nhds hrx)
  have hdu_Z : DifferentiableAt ℝ (D4 i u) Z :=
    ((contDiffOn_D4_one hopen hdiff i).differentiableOn (by decide) _
      hZ).differentiableAt (hopen.mem_nhds hZ)
  have hcongr2 : D4 i (fun y => D4 i u (reflect4 m y)) Z =
      D4 i (fun y => -(if i = m then -1 else 1) * D4 i u y) Z :=
    D4_congr_open i hopen hZ hD1
  rw [D4_reflect4 hdu_diff, D4_const_mul _ i hdu_Z] at hcongr2
  split_ifs at hcongr2 ⊢ <;> linarith

/-! ## Explicit 4D odd-harmonic barrier and Laplacian identity -/

/-- The 4D odd barrier `Zₘ * l(Z)^{-(b+1)}`. -/
def oddBarrier (m : Fin 4) (b : ℝ) (Z : Vec4) : ℝ :=
  Z m * (rad4 Z) ^ (-(b + 1))

theorem contDiffOn_rad4_sq : ContDiffOn ℝ ∞ (fun Z : Vec4 => ∑ i : Fin 4, (Z i) ^ 2) univ := by
  refine ContDiffOn.sum fun i _ => ?_
  exact ((contDiff_coord i).pow 2).contDiffOn

theorem contDiffOn_rad4_rpow (p : ℝ) :
    ContDiffOn ℝ ∞ (fun Z : Vec4 => (rad4 Z) ^ p) (ext4 0) := by
  have h1 : ∀ Z ∈ ext4 0, (rad4 Z) ^ p = (∑ i : Fin 4, (Z i) ^ 2) ^ (p / 2) := by
    intro Z hZ
    have hr : 0 < rad4 Z := hZ
    rw [← rad4_sq Z, ← Real.rpow_natCast (rad4 Z) 2, ← Real.rpow_mul hr.le]
    congr 1; ring
  refine (ContDiffOn.rpow_const_of_ne ?_ ?_).congr h1
  · exact contDiffOn_rad4_sq.mono (subset_univ _)
  · intro Z hZ
    have hr : 0 < rad4 Z := hZ
    rw [← rad4_sq Z]
    exact ne_of_gt (sq_pos_of_pos hr)

theorem contDiffOn_oddBarrier (m : Fin 4) (b : ℝ) :
    ContDiffOn ℝ ∞ (oddBarrier m b) (ext4 0) :=
  ((contDiff_coord m).contDiffOn.mono (subset_univ _)).mul (contDiffOn_rad4_rpow (-(b + 1)))

theorem D4_rad4_rpow (p : ℝ) (i : Fin 4) {Z : Vec4} (hZ : 0 < rad4 Z) :
    D4 i (fun x => (rad4 x) ^ p) Z = p * Z i * (rad4 Z) ^ (p - 2) := by
  have hopen := isOpen_ext4 0
  have hdiff : DifferentiableAt ℝ (fun x => (rad4 x) ^ p) Z :=
    ((contDiffOn_rad4_rpow p).differentiableOn (by simp) Z hZ).differentiableAt (hopen.mem_nhds hZ)
  rw [D4_eq_deriv_line i hdiff]
  have hsq_pos : 0 < ∑ j : Fin 4, (Z j) ^ 2 := by rw [← rad4_sq Z]; positivity
  have hline_eq : (fun t : ℝ => (rad4 (Z + t • e4 i)) ^ p) =ᶠ[𝓝 0]
      (fun t : ℝ => ((∑ j : Fin 4, (Z j) ^ 2) + 2 * Z i * t + t ^ 2) ^ (p / 2)) := by
    have hcont : Continuous (fun t : ℝ => Z + t • e4 i) := by fun_prop
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < rad4 (Z + t • e4 i) :=
      (continuous_rad4.comp hcont).continuousAt.eventually (lt_mem_nhds (by simpa using hZ))
    filter_upwards [hmem] with t ht
    have hsum : ∑ j : Fin 4, ((Z + t • e4 i) j) ^ 2 =
        (∑ j : Fin 4, (Z j) ^ 2) + 2 * Z i * t + t ^ 2 := by
      have hterm : ∀ j : Fin 4, ((Z + t • e4 i) j) ^ 2 =
          (Z j) ^ 2 + if j = i then 2 * Z i * t + t ^ 2 else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [e4]; ring
        · simp [e4, hj]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [← hsum, ← rad4_sq, ← Real.rpow_natCast (rad4 _) 2, ← Real.rpow_mul ht.le]
    congr 1; ring
  rw [hline_eq.deriv_eq]
  have hpoly : HasDerivAt (fun t : ℝ => (∑ j : Fin 4, (Z j) ^ 2) + 2 * Z i * t + t ^ 2)
      (2 * Z i) (0 : ℝ) := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * Z i)).const_add (∑ j : Fin 4, (Z j) ^ 2)
    have h2 := hasDerivAt_pow 2 (0 : ℝ)
    simpa using! h1.fun_add h2
  have hpow := hpoly.rpow_const (p := p / 2) (Or.inl (by simpa using hsq_pos.ne'))
  rw [hpow.deriv]
  simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [← rad4_sq Z, ← Real.rpow_natCast (rad4 Z) 2, ← Real.rpow_mul hZ.le]
  have hexp : ((2 : ℕ) : ℝ) * (p / 2 - 1) = p - 2 := by push_cast; ring
  rw [hexp]
  ring

theorem D4_coord (m i : Fin 4) (Z : Vec4) :
    D4 i (fun x : Vec4 => x m) Z = if m = i then 1 else 0 := by
  have hdiff : DifferentiableAt ℝ (fun x : Vec4 => x m) Z := differentiableAt_coord m Z
  rw [D4_eq_deriv_line i hdiff]
  have heq : (fun t : ℝ => (Z + t • e4 i) m) = fun t => Z m + (if m = i then 1 else 0) * t := by
    ext t
    by_cases h : m = i
    · subst h; simp [e4]
    · simp [e4, h]
  rw [heq]
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (if m = i then (1 : ℝ) else 0)).const_add (Z m)).deriv

theorem D4_oddBarrier (m i : Fin 4) (b : ℝ) {Z : Vec4} (hZ : 0 < rad4 Z) :
    D4 i (oddBarrier m b) Z =
      (if m = i then (rad4 Z) ^ (-(b + 1)) else 0) -
      (b + 1) * Z m * Z i * (rad4 Z) ^ (-(b + 1) - 2) := by
  unfold oddBarrier
  have hopen := isOpen_ext4 0
  have h1 : DifferentiableAt ℝ (fun x : Vec4 => x m) Z := differentiableAt_coord m Z
  have h2 : DifferentiableAt ℝ (fun x => (rad4 x) ^ (-(b + 1))) Z :=
    ((contDiffOn_rad4_rpow (-(b + 1))).differentiableOn (by simp) Z hZ).differentiableAt
      (hopen.mem_nhds hZ)
  rw [D4_mul i h1 h2, D4_coord m i Z, D4_rad4_rpow (-(b + 1)) i hZ]
  split_ifs <;> ring

/-- Exact 4D Laplacian of `oddBarrier m b`: `Δ(Zₘ l^{-(b+1)}) = -(b+1)(3-b) Zₘ l^{-(b+3)}`. -/
theorem lap4_oddBarrier (m : Fin 4) (b : ℝ) {Z : Vec4} (hZ : 0 < rad4 Z) :
    lap4 (oddBarrier m b) Z = -(b + 1) * (3 - b) * Z m * (rad4 Z) ^ (-(b + 3)) := by
  have hopen := isOpen_ext4 0
  have hterm : ∀ i : Fin 4, D4 i (D4 i (oddBarrier m b)) Z =
      (if m = i then -3 * (b + 1) else -(b + 1)) * Z m * (rad4 Z) ^ (-(b + 1) - 2) +
      (b + 1) * (b + 3) * Z m * (Z i) ^ 2 * (rad4 Z) ^ (-(b + 1) - 4) := by
    intro i
    have heq : D4 i (oddBarrier m b) =ᶠ[𝓝 Z]
        fun x => (if m = i then (rad4 x) ^ (-(b + 1)) else 0) -
          (b + 1) * (x m * x i) * (rad4 x) ^ (-(b + 1) - 2) := by
      filter_upwards [hopen.mem_nhds hZ] with x hx
      rw [D4_oddBarrier m i b hx]
      ring
    rw [D4, heq.fderiv_eq]
    have hpow1 : DifferentiableAt ℝ (fun x => (rad4 x) ^ (-(b + 1))) Z :=
      ((contDiffOn_rad4_rpow _).differentiableOn (by simp) Z hZ).differentiableAt (hopen.mem_nhds hZ)
    have hpow2 : DifferentiableAt ℝ (fun x => (rad4 x) ^ (-(b + 1) - 2)) Z :=
      ((contDiffOn_rad4_rpow _).differentiableOn (by simp) Z hZ).differentiableAt (hopen.mem_nhds hZ)
    have hxm : DifferentiableAt ℝ (fun x : Vec4 => x m) Z := differentiableAt_coord m Z
    have hxi : DifferentiableAt ℝ (fun x : Vec4 => x i) Z := differentiableAt_coord i Z
    have hprod : DifferentiableAt ℝ (fun x : Vec4 => (b + 1) * (x m * x i)) Z :=
      (hxm.mul hxi).const_mul _
    have hfirst : DifferentiableAt ℝ (fun x : Vec4 => if m = i then (rad4 x) ^ (-(b + 1)) else 0) Z := by
      split_ifs
      · exact hpow1
      · exact differentiableAt_const 0
    have hsub : D4 i (fun x => (if m = i then (rad4 x) ^ (-(b + 1)) else 0) -
        (b + 1) * (x m * x i) * (rad4 x) ^ (-(b + 1) - 2)) Z =
        D4 i (fun x => if m = i then (rad4 x) ^ (-(b + 1)) else 0) Z -
        D4 i (fun x => (b + 1) * (x m * x i) * (rad4 x) ^ (-(b + 1) - 2)) Z :=
      D4_sub i hfirst (hprod.mul hpow2)
    have hmul : D4 i (fun x => (b + 1) * (x m * x i) * (rad4 x) ^ (-(b + 1) - 2)) Z =
        D4 i (fun x => (b + 1) * (x m * x i)) Z * (rad4 Z) ^ (-(b + 1) - 2) +
        (b + 1) * (Z m * Z i) * D4 i (fun x => (rad4 x) ^ (-(b + 1) - 2)) Z :=
      D4_mul i hprod hpow2
    change D4 i (fun x => (if m = i then (rad4 x) ^ (-(b + 1)) else 0) -
        (b + 1) * (x m * x i) * (rad4 x) ^ (-(b + 1) - 2)) Z = _
    have hcmul : D4 i (fun x => (b + 1) * (x m * x i)) Z =
        (b + 1) * D4 i (fun x => x m * x i) Z := D4_const_mul (b + 1) i (hxm.fun_mul hxi)
    rw [hsub, hmul, hcmul, D4_mul i hxm hxi,
      D4_coord m i Z, D4_coord i i Z, D4_rad4_rpow (-(b + 1) - 2) i hZ]
    have h1val : D4 i (fun x : Vec4 => if m = i then (rad4 x) ^ (-(b + 1)) else 0) Z =
        if m = i then -(b + 1) * Z i * (rad4 Z) ^ (-(b + 1) - 2) else 0 := by
      split_ifs with hmi
      · rw [D4_rad4_rpow (-(b + 1)) i hZ]
      · exact D4_const 0 i Z
    rw [h1val]
    have hexp : (-(b + 1) - 2 - 2 : ℝ) = -(b + 1) - 4 := by ring
    rw [hexp]
    by_cases hmi : m = i
    · subst hmi; simp; ring
    · simp [hmi]; ring
  unfold lap4
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 : ∑ i : Fin 4,
      (if m = i then -3 * (b + 1) else -(b + 1)) * Z m * (rad4 Z) ^ (-(b + 1) - 2) =
      -6 * (b + 1) * Z m * (rad4 Z) ^ (-(b + 1) - 2) := by
    have h : ∀ i : Fin 4,
        (if m = i then -3 * (b + 1) else -(b + 1)) =
        -(b + 1) + (if m = i then -2 * (b + 1) else 0) := by
      intro i; split_ifs <;> ring
    simp_rw [h, add_mul, Finset.sum_add_distrib]
    have h2 : ∑ i : Fin 4, (if m = i then -2 * (b + 1) else 0) * Z m * (rad4 Z) ^ (-(b + 1) - 2) =
        -2 * (b + 1) * Z m * (rad4 Z) ^ (-(b + 1) - 2) := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro i _ him; simp [him.symm]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    rw [h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hsum2 : ∑ i : Fin 4,
      (b + 1) * (b + 3) * Z m * (Z i) ^ 2 * (rad4 Z) ^ (-(b + 1) - 4) =
      (b + 1) * (b + 3) * Z m * (rad4 Z) ^ (-(b + 1) - 2) := by
    have hfactor : ∑ i : Fin 4,
        (b + 1) * (b + 3) * Z m * (Z i) ^ 2 * (rad4 Z) ^ (-(b + 1) - 4) =
        (b + 1) * (b + 3) * Z m * (∑ i : Fin 4, (Z i) ^ 2) * (rad4 Z) ^ (-(b + 1) - 4) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hfactor, ← rad4_sq Z, mul_assoc ((b + 1) * (b + 3) * Z m),
      ← Real.rpow_natCast (rad4 Z) 2, ← Real.rpow_add hZ]
    congr 2; push_cast; ring
  rw [hsum1, hsum2]
  have hexp : (-(b + 1) - 2 : ℝ) = -(b + 3) := by ring
  rw [hexp]
  ring

/-! ## Pointwise maximum principle and 4D odd-harmonic decay theorem -/

/-- At an interior local minimum of a `C²` function on `ℝ`, the second derivative is `≥ 0`. -/
theorem deriv2_nonneg_of_isLocalMin {g : ℝ → ℝ} {t₀ : ℝ}
    (hmin : IsLocalMin g t₀) (hg : ContDiffAt ℝ 2 g t₀) :
    0 ≤ deriv (deriv g) t₀ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨U, hU, hgU⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hmin)
  have hg'0 : deriv g t₀ = 0 := IsLocalMin.deriv_eq_zero hmin
  have hg'' : HasDerivAt (deriv g) (deriv (deriv g) t₀) t₀ := by
    have hV : IsOpen (Metric.ball t₀ δ) := Metric.isOpen_ball
    have hgV : ContDiffOn ℝ 2 g (Metric.ball t₀ δ) := hgU.mono (hball.trans inter_subset_left)
    have hfd : ContDiffOn ℝ 1 (deriv g) (Metric.ball t₀ δ) :=
      hgV.deriv_of_isOpen hV (by decide)
    exact ((hfd.contDiffAt (hV.mem_nhds (Metric.mem_ball_self hδ))).differentiableAt
      (by decide)).hasDerivAt
  have hneg : ∀ᶠ t in 𝓝[>] t₀, deriv g t < 0 := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hg'').mono_left
      (nhdsWithin_mono t₀ (fun t (ht : t₀ < t) => ne_of_gt ht))
    have hev := (hslope.eventually (gt_mem_nhds hlt)).and self_mem_nhdsWithin
    filter_upwards [hev] with t ⟨hsl, htpos⟩
    simp only [slope_def_field, hg'0, sub_zero] at hsl
    have htsub : 0 < t - t₀ := sub_pos.mpr htpos
    exact (div_neg_iff.mp hsl).resolve_left (fun h => by linarith [h.2]) |>.1
  obtain ⟨t, ht_gt, ht_ball, ht_neg⟩ : ∃ t, t₀ < t ∧ t < t₀ + δ ∧ ∀ s ∈ Ioc t₀ t, deriv g s < 0 := by
    obtain ⟨ε, hε, hnegε⟩ := Metric.mem_nhdsWithin_iff.mp hneg
    refine ⟨t₀ + min (ε / 2) (δ / 2), by linarith [lt_min (half_pos hε) (half_pos hδ)], by linarith [min_le_right (ε / 2) (δ / 2)], ?_⟩
    intro s ⟨hs1, hs2⟩
    apply hnegε
    refine ⟨?_, hs1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
    linarith [min_le_left (ε / 2) (δ / 2)]
  have hsub : Icc t₀ t ⊆ Metric.ball t₀ δ := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  have hdiff_on : ∀ s ∈ Icc t₀ t, HasDerivAt g (deriv g s) s := fun s hs => by
    have hOpen := Metric.isOpen_ball (x := t₀) (ε := δ)
    exact ((hgU.mono (hball.trans inter_subset_left)).differentiableOn (by decide) s
      (hsub hs)).differentiableAt (hOpen.mem_nhds (hsub hs)) |>.hasDerivAt
  obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht_gt
    (fun s hs => (hdiff_on s hs).continuousAt.continuousWithinAt)
    (fun s hs => hdiff_on s (Ioo_subset_Icc_self hs))
  have hcneg : deriv g c < 0 := ht_neg c ⟨hc.1, hc.2.le⟩
  have hgt_min : g t₀ ≤ g t := (hball (hsub ⟨ht_gt.le, le_rfl⟩)).2
  have hslope_nonneg : 0 ≤ (g t - g t₀) / (t - t₀) :=
    div_nonneg (sub_nonneg.mpr hgt_min) (sub_pos.mpr ht_gt).le
  linarith

theorem lap4_nonneg_of_isLocalMin {f : Vec4 → ℝ} {Z : Vec4}
    (hmin : IsLocalMin f Z) (hf : ContDiffAt ℝ 2 f Z) :
    0 ≤ lap4 f Z := by
  unfold lap4
  refine Finset.sum_nonneg fun i _ => ?_
  let g : ℝ → ℝ := fun t => f (Z + t • e4 i)
  have hline : ContDiff ℝ 2 (fun t : ℝ => Z + t • e4 i) := by fun_prop
  have hg : ContDiffAt ℝ 2 g 0 := by
    have h0 : Z + (0 : ℝ) • e4 i = Z := by simp
    exact (h0 ▸ hf).comp 0 hline.contDiffAt
  have hgmin : IsLocalMin g 0 := by
    have hcont : ContinuousAt (fun t : ℝ => Z + t • e4 i) 0 := hline.continuous.continuousAt
    rw [IsLocalMin, IsMinFilter] at hmin ⊢
    have hev : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), f Z ≤ f (Z + x • e4 i) :=
      hcont.eventually (by simpa using hmin)
    simpa [g] using hev
  have hge := deriv2_nonneg_of_isLocalMin hgmin hg
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVs, hVo, hZV⟩ := mem_nhds_iff.mp hU
  have hfV := hfU.mono hVs
  have heq : deriv g =ᶠ[𝓝 0] fun t => D4 i f (Z + t • e4 i) := by
    have hcont : Continuous (fun t : ℝ => Z + t • e4 i) := hline.continuous
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by simpa using hZV))] with t ht
    have hdt : DifferentiableAt ℝ f (Z + t • e4 i) :=
      (hfV.differentiableOn (by decide) _ ht).differentiableAt (hVo.mem_nhds ht)
    exact (hasDerivAt_line_at i hdt).deriv
  have hdf : DifferentiableAt ℝ (D4 i f) Z :=
    ((contDiffOn_D4_one hVo hfV i).differentiableOn (by decide) Z hZV).differentiableAt
      (hVo.mem_nhds hZV)
  have heq2 : deriv (deriv g) 0 = D4 i (D4 i f) Z := by
    rw [heq.deriv_eq, D4_eq_deriv_line i hdf]
  linarith

/-- Hadamard-type divisibility for a smooth odd function along coordinate `m`
on the exterior `ext4 R₀`. -/
theorem odd_coord_bound {f : Vec4 → ℝ} {m : Fin 4} {R₀ R₁ C0 C1 γ : ℝ}
    (hR₀ : 0 < R₀) (hR₁ : 2 * R₀ ≤ R₁) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hγ : 0 ≤ γ)
    (hdiff : ContDiffOn ℝ 1 f (ext4 R₀))
    (hodd : ∀ Z, R₀ < rad4 Z → f (reflect4 m Z) = -f Z)
    (hf0 : ∀ Z, R₀ < rad4 Z → |f Z| ≤ C0 * (rad4 Z) ^ (-γ))
    (hf1 : ∀ Z, R₀ < rad4 Z → |D4 m f Z| ≤ C1 * (rad4 Z) ^ (-γ - 1)) :
    ∃ C ≥ 0, ∀ Z, R₁ ≤ rad4 Z → 0 ≤ Z m → |f Z| ≤ C * Z m * (rad4 Z) ^ (-γ - 1) := by
  let C := max (2 * C0) (C1 * (Real.sqrt 3 / 2) ^ (-γ - 1))
  have hsq3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), fun Z hZR hZm => ?_⟩
  have hZr_pos : 0 < rad4 Z := by linarith
  have hZR₀ : R₀ < rad4 Z := by linarith
  by_cases hbig : rad4 Z / 2 ≤ Z m
  · have h1 := hf0 Z hZR₀
    have h2' : (rad4 Z) ^ (-γ) = rad4 Z * (rad4 Z) ^ (-γ - 1) := by
      conv_lhs => rw [show (-γ : ℝ) = 1 + (-γ - 1) by ring, Real.rpow_add hZr_pos, Real.rpow_one]
    have hC0le : 2 * C0 ≤ C := le_max_left _ _
    calc |f Z| ≤ C0 * (rad4 Z) ^ (-γ) := h1
      _ = C0 * (rad4 Z * (rad4 Z) ^ (-γ - 1)) := by rw [h2']
      _ = (2 * C0) * (rad4 Z / 2) * (rad4 Z) ^ (-γ - 1) := by ring
      _ ≤ C * Z m * (rad4 Z) ^ (-γ - 1) := by gcongr
  · push Not at hbig
    rcases eq_or_lt_of_le hZm with hzero | hpos
    · have hfZ : f Z = 0 := odd_zero_on_plane hodd hZR₀ hzero.symm
      rw [hfZ, abs_zero, ← hzero]
      simp
    · let Z0 : Vec4 := Z + (-Z m) • e4 m
      have hZ0m : Z0 m = 0 := by simp [Z0, e4]
      have hseg_rad : ∀ t ∈ Icc (0 : ℝ) (Z m), Real.sqrt 3 / 2 * rad4 Z ≤ rad4 (Z0 + t • e4 m) := by
        intro t ht
        have hsq : (rad4 (Z0 + t • e4 m)) ^ 2 = (rad4 Z) ^ 2 - (Z m) ^ 2 + t ^ 2 := by
          rw [rad4_sq, rad4_sq]
          have hterm : ∀ j : Fin 4, ((Z0 + t • e4 m) j) ^ 2 =
              if j = m then t ^ 2 else (Z j) ^ 2 := by
            intro j
            by_cases hj : j = m
            · subst hj; simp [Z0, e4]
            · simp [Z0, e4, hj]
          simp_rw [hterm]
          have hsplit : ∑ j : Fin 4, (Z j) ^ 2 =
              (Z m) ^ 2 + ∑ j ∈ Finset.univ.erase m, (Z j) ^ 2 :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
          have hsplit2 : ∑ j : Fin 4, (if j = m then t ^ 2 else (Z j) ^ 2) =
              t ^ 2 + ∑ j ∈ Finset.univ.erase m, (Z j) ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
            simp only [ite_true]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [(Finset.mem_erase.mp hj).1]
          linarith
        have hlb : (Real.sqrt 3 / 2 * rad4 Z) ^ 2 ≤ (rad4 (Z0 + t • e4 m)) ^ 2 := by
          rw [hsq, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
          nlinarith [sq_nonneg t]
        nlinarith [rad4_nonneg (Z0 + t • e4 m), mul_nonneg hsq3.le hZr_pos.le]
      have hseg_in : ∀ t ∈ Icc (0 : ℝ) (Z m), R₀ < rad4 (Z0 + t • e4 m) := by
        intro t ht
        have h1 := hseg_rad t ht
        have hsq3_gt : (1 : ℝ) < Real.sqrt 3 := by
          rw [Real.lt_sqrt zero_le_one]; norm_num
        nlinarith
      have hZ0_in : R₀ < rad4 Z0 := by simpa using hseg_in 0 ⟨le_rfl, hpos.le⟩
      have hfZ0 : f Z0 = 0 := odd_zero_on_plane hodd hZ0_in hZ0m
      have hZ_eq : Z0 + (Z m) • e4 m = Z := by
        ext j; by_cases hj : j = m <;> simp [Z0, e4, hj, Pi.single_eq_of_ne]
      have hderiv : ∀ t ∈ Icc (0 : ℝ) (Z m),
          HasDerivAt (fun s => f (Z0 + s • e4 m)) (D4 m f (Z0 + t • e4 m)) t := fun t ht =>
        hasDerivAt_line_at m
          ((hdiff.differentiableOn (by decide) _ (hseg_in t ht)).differentiableAt
            ((isOpen_ext4 R₀).mem_nhds (hseg_in t ht)))
      obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s => f (Z0 + s • e4 m))
        (fun s => D4 m f (Z0 + s • e4 m)) hpos
        (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs => hderiv s (Ioo_subset_Icc_self hs))
      have hfc : |D4 m f (Z0 + c • e4 m)| ≤ C1 * (Real.sqrt 3 / 2) ^ (-γ - 1) * (rad4 Z) ^ (-γ - 1) := by
        have h1 := hf1 _ (hseg_in c (Ioo_subset_Icc_self hc))
        have h2 := hseg_rad c (Ioo_subset_Icc_self hc)
        have hexp_le : (rad4 (Z0 + c • e4 m)) ^ (-γ - 1) ≤ (Real.sqrt 3 / 2 * rad4 Z) ^ (-γ - 1) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hsq3 hZr_pos) h2 (by linarith)
        rw [Real.mul_rpow hsq3.le hZr_pos.le] at hexp_le
        calc |D4 m f (Z0 + c • e4 m)| ≤ C1 * (rad4 (Z0 + c • e4 m)) ^ (-γ - 1) := h1
          _ ≤ C1 * ((Real.sqrt 3 / 2) ^ (-γ - 1) * (rad4 Z) ^ (-γ - 1)) :=
            mul_le_mul_of_nonneg_left hexp_le hC1
          _ = C1 * (Real.sqrt 3 / 2) ^ (-γ - 1) * (rad4 Z) ^ (-γ - 1) := by ring
      have hf_eq : f Z = D4 m f (Z0 + c • e4 m) * Z m := by
        simp only [zero_smul, add_zero, hZ_eq, hfZ0, sub_zero] at hmvt
        exact (eq_div_iff hpos.ne').mp hmvt |>.symm
      rw [hf_eq, abs_mul, abs_of_pos hpos]
      have hCle : C1 * (Real.sqrt 3 / 2) ^ (-γ - 1) ≤ C := le_max_right _ _
      calc |D4 m f (Z0 + c • e4 m)| * Z m
          ≤ (C1 * (Real.sqrt 3 / 2) ^ (-γ - 1) * (rad4 Z) ^ (-γ - 1)) * Z m := by gcongr
        _ = (C1 * (Real.sqrt 3 / 2) ^ (-γ - 1)) * Z m * (rad4 Z) ^ (-γ - 1) := by ring
        _ ≤ C * Z m * (rad4 Z) ^ (-γ - 1) := by gcongr

/-- **4D Odd-Harmonic Barrier Theorem**: an odd `C²` exterior solution of
`Δ u = O₁(l^{-2-δ})` tending to `0` at infinity decays like `|Zₘ| l^{-b-1} ≤ l^{-b}`
for every `0 < b ≤ δ` with `b < 3`. -/
theorem odd_laplacian_decay_C0 {u : Vec4 → ℝ} {m : Fin 4} {R₀ b δ : ℝ}
    (hR₀ : 0 < R₀) (hb : 0 < b) (hb3 : b < 3) (hbd : b ≤ δ)
    (hdiff : ContDiffOn ℝ 2 u (ext4 R₀))
    (hlap_diff : ContDiffOn ℝ 1 (lap4 u) (ext4 R₀))
    (hodd : ∀ Z, R₀ < rad4 Z → u (reflect4 m Z) = -u Z)
    (htend : ∀ ε > 0, ∃ R, ∀ Z, R < rad4 Z → |u Z| ≤ ε)
    (hlap0 : ∃ C0 ≥ 0, ∀ Z, R₀ < rad4 Z → |lap4 u Z| ≤ C0 * (rad4 Z) ^ (-2 - δ))
    (hlap1 : ∃ C1 ≥ 0, ∀ Z, R₀ < rad4 Z → |D4 m (lap4 u) Z| ≤ C1 * (rad4 Z) ^ (-3 - δ)) :
    ∃ K ≥ 0, ∀ Z, 2 * R₀ < rad4 Z → |u Z| ≤ K * |Z m| * (rad4 Z) ^ (-b - 1) := by
  have hodd_lap : ∀ Z, R₀ < rad4 Z → lap4 u (reflect4 m Z) = -lap4 u Z :=
    fun Z hZ => lap4_odd_of_odd hdiff hodd hZ
  obtain ⟨C0, hC0, hlap0'⟩ := hlap0
  obtain ⟨C1, hC1, hlap1'⟩ := hlap1
  have hlap_coord : ∃ Cl ≥ 0, ∀ Z, 2 * R₀ ≤ rad4 Z → 0 ≤ Z m →
      |lap4 u Z| ≤ Cl * Z m * (rad4 Z) ^ (-(2 + δ) - 1) :=
    odd_coord_bound (γ := 2 + δ) hR₀ le_rfl hC0 hC1 (by linarith) hlap_diff hodd_lap
      (fun Z hZ => by have h := hlap0' Z hZ; rwa [show -2 - δ = -(2 + δ) by ring] at h)
      (fun Z hZ => by have h := hlap1' Z hZ; rwa [show -3 - δ = -(2 + δ) - 1 by ring] at h)
  obtain ⟨Cl, hCl, hlap_c⟩ := hlap_coord
  have hshell_compact : IsCompact {Z : Vec4 | Real.sqrt 3 * R₀ ≤ rad4 Z ∧ rad4 Z ≤ 2 * R₀} := by
    have hclosed : IsClosed {Z : Vec4 | Real.sqrt 3 * R₀ ≤ rad4 Z ∧ rad4 Z ≤ 2 * R₀} :=
      (isClosed_le continuous_const continuous_rad4).inter
        (isClosed_le continuous_rad4 continuous_const)
    have hbdd : Bornology.IsBounded {Z : Vec4 | Real.sqrt 3 * R₀ ≤ rad4 Z ∧ rad4 Z ≤ 2 * R₀} := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨2 * R₀, fun Z hZ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_rad4 Z).trans hZ.2
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hshell_sub : {Z : Vec4 | Real.sqrt 3 * R₀ ≤ rad4 Z ∧ rad4 Z ≤ 2 * R₀} ⊆ ext4 R₀ := by
    intro Z hZ
    have hsq3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    change R₀ < rad4 Z
    nlinarith [hZ.1]
  obtain ⟨M0, hM0⟩ := hshell_compact.exists_bound_of_continuousOn (hdiff.continuousOn.mono hshell_sub)
  have hdu_cont : ContinuousOn (D4 m u) (ext4 R₀) :=
    (contDiffOn_D4_one (isOpen_ext4 R₀) hdiff m).continuousOn
  obtain ⟨M1, hM1⟩ := hshell_compact.exists_bound_of_continuousOn (hdu_cont.mono hshell_sub)
  let M0' := max M0 0
  let M1' := max M1 0
  have hM0_nn : 0 ≤ M0' := le_max_right _ _
  have hM1_nn : 0 ≤ M1' := le_max_right _ _
  have hbdy : ∃ Cb ≥ 0, ∀ Z, rad4 Z = 2 * R₀ → 0 ≤ Z m → |u Z| ≤ Cb * Z m := by
    refine ⟨max M1' (M0' / R₀), le_trans hM1_nn (le_max_left _ _), fun Z hZr hZm => ?_⟩
    by_cases hbig : R₀ ≤ Z m
    · have hZmem : Z ∈ {Z : Vec4 | Real.sqrt 3 * R₀ ≤ rad4 Z ∧ rad4 Z ≤ 2 * R₀} := by
        have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact ⟨by nlinarith, hZr.le⟩
      have huZ : |u Z| ≤ M0' := (show |u Z| ≤ M0 by simpa [Real.norm_eq_abs] using hM0 Z hZmem).trans (le_max_left _ _)
      have h1 : M0' ≤ (M0' / R₀) * Z m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR₀]; nlinarith
      exact huZ.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hZm))
    · push Not at hbig
      rcases eq_or_lt_of_le hZm with hzero | hpos
      · have hu0 : u Z = 0 := odd_zero_on_plane hodd (by linarith) hzero.symm
        rw [hu0, abs_zero, ← hzero]; simp
      · let Z0 : Vec4 := Z + (-Z m) • e4 m
        have hZ0m : Z0 m = 0 := by simp [Z0, e4]
        have hseg_mem : ∀ t ∈ Icc (0 : ℝ) (Z m),
            Z0 + t • e4 m ∈ {Z : Vec4 | Real.sqrt 3 * R₀ ≤ rad4 Z ∧ rad4 Z ≤ 2 * R₀} := by
          intro t ht
          have hsq : (rad4 (Z0 + t • e4 m)) ^ 2 = (rad4 Z) ^ 2 - (Z m) ^ 2 + t ^ 2 := by
            rw [rad4_sq, rad4_sq]
            have hterm : ∀ j : Fin 4, ((Z0 + t • e4 m) j) ^ 2 =
                if j = m then t ^ 2 else (Z j) ^ 2 := by
              intro j
              by_cases hj : j = m
              · subst hj; simp [Z0, e4]
              · simp [Z0, e4, hj]
            simp_rw [hterm]
            have hsplit : ∑ j : Fin 4, (Z j) ^ 2 =
                (Z m) ^ 2 + ∑ j ∈ Finset.univ.erase m, (Z j) ^ 2 :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
            have hsplit2 : ∑ j : Fin 4, (if j = m then t ^ 2 else (Z j) ^ 2) =
                t ^ 2 + ∑ j ∈ Finset.univ.erase m, (Z j) ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
              simp only [ite_true]
              congr 1
              refine Finset.sum_congr rfl fun j hj => ?_
              simp [(Finset.mem_erase.mp hj).1]
            linarith
          constructor
          · have hlb : (Real.sqrt 3 * R₀) ^ 2 ≤ (rad4 (Z0 + t • e4 m)) ^ 2 := by
              rw [hsq, hZr, mul_pow, Real.sq_sqrt (by norm_num)]
              nlinarith [sq_nonneg t]
            nlinarith [rad4_nonneg (Z0 + t • e4 m), mul_nonneg (Real.sqrt_nonneg 3) hR₀.le]
          · have hub : (rad4 (Z0 + t • e4 m)) ^ 2 ≤ (2 * R₀) ^ 2 := by
              rw [hsq, hZr]; nlinarith [ht.1, ht.2]
            nlinarith [rad4_nonneg (Z0 + t • e4 m)]
        have hZ0_in : R₀ < rad4 Z0 := hshell_sub (by simpa using hseg_mem 0 ⟨le_rfl, hpos.le⟩)
        have huZ0 : u Z0 = 0 := odd_zero_on_plane hodd hZ0_in hZ0m
        have hZ_eq : Z0 + (Z m) • e4 m = Z := by
          ext j; by_cases hj : j = m <;> simp [Z0, e4, hj, Pi.single_eq_of_ne]
        have hderiv : ∀ t ∈ Icc (0 : ℝ) (Z m),
            HasDerivAt (fun s => u (Z0 + s • e4 m)) (D4 m u (Z0 + t • e4 m)) t := fun t ht =>
          hasDerivAt_line_at m
            ((hdiff.differentiableOn (by decide) _ (hshell_sub (hseg_mem t ht))).differentiableAt
              ((isOpen_ext4 R₀).mem_nhds (hshell_sub (hseg_mem t ht))))
        obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s => u (Z0 + s • e4 m))
          (fun s => D4 m u (Z0 + s • e4 m)) hpos
          (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
          (fun s hs => hderiv s (Ioo_subset_Icc_self hs))
        have hu_eq : u Z = D4 m u (Z0 + c • e4 m) * Z m := by
          simp only [zero_smul, add_zero, hZ_eq, huZ0, sub_zero] at hmvt
          exact (eq_div_iff hpos.ne').mp hmvt |>.symm
        have hdc : |D4 m u (Z0 + c • e4 m)| ≤ M1' :=
          (show |D4 m u (Z0 + c • e4 m)| ≤ M1 by
            simpa [Real.norm_eq_abs] using hM1 _ (hseg_mem c (Ioo_subset_Icc_self hc))).trans
            (le_max_left _ _)
        rw [hu_eq, abs_mul, abs_of_pos hpos]
        exact (mul_le_mul_of_nonneg_right hdc hpos.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  obtain ⟨Cb, hCb, hbdy'⟩ := hbdy
  have hcoef : 0 < (b + 1) * (3 - b) := by nlinarith
  let K : ℝ := max (Cb * (2 * R₀) ^ (b + 1))
    ((Cl * (2 * R₀) ^ (b - δ) + 1) / ((b + 1) * (3 - b)))
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  have hK_bdy : Cb * (2 * R₀) ^ (b + 1) ≤ K := le_max_left _ _
  have hK_lap : Cl * (2 * R₀) ^ (b - δ) < K * ((b + 1) * (3 - b)) := by
    have h1 : (Cl * (2 * R₀) ^ (b - δ) + 1) / ((b + 1) * (3 - b)) ≤ K := le_max_right _ _
    have h2 := (div_le_iff₀ hcoef).mp h1
    linarith
  have hcomp : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∀ Z, 2 * R₀ ≤ rad4 Z → 0 ≤ Z m → s * u Z ≤ K * oddBarrier m b Z := by
    intro s hs Z hZR hZm
    by_contra hgt
    push Not at hgt
    let ε := (s * u Z - K * oddBarrier m b Z) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨R1, hR1⟩ := htend ε hε
    let R2 := max (max R1 (rad4 Z)) (2 * R₀) + 1
    have hR2_gt_R1 : R1 < R2 := by
      have : R1 ≤ max (max R1 (rad4 Z)) (2 * R₀) :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      dsimp only [R2]; linarith
    have hR2_gt_Z : rad4 Z < R2 := by
      have : rad4 Z ≤ max (max R1 (rad4 Z)) (2 * R₀) :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      dsimp only [R2]; linarith
    let A : Set Vec4 := {W | 2 * R₀ ≤ rad4 W ∧ rad4 W ≤ R2 ∧ 0 ≤ W m}
    have hA_compact : IsCompact A := by
      have hclosed : IsClosed A :=
        (isClosed_le continuous_const continuous_rad4).inter
          ((isClosed_le continuous_rad4 continuous_const).inter
            (isClosed_le continuous_const (continuous_apply m)))
      have hbdd : Bornology.IsBounded A := by
        rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨R2, fun W hW => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_rad4 W).trans hW.2.1
      exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
    have hA_sub : A ⊆ ext4 R₀ := fun W hW => by change R₀ < rad4 W; linarith [hW.1]
    have hA_sub0 : A ⊆ ext4 0 := fun W hW => by change 0 < rad4 W; linarith [hW.1]
    let v : Vec4 → ℝ := fun W => K * oddBarrier m b W - s * u W + ε
    have hv_cont : ContinuousOn v A := by
      have h1 := ((contDiffOn_oddBarrier m b).continuousOn.mono hA_sub0).const_mul K
      have h2 := (hdiff.continuousOn.mono hA_sub).const_mul s
      exact (h1.sub h2).add continuousOn_const
    have hZ_in_A : Z ∈ A := ⟨hZR, hR2_gt_Z.le, hZm⟩
    obtain ⟨W, hWA, hWmin⟩ := hA_compact.exists_isMinOn ⟨Z, hZ_in_A⟩ hv_cont
    have hvZ_neg : v Z < 0 := by simp only [v, ε]; linarith
    have hvW_neg : v W < 0 := (hWmin hZ_in_A).trans_lt hvZ_neg
    have hW_rad_pos : 0 < rad4 W := by linarith [hWA.1]
    have hWm_pos : 0 < W m := by
      rcases eq_or_lt_of_le hWA.2.2 with h0 | hpos
      · have hu0 : u W = 0 := odd_zero_on_plane hodd (hA_sub hWA) h0.symm
        have hb0 : oddBarrier m b W = 0 := by simp [oddBarrier, ← h0]
        simp only [v, hu0, hb0, mul_zero, sub_zero, zero_add] at hvW_neg
        linarith
      · exact hpos
    have hW_gt_2R0 : 2 * R₀ < rad4 W := by
      rcases eq_or_lt_of_le hWA.1 with h0 | hpos
      · have hu_le : s * u W ≤ Cb * W m := by
          have habs := hbdy' W h0.symm hWA.2.2
          rcases hs with rfl | rfl
          · linarith [(abs_le.mp habs).2]
          · linarith [(abs_le.mp habs).1]
        have hbar_ge : Cb * W m ≤ K * oddBarrier m b W := by
          unfold oddBarrier
          rw [← h0]
          have hpow : (2 * R₀) ^ (b + 1) * (2 * R₀) ^ (-(b + 1)) = 1 := by
            rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
          calc Cb * W m = (Cb * (2 * R₀) ^ (b + 1)) * (W m * (2 * R₀) ^ (-(b + 1))) := by
                rw [mul_assoc, mul_left_comm ((2 * R₀) ^ (b + 1)), hpow, mul_one]
            _ ≤ K * (W m * (2 * R₀) ^ (-(b + 1))) :=
                mul_le_mul_of_nonneg_right hK_bdy (mul_nonneg hWA.2.2 (Real.rpow_nonneg (by positivity) _))
        simp only [v] at hvW_neg
        linarith
      · exact hpos
    have hW_lt_R2 : rad4 W < R2 := by
      rcases eq_or_lt_of_le hWA.2.1 with h0 | hpos
      · have hu_le : |u W| ≤ ε := hR1 W (h0.symm ▸ hR2_gt_R1)
        have hsu : s * u W ≤ ε := by
          rcases hs with rfl | rfl
          · linarith [(abs_le.mp hu_le).2]
          · linarith [(abs_le.mp hu_le).1]
        have hbar_nn : 0 ≤ K * oddBarrier m b W :=
          mul_nonneg hK_nn (mul_nonneg hWA.2.2 (Real.rpow_nonneg hW_rad_pos.le _))
        simp only [v] at hvW_neg
        linarith
      · exact hpos
    have hA_nhds : A ∈ 𝓝 W := by
      have hU : IsOpen {X : Vec4 | 2 * R₀ < rad4 X ∧ rad4 X < R2 ∧ 0 < X m} :=
        (isOpen_lt continuous_const continuous_rad4).inter
          ((isOpen_lt continuous_rad4 continuous_const).inter
            (isOpen_lt continuous_const (continuous_apply m)))
      exact Filter.mem_of_superset (hU.mem_nhds ⟨hW_gt_2R0, hW_lt_R2, hWm_pos⟩)
        fun X hX => ⟨hX.1.le, hX.2.1.le, hX.2.2.le⟩
    have hlocmin : IsLocalMin v W := by
      rw [IsLocalMin, IsMinFilter]
      exact Filter.mem_of_superset hA_nhds fun X hX => hWmin hX
    have hbar_c2 : ContDiffAt ℝ 2 (oddBarrier m b) W :=
      ((contDiffOn_oddBarrier m b).of_le (by simp)).contDiffAt ((isOpen_ext4 0).mem_nhds hW_rad_pos)
    have hu_c2 : ContDiffAt ℝ 2 u W :=
      hdiff.contDiffAt ((isOpen_ext4 R₀).mem_nhds (hA_sub hWA))
    have hv_c2 : ContDiffAt ℝ 2 v W :=
      ((contDiffAt_const.mul hbar_c2).sub (contDiffAt_const.mul hu_c2)).add contDiffAt_const
    have hlap_nn : 0 ≤ lap4 v W := lap4_nonneg_of_isLocalMin hlocmin hv_c2
    have hlap_eq : lap4 v W = K * lap4 (oddBarrier m b) W - s * lap4 u W := by
      change lap4 (fun X => (K * oddBarrier m b X - s * u X) + ε) W = _
      rw [lap4_const_add ε ((contDiffAt_const.mul hbar_c2).sub (contDiffAt_const.mul hu_c2)),
        lap4_sub (contDiffAt_const.mul hbar_c2) (contDiffAt_const.mul hu_c2),
        lap4_const_mul K hbar_c2, lap4_const_mul s hu_c2]
    rw [hlap_eq, lap4_oddBarrier m b hW_rad_pos] at hlap_nn
    have hsrc := hlap_c W hWA.1 hWA.2.2
    have hsu_lap : -(s * lap4 u W) ≤ Cl * W m * (rad4 W) ^ (-(2 + δ) - 1) := by
      rcases hs with rfl | rfl
      · linarith [(abs_le.mp hsrc).1]
      · linarith [(abs_le.mp hsrc).2]
    have hpow_le : (rad4 W) ^ (-(2 + δ) - 1) ≤ (2 * R₀) ^ (b - δ) * (rad4 W) ^ (-(b + 3)) := by
      have hexp : (-(2 + δ) - 1 : ℝ) = (b - δ) + -(b + 3) := by ring
      rw [hexp, Real.rpow_add hW_rad_pos]
      have h1 : (rad4 W) ^ (b - δ) ≤ (2 * R₀) ^ (b - δ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hWA.1 (by linarith)
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hW_rad_pos.le _)
    have hstrict : Cl * W m * (rad4 W) ^ (-(2 + δ) - 1) <
        K * ((b + 1) * (3 - b)) * W m * (rad4 W) ^ (-(b + 3)) := by
      have hpos_fac : 0 < W m * (rad4 W) ^ (-(b + 3)) :=
        mul_pos hWm_pos (Real.rpow_pos_of_pos hW_rad_pos _)
      calc Cl * W m * (rad4 W) ^ (-(2 + δ) - 1)
          ≤ Cl * W m * ((2 * R₀) ^ (b - δ) * (rad4 W) ^ (-(b + 3))) :=
            mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hCl hWA.2.2)
        _ = (Cl * (2 * R₀) ^ (b - δ)) * (W m * (rad4 W) ^ (-(b + 3))) := by ring
        _ < (K * ((b + 1) * (3 - b))) * (W m * (rad4 W) ^ (-(b + 3))) :=
            mul_lt_mul_of_pos_right hK_lap hpos_fac
        _ = K * ((b + 1) * (3 - b)) * W m * (rad4 W) ^ (-(b + 3)) := by ring
    linarith
  refine ⟨K, hK_nn, fun Z hZ => ?_⟩
  by_cases hZm : 0 ≤ Z m
  · rw [abs_of_nonneg hZm, abs_le]
    have h1 := hcomp 1 (Or.inl rfl) Z hZ.le hZm
    have h2 := hcomp (-1) (Or.inr rfl) Z hZ.le hZm
    have hexp : -(b + 1) = -b - 1 := by ring
    simp only [one_mul, neg_one_mul, oddBarrier, hexp] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · push Not at hZm
    have hrm : 0 ≤ (reflect4 m Z) m := by simp [reflect4]; linarith
    have hrad : 2 * R₀ < rad4 (reflect4 m Z) := by rw [rad4_reflect4]; exact hZ
    have h1 := hcomp 1 (Or.inl rfl) (reflect4 m Z) hrad.le hrm
    have h2 := hcomp (-1) (Or.inr rfl) (reflect4 m Z) hrad.le hrm
    have hu_ref : u (reflect4 m Z) = -u Z := hodd Z (by linarith)
    rw [hu_ref] at h1 h2
    have hexp : -(b + 1) = -b - 1 := by ring
    simp only [one_mul, neg_one_mul, neg_neg, oddBarrier, rad4_reflect4, reflect4, ite_true,
      hexp] at h1 h2
    rw [abs_of_neg hZm, abs_le]
    exact ⟨by linarith, by linarith⟩

/-! ## 1D Lagrange-Taylor interpolation and `DecayInf` lifting -/

/-- Lagrange-Taylor 1D first-derivative interpolation: if `g` is `C^k` (`k ≥ 2`) in a
neighborhood of `[0, k*h]` with `|g| ≤ M₀` and `|g^{(k)}| ≤ M_k` on `[0, k*h]`, then
`|g'(0)| ≤ C_k (M₀ / h + M_k h^{k-1})`. -/
theorem interp_first_deriv (k : ℕ) (hk : 2 ≤ k) :
    ∃ C ≥ 0, ∀ {g : ℝ → ℝ} {h M0 Mk : ℝ}, 0 < h → 0 ≤ M0 → 0 ≤ Mk →
      (∀ t ∈ Icc 0 ((k : ℝ) * h), ContDiffAt ℝ k g t) →
      (∀ t ∈ Icc 0 ((k : ℝ) * h), |g t| ≤ M0) →
      (∀ t ∈ Icc 0 ((k : ℝ) * h), |iteratedDeriv k g t| ≤ Mk) →
      |deriv g 0| ≤ C * (M0 / h + Mk * h ^ (k - 1)) := by
  let s : Finset (Fin k) := Finset.univ
  let v : Fin k → ℝ := fun m => (m : ℝ)
  have hvs : Set.InjOn v (s : Set (Fin k)) := fun a _ b _ hab =>
    Fin.ext (Nat.cast_injective hab)
  let c : Fin k → ℝ := fun m => (Lagrange.basis s v m).coeff 1
  let C : ℝ := ∑ m : Fin k, |c m| * (1 + (m : ℝ) ^ k / (k.factorial : ℝ))
  refine ⟨C, Finset.sum_nonneg fun m _ => by positivity, ?_⟩
  intro g h M0 Mk hh hM0 hMk hdiff hg0 hgk
  let coeffP : ℕ → ℝ := fun j => iteratedDeriv j g 0 * h ^ j / (j.factorial : ℝ)
  let P : ℝ[X] := ∑ j ∈ Finset.range k, Polynomial.C (coeffP j) * Polynomial.X ^ j
  have hP_deg : P.degree < (s.card : WithBot ℕ) := by
    have hcard : s.card = k := by simp [s]
    rw [hcard]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    exact (Polynomial.degree_C_mul_X_pow_le j (coeffP j)).trans_lt (WithBot.coe_lt_coe.mpr hjk)
  have hP_interp := Lagrange.eq_interpolate hvs hP_deg
  have hP_coeff1 : P.coeff 1 = deriv g 0 * h := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [coeffP, iteratedDeriv_one]
    · intro j _ hj1
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (fun h => (hj1 h.symm).elim),
        mul_zero]
    · intro h1; exact (h1 (Finset.mem_range.mpr (by omega))).elim
  have hinterp_coeff1 : (Lagrange.interpolate s v (fun m => P.eval (v m))).coeff 1 =
      ∑ m : Fin k, P.eval (v m) * c m := by
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_C_mul]
  have hPeval : ∀ m : Fin k,
      |P.eval (v m)| ≤ M0 + Mk * (m : ℝ) ^ k * h ^ k / (k.factorial : ℝ) := by
    intro m
    have hm_le : (m : ℝ) * h ≤ (k : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast m.isLt.le) hh.le
    rcases eq_or_lt_of_le (Nat.zero_le (m : ℕ)) with hm0 | hmpos
    · have hm0' : (m : ℕ) = 0 := hm0.symm
      have hv0 : v m = 0 := by simp [v, hm0']
      have hP0 : P.eval 0 = g 0 := by
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
        · simp [coeffP]
        · intro j _ hj0; simp [zero_pow hj0]
        · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim
      rw [hv0, hP0, hm0', Nat.cast_zero, zero_pow (by omega), mul_zero, zero_mul, zero_div, add_zero]
      exact hg0 0 ⟨le_rfl, by positivity⟩
    · have hx_pos : 0 < (m : ℝ) * h := mul_pos (by exact_mod_cast hmpos) hh
      have huIcc : uIcc 0 ((m : ℝ) * h) = Icc 0 ((m : ℝ) * h) := uIcc_of_le hx_pos.le
      have hsub : Icc 0 ((m : ℝ) * h) ⊆ Icc 0 ((k : ℝ) * h) := Icc_subset_Icc_right hm_le
      have hdiff_sub : ContDiffOn ℝ (((k - 1 : ℕ) : WithTop ℕ∞) + 1) g (uIcc 0 ((m : ℝ) * h)) := by
        have hkeq : (((k - 1 : ℕ) : WithTop ℕ∞) + 1) = (k : WithTop ℕ∞) := by
          norm_cast; omega
        rw [huIcc, hkeq]
        exact fun t ht => (hdiff t (hsub ht)).contDiffWithinAt
      obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := k - 1)
        hx_pos.ne hdiff_sub
      have hPeval_eq : P.eval (v m) =
          taylorWithinEval g (k - 1) (uIcc 0 ((m : ℝ) * h)) 0 ((m : ℝ) * h) := by
        rw [taylor_within_apply, huIcc, Polynomial.eval_finsetSum]
        have hrange : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hrange]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcd0 : ContDiffAt ℝ j g 0 :=
          (hdiff 0 ⟨le_rfl, by positivity⟩).of_le (by exact_mod_cast (by omega : j ≤ k))
        have hit_eq : iteratedDerivWithin j g (Icc 0 ((m : ℝ) * h)) 0 = iteratedDeriv j g 0 := by
          rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv]
          congr 1
          exact iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hx_pos) hcd0
            (left_mem_Icc.mpr hx_pos.le)
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          coeffP, v, hit_eq, sub_zero, smul_eq_mul, mul_pow]
        ring
      have hPeval_sub : P.eval (v m) = g ((m : ℝ) * h) -
          iteratedDeriv k g x' * ((m : ℝ) * h) ^ k / (k.factorial : ℝ) := by
        rw [hPeval_eq]
        rw [show (k - 1) + 1 = k by omega] at hrem
        simp only [sub_zero] at hrem
        linarith
      rw [hPeval_sub]
      have hx'_mem : x' ∈ Icc 0 ((k : ℝ) * h) := by
        rw [uIoo_of_lt hx_pos] at hx'
        exact hsub (Ioo_subset_Icc_self hx')
      have hterm1 : |g ((m : ℝ) * h)| ≤ M0 := hg0 _ ⟨hx_pos.le, hm_le⟩
      have hterm2 : |iteratedDeriv k g x' * ((m : ℝ) * h) ^ k / (k.factorial : ℝ)| ≤
          Mk * (m : ℝ) ^ k * h ^ k / (k.factorial : ℝ) := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hx_pos, Nat.abs_cast, mul_pow]
        have h1 := hgk x' hx'_mem
        have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
        rw [div_le_div_iff_of_pos_right hfac]
        calc |iteratedDeriv k g x'| * ((m : ℝ) ^ k * h ^ k)
            ≤ Mk * ((m : ℝ) ^ k * h ^ k) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = Mk * (m : ℝ) ^ k * h ^ k := by ring
      calc |g ((m : ℝ) * h) - iteratedDeriv k g x' * ((m : ℝ) * h) ^ k / (k.factorial : ℝ)|
          ≤ |g ((m : ℝ) * h)| + |iteratedDeriv k g x' * ((m : ℝ) * h) ^ k / (k.factorial : ℝ)| :=
            abs_sub _ _
        _ ≤ M0 + Mk * (m : ℝ) ^ k * h ^ k / (k.factorial : ℝ) := add_le_add hterm1 hterm2
  have hmain : |deriv g 0 * h| ≤ C * (M0 + Mk * h ^ k) := by
    rw [← hP_coeff1, hP_interp, hinterp_coeff1]
    calc |∑ m : Fin k, P.eval (v m) * c m|
        ≤ ∑ m : Fin k, |P.eval (v m) * c m| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin k, |P.eval (v m)| * |c m| := by simp_rw [abs_mul]
      _ ≤ ∑ m : Fin k, (M0 + Mk * (m : ℝ) ^ k * h ^ k / (k.factorial : ℝ)) * |c m| :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hPeval m) (abs_nonneg _)
      _ ≤ ∑ m : Fin k, (|c m| * (1 + (m : ℝ) ^ k / (k.factorial : ℝ))) * (M0 + Mk * h ^ k) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have h1 : 0 ≤ |c m| := abs_nonneg _
          have h2 : 0 ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := by positivity
          have h3 : 0 ≤ Mk * h ^ k := by positivity
          have hrew : Mk * (m : ℝ) ^ k * h ^ k / (k.factorial : ℝ) =
              ((m : ℝ) ^ k / (k.factorial : ℝ)) * (Mk * h ^ k) := by ring
          rw [hrew]
          have hle : M0 + (m : ℝ) ^ k / (k.factorial : ℝ) * (Mk * h ^ k) ≤
              (1 + (m : ℝ) ^ k / (k.factorial : ℝ)) * (M0 + Mk * h ^ k) := by nlinarith
          calc (M0 + (m : ℝ) ^ k / (k.factorial : ℝ) * (Mk * h ^ k)) * |c m|
              ≤ ((1 + (m : ℝ) ^ k / (k.factorial : ℝ)) * (M0 + Mk * h ^ k)) * |c m| :=
                mul_le_mul_of_nonneg_right hle h1
            _ = |c m| * (1 + (m : ℝ) ^ k / (k.factorial : ℝ)) * (M0 + Mk * h ^ k) := by ring
      _ = C * (M0 + Mk * h ^ k) := by rw [← Finset.sum_mul]
  rw [abs_mul, abs_of_pos hh] at hmain
  rw [← le_div_iff₀ hh] at hmain
  refine hmain.trans_eq ?_
  have hhk : h ^ k / h = h ^ (k - 1) := by
    have hpow : h ^ k = h ^ (k - 1) * h := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow, mul_div_cancel_right₀ _ hh.ne']
  rw [mul_div_assoc, add_div, mul_div_assoc, hhk]

theorem iteratedDeriv_line_shift (f : ℝ → ℝ) (t : ℝ) :
    ∀ k : ℕ, iteratedDeriv k (fun s => f (s + t)) 0 = iteratedDeriv k f t := by
  intro k
  simpa only [zero_add] using congrFun (iteratedDeriv_comp_add_const k f t) 0

theorem iteratedDeriv_line_eq_partialIter {v : Vec4 → ℝ} {R₀ : ℝ}
    (hv : ContDiffOn ℝ ∞ v (ext4 R₀)) (i : Fin 4) :
    ∀ k : ℕ, ∀ Z, R₀ < rad4 Z →
      iteratedDeriv k (fun t : ℝ => v (Z + t • e4 i)) 0 =
        partialIter (List.replicate k i) v Z
  | 0, Z, _ => by simp [partialIter]
  | k + 1, Z, hZ => by
    have hopen := isOpen_ext4 R₀
    have hcont : Continuous (fun t : ℝ => Z + t • e4 i) := by fun_prop
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), R₀ < rad4 (Z + t • e4 i) :=
      (continuous_rad4.comp hcont).continuousAt.eventually (lt_mem_nhds (by simpa using hZ))
    have heq : iteratedDeriv k (fun t : ℝ => v (Z + t • e4 i)) =ᶠ[𝓝 0]
        fun t => partialIter (List.replicate k i) v (Z + t • e4 i) := by
      filter_upwards [hmem] with t ht
      have hshift : iteratedDeriv k (fun s : ℝ => v ((Z + t • e4 i) + s • e4 i)) 0 =
          iteratedDeriv k (fun s : ℝ => v (Z + s • e4 i)) t := by
        have hcomp : (fun s : ℝ => v ((Z + t • e4 i) + s • e4 i)) =
            fun s => (fun u => v (Z + u • e4 i)) (s + t) := by
          ext s; congr 1; ext j; simp [add_smul]; ring
        rw [hcomp]
        exact iteratedDeriv_line_shift (fun u => v (Z + u • e4 i)) t k
      rw [← hshift]
      exact iteratedDeriv_line_eq_partialIter hv i k (Z + t • e4 i) ht
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hdiff : DifferentiableAt ℝ (partialIter (List.replicate k i) v) Z :=
      ((contDiffOn_partialIter hopen hv (List.replicate k i)).differentiableOn (by simp) Z
        hZ).differentiableAt (hopen.mem_nhds hZ)
    rw [← D4_eq_deriv_line i hdiff]
    rfl

theorem iteratedDeriv_line_at {v : Vec4 → ℝ} {R₀ : ℝ}
    (hv : ContDiffOn ℝ ∞ v (ext4 R₀)) (i : Fin 4) (k : ℕ) {Z : Vec4} {t : ℝ}
    (ht : R₀ < rad4 (Z + t • e4 i)) :
    iteratedDeriv k (fun s : ℝ => v (Z + s • e4 i)) t =
      partialIter (List.replicate k i) v (Z + t • e4 i) := by
  have hcomp : (fun s : ℝ => v ((Z + t • e4 i) + s • e4 i)) =
      fun s => (fun u => v (Z + u • e4 i)) (s + t) := by
    ext s; congr 1; ext j; simp [add_smul]; ring
  have h1 := iteratedDeriv_line_eq_partialIter hv i k (Z + t • e4 i) ht
  rw [hcomp, iteratedDeriv_line_shift (fun u => v (Z + u • e4 i)) t k] at h1
  exact h1

/-- Single-step derivative lift: if `v` is smooth on `ext4 R₀`, has C⁰ decay `r^{-β}` on
`ext4 R₁`, and `∂ᵢ^k v` decays like `r^{-γ - k}` (`0 ≤ γ < β`), then `∂ᵢ v` decays like
`r^{-β' - 1}` for every `β' < β`. -/
theorem decay_first_deriv_step {v : Vec4 → ℝ} {R₀ R₁ β β' γ : ℝ} (i : Fin 4)
    (hR₀ : 0 < R₀) (hR₁ : R₀ ≤ R₁) (hγ : 0 ≤ γ) (hγβ : γ < β) (hβ' : β' < β)
    (hdiff : ContDiffOn ℝ ∞ v (ext4 R₀))
    (hv0 : ∃ C0 ≥ 0, ∀ Z, R₁ < rad4 Z → |v Z| ≤ C0 * (rad4 Z) ^ (-β))
    (hvk : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ Z, R₀ < rad4 Z →
      |partialIter (List.replicate k i) v Z| ≤ Ck * (rad4 Z) ^ (-γ - (k : ℝ))) :
    ∃ R₂ ≥ R₁, ∃ C ≥ 0, ∀ Z, R₂ < rad4 Z → |D4 i v Z| ≤ C * (rad4 Z) ^ (-β' - 1) := by
  obtain ⟨k, hk2, hk_small⟩ : ∃ k : ℕ, 2 ≤ k ∧ (β - γ) / (k : ℝ) ≤ β - β' := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((β - γ) / (β - β'))
    refine ⟨max n 2, le_max_right _ _, ?_⟩
    have hpos : 0 < β - β' := sub_pos.mpr hβ'
    have hkn : (n : ℝ) ≤ (max n 2 : ℕ) := by exact_mod_cast le_max_left n 2
    have hkpos : (0 : ℝ) < (max n 2 : ℕ) := by positivity
    rw [div_le_iff₀ hkpos]
    have h1 := (div_lt_iff₀ hpos).mp hn
    nlinarith
  obtain ⟨Cinterp, hCinterp, hinterp⟩ := interp_first_deriv k hk2
  obtain ⟨C0, hC0, hv0'⟩ := hv0
  obtain ⟨Ck, hCk, hvk'⟩ := hvk k
  let θ : ℝ := (β - γ) / (k : ℝ)
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr hγβ) (by positivity)
  let R₂ : ℝ := max (max (2 * R₁) 1) ((2 * (k : ℝ)) ^ (1 / θ))
  have hR₂_ge_2R1 : 2 * R₁ ≤ R₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR₂_ge_1 : 1 ≤ R₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR₂_ge_R1 : R₁ ≤ R₂ := by linarith
  have hR₂_ge_pow : (2 * (k : ℝ)) ^ (1 / θ) ≤ R₂ := le_max_right _ _
  let M0fac : ℝ := C0 * (1 / 2 : ℝ) ^ (-β)
  let Mkfac : ℝ := Ck * (1 / 2 : ℝ) ^ (-γ - (k : ℝ))
  refine ⟨R₂, hR₂_ge_R1, Cinterp * (M0fac + Mkfac), by positivity, fun Z hZ => ?_⟩
  have hr_pos : 0 < rad4 Z := by linarith
  have hr_ge1 : 1 ≤ rad4 Z := by linarith
  have hZR0 : R₀ < rad4 Z := by linarith
  let h : ℝ := (rad4 Z) ^ (1 - θ)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hr_pos _
  have hkh_le : (k : ℝ) * h ≤ rad4 Z / 2 := by
    have hpow : (2 * (k : ℝ)) ≤ (rad4 Z) ^ θ := by
      have h1 : ((2 * (k : ℝ)) ^ (1 / θ)) ^ θ ≤ (rad4 Z) ^ θ :=
        Real.rpow_le_rpow (by positivity) (hR₂_ge_pow.trans hZ.le) hθ_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at h1
      exact h1
    have hmul : (rad4 Z) ^ θ * h = rad4 Z := by
      simp only [h]
      rw [← Real.rpow_add hr_pos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
    have h2 : (2 * (k : ℝ)) * h ≤ (rad4 Z) ^ θ * h := mul_le_mul_of_nonneg_right hpow hh_pos.le
    rw [hmul] at h2
    linarith
  have hseg_rad : ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), rad4 Z / 2 ≤ rad4 (Z + t • e4 i) := by
    intro t ht
    have h1 := rad4_sub_ge Z (t • e4 i)
    rw [rad4_smul, rad4_e4, mul_one, abs_of_nonneg ht.1] at h1
    linarith [ht.2]
  have hseg_R1 : ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), R₁ < rad4 (Z + t • e4 i) := by
    intro t ht; linarith [hseg_rad t ht]
  have hseg_R0 : ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), R₀ < rad4 (Z + t • e4 i) := by
    intro t ht; linarith [hseg_R1 t ht]
  let g : ℝ → ℝ := fun t => v (Z + t • e4 i)
  have hg_cd : ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), ContDiffAt ℝ k g t := by
    intro t ht
    have hline : ContDiff ℝ ∞ (fun s : ℝ => Z + s • e4 i) := by fun_prop
    have hv_at : ContDiffAt ℝ k v (Z + t • e4 i) :=
      (hdiff.of_le (by simp)).contDiffAt ((isOpen_ext4 R₀).mem_nhds (hseg_R0 t ht))
    exact hv_at.comp t (hline.contDiffAt.of_le (by simp))
  have hg0 : ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), |g t| ≤ M0fac * (rad4 Z) ^ (-β) := by
    intro t ht
    have h1 := hv0' _ (hseg_R1 t ht)
    have h2 : (rad4 (Z + t • e4 i)) ^ (-β) ≤ (1 / 2 * rad4 Z) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hseg_rad t ht]) (by linarith)
    rw [Real.mul_rpow (by positivity) hr_pos.le] at h2
    calc |g t| ≤ C0 * (rad4 (Z + t • e4 i)) ^ (-β) := h1
      _ ≤ C0 * ((1 / 2 : ℝ) ^ (-β) * (rad4 Z) ^ (-β)) := mul_le_mul_of_nonneg_left h2 hC0
      _ = M0fac * (rad4 Z) ^ (-β) := by ring
  have hgk : ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h),
      |iteratedDeriv k g t| ≤ Mkfac * (rad4 Z) ^ (-γ - (k : ℝ)) := by
    intro t ht
    rw [iteratedDeriv_line_at hdiff i k (hseg_R0 t ht)]
    have h1 := hvk' _ (hseg_R0 t ht)
    have h2 : (rad4 (Z + t • e4 i)) ^ (-γ - (k : ℝ)) ≤ (1 / 2 * rad4 Z) ^ (-γ - (k : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hseg_rad t ht]) (by linarith)
    rw [Real.mul_rpow (by positivity) hr_pos.le] at h2
    calc |partialIter (List.replicate k i) v (Z + t • e4 i)|
        ≤ Ck * (rad4 (Z + t • e4 i)) ^ (-γ - (k : ℝ)) := h1
      _ ≤ Ck * ((1 / 2 : ℝ) ^ (-γ - (k : ℝ)) * (rad4 Z) ^ (-γ - (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hCk
      _ = Mkfac * (rad4 Z) ^ (-γ - (k : ℝ)) := by ring
  have hbound := hinterp hh_pos (by positivity) (by positivity) hg_cd hg0 hgk
  have hderiv0 : D4 i v Z = deriv g 0 :=
    D4_eq_deriv_line i ((hdiff.differentiableOn (by simp) Z hZR0).differentiableAt
      ((isOpen_ext4 R₀).mem_nhds hZR0))
  rw [hderiv0]
  have hterm1 : (rad4 Z) ^ (-β) / h = (rad4 Z) ^ (-β - 1 + θ) := by
    simp only [h]
    rw [← Real.rpow_sub hr_pos]
    congr 1; ring
  have hterm2 : (rad4 Z) ^ (-γ - (k : ℝ)) * h ^ (k - 1) = (rad4 Z) ^ (-β - 1 + θ) := by
    simp only [h]
    rw [← Real.rpow_natCast _ (k - 1), ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
    congr 1
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have hk1 : 1 ≤ k := by omega
      rw [Nat.cast_sub hk1, Nat.cast_one]
    have hkθ : (k : ℝ) * θ = β - γ := mul_div_cancel₀ _ (by positivity)
    rw [hkm1]
    nlinarith
  have hexp_le : (rad4 Z) ^ (-β - 1 + θ) ≤ (rad4 Z) ^ (-β' - 1) :=
    Real.rpow_le_rpow_of_exponent_le hr_ge1 (by dsimp only [θ]; linarith)
  calc |deriv g 0|
      ≤ Cinterp * (M0fac * (rad4 Z) ^ (-β) / h +
          Mkfac * (rad4 Z) ^ (-γ - (k : ℝ)) * h ^ (k - 1)) := hbound
    _ = Cinterp * (M0fac * ((rad4 Z) ^ (-β) / h) +
          Mkfac * ((rad4 Z) ^ (-γ - (k : ℝ)) * h ^ (k - 1))) := by ring
    _ = Cinterp * (M0fac + Mkfac) * (rad4 Z) ^ (-β - 1 + θ) := by rw [hterm1, hterm2]; ring
    _ ≤ Cinterp * (M0fac + Mkfac) * (rad4 Z) ^ (-β' - 1) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- Compact-shell uniformization: if a smooth function on `ext4 R₀` satisfies a decay bound on
some larger `ext4 R₁`, it satisfies the same decay bound on `ext4 R` for any `R > R₀`. -/
theorem uniformize_decay {f : Vec4 → ℝ} {R₀ R R₁ α : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hα : 0 ≤ α)
    (hcont : ContinuousOn f (ext4 R₀))
    (hfar : ∃ C ≥ 0, ∀ Z, R₁ < rad4 Z → |f Z| ≤ C * (rad4 Z) ^ (-α)) :
    ∃ C ≥ 0, ∀ Z, R < rad4 Z → |f Z| ≤ C * (rad4 Z) ^ (-α) := by
  obtain ⟨Cf, hCf, hfar'⟩ := hfar
  let R₂ := max R (R₁ + 1)
  have hshell_compact : IsCompact {Z : Vec4 | R ≤ rad4 Z ∧ rad4 Z ≤ R₂} := by
    have hclosed : IsClosed {Z : Vec4 | R ≤ rad4 Z ∧ rad4 Z ≤ R₂} :=
      (isClosed_le continuous_const continuous_rad4).inter
        (isClosed_le continuous_rad4 continuous_const)
    have hbdd : Bornology.IsBounded {Z : Vec4 | R ≤ rad4 Z ∧ rad4 Z ≤ R₂} := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R₂, fun Z hZ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_rad4 Z).trans hZ.2
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hshell_sub : {Z : Vec4 | R ≤ rad4 Z ∧ rad4 Z ≤ R₂} ⊆ ext4 R₀ := fun Z hZ => by
    change R₀ < rad4 Z; linarith [hZ.1]
  obtain ⟨M, hM⟩ := hshell_compact.exists_bound_of_continuousOn (hcont.mono hshell_sub)
  let M' := max M 0
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨max Cf (M' * R₂ ^ α), le_trans hCf (le_max_left _ _), fun Z hZ => ?_⟩
  by_cases hbig : R₂ < rad4 Z
  · have h1 := hfar' Z (lt_of_le_of_lt (by linarith [le_max_right R (R₁ + 1)]) hbig)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
  · push Not at hbig
    have hZmem : Z ∈ {Z : Vec4 | R ≤ rad4 Z ∧ rad4 Z ≤ R₂} := ⟨hZ.le, hbig⟩
    have hfZ : |f Z| ≤ M' := (show |f Z| ≤ M by simpa [Real.norm_eq_abs] using hM Z hZmem).trans (le_max_left _ _)
    have hZr_pos : 0 < rad4 Z := by linarith
    have h1 : (rad4 Z) ^ α ≤ R₂ ^ α := Real.rpow_le_rpow hZr_pos.le hbig hα
    have h2 : M' ≤ (M' * R₂ ^ α) * (rad4 Z) ^ (-α) := by
      have hpow : (rad4 Z) ^ α * (rad4 Z) ^ (-α) = 1 := by
        rw [← Real.rpow_add hZr_pos, add_neg_cancel, Real.rpow_zero]
      calc M' = M' * ((rad4 Z) ^ α * (rad4 Z) ^ (-α)) := by rw [hpow, mul_one]
        _ ≤ M' * (R₂ ^ α * (rad4 Z) ^ (-α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hZr_pos.le _))
              (le_max_right _ _)
        _ = (M' * R₂ ^ α) * (rad4 Z) ^ (-α) := by ring
    exact hfZ.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hZr_pos.le _)))

/-- **Interpolation lift from C⁰ to `DecayInf`**: if `u` has ambient `O_∞(l^{-α})` decay and
improved C⁰ decay `O(l^{-b})` (`0 ≤ α < b`), then `u` has `O_∞(l^{-b'})` decay for every `b' < b`. -/
theorem decayInf_of_decayC0 {u : Vec4 → ℝ} {R₀ R₁ R α b b' : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hα : 0 ≤ α) (hαb : α < b) (hb' : b' < b) (hb'_nn : 0 ≤ b')
    (hinf : DecayInf u R₀ α) (hc0 : DecayC0 u R₁ b) :
    DecayInf u R b' := by
  have hsub : ext4 R ⊆ ext4 R₀ := fun Z hZ => lt_trans hR hZ
  refine ⟨hinf.1.mono hsub, fun L => ?_⟩
  have hstep : ∀ n : ℕ, ∀ L : List (Fin 4), L.length = n →
      ∀ c : ℝ, α < c → c < b →
        ∃ RL ≥ max R₀ R₁, ∃ C ≥ 0, ∀ Z, RL < rad4 Z →
          |partialIter L u Z| ≤ C * (rad4 Z) ^ (-c - (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro L hlen c _ hcb
      cases L with
      | nil =>
        obtain ⟨C0, hC0, hc0'⟩ := hc0
        refine ⟨max (max R₀ R₁) 1, le_max_left _ _, C0, hC0, fun Z hZ => ?_⟩
        have hZr1 : 1 ≤ rad4 Z := (le_max_right _ _).trans hZ.le
        have hZrR1 : R₁ < rad4 Z := lt_of_le_of_lt (le_trans (le_max_right R₀ R₁) (le_max_left _ _)) hZ
        have h1 := hc0' Z hZrR1
        have h2 : (rad4 Z) ^ (-b) ≤ (rad4 Z) ^ (-c) :=
          Real.rpow_le_rpow_of_exponent_le hZr1 (by linarith)
        simpa [partialIter] using h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro L hlen c hαc hcb
      cases L with
      | nil => simp at hlen
      | cons i is =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        let c_mid := (c + b) / 2
        have hα_mid : α < c_mid := by dsimp only [c_mid]; linarith
        have hc_mid : c < c_mid := by dsimp only [c_mid]; linarith
        have hmid_b : c_mid < b := by dsimp only [c_mid]; linarith
        obtain ⟨RL, hRL, C0, hC0, his⟩ := ih is hlen c_mid hα_mid hmid_b
        have hRL_R0 : R₀ ≤ RL := le_trans (le_max_left _ _) hRL
        have hdiff_is : ContDiffOn ℝ ∞ (partialIter is u) (ext4 R₀) :=
          contDiffOn_partialIter (isOpen_ext4 R₀) hinf.1 is
        have hvk : ∀ k : ℕ, ∃ Ck ≥ 0, ∀ Z, R₀ < rad4 Z →
            |partialIter (List.replicate k i) (partialIter is u) Z| ≤
              Ck * (rad4 Z) ^ (-(α + (n : ℝ)) - (k : ℝ)) := by
          intro k
          obtain ⟨Ck, hCk, hk'⟩ := hinf.2 (List.replicate k i ++ is)
          refine ⟨Ck, hCk, fun Z hZ => ?_⟩
          rw [← partialIter_append]
          have h := hk' Z hZ; simp only [List.length_append, List.length_replicate, hlen, Nat.cast_add] at h; rwa [show -α - ((k : ℝ) + (n : ℝ)) = -(α + (n : ℝ)) - (k : ℝ) by ring] at h
        obtain ⟨R₂, hR₂, C, hC, hD⟩ := decay_first_deriv_step (v := partialIter is u)
          (β := c_mid + (n : ℝ)) (β' := c + (n : ℝ)) (γ := α + (n : ℝ)) i
          hR₀ hRL_R0 (by positivity) (by linarith) (by linarith) hdiff_is
          ⟨C0, hC0, fun Z hZ => by simpa [show -c_mid - (n : ℝ) = -(c_mid + (n : ℝ)) by ring] using his Z hZ⟩
          hvk
        refine ⟨R₂, hRL.trans hR₂, C, hC, fun Z hZ => ?_⟩
        change |D4 i (partialIter is u) Z| ≤ _
        have h := hD Z hZ; rwa [show -(c + (n : ℝ)) - 1 = -c - ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h
  let c := max b' ((α + b) / 2)
  have hαc : α < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hcb : c < b := max_lt hb' (by linarith)
  have hb'c : b' ≤ c := le_max_left _ _
  obtain ⟨RL, _, C, hC, hfar⟩ := hstep L.length L rfl c hαc hcb
  have hfar_b' : ∃ C ≥ 0, ∀ Z, max RL 1 < rad4 Z →
      |partialIter L u Z| ≤ C * (rad4 Z) ^ (-(b' + (L.length : ℝ))) := by
    refine ⟨C, hC, fun Z hZ => ?_⟩
    have hZRL : RL < rad4 Z := lt_of_le_of_lt (le_max_left _ _) hZ
    have hZ1 : 1 ≤ rad4 Z := (le_max_right _ _).trans hZ.le
    have h1 := hfar Z hZRL
    have h2 : (rad4 Z) ^ (-c - (L.length : ℝ)) ≤ (rad4 Z) ^ (-(b' + (L.length : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
  have hcont_L : ContinuousOn (partialIter L u) (ext4 R₀) :=
    (contDiffOn_partialIter (isOpen_ext4 R₀) hinf.1 L).continuousOn
  obtain ⟨Cu, hCu, hu⟩ := uniformize_decay hR₀ hR (by positivity : 0 ≤ b' + (L.length : ℝ))
    hcont_L hfar_b'
  refine ⟨Cu, hCu, fun Z hZ => ?_⟩
  simpa [show -(b' + (L.length : ℝ)) = -b' - (L.length : ℝ) by ring] using hu Z hZ

/-- **Exterior 4D Poisson Decay Bootstrap (eq. 10.2)**:
If `u` is `O_∞(l^{-α})` (`α > 0`), odd in coordinate `Zₘ`, and `Δ u = O_∞(l^{-2-δ})`,
then `u` is `O_∞(l^{-b'})` for every `0 < b' < min δ 3`. -/
theorem odd_laplacian_decayInf {u : Vec4 → ℝ} {m : Fin 4} {R₀ R α δ b' : ℝ}
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hα : 0 < α) (hb'_pos : 0 < b')
    (hb'_δ : b' < δ) (hb'_3 : b' < 3)
    (hu : DecayInf u R₀ α)
    (hodd : ∀ Z, R₀ < rad4 Z → u (reflect4 m Z) = -u Z)
    (hlap : DecayInf (lap4 u) R₀ (2 + δ)) :
    DecayInf u R b' := by
  by_cases hle : b' ≤ α
  · refine ⟨hu.1.mono (fun Z hZ => lt_trans hR hZ), fun L => ?_⟩
    obtain ⟨C, hC, hL⟩ := hu.2 L
    have hfar : ∃ C ≥ 0, ∀ Z, max R₀ 1 < rad4 Z →
        |partialIter L u Z| ≤ C * (rad4 Z) ^ (-(b' + (L.length : ℝ))) := by
      refine ⟨C, hC, fun Z hZ => ?_⟩
      have h1 := hL Z (lt_of_le_of_lt (le_max_left _ _) hZ)
      have h2 : (rad4 Z) ^ (-α - (L.length : ℝ)) ≤ (rad4 Z) ^ (-(b' + (L.length : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le ((le_max_right _ _).trans hZ.le) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
    have hcont : ContinuousOn (partialIter L u) (ext4 R₀) :=
      (contDiffOn_partialIter (isOpen_ext4 R₀) hu.1 L).continuousOn
    obtain ⟨Cu, hCu, hu'⟩ := uniformize_decay hR₀ hR (by positivity : 0 ≤ b' + (L.length : ℝ))
      hcont hfar
    refine ⟨Cu, hCu, fun Z hZ => ?_⟩
    simpa [show -(b' + (L.length : ℝ)) = -b' - (L.length : ℝ) by ring] using hu' Z hZ
  · push Not at hle
    let b := min ((b' + δ) / 2) ((b' + 3) / 2)
    have hb'_b : b' < b := lt_min (by linarith) (by linarith)
    have hb_pos : 0 < b := lt_trans hb'_pos hb'_b
    have hb_3 : b < 3 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hb_δ : b ≤ δ := le_trans (min_le_left _ _) (by linarith)
    have hα_b : α < b := lt_trans hle hb'_b
    have htend : ∀ ε > 0, ∃ R1, ∀ Z, R1 < rad4 Z → |u Z| ≤ ε := by
      intro ε hε
      obtain ⟨C0, hC0, h0⟩ := hu.2 []
      refine ⟨max R₀ ((max C0 1 / ε) ^ (1 / α)), fun Z hZ => ?_⟩
      have hZR0 : R₀ < rad4 Z := lt_of_le_of_lt (le_max_left _ _) hZ
      have hZpow : (max C0 1 / ε) ^ (1 / α) < rad4 Z := lt_of_le_of_lt (le_max_right _ _) hZ
      have h1 := h0 Z hZR0
      simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero] at h1
      have hpow : max C0 1 / ε ≤ (rad4 Z) ^ α := by
        have hp := Real.rpow_le_rpow (by positivity) hZpow.le hα.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hp
        exact hp
      have hZr_pos : 0 < rad4 Z := lt_trans hR₀ hZR0
      have hinv : (rad4 Z) ^ (-α) ≤ ε / max C0 1 := by
        rw [Real.rpow_neg hZr_pos.le, le_div_iff₀ (by positivity)]
        have h2 : max C0 1 / ε * ((rad4 Z) ^ α)⁻¹ ≤ 1 := by
          calc max C0 1 / ε * ((rad4 Z) ^ α)⁻¹ ≤ (rad4 Z) ^ α * ((rad4 Z) ^ α)⁻¹ :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
            _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hZr_pos α).ne'
        rw [div_mul_eq_mul_div, div_le_one hε] at h2
        linarith
      calc |u Z| ≤ C0 * (rad4 Z) ^ (-α) := h1
        _ ≤ max C0 1 * (ε / max C0 1) :=
            mul_le_mul (le_max_left _ _) hinv (Real.rpow_nonneg hZr_pos.le _) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
    obtain ⟨Cl0, hCl0, hl0⟩ := hlap.2 []
    obtain ⟨Cl1, hCl1, hl1⟩ := hlap.2 [m]
    have hlap0 : ∃ C0 ≥ 0, ∀ Z, R₀ < rad4 Z → |lap4 u Z| ≤ C0 * (rad4 Z) ^ (-2 - δ) :=
      ⟨Cl0, hCl0, fun Z hZ => by
        have h := hl0 Z hZ
        simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero] at h
        rwa [show -(2 + δ) = -2 - δ by ring] at h⟩
    have hlap1 : ∃ C1 ≥ 0, ∀ Z, R₀ < rad4 Z → |D4 m (lap4 u) Z| ≤ C1 * (rad4 Z) ^ (-3 - δ) :=
      ⟨Cl1, hCl1, fun Z hZ => by
        have h := hl1 Z hZ
        simp only [partialIter, List.length_singleton, Nat.cast_one] at h
        rwa [show -(2 + δ) - 1 = -3 - δ by ring] at h⟩
    obtain ⟨K, hK, hbar⟩ := odd_laplacian_decay_C0 hR₀ hb_pos hb_3 hb_δ
      (hu.1.of_le (by simp)) (hlap.1.of_le (by simp)) hodd htend hlap0 hlap1
    have hc0 : DecayC0 u (2 * R₀) b := by
      refine ⟨K, hK, fun Z hZ => ?_⟩
      have hZr_pos : 0 < rad4 Z := by linarith
      have h1 := hbar Z hZ
      have h2 : |Z m| * (rad4 Z) ^ (-b - 1) ≤ (rad4 Z) ^ (-b) := by
        calc |Z m| * (rad4 Z) ^ (-b - 1) ≤ rad4 Z * (rad4 Z) ^ (-b - 1) :=
              mul_le_mul_of_nonneg_right (abs_le_rad4 Z m) (Real.rpow_nonneg hZr_pos.le _)
          _ = (rad4 Z) ^ (-b) := by
              conv_rhs => rw [show (-b : ℝ) = 1 + (-b - 1) by ring, Real.rpow_add hZr_pos, Real.rpow_one]
      exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hK)
    exact decayInf_of_decayC0 hR₀ hR hα.le hα_b hb'_b hb'_pos.le hu hc0

/-! ## Algebra closure properties of `DecayInf` -/

namespace DecayInf

theorem mono_R {f : Vec4 → ℝ} {R₀ R₁ α : ℝ} (hR : R₀ ≤ R₁) (hf : DecayInf f R₀ α) :
    DecayInf f R₁ α :=
  ⟨hf.1.mono fun _ hZ => lt_of_le_of_lt hR hZ,
   fun L => let ⟨C, hC, h⟩ := hf.2 L; ⟨C, hC, fun Z hZ => h Z (lt_of_le_of_lt hR hZ)⟩⟩

theorem mono_exp {f : Vec4 → ℝ} {R₀ α β : ℝ} (hR₀ : 1 ≤ R₀) (hβα : β ≤ α)
    (hf : DecayInf f R₀ α) : DecayInf f R₀ β := by
  refine ⟨hf.1, fun L => ?_⟩
  obtain ⟨C, hC, hL⟩ := hf.2 L
  refine ⟨C, hC, fun Z hZ => ?_⟩
  have h1 := hL Z hZ
  have h2 : (rad4 Z) ^ (-α - (L.length : ℝ)) ≤ (rad4 Z) ^ (-β - (L.length : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)

theorem zero (R₀ α : ℝ) : DecayInf (fun _ => (0 : ℝ)) R₀ α := by
  refine ⟨contDiffOn_const, fun L => ⟨0, le_rfl, fun _ _ => ?_⟩⟩
  have hz : ∀ M : List (Fin 4), partialIter M (fun _ => (0 : ℝ)) = fun _ => 0 := by
    intro M
    induction M with
    | nil => rfl
    | cons i is ih =>
      ext x; simp only [partialIter, ih]; exact D4_const 0 i x
  simp [hz L]

theorem const_mul {f : Vec4 → ℝ} {R₀ α : ℝ} (c : ℝ) (hf : DecayInf f R₀ α) :
    DecayInf (fun Z => c * f Z) R₀ α := by
  refine ⟨contDiffOn_const.mul hf.1, fun L => ?_⟩
  obtain ⟨C, hC, hL⟩ := hf.2 L
  have heq : ∀ M : List (Fin 4), ∀ Z ∈ ext4 R₀,
      partialIter M (fun x => c * f x) Z = c * partialIter M f Z := by
    intro M
    induction M with
    | nil => intro Z _; rfl
    | cons i is ih =>
      intro Z hZ
      have hopen := isOpen_ext4 R₀
      rw [partialIter, D4_congr_open i hopen hZ ih]
      exact D4_const_mul c i
        (((contDiffOn_partialIter hopen hf.1 is).differentiableOn (by simp) Z hZ).differentiableAt
          (hopen.mem_nhds hZ))
  refine ⟨|c| * C, by positivity, fun Z hZ => ?_⟩
  rw [heq L Z hZ, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL Z hZ) (abs_nonneg c)

theorem neg {f : Vec4 → ℝ} {R₀ α : ℝ} (hf : DecayInf f R₀ α) :
    DecayInf (fun Z => -f Z) R₀ α := by
  simpa using hf.const_mul (-1)

theorem add {f g : Vec4 → ℝ} {R₀ α : ℝ} (hf : DecayInf f R₀ α) (hg : DecayInf g R₀ α) :
    DecayInf (fun Z => f Z + g Z) R₀ α := by
  refine ⟨hf.1.add hg.1, fun L => ?_⟩
  obtain ⟨Cf, hCf, hfL⟩ := hf.2 L
  obtain ⟨Cg, hCg, hgL⟩ := hg.2 L
  have heq : ∀ M : List (Fin 4), ∀ Z ∈ ext4 R₀,
      partialIter M (fun x => f x + g x) Z = partialIter M f Z + partialIter M g Z := by
    intro M
    induction M with
    | nil => intro Z _; rfl
    | cons i is ih =>
      intro Z hZ
      have hopen := isOpen_ext4 R₀
      rw [partialIter, D4_congr_open i hopen hZ ih]
      exact D4_add i
        (((contDiffOn_partialIter hopen hf.1 is).differentiableOn (by simp) Z hZ).differentiableAt
          (hopen.mem_nhds hZ))
        (((contDiffOn_partialIter hopen hg.1 is).differentiableOn (by simp) Z hZ).differentiableAt
          (hopen.mem_nhds hZ))
  refine ⟨Cf + Cg, by positivity, fun Z hZ => ?_⟩
  rw [heq L Z hZ, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hfL Z hZ) (hgL Z hZ))

theorem sub {f g : Vec4 → ℝ} {R₀ α : ℝ} (hf : DecayInf f R₀ α) (hg : DecayInf g R₀ α) :
    DecayInf (fun Z => f Z - g Z) R₀ α := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem finset_sum {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {R₀ α : ℝ}
    (hf : ∀ a ∈ s, DecayInf (f a) R₀ α) :
    DecayInf (fun Z => ∑ a ∈ s, f a Z) R₀ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DecayInf.zero R₀ α
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h1.add h2

theorem partialDeriv {f : Vec4 → ℝ} {R₀ α : ℝ} (i : Fin 4) (hf : DecayInf f R₀ α) :
    DecayInf (D4 i f) R₀ (α + 1) := by
  refine ⟨contDiffOn_D4_top (isOpen_ext4 R₀) hf.1 i, fun L => ?_⟩
  obtain ⟨C, hC, hL⟩ := hf.2 (L ++ [i])
  refine ⟨C, hC, fun Z hZ => ?_⟩
  have heq : partialIter L (D4 i f) Z = partialIter (L ++ [i]) f Z := by
    rw [partialIter_append]; rfl
  rw [heq]
  have h := hL Z hZ
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h
  rwa [show -α - ((L.length : ℝ) + 1) = -(α + 1) - (L.length : ℝ) by ring] at h

theorem lap4 {f : Vec4 → ℝ} {R₀ α : ℝ} (hf : DecayInf f R₀ α) :
    DecayInf (Asymptotics.lap4 f) R₀ (α + 2) := by
  have h : Asymptotics.lap4 f = fun Z => ∑ i : Fin 4, D4 i (D4 i f) Z := rfl
  rw [h]
  refine DecayInf.finset_sum Finset.univ fun i _ => ?_
  have h1 := (hf.partialDeriv i).partialDeriv i
  simpa [show α + 1 + 1 = α + 2 by ring] using h1

theorem const (c R₀ : ℝ) : DecayInf (fun _ => c) R₀ 0 := by
  refine ⟨contDiffOn_const, fun L => ?_⟩
  cases L with
  | nil =>
    refine ⟨|c|, abs_nonneg c, fun _ _ => ?_⟩
    simp [partialIter]
  | cons i is =>
    refine ⟨0, le_rfl, fun Z _ => ?_⟩
    have hz : partialIter (i :: is) (fun _ => c) Z = 0 := by
      rw [show i :: is = (i :: is).dropLast ++ [(i :: is).getLast (List.cons_ne_nil _ _)] from
        (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm, partialIter_append]
      have hd : D4 ((i :: is).getLast (List.cons_ne_nil _ _)) (fun _ => c) = fun _ => 0 := by
        ext x; exact D4_const c _ x
      change partialIter _ (D4 _ (fun _ => c)) Z = 0
      rw [hd]
      have h0 : ∀ M : List (Fin 4), partialIter M (fun _ => (0 : ℝ)) = fun _ => 0 := by
        intro M; induction M with
        | nil => rfl
        | cons a as ih => ext x; simp only [partialIter, ih]; exact D4_const 0 a x
      simp [h0]
    simp [hz]

theorem mul {f g : Vec4 → ℝ} {R₀ α β : ℝ} (hR₀ : 0 < R₀)
    (hf : DecayInf f R₀ α) (hg : DecayInf g R₀ β) :
    DecayInf (fun Z => f Z * g Z) R₀ (α + β) := by
  refine ⟨hf.1.mul hg.1, fun L => ?_⟩
  suffices hgen : ∀ M : List (Fin 4), ∀ {u v : Vec4 → ℝ} {a b : ℝ},
      DecayInf u R₀ a → DecayInf v R₀ b →
      ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z →
        |partialIter M (fun x => u x * v x) Z| ≤ C * (rad4 Z) ^ (-(a + b) - (M.length : ℝ)) from
    hgen L hf hg
  intro M
  refine List.reverseRecOn (motive := fun M => ∀ {u v : Vec4 → ℝ} {a b : ℝ},
      DecayInf u R₀ a → DecayInf v R₀ b →
      ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z →
        |partialIter M (fun x => u x * v x) Z| ≤ C * (rad4 Z) ^ (-(a + b) - (M.length : ℝ))) M ?_ ?_
  · intro u v a b hu hv
    obtain ⟨Cu, hCu, hu0⟩ := hu.2 []
    obtain ⟨Cv, hCv, hv0⟩ := hv.2 []
    refine ⟨Cu * Cv, by positivity, fun Z hZ => ?_⟩
    have h1 := hu0 Z hZ
    have h2 := hv0 Z hZ
    simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero] at h1 h2 ⊢
    rw [abs_mul]
    calc |u Z| * |v Z| ≤ (Cu * (rad4 Z) ^ (-a)) * (Cv * (rad4 Z) ^ (-b)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCu (Real.rpow_nonneg (rad4_nonneg Z) _))
      _ = (Cu * Cv) * ((rad4 Z) ^ (-a) * (rad4 Z) ^ (-b)) := by ring
      _ = (Cu * Cv) * (rad4 Z) ^ (-(a + b)) := by
          rw [← Real.rpow_add (lt_trans hR₀ hZ)]; congr 2; ring
  · intro is i ih u v a b hu hv
    have hopen := isOpen_ext4 R₀
    obtain ⟨C1, hC1, h1'⟩ := ih (hu.partialDeriv i) hv
    obtain ⟨C2, hC2, h2'⟩ := ih hu (hv.partialDeriv i)
    refine ⟨C1 + C2, by positivity, fun Z hZ => ?_⟩
    rw [partialIter_append]
    change |partialIter is (D4 i (fun x => u x * v x)) Z| ≤ _
    have hprod_eq : ∀ x ∈ ext4 R₀,
        D4 i (fun y => u y * v y) x = D4 i u x * v x + u x * D4 i v x := fun x hx =>
      D4_mul i ((hu.1.differentiableOn (by simp) x hx).differentiableAt (hopen.mem_nhds hx))
        ((hv.1.differentiableOn (by simp) x hx).differentiableAt (hopen.mem_nhds hx))
    rw [partialIter_congr_open hopen hprod_eq is Z hZ]
    have hadd_eq : ∀ M : List (Fin 4), ∀ {p q : Vec4 → ℝ},
        ContDiffOn ℝ ∞ p (ext4 R₀) → ContDiffOn ℝ ∞ q (ext4 R₀) →
        ∀ x ∈ ext4 R₀, partialIter M (fun y => p y + q y) x =
          partialIter M p x + partialIter M q x := by
      intro M
      induction M with
      | nil => intro p q _ _ x _; rfl
      | cons j js ihM =>
        intro p q hp hq x hx
        rw [partialIter, D4_congr_open j hopen hx (ihM hp hq)]
        exact D4_add j
          (((contDiffOn_partialIter hopen hp js).differentiableOn (by simp) x hx).differentiableAt
            (hopen.mem_nhds hx))
          (((contDiffOn_partialIter hopen hq js).differentiableOn (by simp) x hx).differentiableAt
            (hopen.mem_nhds hx))
    rw [hadd_eq is ((hu.partialDeriv i).1.mul hv.1) (hu.1.mul (hv.partialDeriv i).1) Z hZ]
    have hlen : ((is ++ [i]).length : ℝ) = (is.length : ℝ) + 1 := by simp
    have hexp1 : -((a + 1) + b) - (is.length : ℝ) = -(a + b) - ((is ++ [i]).length : ℝ) := by
      rw [hlen]; ring
    have hexp2 : -(a + (b + 1)) - (is.length : ℝ) = -(a + b) - ((is ++ [i]).length : ℝ) := by
      rw [hlen]; ring
    calc |partialIter is (fun x => D4 i u x * v x) Z + partialIter is (fun x => u x * D4 i v x) Z|
        ≤ |partialIter is (fun x => D4 i u x * v x) Z| +
          |partialIter is (fun x => u x * D4 i v x) Z| := abs_add_le _ _
      _ ≤ C1 * (rad4 Z) ^ (-((a + 1) + b) - (is.length : ℝ)) +
          C2 * (rad4 Z) ^ (-(a + (b + 1)) - (is.length : ℝ)) := add_le_add (h1' Z hZ) (h2' Z hZ)
      _ = (C1 + C2) * (rad4 Z) ^ (-(a + b) - ((is ++ [i]).length : ℝ)) := by
          rw [hexp1, hexp2]; ring

/-- If `f` is smooth with `DecayInf f R₀ 0` and bounded away from `0` (`c ≤ |f Z|`),
then `f⁻¹` also satisfies `DecayInf (fun Z => (f Z)⁻¹) R₀ 0`. -/
theorem inv_of_bounded_below {f : Vec4 → ℝ} {R₀ c : ℝ} (hR₀ : 0 < R₀) (hc : 0 < c)
    (hf : DecayInf f R₀ 0) (hlb : ∀ Z, R₀ < rad4 Z → c ≤ |f Z|) :
    DecayInf (fun Z => (f Z)⁻¹) R₀ 0 := by
  have hne : ∀ Z ∈ ext4 R₀, f Z ≠ 0 := fun Z hZ h0 => by
    have := hlb Z hZ; rw [h0, abs_zero] at this; linarith
  have hcd : ContDiffOn ℝ ∞ (fun Z => (f Z)⁻¹) (ext4 R₀) := hf.1.inv hne
  refine ⟨hcd, ?_⟩
  have hstrong : ∀ n : ℕ, ∀ L : List (Fin 4), L.length ≤ n →
      ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z →
        |partialIter L (fun x => (f x)⁻¹) Z| ≤ C * (rad4 Z) ^ (-(0 : ℝ) - (L.length : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro L hlen
      have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hL
      refine ⟨c⁻¹, by positivity, fun Z hZ => ?_⟩
      simp only [partialIter, List.length_nil, Nat.cast_zero, neg_zero, sub_zero, Real.rpow_zero,
        mul_one, abs_inv]
      exact inv_anti₀ hc (hlb Z hZ)
    | succ n ih =>
      intro L hlen
      cases L using List.reverseRecOn with
      | nil => exact ih [] (Nat.zero_le n)
      | append_singleton is i =>
        have his_le : is.length ≤ n := by simp at hlen; omega
        have hopen := isOpen_ext4 R₀
        have hmul_le : ∀ M : List (Fin 4), M.length ≤ n →
            ∀ {u v : Vec4 → ℝ} {a b : ℝ},
            ContDiffOn ℝ ∞ u (ext4 R₀) → ContDiffOn ℝ ∞ v (ext4 R₀) →
            (∀ K : List (Fin 4), K.length ≤ M.length →
              ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z → |partialIter K u Z| ≤ C * (rad4 Z) ^ (-a - (K.length : ℝ))) →
            (∀ K : List (Fin 4), K.length ≤ M.length →
              ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z → |partialIter K v Z| ≤ C * (rad4 Z) ^ (-b - (K.length : ℝ))) →
            ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z →
              |partialIter M (fun x => u x * v x) Z| ≤ C * (rad4 Z) ^ (-(a + b) - (M.length : ℝ)) := by
          intro M
          refine List.reverseRecOn (motive := fun M => M.length ≤ n →
              ∀ {u v : Vec4 → ℝ} {a b : ℝ},
              ContDiffOn ℝ ∞ u (ext4 R₀) → ContDiffOn ℝ ∞ v (ext4 R₀) →
              (∀ K : List (Fin 4), K.length ≤ M.length →
                ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z → |partialIter K u Z| ≤ C * (rad4 Z) ^ (-a - (K.length : ℝ))) →
              (∀ K : List (Fin 4), K.length ≤ M.length →
                ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z → |partialIter K v Z| ≤ C * (rad4 Z) ^ (-b - (K.length : ℝ))) →
              ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z →
                |partialIter M (fun x => u x * v x) Z| ≤ C * (rad4 Z) ^ (-(a + b) - (M.length : ℝ))) M ?_ ?_
          · intro _ u v a b _ _ hu hv
            obtain ⟨Cu, hCu, hu0⟩ := hu [] le_rfl
            obtain ⟨Cv, hCv, hv0⟩ := hv [] le_rfl
            refine ⟨Cu * Cv, by positivity, fun Z hZ => ?_⟩
            have h1 := hu0 Z hZ; have h2 := hv0 Z hZ
            simp only [partialIter, List.length_nil, Nat.cast_zero, sub_zero] at h1 h2 ⊢
            rw [abs_mul]
            calc |u Z| * |v Z| ≤ (Cu * (rad4 Z) ^ (-a)) * (Cv * (rad4 Z) ^ (-b)) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hCu (Real.rpow_nonneg (rad4_nonneg Z) _))
              _ = (Cu * Cv) * ((rad4 Z) ^ (-a) * (rad4 Z) ^ (-b)) := by ring
              _ = (Cu * Cv) * (rad4 Z) ^ (-(a + b)) := by
                  rw [← Real.rpow_add (lt_trans hR₀ hZ)]; congr 2; ring
          · intro ms j ihM hms_len u v a b hu_cd hv_cd hu hv
            have hms_le : ms.length ≤ n := by simp at hms_len; omega
            have hdu_bd : ∀ K : List (Fin 4), K.length ≤ ms.length →
                ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z →
                  |partialIter K (D4 j u) Z| ≤ C * (rad4 Z) ^ (-(a + 1) - (K.length : ℝ)) := by
              intro K hK
              obtain ⟨C, hC, hK'⟩ := hu (K ++ [j]) (by simp; omega)
              refine ⟨C, hC, fun Z hZ => ?_⟩
              have heq : partialIter K (D4 j u) Z = partialIter (K ++ [j]) u Z := by
                rw [partialIter_append]; rfl
              rw [heq]
              have h := hK' Z hZ; simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h; rwa [show -a - ((K.length : ℝ) + 1) = -(a + 1) - (K.length : ℝ) by ring] at h
            have hdv_bd : ∀ K : List (Fin 4), K.length ≤ ms.length →
                ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z →
                  |partialIter K (D4 j v) Z| ≤ C * (rad4 Z) ^ (-(b + 1) - (K.length : ℝ)) := by
              intro K hK
              obtain ⟨C, hC, hK'⟩ := hv (K ++ [j]) (by simp; omega)
              refine ⟨C, hC, fun Z hZ => ?_⟩
              have heq : partialIter K (D4 j v) Z = partialIter (K ++ [j]) v Z := by
                rw [partialIter_append]; rfl
              rw [heq]
              have h := hK' Z hZ; simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h; rwa [show -b - ((K.length : ℝ) + 1) = -(b + 1) - (K.length : ℝ) by ring] at h
            obtain ⟨C1, hC1, h1⟩ := ihM hms_le (contDiffOn_D4_top hopen hu_cd j) hv_cd hdu_bd
              (fun K hK => hv K (by simp; omega))
            obtain ⟨C2, hC2, h2⟩ := ihM hms_le hu_cd (contDiffOn_D4_top hopen hv_cd j)
              (fun K hK => hu K (by simp; omega)) hdv_bd
            refine ⟨C1 + C2, by positivity, fun Z hZ => ?_⟩
            rw [partialIter_append]
            change |partialIter ms (D4 j (fun x => u x * v x)) Z| ≤ _
            have hpeq : ∀ x ∈ ext4 R₀,
                D4 j (fun y => u y * v y) x = D4 j u x * v x + u x * D4 j v x := fun x hx =>
              D4_mul j ((hu_cd.differentiableOn (by simp) x hx).differentiableAt (hopen.mem_nhds hx))
                ((hv_cd.differentiableOn (by simp) x hx).differentiableAt (hopen.mem_nhds hx))
            rw [partialIter_congr_open hopen hpeq ms Z hZ]
            have hadd_eq : ∀ K : List (Fin 4), ∀ {p q : Vec4 → ℝ},
                ContDiffOn ℝ ∞ p (ext4 R₀) → ContDiffOn ℝ ∞ q (ext4 R₀) →
                ∀ x ∈ ext4 R₀, partialIter K (fun y => p y + q y) x =
                  partialIter K p x + partialIter K q x := by
              intro K; induction K with
              | nil => intro _ _ _ _ _ _; rfl
              | cons r rs ihK =>
                intro p q hp hq x hx
                rw [partialIter, D4_congr_open r hopen hx (ihK hp hq)]
                exact D4_add r
                  (((contDiffOn_partialIter hopen hp rs).differentiableOn (by simp) x hx).differentiableAt
                    (hopen.mem_nhds hx))
                  (((contDiffOn_partialIter hopen hq rs).differentiableOn (by simp) x hx).differentiableAt
                    (hopen.mem_nhds hx))
            rw [hadd_eq ms ((contDiffOn_D4_top hopen hu_cd j).mul hv_cd)
              (hu_cd.mul (contDiffOn_D4_top hopen hv_cd j)) Z hZ]
            have hl : ((ms ++ [j]).length : ℝ) = (ms.length : ℝ) + 1 := by simp
            have he1 : -((a + 1) + b) - (ms.length : ℝ) = -(a + b) - ((ms ++ [j]).length : ℝ) := by
              rw [hl]; ring
            have he2 : -(a + (b + 1)) - (ms.length : ℝ) = -(a + b) - ((ms ++ [j]).length : ℝ) := by
              rw [hl]; ring
            calc |partialIter ms (fun x => D4 j u x * v x) Z +
                    partialIter ms (fun x => u x * D4 j v x) Z|
                ≤ |partialIter ms (fun x => D4 j u x * v x) Z| +
                  |partialIter ms (fun x => u x * D4 j v x) Z| := abs_add_le _ _
              _ ≤ C1 * (rad4 Z) ^ (-((a + 1) + b) - (ms.length : ℝ)) +
                  C2 * (rad4 Z) ^ (-(a + (b + 1)) - (ms.length : ℝ)) := add_le_add (h1 Z hZ) (h2 Z hZ)
              _ = (C1 + C2) * (rad4 Z) ^ (-(a + b) - ((ms ++ [j]).length : ℝ)) := by
                  rw [he1, he2]; ring
        have hsq_bd : ∀ K : List (Fin 4), K.length ≤ is.length →
            ∃ C ≥ 0, ∀ Z, R₀ < rad4 Z →
              |partialIter K (fun x => (f x)⁻¹ * (f x)⁻¹) Z| ≤
                C * (rad4 Z) ^ (-(0 : ℝ) - (K.length : ℝ)) := by
          intro K hK
          simpa using hmul_le K (hK.trans his_le) hcd hcd
            (fun M hM => ih M (hM.trans (hK.trans his_le)))
            (fun M hM => ih M (hM.trans (hK.trans his_le)))
        obtain ⟨C, hC, hmain⟩ := hmul_le is his_le (hf.partialDeriv i).1 (hcd.mul hcd)
          (fun K _ => (hf.partialDeriv i).2 K) hsq_bd
        refine ⟨C, hC, fun Z hZ => ?_⟩
        rw [partialIter_append]
        change |partialIter is (D4 i (fun x => (f x)⁻¹)) Z| ≤ _
        have hinveq : ∀ x ∈ ext4 R₀,
            D4 i (fun y => (f y)⁻¹) x = -(D4 i f x * ((f x)⁻¹ * (f x)⁻¹)) := fun x hx =>
          D4_inv i ((hf.1.differentiableOn (by simp) x hx).differentiableAt (hopen.mem_nhds hx))
            (hne x hx)
        rw [partialIter_congr_open hopen hinveq is Z hZ]
        have hneg_eq : ∀ K : List (Fin 4), ∀ p : Vec4 → ℝ,
            ∀ x ∈ ext4 R₀, partialIter K (fun y => -p y) x = -partialIter K p x := by
          intro K p; induction K with
          | nil => intro _ _; rfl
          | cons r rs ihK =>
            intro x hx
            rw [partialIter, D4_congr_open r hopen hx ihK, D4_neg]
            rfl
        rw [hneg_eq is _ Z hZ, abs_neg]
        have h := hmain Z hZ; rw [show -((0 + 1) + 0) - (is.length : ℝ) = -(0 : ℝ) - ((is ++ [i]).length : ℝ) by simp; ring] at h; exact h
  exact fun L => hstrong L.length L le_rfl

end DecayInf

end

end TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics
