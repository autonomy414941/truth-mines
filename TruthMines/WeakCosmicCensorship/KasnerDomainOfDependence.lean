module

public import TruthMines.WeakCosmicCensorship.Spacetime4D
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact 4D Einstein vacuum Kasner development, Kretschmann blowup, and causal domain of dependence

This module constructs the rescaled 4D Lorentzian Kasner spacetime metric `kasnerMetric4 c T` on
the open slab `kasnerSlab4 T = {p ∈ ℝ^{1+3} | p 0 < T}` and proves in pure Lean 4:

1. **Exact 4D Lorentzian Einstein vacuum solution (`satisfiesEinsteinVacuum4_kasnerMetric4`)**:
   `kasnerMetric4 c T` has genuine Lorentzian signature `(-, +, +, +)` and satisfies the full
   nonlinear 4D Einstein vacuum equations `Ric^{(4)}_{αβ}(kasnerMetric4 c T) = 0` on `{p 0 < T}`.
2. **Coordinate-invariant 4D Kretschmann curvature blowup (`kretschmann4_kasnerMetric4`)**:
   `kretschmann4 (kasnerMetric4 c T) p = 64 / (27 * c ^ 4 * (T - p 0) ^ 4)` for all `p 0 < T`,
   diverging to `+∞` as `p 0 → T⁻`.
3. **Exact `3 + 1` Cauchy initial-data induction (`inducesSynchronousData3_kasnerMetric4`)**:
   For `T = r₀ / 3`, `kasnerMetric4 c (r₀ / 3)` induces at `t = 0` the synchronous initial data
   `(c² I₃, (c / r₀) diag(-2, -2, 1))`, matching identically the flat-Kasner core
   `{‖x‖ ≤ (21 / 10) r₀}` of the globally asymptotically flat 3D Einstein vacuum initial data of
   `TruthMines.VacuumTrappedSurfaces.Main`.
4. **Future-incomplete unit timelike geodesics & causal domain-of-dependence containment**:
   Every comoving observer `s ↦ mkSpacetimePt4 (s / c) x₀` (`s ∈ [0, c T)`) is a future-incomplete
   unit-proper-time timelike geodesic of total proper time `c T = c r₀ / 3` along which the
   Kretschmann scalar blows up as `64 / (27 (c T - s)⁴) → +∞`, and every `C¹` future-directed
   causal curve in `[0, r₀ / 3) × ℝ³` ending in `[0, r₀ / 3) × B(0, r₀)` stays strictly inside the
   flat-Kasner core `{‖x‖ < (21 / 10) r₀}` for all intermediate times.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff Real Topology

namespace TruthMines.WeakCosmicCensorship

open TruthMines.VacuumTrappedSurfaces

/-- Open spacetime slab `{p ∈ ℝ^{1+3} | p 0 < T}` prior to the Kasner curvature singularity `t = T`. -/
def kasnerSlab4 (T : ℝ) : Set SpacetimePt4 :=
  { p : SpacetimePt4 | p 0 < T }

/-- Positive cube-root time scale `s(t) = ((T - t) / T)^{1/3}` for `t < T`, `T > 0`. -/
def kasnerScale (T t : ℝ) : ℝ :=
  ((T - t) / T) ^ ((1 : ℝ) / 3)

lemma kasnerScale_pos {T t : ℝ} (hT : 0 < T) (ht : t < T) :
    0 < kasnerScale T t := by
  unfold kasnerScale
  exact Real.rpow_pos_of_pos (div_pos (by linarith) hT) _

lemma kasnerScale_ne_zero {T t : ℝ} (hT : 0 < T) (ht : t < T) :
    kasnerScale T t ≠ 0 :=
  ne_of_gt (kasnerScale_pos hT ht)

lemma kasnerScale_pow_three {T t : ℝ} (hT : 0 < T) (ht : t < T) :
    (kasnerScale T t) ^ 3 = (T - t) / T := by
  unfold kasnerScale
  have hpos : 0 ≤ (T - t) / T := le_of_lt (div_pos (by linarith) hT)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
  norm_num

lemma mul_kasnerScale_pow_three {T t : ℝ} (hT : 0 < T) (ht : t < T) :
    T * (kasnerScale T t) ^ 3 = T - t := by
  rw [kasnerScale_pow_three hT ht, mul_div_cancel₀ _ (ne_of_gt hT)]

lemma hasDerivAt_kasnerScale {T t : ℝ} (hT : 0 < T) (ht : t < T) :
    HasDerivAt (kasnerScale T) (-(1 / (3 * T * (kasnerScale T t) ^ 2))) t := by
  unfold kasnerScale
  have hu_pos : 0 < (T - t) / T := div_pos (by linarith) hT
  have hdu : HasDerivAt (fun τ : ℝ => (T - τ) / T) (-(1 / T)) t := by
    have h1 : HasDerivAt (fun τ : ℝ => T - τ) (-1) t := by
      simpa using (hasDerivAt_const t T).fun_sub (hasDerivAt_id t)
    simpa [neg_div] using h1.div_const T
  have hrp := hdu.rpow_const (p := (1 : ℝ) / 3) (Or.inl (ne_of_gt hu_pos))
  refine hrp.congr_deriv ?_
  have hs_ne : (((T - t) / T) ^ ((1 : ℝ) / 3)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hu_pos _)
  have hpow : ((T - t) / T) ^ ((1 : ℝ) / 3 - 1) =
      ((((T - t) / T) ^ ((1 : ℝ) / 3)) ^ 2)⁻¹ := by
    have h1 : (1 : ℝ) / 3 - 1 = -(((1 : ℝ) / 3) * (2 : ℕ)) := by norm_num
    rw [h1, Real.rpow_neg (le_of_lt hu_pos), Real.rpow_mul (le_of_lt hu_pos), Real.rpow_natCast]
  rw [hpow]
  have hT_ne : T ≠ 0 := ne_of_gt hT
  field_simp

/-- Diagonal entries `d_μ(t)` of the rescaled 4D Kasner metric:
`d_0 = -c²`, `d_1 = d_2 = c² s(t)⁴`, `d_3 = c² (s(t)²)⁻¹`. -/
def kasnerDiagEntry (c T : ℝ) (μ : Fin 4) (t : ℝ) : ℝ :=
  match μ with
  | ⟨0, _⟩ => -(c ^ 2)
  | ⟨1, _⟩ => c ^ 2 * (kasnerScale T t) ^ 4
  | ⟨2, _⟩ => c ^ 2 * (kasnerScale T t) ^ 4
  | ⟨3, _⟩ => c ^ 2 * ((kasnerScale T t) ^ 2)⁻¹

/-- Rescaled 4D Lorentzian Kasner vacuum metric on `ℝ^{1+3}` (`t < T`):
`g = -c² dt² + c² ((T - t)/T)^{4/3} ((dx¹)² + (dx²)²) + c² ((T - t)/T)^{-2/3} (dx³)²`. -/
def kasnerMetric4 (c T : ℝ) : Sym2Field4 :=
  fun p => Matrix.diagonal (fun μ : Fin 4 => kasnerDiagEntry c T μ (p 0))

private lemma pderivE4_timeComp {f : ℝ → ℝ} {f' : ℝ} {p : SpacetimePt4}
    (hf : HasDerivAt f f' (p 0)) (α : Fin 4) :
    pderivE4 α (fun q : SpacetimePt4 => f (q 0)) p = if α = 0 then f' else 0 := by
  have hcomp : HasFDerivAt (fun q : SpacetimePt4 => f (q 0))
      (f' • coordCLM4 0) p := by
    simpa [Function.comp_def] using hf.comp_hasFDerivAt p (coordCLM4 0).hasFDerivAt
  unfold pderivE4
  rw [hcomp.fderiv]
  fin_cases α <;> simp [coordCLM4, basisE4]

private lemma kasnerDiagEntry_ne_zero {c T t : ℝ} (hc : 0 < c) (hT : 0 < T) (ht : t < T)
    (μ : Fin 4) : kasnerDiagEntry c T μ t ≠ 0 := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hs_ne : kasnerScale T t ≠ 0 := kasnerScale_ne_zero hT ht
  fin_cases μ <;> simp [kasnerDiagEntry, hc_ne, hs_ne]

private lemma kasnerMetric4_inv {c T : ℝ} {p : SpacetimePt4}
    (hc : 0 < c) (hT : 0 < T) (hp : p 0 < T) :
    (kasnerMetric4 c T p)⁻¹ =
      Matrix.diagonal (fun μ : Fin 4 => (kasnerDiagEntry c T μ (p 0))⁻¹) := by
  unfold kasnerMetric4
  have hmul : Matrix.diagonal (fun μ : Fin 4 => kasnerDiagEntry c T μ (p 0)) *
      Matrix.diagonal (fun μ : Fin 4 => (kasnerDiagEntry c T μ (p 0))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext μ ν
    by_cases h : μ = ν
    · subst h
      simp [mul_inv_cancel₀ (kasnerDiagEntry_ne_zero hc hT hp μ)]
    · simp [h]
  exact Matrix.inv_eq_right_inv hmul

/-- Genuine `(-, +, +, +)` Lorentzian signature of `kasnerMetric4 c T` on `kasnerSlab4 T`. -/
lemma isLorentzianMetric4_kasnerMetric4 {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    IsLorentzianMetric4 (kasnerMetric4 c T) (kasnerSlab4 T) where
  symm p _ := by
    unfold kasnerMetric4
    exact Matrix.isSymm_diagonal _
  det_neg p hp := by
    have hs : 0 < kasnerScale T (p 0) := kasnerScale_pos hT hp
    unfold kasnerMetric4
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [kasnerDiagEntry]
    have hprod : -(c ^ 2) * (c ^ 2 * kasnerScale T (p 0) ^ 4) *
        (c ^ 2 * kasnerScale T (p 0) ^ 4) * (c ^ 2 * (kasnerScale T (p 0) ^ 2)⁻¹) =
        -(c ^ 8 * kasnerScale T (p 0) ^ 6) := by
      have hs_ne : kasnerScale T (p 0) ≠ 0 := ne_of_gt hs
      field_simp
    rw [hprod]
    have hpos : 0 < c ^ 8 * kasnerScale T (p 0) ^ 6 := by positivity
    linarith
  exists_timelike p _ := by
    refine ⟨fun μ => if μ = 0 then 1 else 0, ?_⟩
    unfold kasnerMetric4
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, kasnerDiagEntry]
    norm_num
    nlinarith [sq_pos_of_pos hc]
  spatial_posDef p hp := by
    have hs : 0 < kasnerScale T (p 0) := kasnerScale_pos hT hp
    let E : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun μ i => if μ.val = i.val + 1 then 1 else 0
    refine ⟨E, ?_⟩
    have hEq : Eᵀ * kasnerMetric4 c T p * E =
        Matrix.diagonal (fun i : Fin 3 => kasnerDiagEntry c T ⟨i.val + 1, by omega⟩ (p 0)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, kasnerMetric4, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, Fin.sum_univ_four]
    change (Eᵀ * kasnerMetric4 c T p * E).PosDef
    rw [hEq, Matrix.posDef_iff_dotProduct_mulVec]
    have hHerm : (Matrix.diagonal
        (fun i : Fin 3 => kasnerDiagEntry c T ⟨i.val + 1, by omega⟩ (p 0))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isSymm_diagonal _
    refine ⟨hHerm, fun v hv => ?_⟩
    simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three,
      kasnerDiagEntry]
    have hd1 : 0 < c ^ 2 * kasnerScale T (p 0) ^ 4 := by positivity
    have hd3 : 0 < c ^ 2 * (kasnerScale T (p 0) ^ 2)⁻¹ := by positivity
    have ht0 : 0 ≤ v 0 * (c ^ 2 * kasnerScale T (p 0) ^ 4 * v 0) := by
      have : v 0 * (c ^ 2 * kasnerScale T (p 0) ^ 4 * v 0) =
          (c ^ 2 * kasnerScale T (p 0) ^ 4) * (v 0) ^ 2 := by ring
      rw [this]; positivity
    have ht1 : 0 ≤ v 1 * (c ^ 2 * kasnerScale T (p 0) ^ 4 * v 1) := by
      have : v 1 * (c ^ 2 * kasnerScale T (p 0) ^ 4 * v 1) =
          (c ^ 2 * kasnerScale T (p 0) ^ 4) * (v 1) ^ 2 := by ring
      rw [this]; positivity
    have ht2 : 0 ≤ v 2 * (c ^ 2 * (kasnerScale T (p 0) ^ 2)⁻¹ * v 2) := by
      have : v 2 * (c ^ 2 * (kasnerScale T (p 0) ^ 2)⁻¹ * v 2) =
          (c ^ 2 * (kasnerScale T (p 0) ^ 2)⁻¹) * (v 2) ^ 2 := by ring
      rw [this]; positivity
    by_contra hle
    push Not at hle
    have hv0 : v 0 = 0 := by
      have hsq : (v 0) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (v 0)]
    have hv1 : v 1 = 0 := by
      have hsq : (v 1) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (v 1)]
    have hv2 : v 2 = 0 := by
      have hsq : (v 2) ^ 2 ≤ 0 := by nlinarith
      nlinarith [sq_nonneg (v 2)]
    apply hv
    ext i; fin_cases i <;> assumption

/-! ### Exact Christoffel symbols, Riemann tensor, Ricci flatness, and Kretschmann blowup -/

private def kasnerDiagDeriv (c T s : ℝ) (μ : Fin 4) : ℝ :=
  match μ with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => -(4 * c ^ 2 * s / (3 * T))
  | ⟨2, _⟩ => -(4 * c ^ 2 * s / (3 * T))
  | ⟨3, _⟩ => 2 * c ^ 2 / (3 * T * s ^ 5)

private lemma hasDerivAt_kasnerDiagEntry {c T t : ℝ} (hT : 0 < T) (ht : t < T) (μ : Fin 4) :
    HasDerivAt (kasnerDiagEntry c T μ) (kasnerDiagDeriv c T (kasnerScale T t) μ) t := by
  have hs := hasDerivAt_kasnerScale hT ht
  have hs_ne : kasnerScale T t ≠ 0 := kasnerScale_ne_zero hT ht
  have hT_ne : T ≠ 0 := ne_of_gt hT
  fin_cases μ
  · exact hasDerivAt_const t (-(c ^ 2))
  · change HasDerivAt (fun τ => c ^ 2 * (kasnerScale T τ) ^ 4)
      (-(4 * c ^ 2 * kasnerScale T t / (3 * T))) t
    refine ((hs.fun_pow 4).const_mul (c ^ 2)).congr_deriv ?_
    norm_num; field_simp
  · change HasDerivAt (fun τ => c ^ 2 * (kasnerScale T τ) ^ 4)
      (-(4 * c ^ 2 * kasnerScale T t / (3 * T))) t
    refine ((hs.fun_pow 4).const_mul (c ^ 2)).congr_deriv ?_
    norm_num; field_simp
  · change HasDerivAt (fun τ => c ^ 2 * ((kasnerScale T τ) ^ 2)⁻¹)
      (2 * c ^ 2 / (3 * T * (kasnerScale T t) ^ 5)) t
    have hpow2_ne : (kasnerScale T t) ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
    refine (((hs.fun_pow 2).fun_inv hpow2_ne).const_mul (c ^ 2)).congr_deriv ?_
    norm_num; field_simp

/-- Closed-form Christoffel symbols `Γ^ρ_{αβ}` of `kasnerMetric4 c T` in terms of
`s = kasnerScale T (p 0)` (independent of `c`). -/
def kasnerChristoffelFormula (T s : ℝ) (ρ α β : Fin 4) : ℝ :=
  if ρ = 0 ∧ ((α = 1 ∧ β = 1) ∨ (α = 2 ∧ β = 2)) then -(2 * s / (3 * T))
  else if ρ = 0 ∧ α = 3 ∧ β = 3 then 1 / (3 * T * s ^ 5)
  else if (ρ = 1 ∧ ((α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0))) ∨
          (ρ = 2 ∧ ((α = 0 ∧ β = 2) ∨ (α = 2 ∧ β = 0))) then -(2 / (3 * T * s ^ 3))
  else if ρ = 3 ∧ ((α = 0 ∧ β = 3) ∨ (α = 3 ∧ β = 0)) then 1 / (3 * T * s ^ 3)
  else 0

lemma christoffel4_kasnerMetric4 {c T : ℝ} {p : SpacetimePt4}
    (hc : 0 < c) (hT : 0 < T) (hp : p 0 < T) (ρ α β : Fin 4) :
    christoffel4 (kasnerMetric4 c T) p ρ α β =
      kasnerChristoffelFormula T (kasnerScale T (p 0)) ρ α β := by
  have hpd : ∀ γ μ ν : Fin 4,
      pderivE4 γ (fun q => kasnerMetric4 c T q μ ν) p =
        if γ = 0 ∧ μ = ν then kasnerDiagDeriv c T (kasnerScale T (p 0)) μ else 0 := by
    intro γ μ ν
    by_cases hμν : μ = ν
    · subst hμν
      have hfun : (fun q : SpacetimePt4 => kasnerMetric4 c T q μ μ) =
          fun q : SpacetimePt4 => kasnerDiagEntry c T μ (q 0) := by
        ext q; simp [kasnerMetric4]
      rw [hfun, pderivE4_timeComp (hasDerivAt_kasnerDiagEntry hT hp μ) γ]
      by_cases hγ : γ = 0 <;> simp [hγ]
    · have hfun : (fun q : SpacetimePt4 => kasnerMetric4 c T q μ ν) = fun _ => 0 := by
        ext q; simp [kasnerMetric4, hμν]
      rw [hfun, pderivE4_const]
      simp [hμν]
  unfold christoffel4
  rw [kasnerMetric4_inv hc hT hp]
  simp only [hpd]
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hs_ne : kasnerScale T (p 0) ≠ 0 := kasnerScale_ne_zero hT hp
  fin_cases ρ <;> fin_cases α <;> fin_cases β <;>
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply, kasnerDiagEntry, kasnerDiagDeriv,
      kasnerChristoffelFormula] <;>
    norm_num <;>
    (try field_simp) <;>
    ring

def kasnerChristoffelTimeDeriv (T s : ℝ) (ρ α β : Fin 4) : ℝ :=
  if ρ = 0 ∧ ((α = 1 ∧ β = 1) ∨ (α = 2 ∧ β = 2)) then 2 / (9 * T ^ 2 * s ^ 2)
  else if ρ = 0 ∧ α = 3 ∧ β = 3 then 5 / (9 * T ^ 2 * s ^ 8)
  else if (ρ = 1 ∧ ((α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0))) ∨
          (ρ = 2 ∧ ((α = 0 ∧ β = 2) ∨ (α = 2 ∧ β = 0))) then -(2 / (3 * T ^ 2 * s ^ 6))
  else if ρ = 3 ∧ ((α = 0 ∧ β = 3) ∨ (α = 3 ∧ β = 0)) then 1 / (3 * T ^ 2 * s ^ 6)
  else 0

private lemma hasDerivAt_kasnerChristoffelFormula {T t : ℝ} (hT : 0 < T) (ht : t < T)
    (ρ α β : Fin 4) :
    HasDerivAt (fun τ => kasnerChristoffelFormula T (kasnerScale T τ) ρ α β)
      (kasnerChristoffelTimeDeriv T (kasnerScale T t) ρ α β) t := by
  have hs := hasDerivAt_kasnerScale hT ht
  have hs_ne : kasnerScale T t ≠ 0 := kasnerScale_ne_zero hT ht
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have h1 : HasDerivAt (fun τ => -(2 * kasnerScale T τ / (3 * T)))
      (2 / (9 * T ^ 2 * (kasnerScale T t) ^ 2)) t :=
    (((hs.const_mul 2).div_const (3 * T)).fun_neg).congr_deriv (by field_simp; ring)
  have hden5_ne : 3 * T * (kasnerScale T t) ^ 5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hT_ne) (pow_ne_zero 5 hs_ne)
  have h2 : HasDerivAt (fun τ => 1 / (3 * T * (kasnerScale T τ) ^ 5))
      (5 / (9 * T ^ 2 * (kasnerScale T t) ^ 8)) t := by
    have h0 : HasDerivAt (fun τ => (3 * T * (kasnerScale T τ) ^ 5)⁻¹)
        (5 / (9 * T ^ 2 * (kasnerScale T t) ^ 8)) t :=
      (((hs.fun_pow 5).const_mul (3 * T)).fun_inv hden5_ne).congr_deriv
        (by norm_num; field_simp; ring)
    simpa only [one_div] using h0
  have hden3_ne : 3 * T * (kasnerScale T t) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hT_ne) (pow_ne_zero 3 hs_ne)
  have h3 : HasDerivAt (fun τ => -(2 / (3 * T * (kasnerScale T τ) ^ 3)))
      (-(2 / (3 * T ^ 2 * (kasnerScale T t) ^ 6))) t := by
    have h0 : HasDerivAt (fun τ => -(2 * (3 * T * (kasnerScale T τ) ^ 3)⁻¹))
        (-(2 / (3 * T ^ 2 * (kasnerScale T t) ^ 6))) t :=
      (((((hs.fun_pow 3).const_mul (3 * T)).fun_inv hden3_ne).const_mul 2).fun_neg).congr_deriv
        (by norm_num; field_simp)
    simpa only [div_eq_mul_inv] using h0
  have h4 : HasDerivAt (fun τ => 1 / (3 * T * (kasnerScale T τ) ^ 3))
      (1 / (3 * T ^ 2 * (kasnerScale T t) ^ 6)) t := by
    have h0 : HasDerivAt (fun τ => (3 * T * (kasnerScale T τ) ^ 3)⁻¹)
        (1 / (3 * T ^ 2 * (kasnerScale T t) ^ 6)) t :=
      (((hs.fun_pow 3).const_mul (3 * T)).fun_inv hden3_ne).congr_deriv (by norm_num; field_simp)
    simpa only [one_div] using h0
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  dsimp only [kasnerChristoffelFormula, kasnerChristoffelTimeDeriv]
  split_ifs
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h0

private lemma pderivE4_christoffel4_kasnerMetric4 {c T : ℝ} {p : SpacetimePt4}
    (hc : 0 < c) (hT : 0 < T) (hp : p 0 < T) (γ ρ α β : Fin 4) :
    pderivE4 γ (fun q => christoffel4 (kasnerMetric4 c T) q ρ α β) p =
      if γ = 0 then kasnerChristoffelTimeDeriv T (kasnerScale T (p 0)) ρ α β else 0 := by
  have hopen : IsOpen (kasnerSlab4 T) :=
    isOpen_Iio.preimage (coordCLM4 0).continuous
  have hev : (fun q => christoffel4 (kasnerMetric4 c T) q ρ α β) =ᶠ[𝓝 p]
      (fun q => kasnerChristoffelFormula T (kasnerScale T (q 0)) ρ α β) :=
    Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq =>
      christoffel4_kasnerMetric4 hc hT hq ρ α β
  unfold pderivE4
  rw [hev.fderiv_eq]
  exact pderivE4_timeComp (hasDerivAt_kasnerChristoffelFormula hT hp ρ α β) γ

/-- Closed-form Riemann curvature tensor `R^ρ_{σαβ}` of `kasnerMetric4 c T` in terms of
`s = kasnerScale T (p 0)`. -/
def kasnerRiemannFormula (T s : ℝ) (ρ σ α β : Fin 4) : ℝ :=
  (if α = 0 then kasnerChristoffelTimeDeriv T s ρ β σ else 0) -
  (if β = 0 then kasnerChristoffelTimeDeriv T s ρ α σ else 0) +
  ∑ μ : Fin 4,
    (kasnerChristoffelFormula T s ρ α μ * kasnerChristoffelFormula T s μ β σ -
     kasnerChristoffelFormula T s ρ β μ * kasnerChristoffelFormula T s μ α σ)

lemma riemann4_kasnerMetric4 {c T : ℝ} {p : SpacetimePt4}
    (hc : 0 < c) (hT : 0 < T) (hp : p 0 < T) (ρ σ α β : Fin 4) :
    riemann4 (kasnerMetric4 c T) p ρ σ α β =
      kasnerRiemannFormula T (kasnerScale T (p 0)) ρ σ α β := by
  unfold riemann4 kasnerRiemannFormula
  rw [pderivE4_christoffel4_kasnerMetric4 hc hT hp α ρ β σ,
      pderivE4_christoffel4_kasnerMetric4 hc hT hp β ρ α σ]
  simp only [christoffel4_kasnerMetric4 hc hT hp]

/-- **Exact nonlinear 4D Einstein vacuum equations (`Ric^{(4)} = 0`)** for the rescaled 4D Kasner
spacetime `kasnerMetric4 c T` on `{p ∈ ℝ^{1+3} | p 0 < T}`. -/
theorem satisfiesEinsteinVacuum4_kasnerMetric4 {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    SatisfiesEinsteinVacuum4 (kasnerMetric4 c T) (kasnerSlab4 T) where
  lorentzian := isLorentzianMetric4_kasnerMetric4 hc hT
  ricci_eq_zero p hp α β := by
    unfold ricci4
    simp only [riemann4_kasnerMetric4 hc hT hp]
    have hT_ne : T ≠ 0 := ne_of_gt hT
    have hs_ne : kasnerScale T (p 0) ≠ 0 := kasnerScale_ne_zero hT hp
    fin_cases α <;> fin_cases β <;>
      simp only [Fin.sum_univ_four, kasnerRiemannFormula, kasnerChristoffelTimeDeriv,
        kasnerChristoffelFormula] <;>
      norm_num <;>
      (try field_simp) <;>
      ring

private lemma riemannLower4_kasnerMetric4 {c T : ℝ} {p : SpacetimePt4}
    (hc : 0 < c) (hT : 0 < T) (hp : p 0 < T) (τ σ α β : Fin 4) :
    riemannLower4 (kasnerMetric4 c T) p τ σ α β =
      kasnerDiagEntry c T τ (p 0) *
        kasnerRiemannFormula T (kasnerScale T (p 0)) τ σ α β := by
  unfold riemannLower4
  rw [Finset.sum_eq_single τ]
  · rw [riemann4_kasnerMetric4 hc hT hp]; simp [kasnerMetric4]
  · intro ρ _ hρ
    have hne : τ ≠ ρ := Ne.symm hρ
    simp [kasnerMetric4, hne]
  · intro h; exact (h (Finset.mem_univ τ)).elim

/-- **Exact coordinate-invariant 4D Kretschmann curvature scalar** of `kasnerMetric4 c T`:
`K^{(4)}(p) = 64 / (27 c⁴ (T - p 0)⁴)` for all `p ∈ kasnerSlab4 T`, blowing up to `+∞` as
`p 0 → T⁻`. -/
theorem kretschmann4_kasnerMetric4 {c T : ℝ} {p : SpacetimePt4}
    (hc : 0 < c) (hT : 0 < T) (hp : p 0 < T) :
    kretschmann4 (kasnerMetric4 c T) p =
      64 / (27 * c ^ 4 * (T - p 0) ^ 4) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hs_ne : kasnerScale T (p 0) ≠ 0 := kasnerScale_ne_zero hT hp
  have hTt_ne : T - p 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  have hdiag_collapse :
      kretschmann4 (kasnerMetric4 c T) p =
        ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          kasnerDiagEntry c T τ (p 0) *
            (kasnerDiagEntry c T σ (p 0))⁻¹ *
            (kasnerDiagEntry c T α (p 0))⁻¹ *
            (kasnerDiagEntry c T β (p 0))⁻¹ *
            (kasnerRiemannFormula T (kasnerScale T (p 0)) τ σ α β) ^ 2 := by
    unfold kretschmann4
    rw [kasnerMetric4_inv hc hT hp]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [Matrix.diagonal_apply]
    have h4 : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
          (if τ = τ' then (kasnerDiagEntry c T τ (p 0))⁻¹ else 0) *
          (if σ = σ' then (kasnerDiagEntry c T σ (p 0))⁻¹ else 0) *
          (if α = α' then (kasnerDiagEntry c T α (p 0))⁻¹ else 0) *
          (if β = β' then (kasnerDiagEntry c T β (p 0))⁻¹ else 0) *
          riemannLower4 (kasnerMetric4 c T) p τ σ α β * f τ' σ' α' β') =
        (kasnerDiagEntry c T τ (p 0))⁻¹ * (kasnerDiagEntry c T σ (p 0))⁻¹ *
          (kasnerDiagEntry c T α (p 0))⁻¹ * (kasnerDiagEntry c T β (p 0))⁻¹ *
          riemannLower4 (kasnerMetric4 c T) p τ σ α β * f τ σ α β := by
      intro f
      simp [ite_mul, zero_mul, mul_ite, mul_zero]
    rw [h4 (fun τ' σ' α' β' => riemannLower4 (kasnerMetric4 c T) p τ' σ' α' β'),
        riemannLower4_kasnerMetric4 hc hT hp τ σ α β]
    have hdτ : kasnerDiagEntry c T τ (p 0) ≠ 0 := kasnerDiagEntry_ne_zero hc hT hp τ
    field_simp
  rw [hdiag_collapse]
  have hsum :
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        kasnerDiagEntry c T τ (p 0) *
          (kasnerDiagEntry c T σ (p 0))⁻¹ *
          (kasnerDiagEntry c T α (p 0))⁻¹ *
          (kasnerDiagEntry c T β (p 0))⁻¹ *
          (kasnerRiemannFormula T (kasnerScale T (p 0)) τ σ α β) ^ 2) =
      64 / (27 * c ^ 4 * (T * (kasnerScale T (p 0)) ^ 3) ^ 4) := by
    simp only [Fin.sum_univ_four, kasnerDiagEntry, kasnerRiemannFormula,
      kasnerChristoffelTimeDeriv, kasnerChristoffelFormula]
    norm_num
    field_simp
    ring
  rw [hsum, mul_kasnerScale_pow_three hT hp]

/-! ### `3 + 1` Cauchy initial-data induction matching the flat-Kasner core of `PR #844` -/

/-- Constant flat spatial metric `c² I₃` on `ℝ³`. -/
def flatScaledMetric3 (c : ℝ) : Sym2Field3 :=
  fun _ => Matrix.diagonal (fun _ : Fin 3 => c ^ 2)

/-- Constant rescaled Kasner extrinsic curvature `(c / r₀) diag(-2, -2, 1)` on `ℝ³`. -/
def kasnerCoreSecondFund3 (c r₀ : ℝ) : Sym2Field3 :=
  fun _ => Matrix.diagonal fun i : Fin 3 =>
    if i = 2 then c / r₀ else -(2 * c / r₀)

private lemma kasnerScale_zero {T : ℝ} (hT : 0 < T) :
    kasnerScale T 0 = 1 := by
  unfold kasnerScale
  rw [sub_zero, div_self (ne_of_gt hT), Real.one_rpow]

/-- At `t = 0`, `kasnerMetric4 c (r₀ / 3)` induces the exact synchronous `3 + 1` initial data
`(flatScaledMetric3 c, kasnerCoreSecondFund3 c r₀)` on `ℝ³`, matching identically the core ball
`{‖x‖ ≤ (21 / 10) r₀}` of the globally asymptotically flat 3D Einstein vacuum initial data. -/
theorem inducesSynchronousData3_kasnerMetric4 {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) :
    InducesSynchronousData3 (kasnerMetric4 c (r₀ / 3)) c
      (flatScaledMetric3 c) (kasnerCoreSecondFund3 c r₀) Set.univ where
  c_pos := hc
  lapse_eq x _ := by
    simp [kasnerMetric4, kasnerDiagEntry]
  shift_eq x _ i := by
    fin_cases i <;> simp [kasnerMetric4]
  metric_eq x _ i j := by
    have hT : 0 < r₀ / 3 := by linarith
    have hs0 : kasnerScale (r₀ / 3) 0 = 1 := kasnerScale_zero hT
    fin_cases i <;> fin_cases j <;>
      simp [kasnerMetric4, flatScaledMetric3, kasnerDiagEntry, hs0]
  secondFund_eq x _ i j := by
    have hT : 0 < r₀ / 3 := by linarith
    have hp0 : (mkSpacetimePt4 0 x) 0 < r₀ / 3 := by simp [hT]
    have hs0 : kasnerScale (r₀ / 3) 0 = 1 := kasnerScale_zero hT
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
    by_cases hij : i = j
    · subst hij
      have hfun : (fun p : SpacetimePt4 =>
          kasnerMetric4 c (r₀ / 3) p ⟨i.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩) =
          fun p : SpacetimePt4 => kasnerDiagEntry c (r₀ / 3) ⟨i.val + 1, by omega⟩ (p 0) := by
        ext p; simp [kasnerMetric4]
      rw [hfun,
          pderivE4_timeComp (hasDerivAt_kasnerDiagEntry hT hp0 ⟨i.val + 1, by omega⟩) 0]
      simp only [ ↓reduceIte, mkSpacetimePt4_zero, hs0]
      fin_cases i <;>
        simp only [kasnerDiagDeriv, kasnerCoreSecondFund3, Matrix.diagonal_apply] <;>
        norm_num <;>
        field_simp <;>
        ring
    · have hfun : (fun p : SpacetimePt4 =>
          kasnerMetric4 c (r₀ / 3) p ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) =
          fun _ => 0 := by
        ext p
        have hne : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ ⟨j.val + 1, by omega⟩ := by
          intro h
          apply hij
          ext
          exact Nat.add_right_cancel (congrArg Fin.val h)
        simp [kasnerMetric4, hne]
      rw [hfun, pderivE4_const]
      simp [kasnerCoreSecondFund3, hij]

/-! ### Future-incomplete unit timelike observer geodesics and Kretschmann blowup -/

/-- Comoving unit-proper-time observer worldline `s ↦ (s / c, x₀)` (`s ∈ [0, c T)`). -/
def kasnerComovingObserver4 (c : ℝ) (x₀ : Vec3) (s : ℝ) : SpacetimePt4 :=
  mkSpacetimePt4 (s / c) x₀

/-- Every comoving observer `kasnerComovingObserver4 c x₀` is a future-directed unit-proper-time
timelike geodesic in `kasnerSlab4 T` on the finite proper-time interval `[0, c T)`, along which
the coordinate-invariant 4D Kretschmann scalar equals `64 / (27 (c T - s)⁴)`. -/
theorem isFutureTimelikeUnitGeodesicOn4_kasnerComovingObserver4
    {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (x₀ : Vec3) :
    IsFutureTimelikeUnitGeodesicOn4 (kasnerMetric4 c T) (kasnerSlab4 T)
      (kasnerComovingObserver4 c x₀) (c * T) ∧
    ∀ s ∈ Ico (0 : ℝ) (c * T),
      kretschmann4 (kasnerMetric4 c T) (kasnerComovingObserver4 c x₀ s) =
        64 / (27 * (c * T - s) ^ 4) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hL : 0 < c * T := mul_pos hc hT
  have hmaps : MapsTo (kasnerComovingObserver4 c x₀) (Ico 0 (c * T)) (kasnerSlab4 T) := by
    intro s hs
    change s / c < T
    rw [div_lt_iff₀ hc]
    linarith [hs.2]
  have hd0 : deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ 0) = fun _ => 1 / c := by
    ext τ
    have hd : HasDerivAt (fun r : ℝ => r / c) (1 / c) τ := by
      simpa using (hasDerivAt_id τ).div_const c
    rw [← hd.deriv]
    congr 1
  have hdi : ∀ i : Fin 3,
      deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ ⟨i.val + 1, by omega⟩) =
        fun _ => 0 := by
    intro i
    ext τ
    have hconst : (fun r : ℝ => kasnerComovingObserver4 c x₀ r ⟨i.val + 1, by omega⟩) =
        fun _ => x₀ i := by
      ext r; simp [kasnerComovingObserver4]
    rw [hconst, deriv_const]
  have hquad : ∀ s : ℝ,
      ∑ α : Fin 4, ∑ β : Fin 4,
        kasnerMetric4 c T (kasnerComovingObserver4 c x₀ s) α β *
          deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ α) s *
          deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ β) s = -1 := by
    intro s
    have h1 : deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ 1) s = 0 :=
      congrFun (hdi ⟨0, by omega⟩) s
    have h2 : deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ 2) s = 0 :=
      congrFun (hdi ⟨1, by omega⟩) s
    have h3 : deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ 3) s = 0 :=
      congrFun (hdi ⟨2, by omega⟩) s
    simp only [Fin.sum_univ_four, kasnerMetric4, Matrix.diagonal_apply, kasnerDiagEntry,
      hd0, h1, h2, h3]
    norm_num
    field_simp
  refine ⟨⟨hL, ⟨hmaps, ?_, ?_, ?_, ?_⟩, fun s _ => hquad s⟩, ?_⟩
  · intro μ
    fin_cases μ
    · have hc2 : ContDiff ℝ 2 (fun τ : ℝ => τ / c) := contDiff_id.div_const c
      exact hc2.contDiffOn
    · change ContDiffOn ℝ 2 (fun s : ℝ => kasnerComovingObserver4 c x₀ s ⟨0 + 1, by omega⟩) _
      have hEq : (fun s : ℝ => kasnerComovingObserver4 c x₀ s ⟨0 + 1, by omega⟩) =
          fun _ => x₀ 0 := by
        ext r; exact mkSpacetimePt4_succ (r / c) x₀ ⟨0, by omega⟩
      rw [hEq]; exact contDiff_const.contDiffOn
    · change ContDiffOn ℝ 2 (fun s : ℝ => kasnerComovingObserver4 c x₀ s ⟨1 + 1, by omega⟩) _
      have hEq : (fun s : ℝ => kasnerComovingObserver4 c x₀ s ⟨1 + 1, by omega⟩) =
          fun _ => x₀ 1 := by
        ext r; exact mkSpacetimePt4_succ (r / c) x₀ ⟨1, by omega⟩
      rw [hEq]; exact contDiff_const.contDiffOn
    · change ContDiffOn ℝ 2 (fun s : ℝ => kasnerComovingObserver4 c x₀ s ⟨2 + 1, by omega⟩) _
      have hEq : (fun s : ℝ => kasnerComovingObserver4 c x₀ s ⟨2 + 1, by omega⟩) =
          fun _ => x₀ 2 := by
        ext r; exact mkSpacetimePt4_succ (r / c) x₀ ⟨2, by omega⟩
      rw [hEq]; exact contDiff_const.contDiffOn
  · intro s _
    rw [hd0]
    exact div_pos zero_lt_one hc
  · intro s _
    linarith [hquad s]
  · intro s hs ρ
    have hp : kasnerComovingObserver4 c x₀ s 0 < T := hmaps hs
    have h1 : deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ 1) s = 0 :=
      congrFun (hdi ⟨0, by omega⟩) s
    have h2 : deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ 2) s = 0 :=
      congrFun (hdi ⟨1, by omega⟩) s
    have h3 : deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ 3) s = 0 :=
      congrFun (hdi ⟨2, by omega⟩) s
    have hd2 : deriv (deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ ρ)) s = 0 := by
      fin_cases ρ
      · change deriv (deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ 0)) s = 0
        rw [hd0, deriv_const]
      · change deriv (deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ ⟨0 + 1, by omega⟩)) s = 0
        rw [hdi ⟨0, by omega⟩, deriv_const]
      · change deriv (deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ ⟨1 + 1, by omega⟩)) s = 0
        rw [hdi ⟨1, by omega⟩, deriv_const]
      · change deriv (deriv (fun τ : ℝ => kasnerComovingObserver4 c x₀ τ ⟨2 + 1, by omega⟩)) s = 0
        rw [hdi ⟨2, by omega⟩, deriv_const]
    rw [hd2]
    simp only [christoffel4_kasnerMetric4 hc hT hp, Fin.sum_univ_four, hd0, h1, h2, h3,
      mul_zero, zero_mul, add_zero]
    fin_cases ρ <;> simp [kasnerChristoffelFormula]
  · intro s hs
    have hp : kasnerComovingObserver4 c x₀ s 0 < T := hmaps hs
    rw [kretschmann4_kasnerMetric4 hc hT hp]
    simp only [kasnerComovingObserver4, mkSpacetimePt4_zero]
    have hEq : c ^ 4 * (T - s / c) ^ 4 = (c * T - s) ^ 4 := by
      calc c ^ 4 * (T - s / c) ^ 4
          = (c * (T - s / c)) ^ 4 := (mul_pow c (T - s / c) 4).symm
        _ = (c * T - s) ^ 4 := by
            congr 1
            field_simp
    rw [mul_assoc 27 (c ^ 4), hEq]

/-! ### Causal future domain-of-dependence propagation bound into the `PR #844` core ball -/

/-- **Exact Kasner light-cone propagation bound & domain-of-dependence containment**:
Along any future-directed differentiable causal curve `γ : ℝ → SpacetimePt4` in
`kasnerMetric4 c (r₀ / 3)` on `[a, b]` (`a ≤ b`) with `0 ≤ γ a 0` and `γ b 0 < r₀ / 3`:
1. The spatial displacement satisfies `‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ < (11 / 10) r₀`;
2. Consequently, if `‖spatialPart4 (γ b)‖ ≤ r₀` (so `γ b` lies anywhere in the singular cylinder
   `[0, r₀ / 3) × B̄(0, r₀)` up to the Kretschmann blowup hypersurface `t = r₀ / 3`), then
   `‖spatialPart4 (γ a)‖ < (21 / 10) r₀`, strictly inside the flat-Kasner core ball
   `{‖x‖ ≤ (21 / 10) r₀}` of the globally asymptotically flat 3D vacuum initial data. -/
theorem causal_domainOfDependence_kasnerCore
    {c r₀ a b : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (hab : a ≤ b)
    {γ : ℝ → SpacetimePt4}
    (hdiff : ∀ μ : Fin 4, ∀ s ∈ Icc a b, DifferentiableAt ℝ (fun τ => γ τ μ) s)
    (ha0 : 0 ≤ γ a 0) (hbT : γ b 0 < r₀ / 3)
    (hfut : ∀ s ∈ Icc a b, 0 ≤ deriv (fun τ => γ τ 0) s)
    (hcausal : ∀ s ∈ Icc a b,
      ∑ α : Fin 4, ∑ β : Fin 4,
        kasnerMetric4 c (r₀ / 3) (γ s) α β *
          deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s ≤ 0) :
    ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ < (11 / 10 : ℝ) * r₀ ∧
    (‖spatialPart4 (γ b)‖ ≤ r₀ → ‖spatialPart4 (γ a)‖ < (21 / 10 : ℝ) * r₀) := by
  let T : ℝ := r₀ / 3
  have hT : 0 < T := by dsimp [T]; linarith
  have hcont : ∀ μ : Fin 4, ContinuousOn (fun τ => γ τ μ) (Icc a b) := fun μ s hs =>
    (hdiff μ s hs).continuousAt.continuousWithinAt
  have hmono0 : MonotoneOn (fun τ => γ τ 0) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (hcont 0) ?_ ?_
    · exact fun s hs => (hdiff 0 s (interior_subset hs)).differentiableWithinAt
    · exact fun s hs => hfut s (interior_subset hs)
  have ht_lt : ∀ s ∈ Icc a b, γ s 0 < T := fun s hs =>
    lt_of_le_of_lt (hmono0 hs ⟨hab, le_rfl⟩ hs.2) hbT
  have hscale_a_le : kasnerScale T (γ a 0) ≤ 1 := by
    unfold kasnerScale
    have hpos : 0 ≤ (T - γ a 0) / T :=
      le_of_lt (div_pos (by linarith [ht_lt a ⟨le_rfl, hab⟩]) hT)
    have hle1 : (T - γ a 0) / T ≤ 1 := (div_le_one hT).mpr (by linarith)
    exact Real.rpow_le_one hpos hle1 (by norm_num)
  have hscale_b_pos : 0 < kasnerScale T (γ b 0) :=
    kasnerScale_pos hT (ht_lt b ⟨hab, le_rfl⟩)
  -- Componentwise causal speed bounds at every `s ∈ Icc a b`:
  have hspeed : ∀ s ∈ Icc a b,
      (kasnerScale T (γ s 0)) ^ 4 *
        ((deriv (fun τ => γ τ 1) s) ^ 2 + (deriv (fun τ => γ τ 2) s) ^ 2) ≤
        (deriv (fun τ => γ τ 0) s) ^ 2 ∧
      ((kasnerScale T (γ s 0)) ^ 2)⁻¹ * (deriv (fun τ => γ τ 3) s) ^ 2 ≤
        (deriv (fun τ => γ τ 0) s) ^ 2 := by
    intro s hs
    have hq : ∑ α : Fin 4, ∑ β : Fin 4,
        kasnerMetric4 c T (γ s) α β *
          deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s ≤ 0 := hcausal s hs
    simp only [Fin.sum_univ_four, kasnerMetric4, Matrix.diagonal_apply, kasnerDiagEntry] at hq
    norm_num at hq
    have hs_pos : 0 < kasnerScale T (γ s 0) := kasnerScale_pos hT (ht_lt s hs)
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
    have hq' : -(c ^ 2 * (deriv (fun τ => γ τ 0) s) ^ 2) +
        c ^ 2 * (kasnerScale T (γ s 0)) ^ 4 *
          ((deriv (fun τ => γ τ 1) s) ^ 2 + (deriv (fun τ => γ τ 2) s) ^ 2) +
        c ^ 2 * ((kasnerScale T (γ s 0)) ^ 2)⁻¹ * (deriv (fun τ => γ τ 3) s) ^ 2 ≤ 0 := by
      linarith
    have hterm3_nn : 0 ≤ c ^ 2 * ((kasnerScale T (γ s 0)) ^ 2)⁻¹ *
        (deriv (fun τ => γ τ 3) s) ^ 2 := by positivity
    have hterm12_nn : 0 ≤ c ^ 2 * (kasnerScale T (γ s 0)) ^ 4 *
        ((deriv (fun τ => γ τ 1) s) ^ 2 + (deriv (fun τ => γ τ 2) s) ^ 2) := by positivity
    constructor
    · nlinarith
    · nlinarith
  -- Planar `(x¹, x²)` displacement bound `< 3 T = r₀`:
  have h12_sq : (γ b 1 - γ a 1) ^ 2 + (γ b 2 - γ a 2) ^ 2 < r₀ ^ 2 := by
    by_cases hzero : (γ b 1 - γ a 1) ^ 2 + (γ b 2 - γ a 2) ^ 2 = 0
    · rw [hzero]; positivity
    · let R12 : ℝ := Real.sqrt ((γ b 1 - γ a 1) ^ 2 + (γ b 2 - γ a 2) ^ 2)
      have hR12_pos : 0 < R12 :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hzero))
      let w1 : ℝ := (γ b 1 - γ a 1) / R12
      let w2 : ℝ := (γ b 2 - γ a 2) / R12
      have hw_sq : w1 ^ 2 + w2 ^ 2 = 1 := by
        dsimp [w1, w2, R12]
        have hsum_nn : 0 ≤ (γ b 1 - γ a 1) ^ 2 + (γ b 2 - γ a 2) ^ 2 := by positivity
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hsum_nn, div_self hzero]
      let Φ12 : ℝ → ℝ := fun s =>
        -3 * T * kasnerScale T (γ s 0) - (w1 * γ s 1 + w2 * γ s 2)
      have hΦ12_diff : ∀ s ∈ Icc a b,
          HasDerivAt Φ12
            ((deriv (fun τ => γ τ 0) s) / (kasnerScale T (γ s 0)) ^ 2 -
              (w1 * deriv (fun τ => γ τ 1) s + w2 * deriv (fun τ => γ τ 2) s)) s := by
        intro s hs
        have hd_sc := (hasDerivAt_kasnerScale hT (ht_lt s hs)).comp s (hdiff 0 s hs).hasDerivAt
        have hd_t : HasDerivAt (fun τ => -3 * T * kasnerScale T (γ τ 0))
            ((deriv (fun τ => γ τ 0) s) / (kasnerScale T (γ s 0)) ^ 2) s := by
          refine (hd_sc.const_mul (-3 * T)).congr_deriv ?_
          have hT_ne : T ≠ 0 := ne_of_gt hT
          have hs_ne : kasnerScale T (γ s 0) ≠ 0 := kasnerScale_ne_zero hT (ht_lt s hs)
          field_simp
        have hd_x := (((hdiff 1 s hs).hasDerivAt.const_mul w1).add
          ((hdiff 2 s hs).hasDerivAt.const_mul w2))
        exact hd_t.fun_sub hd_x
      have hΦ12_mono : MonotoneOn Φ12 (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun s hs => (hΦ12_diff s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hΦ12_diff s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          ?_
        intro s hs
        have hsI : s ∈ Icc a b := interior_subset hs
        rw [(hΦ12_diff s hsI).deriv]
        have hs_pos : 0 < kasnerScale T (γ s 0) := kasnerScale_pos hT (ht_lt s hsI)
        have hcs : (w1 * deriv (fun τ => γ τ 1) s + w2 * deriv (fun τ => γ τ 2) s) ^ 2 ≤
            (w1 ^ 2 + w2 ^ 2) *
              ((deriv (fun τ => γ τ 1) s) ^ 2 + (deriv (fun τ => γ τ 2) s) ^ 2) := by
          nlinarith [sq_nonneg (w1 * deriv (fun τ => γ τ 2) s - w2 * deriv (fun τ => γ τ 1) s)]
        rw [hw_sq, one_mul] at hcs
        have hbd : ((kasnerScale T (γ s 0)) ^ 2 *
            (w1 * deriv (fun τ => γ τ 1) s + w2 * deriv (fun τ => γ τ 2) s)) ^ 2 ≤
            (deriv (fun τ => γ τ 0) s) ^ 2 := by
          calc ((kasnerScale T (γ s 0)) ^ 2 *
              (w1 * deriv (fun τ => γ τ 1) s + w2 * deriv (fun τ => γ τ 2) s)) ^ 2
              = (kasnerScale T (γ s 0)) ^ 4 *
                  (w1 * deriv (fun τ => γ τ 1) s + w2 * deriv (fun τ => γ τ 2) s) ^ 2 := by ring
            _ ≤ (kasnerScale T (γ s 0)) ^ 4 *
                  ((deriv (fun τ => γ τ 1) s) ^ 2 + (deriv (fun τ => γ τ 2) s) ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (by positivity)
            _ ≤ (deriv (fun τ => γ τ 0) s) ^ 2 := (hspeed s hsI).1
        have habs := abs_le_of_sq_le_sq' hbd (hfut s hsI)
        have hup : w1 * deriv (fun τ => γ τ 1) s + w2 * deriv (fun τ => γ τ 2) s ≤
            (deriv (fun τ => γ τ 0) s) / (kasnerScale T (γ s 0)) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hs_pos)]
          linarith [habs.2]
        linarith
      have hle := hΦ12_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      dsimp [Φ12] at hle
      have hproj : w1 * (γ b 1 - γ a 1) + w2 * (γ b 2 - γ a 2) = R12 := by
        dsimp [w1, w2, R12]
        have hsum_nn : 0 ≤ (γ b 1 - γ a 1) ^ 2 + (γ b 2 - γ a 2) ^ 2 := by positivity
        have hR_ne : Real.sqrt ((γ b 1 - γ a 1) ^ 2 + (γ b 2 - γ a 2) ^ 2) ≠ 0 :=
          ne_of_gt hR12_pos
        calc (γ b 1 - γ a 1) / R12 * (γ b 1 - γ a 1) + (γ b 2 - γ a 2) / R12 * (γ b 2 - γ a 2)
            = ((γ b 1 - γ a 1) ^ 2 + (γ b 2 - γ a 2) ^ 2) / R12 := by ring
          _ = R12 ^ 2 / R12 := by dsimp [R12]; rw [Real.sq_sqrt hsum_nn]
          _ = R12 := by dsimp [R12]; field_simp
      have hR12_le : R12 ≤ 3 * T * (kasnerScale T (γ a 0) - kasnerScale T (γ b 0)) := by
        linarith
      have hR12_lt : R12 < r₀ := by
        have hlt1 : 3 * T * (kasnerScale T (γ a 0) - kasnerScale T (γ b 0)) < 3 * T * 1 :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
        have h3T : 3 * T * 1 = r₀ := by dsimp [T]; ring
        linarith
      have hsq_lt : R12 ^ 2 < r₀ ^ 2 := sq_lt_sq' (by linarith) hR12_lt
      dsimp [R12] at hsq_lt
      rwa [Real.sq_sqrt (by positivity)] at hsq_lt
  -- Vertical `x³` displacement bound `< (1 / 4) r₀`:
  have h3_abs : |γ b 3 - γ a 3| ≤ r₀ / 4 := by
    have hsign : ∀ σ : ℝ, σ ^ 2 = 1 → σ * (γ b 3 - γ a 3) ≤ r₀ / 4 := by
      intro σ hσ
      let Φ3 : ℝ → ℝ := fun s =>
        -(3 / 4 : ℝ) * T * (kasnerScale T (γ s 0)) ^ 4 - σ * γ s 3
      have hΦ3_diff : ∀ s ∈ Icc a b,
          HasDerivAt Φ3
            (kasnerScale T (γ s 0) * deriv (fun τ => γ τ 0) s -
              σ * deriv (fun τ => γ τ 3) s) s := by
        intro s hs
        have hd_sc : HasDerivAt (fun τ => kasnerScale T (γ τ 0))
            (-(1 / (3 * T * (kasnerScale T (γ s 0)) ^ 2)) * deriv (fun τ => γ τ 0) s) s := by
          simpa [Function.comp_def] using
            (hasDerivAt_kasnerScale hT (ht_lt s hs)).comp s (hdiff 0 s hs).hasDerivAt
        have hd_t : HasDerivAt (fun τ => -(3 / 4 : ℝ) * T * (kasnerScale T (γ τ 0)) ^ 4)
            (kasnerScale T (γ s 0) * deriv (fun τ => γ τ 0) s) s := by
          refine ((hd_sc.fun_pow 4).const_mul (-(3 / 4 : ℝ) * T)).congr_deriv ?_
          have hT_ne : T ≠ 0 := ne_of_gt hT
          have hs_ne : kasnerScale T (γ s 0) ≠ 0 := kasnerScale_ne_zero hT (ht_lt s hs)
          norm_num; field_simp
        exact hd_t.fun_sub ((hdiff 3 s hs).hasDerivAt.const_mul σ)
      have hΦ3_mono : MonotoneOn Φ3 (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun s hs => (hΦ3_diff s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hΦ3_diff s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          ?_
        intro s hs
        have hsI : s ∈ Icc a b := interior_subset hs
        rw [(hΦ3_diff s hsI).deriv]
        have hs_pos : 0 < kasnerScale T (γ s 0) := kasnerScale_pos hT (ht_lt s hsI)
        have hbd : (σ * deriv (fun τ => γ τ 3) s) ^ 2 ≤
            (kasnerScale T (γ s 0) * deriv (fun τ => γ τ 0) s) ^ 2 := by
          have hsp := (hspeed s hsI).2
          have hmul := mul_le_mul_of_nonneg_left hsp (le_of_lt (sq_pos_of_pos hs_pos))
          have hs2_ne : (kasnerScale T (γ s 0)) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hs_pos)
          have h1 : (kasnerScale T (γ s 0)) ^ 2 *
              (((kasnerScale T (γ s 0)) ^ 2)⁻¹ * (deriv (fun τ => γ τ 3) s) ^ 2) =
              (deriv (fun τ => γ τ 3) s) ^ 2 := by field_simp
          rw [h1] at hmul
          calc (σ * deriv (fun τ => γ τ 3) s) ^ 2
              = σ ^ 2 * (deriv (fun τ => γ τ 3) s) ^ 2 := by ring
            _ = (deriv (fun τ => γ τ 3) s) ^ 2 := by rw [hσ, one_mul]
            _ ≤ (kasnerScale T (γ s 0)) ^ 2 * (deriv (fun τ => γ τ 0) s) ^ 2 := hmul
            _ = (kasnerScale T (γ s 0) * deriv (fun τ => γ τ 0) s) ^ 2 := by ring
        have habs := abs_le_of_sq_le_sq' hbd (mul_nonneg (le_of_lt hs_pos) (hfut s hsI))
        linarith [habs.2]
      have hle := hΦ3_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      dsimp [Φ3] at hle
      have hpow4_le : (kasnerScale T (γ a 0)) ^ 4 ≤ 1 :=
        pow_le_one₀ (le_of_lt (kasnerScale_pos hT (ht_lt a ⟨le_rfl, hab⟩))) hscale_a_le
      have hpow4_pos : 0 < (kasnerScale T (γ b 0)) ^ 4 := pow_pos hscale_b_pos 4
      dsimp [T] at hle
      nlinarith
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have := hsign (-1) (by norm_num); linarith
    · have := hsign 1 (by norm_num); linarith
  have hnorm_lt : ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ < (11 / 10 : ℝ) * r₀ := by
    have hrhs_pos : 0 < (11 / 10 : ℝ) * r₀ := by positivity
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (le_of_lt hrhs_pos)]
    apply Real.sqrt_lt_sqrt (sq_nonneg _)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h3_sq : (γ b 3 - γ a 3) ^ 2 ≤ (r₀ / 4) ^ 2 := by
      rw [← sq_abs (γ b 3 - γ a 3), ← sq_abs (r₀ / 4)]
      have habs_r : |r₀ / 4| = r₀ / 4 := abs_of_pos (by positivity)
      rw [habs_r]
      exact pow_le_pow_left₀ (abs_nonneg _) h3_abs 2
    have hcoord : (spatialPart4 (γ b) - spatialPart4 (γ a)) 0 = γ b 1 - γ a 1 ∧
        (spatialPart4 (γ b) - spatialPart4 (γ a)) 1 = γ b 2 - γ a 2 ∧
        (spatialPart4 (γ b) - spatialPart4 (γ a)) 2 = γ b 3 - γ a 3 := ⟨rfl, rfl, rfl⟩
    rw [hcoord.1, hcoord.2.1, hcoord.2.2]
    nlinarith
  refine ⟨hnorm_lt, fun hb_le => ?_⟩
  calc ‖spatialPart4 (γ a)‖
      = ‖spatialPart4 (γ b) - (spatialPart4 (γ b) - spatialPart4 (γ a))‖ := by abel_nf
    _ ≤ ‖spatialPart4 (γ b)‖ + ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ := norm_sub_le _ _
    _ < r₀ + (11 / 10 : ℝ) * r₀ := add_lt_add_of_le_of_lt hb_le hnorm_lt
    _ = (21 / 10 : ℝ) * r₀ := by ring

/-- **Sharp 3D Kasner backward light-cone displacement bound** (`≤ r₀ (1 - u(t_b)) < r₀`):
Along any future-directed differentiable causal curve `γ : ℝ → SpacetimePt4` in
`kasnerMetric4 c (r₀ / 3)` on `[a, b]` (`a ≤ b`) with `0 ≤ γ a 0` and `γ b 0 < r₀ / 3`, the full
3D Euclidean spatial displacement satisfies the sharp bound
`‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ ≤ r₀ * (1 - kasnerScale (r₀ / 3) (γ b 0)) < r₀`.
In particular, every trapped ellipsoid `kasnerTrappedEllipsoid3 r₀ t` for `u(t)` sufficiently small
lies strictly inside the causal domain of dependence `𝒟⁺(B(0, q_core * r₀))` for any `q_core > 1`
(such as `q_core = 126 / 125 = 1.008`). -/
theorem causal_domainOfDependence_kasner_sharp
    {c r₀ a b : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (hab : a ≤ b)
    {γ : ℝ → SpacetimePt4}
    (hdiff : ∀ μ : Fin 4, ∀ s ∈ Icc a b, DifferentiableAt ℝ (fun τ => γ τ μ) s)
    (ha0 : 0 ≤ γ a 0) (hbT : γ b 0 < r₀ / 3)
    (hfut : ∀ s ∈ Icc a b, 0 ≤ deriv (fun τ => γ τ 0) s)
    (hcausal : ∀ s ∈ Icc a b,
      ∑ α : Fin 4, ∑ β : Fin 4,
        kasnerMetric4 c (r₀ / 3) (γ s) α β *
          deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s ≤ 0) :
    ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ ≤
      r₀ * (1 - kasnerScale (r₀ / 3) (γ b 0)) ∧
    ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ < r₀ := by
  let T : ℝ := r₀ / 3
  have hT : 0 < T := by dsimp [T]; linarith
  have hcont : ∀ μ : Fin 4, ContinuousOn (fun τ => γ τ μ) (Icc a b) := fun μ s hs =>
    (hdiff μ s hs).continuousAt.continuousWithinAt
  have hmono0 : MonotoneOn (fun τ => γ τ 0) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (hcont 0) ?_ ?_
    · exact fun s hs => (hdiff 0 s (interior_subset hs)).differentiableWithinAt
    · exact fun s hs => hfut s (interior_subset hs)
  have ht_lt : ∀ s ∈ Icc a b, γ s 0 < T := fun s hs =>
    lt_of_le_of_lt (hmono0 hs ⟨hab, le_rfl⟩ hs.2) hbT
  have ht_nn : ∀ s ∈ Icc a b, 0 ≤ γ s 0 := fun s hs =>
    le_trans ha0 (hmono0 ⟨le_rfl, hab⟩ hs hs.1)
  have hscale_le_one : ∀ s ∈ Icc a b, kasnerScale T (γ s 0) ≤ 1 := by
    intro s hs
    unfold kasnerScale
    have hpos : 0 ≤ (T - γ s 0) / T := le_of_lt (div_pos (by linarith [ht_lt s hs]) hT)
    have hle1 : (T - γ s 0) / T ≤ 1 := (div_le_one hT).mpr (by linarith [ht_nn s hs])
    exact Real.rpow_le_one hpos hle1 (by norm_num)
  have hscale_b_pos : 0 < kasnerScale T (γ b 0) :=
    kasnerScale_pos hT (ht_lt b ⟨hab, le_rfl⟩)
  have hmain : ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ ≤
      r₀ * (1 - kasnerScale T (γ b 0)) := by
    by_cases hzero : ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖ = 0
    · rw [hzero]
      exact mul_nonneg (le_of_lt hr₀) (by linarith [hscale_le_one b ⟨hab, le_rfl⟩])
    · set R3 : ℝ := ‖spatialPart4 (γ b) - spatialPart4 (γ a)‖
      have hR3_pos : 0 < R3 := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      have hR3_ne : R3 ≠ 0 := ne_of_gt hR3_pos
      have hR3_sq : (γ b 1 - γ a 1) ^ 2 + (γ b 2 - γ a 2) ^ 2 + (γ b 3 - γ a 3) ^ 2 = R3 ^ 2 := by
        dsimp [R3]
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hc0 : (spatialPart4 (γ b) - spatialPart4 (γ a)) 0 = γ b 1 - γ a 1 := rfl
        have hc1 : (spatialPart4 (γ b) - spatialPart4 (γ a)) 1 = γ b 2 - γ a 2 := rfl
        have hc2 : (spatialPart4 (γ b) - spatialPart4 (γ a)) 2 = γ b 3 - γ a 3 := rfl
        rw [hc0, hc1, hc2]
      let w1 : ℝ := (γ b 1 - γ a 1) / R3
      let w2 : ℝ := (γ b 2 - γ a 2) / R3
      let w3 : ℝ := (γ b 3 - γ a 3) / R3
      have hw_sq : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 1 := by
        dsimp [w1, w2, w3]
        rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hR3_sq, div_self (pow_ne_zero 2 hR3_ne)]
      let Φ : ℝ → ℝ := fun s =>
        -3 * T * kasnerScale T (γ s 0) - (w1 * γ s 1 + w2 * γ s 2 + w3 * γ s 3)
      have hΦ_diff : ∀ s ∈ Icc a b,
          HasDerivAt Φ
            ((deriv (fun τ => γ τ 0) s) / (kasnerScale T (γ s 0)) ^ 2 -
              (w1 * deriv (fun τ => γ τ 1) s + w2 * deriv (fun τ => γ τ 2) s +
                w3 * deriv (fun τ => γ τ 3) s)) s := by
        intro s hs
        have hd_sc := (hasDerivAt_kasnerScale hT (ht_lt s hs)).comp s (hdiff 0 s hs).hasDerivAt
        have hd_t : HasDerivAt (fun τ => -3 * T * kasnerScale T (γ τ 0))
            ((deriv (fun τ => γ τ 0) s) / (kasnerScale T (γ s 0)) ^ 2) s := by
          refine (hd_sc.const_mul (-3 * T)).congr_deriv ?_
          have hT_ne : T ≠ 0 := ne_of_gt hT
          have hs_ne : kasnerScale T (γ s 0) ≠ 0 := kasnerScale_ne_zero hT (ht_lt s hs)
          field_simp
        have hd_x := ((((hdiff 1 s hs).hasDerivAt.const_mul w1).add
          ((hdiff 2 s hs).hasDerivAt.const_mul w2)).add
          ((hdiff 3 s hs).hasDerivAt.const_mul w3))
        exact hd_t.fun_sub hd_x
      have hΦ_mono : MonotoneOn Φ (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun s hs => (hΦ_diff s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hΦ_diff s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          ?_
        intro s hs
        have hsI : s ∈ Icc a b := interior_subset hs
        rw [(hΦ_diff s hsI).deriv]
        set u : ℝ := kasnerScale T (γ s 0)
        have hu_pos : 0 < u := kasnerScale_pos hT (ht_lt s hsI)
        have hu_le1 : u ≤ 1 := hscale_le_one s hsI
        have hu6_le1 : u ^ 6 ≤ 1 := pow_le_one₀ (le_of_lt hu_pos) hu_le1
        have hq : ∑ α : Fin 4, ∑ β : Fin 4,
            kasnerMetric4 c T (γ s) α β *
              deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s ≤ 0 := hcausal s hsI
        simp only [Fin.sum_univ_four, kasnerMetric4, Matrix.diagonal_apply, kasnerDiagEntry] at hq
        norm_num at hq
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc
        have hsp : u ^ 4 * ((deriv (fun τ => γ τ 1) s) ^ 2 + (deriv (fun τ => γ τ 2) s) ^ 2) +
            (u ^ 2)⁻¹ * (deriv (fun τ => γ τ 3) s) ^ 2 ≤ (deriv (fun τ => γ τ 0) s) ^ 2 := by
          have hq' : -(c ^ 2 * (deriv (fun τ => γ τ 0) s) ^ 2) +
              c ^ 2 * u ^ 4 * ((deriv (fun τ => γ τ 1) s) ^ 2 + (deriv (fun τ => γ τ 2) s) ^ 2) +
              c ^ 2 * (u ^ 2)⁻¹ * (deriv (fun τ => γ τ 3) s) ^ 2 ≤ 0 := by
            dsimp [u]; linarith
          nlinarith
        set v1 : ℝ := deriv (fun τ => γ τ 1) s
        set v2 : ℝ := deriv (fun τ => γ τ 2) s
        set v3 : ℝ := deriv (fun τ => γ τ 3) s
        have hu2_ne : u ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hu_pos)
        -- 3D weighted Cauchy-Schwarz: `(u² (w₁ v₁ + w₂ v₂ + w₃ v₃))² ≤ (w₁² + w₂² + w₃² u⁶) (u⁴ (v₁² + v₂²) + u⁻² v₃²)`
        have hcs3 : (u ^ 2 * (w1 * v1 + w2 * v2 + w3 * v3)) ^ 2 ≤
            (w1 ^ 2 + w2 ^ 2 + w3 ^ 2 * u ^ 6) * (u ^ 4 * (v1 ^ 2 + v2 ^ 2) + (u ^ 2)⁻¹ * v3 ^ 2) := by
          have hid : (w1 ^ 2 + w2 ^ 2 + w3 ^ 2 * u ^ 6) * (u ^ 4 * (v1 ^ 2 + v2 ^ 2) + (u ^ 2)⁻¹ * v3 ^ 2) -
              (u ^ 2 * (w1 * v1 + w2 * v2 + w3 * v3)) ^ 2 =
            u ^ 4 * (w1 * v2 - w2 * v1) ^ 2 +
              (u ^ 2)⁻¹ * (w1 * v3 - w3 * u ^ 6 * v1) ^ 2 +
              (u ^ 2)⁻¹ * (w2 * v3 - w3 * u ^ 6 * v2) ^ 2 := by
            field_simp; ring
          have hnn : 0 ≤ u ^ 4 * (w1 * v2 - w2 * v1) ^ 2 +
              (u ^ 2)⁻¹ * (w1 * v3 - w3 * u ^ 6 * v1) ^ 2 +
              (u ^ 2)⁻¹ * (w2 * v3 - w3 * u ^ 6 * v2) ^ 2 := by positivity
          linarith
        have hw_u : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 * u ^ 6 ≤ 1 := by
          have : w3 ^ 2 * u ^ 6 ≤ w3 ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hu6_le1 (sq_nonneg w3)
          linarith
        have hbd : (u ^ 2 * (w1 * v1 + w2 * v2 + w3 * v3)) ^ 2 ≤
            (deriv (fun τ => γ τ 0) s) ^ 2 := by
          calc (u ^ 2 * (w1 * v1 + w2 * v2 + w3 * v3)) ^ 2
              ≤ (w1 ^ 2 + w2 ^ 2 + w3 ^ 2 * u ^ 6) *
                  (u ^ 4 * (v1 ^ 2 + v2 ^ 2) + (u ^ 2)⁻¹ * v3 ^ 2) := hcs3
            _ ≤ 1 * (u ^ 4 * (v1 ^ 2 + v2 ^ 2) + (u ^ 2)⁻¹ * v3 ^ 2) :=
                mul_le_mul_of_nonneg_right hw_u (by positivity)
            _ ≤ (deriv (fun τ => γ τ 0) s) ^ 2 := by rw [one_mul]; exact hsp
        have habs := abs_le_of_sq_le_sq' hbd (hfut s hsI)
        have hup : w1 * v1 + w2 * v2 + w3 * v3 ≤ (deriv (fun τ => γ τ 0) s) / u ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hu_pos)]
          linarith [habs.2]
        linarith
      have hle := hΦ_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      dsimp [Φ] at hle
      have hproj : w1 * (γ b 1 - γ a 1) + w2 * (γ b 2 - γ a 2) + w3 * (γ b 3 - γ a 3) = R3 := by
        dsimp [w1, w2, w3]
        calc (γ b 1 - γ a 1) / R3 * (γ b 1 - γ a 1) +
              (γ b 2 - γ a 2) / R3 * (γ b 2 - γ a 2) +
              (γ b 3 - γ a 3) / R3 * (γ b 3 - γ a 3)
            = ((γ b 1 - γ a 1) ^ 2 + (γ b 2 - γ a 2) ^ 2 + (γ b 3 - γ a 3) ^ 2) / R3 := by ring
          _ = R3 ^ 2 / R3 := by rw [hR3_sq]
          _ = R3 := by field_simp
      have h3T : 3 * T = r₀ := by dsimp [T]; ring
      have hscale_a : kasnerScale T (γ a 0) ≤ 1 := hscale_le_one a ⟨le_rfl, hab⟩
      nlinarith
  refine ⟨hmain, lt_of_le_of_lt hmain ?_⟩
  have : 1 - kasnerScale T (γ b 0) < 1 := by linarith
  nlinarith

end TruthMines.WeakCosmicCensorship
