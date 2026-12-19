module

public import TruthMines.WeakCosmicCensorship.TrappedSurfaceBarrier

/-!
# Coexistence of interior trapped surfaces, causal censorship, and exterior `ℐ⁺` completeness

This module constructs the horizon-penetrating 4D Cartesian Kerr–Schild Lorentzian Einstein vacuum
spacetime family `kerrSchildMetric4 M` (`M > 0`) on `kerrSchildDomain4 = {p ∈ ℝ^{1+3} | x ≠ 0}` and
proves in 100% pure Lean 4:

1. **Exact 4D Lorentzian Einstein vacuum equations & Kretschmann blowup**
   (`satisfiesEinsteinVacuum4_kerrSchildMetric4`, `kretschmann4_kerrSchildMetric4`):
   `kerrSchildMetric4 M` has genuine Lorentzian signature `(-, +, +, +)` with determinant `-1`,
   exact polynomial inverse `η_{μν} - (2 M / r) ℓ^μ ℓ^ν`, universal closed-form 4D Christoffel and
   Riemann tensors, identically vanishing 4D Ricci tensor `Ric^{(4)} = 0` everywhere on `{r > 0}`
   (smoothly penetrating the event horizon `{r = 2 M}`), and coordinate-invariant Kretschmann
   scalar `K^{(4)}(p) = 48 M² / r⁶ → +∞` as `r → 0⁺`.
2. **Event-horizon causal censorship & interior curvature-blowup null geodesic incompleteness**
   (`kerrSchild_horizon_causal_censorship4`, `isFutureNullGeodesicOn4_kerrSchildIngoingRay4`):
   Every future-directed differentiable causal curve starting in `{‖x‖ ≤ 2 M}` remains confined to
   `{‖x‖ ≤ 2 M}` for all future parameters (and hence can never reach the exterior region
   `kerrSchildExterior4 M = {‖x‖ > 2 M}`), while every interior radius `r₀ ∈ (0, 2 M]` launches an
   exact future-incomplete affine null geodesic reaching infinite Kretschmann curvature in finite
   affine time `r₀ ≤ 2 M`.
3. **Sharp constant-`t` slice trapping dichotomy**
   (`isTrappedSurface3_kerrSchildSlice_interior`, `no_trapped_surface_kerrSchildSlice_exterior`):
   On the induced `3 + 1` constant-`t` Cauchy slices `(kerrSchildSliceMetric3 M,
   kerrSchildSliceSecondFund3 M)`, every round sphere `0 < r < 2 M` is `IsTrappedSurface3`, whereas
   by our universal Riemannian barrier theorem `no_trapped_surface_of_radial_barrier3`, *no* compact
   embedded `C²` closed `2`-surface `S : ClosedSurface3` of *any* topology, genus, or shape in
   `{‖x‖ ≥ 2 M}` is trapped.
4. **Christodoulou future null infinity (`ℐ⁺`) completeness & unified coexistence theorem**
   (`hasCompleteFutureNullInfinityAlongGenerator4_kerrSchildExterior4`,
   `coexistence_interior_trapping_censorship_and_complete_null_infinity4`):
   On the exterior asymptotically flat region `kerrSchildExterior4 M = {‖x‖ > 2 M}`,
   `kerrSchildMetric4 M` satisfies Christodoulou's future null infinity completeness criterion
   `HasCompleteFutureNullInfinityAlongGenerator4`, establishing in pure Lean 4 the exact coexistence
   of complete exterior future null infinity `ℐ⁺` with interior compact trapped surfaces, future
   geodesic-incompleteness curvature singularities, and event-horizon causal censorship in 4D
   Lorentzian Einstein vacuum gravity.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff Real Topology

namespace TruthMines.WeakCosmicCensorship

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Horizon-penetrating Cartesian Kerr–Schild 4D metric, determinant `-1`, and inverse -/

/-- Horizon-penetrating 4D spacetime domain `{p ∈ ℝ^{1+3} | spatialPart4 p ≠ 0}` (`r > 0`). -/
def kerrSchildDomain4 : Set SpacetimePt4 :=
  { p : SpacetimePt4 | spatialPart4 p ≠ 0 }

/-- Exterior asymptotically flat spacetime region `{p ∈ ℝ^{1+3} | 2 M < ‖spatialPart4 p‖}`. -/
def kerrSchildExterior4 (M : ℝ) : Set SpacetimePt4 :=
  { p : SpacetimePt4 | 2 * M < ‖spatialPart4 p‖ }

lemma kerrSchildExterior4_subset_domain {M : ℝ} (hM : 0 ≤ M) :
    kerrSchildExterior4 M ⊆ kerrSchildDomain4 := by
  intro p hp
  change spatialPart4 p ≠ 0
  change 2 * M < ‖spatialPart4 p‖ at hp
  intro h0
  rw [h0, norm_zero] at hp
  linarith

/-- Spatial Euclidean radius `r(p) = ‖spatialPart4 p‖` on `SpacetimePt4`. -/
def ksRadius4 (p : SpacetimePt4) : ℝ :=
  ‖spatialPart4 p‖

lemma ksRadius4_pos {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    0 < ksRadius4 p :=
  norm_pos_iff.mpr hp

lemma ksRadius4_ne_zero {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    ksRadius4 p ≠ 0 :=
  ne_of_gt (ksRadius4_pos hp)

lemma ksRadius4_sq (p : SpacetimePt4) :
    (ksRadius4 p) ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 := by
  unfold ksRadius4
  rw [norm_sq_eq_sum_fin3]
  rfl

/-- Radial spatial unit vector `n_μ(p) = (0, x¹/r, x²/r, x³/r)` embedded in `ℝ^{1+3}`. -/
def ksUnitNormal4 (p : SpacetimePt4) (μ : Fin 4) : ℝ :=
  if μ = 0 then 0 else p μ / ksRadius4 p

/-- Constant time covector `u_μ = δ_{μ 0}`. -/
def ksTimeCov4 (μ : Fin 4) : ℝ :=
  if μ = 0 then 1 else 0

/-- Constant raised time vector `u^μ = η^{μν} u_ν = -δ_{μ 0}`. -/
def ksTimeCon4 (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 0

/-- Covariant ingoing Kerr–Schild null covector `ℓ_μ(p) = u_μ + n_μ(p) = (1, x/r)`. -/
def ksNullCov4 (p : SpacetimePt4) (μ : Fin 4) : ℝ :=
  ksTimeCov4 μ + ksUnitNormal4 p μ

/-- Contravariant ingoing Kerr–Schild null vector `ℓ^μ(p) = η^{μν} ℓ_ν(p) = u^μ + n_μ(p) = (-1, x/r)`. -/
def ksNullCon4 (p : SpacetimePt4) (μ : Fin 4) : ℝ :=
  ksTimeCon4 μ + ksUnitNormal4 p μ

/-- Angular `2`-sphere orthogonal projector `P_{αβ}(p) = δ^{(3)}_{αβ} - n_α(p) n_β(p)` on `ℝ^{1+3}`. -/
def ksAngProj4 (p : SpacetimePt4) (α β : Fin 4) : ℝ :=
  (if α = β ∧ α ≠ 0 then 1 else 0) - ksUnitNormal4 p α * ksUnitNormal4 p β

/-- Horizon-penetrating 4D Cartesian Kerr–Schild metric `g_M(p)_{μν} = η_{μν} + (2 M / r) ℓ_μ ℓ_ν`. -/
def kerrSchildMetric4 (M : ℝ) : Sym2Field4 :=
  fun p => Matrix.of fun μ ν =>
    minkowskiMetric4 p μ ν + (2 * M / ksRadius4 p) * ksNullCov4 p μ * ksNullCov4 p ν

/-- Explicit polynomial inverse matrix `g_M^{-1}(p)^{μν} = η^{μν} - (2 M / r) ℓ^μ ℓ^ν`. -/
def kerrSchildInvMatrix4 (M : ℝ) (p : SpacetimePt4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    minkowskiMetric4 p μ ν - (2 * M / ksRadius4 p) * ksNullCon4 p μ * ksNullCon4 p ν

/-! ### Orthonormal `(u, n, P)` contraction algebra on `Fin 4` -/

private lemma sum_ksUnitNormal4_sq {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    (∑ μ : Fin 4, (ksUnitNormal4 p μ) ^ 2) = 1 := by
  have hr : ksRadius4 p ≠ 0 := ksRadius4_ne_zero hp
  have hrsq := ksRadius4_sq p
  simp only [Fin.sum_univ_four, ksUnitNormal4]
  norm_num
  field_simp [hr]
  linarith

private lemma ksUnitNormal4_123_sq {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    (ksUnitNormal4 p 1) ^ 2 + (ksUnitNormal4 p 2) ^ 2 + (ksUnitNormal4 p 3) ^ 2 = 1 := by
  have h := sum_ksUnitNormal4_sq hp
  simp only [Fin.sum_univ_four, ksUnitNormal4] at h
  norm_num at h
  simpa only [ksUnitNormal4, Fin.isValue, Fin.reduceEq, ↓reduceIte] using h

private lemma ksTimeCon4_eq_neg (μ : Fin 4) : ksTimeCon4 μ = -ksTimeCov4 μ := by
  fin_cases μ <;> simp [ksTimeCon4, ksTimeCov4]

private lemma ksAngProj4_symm (p : SpacetimePt4) (α β : Fin 4) :
    ksAngProj4 p α β = ksAngProj4 p β α := by
  unfold ksAngProj4
  by_cases h : α = β
  · subst h; ring
  · have h' : ¬(β = α) := fun hba => h hba.symm
    simp [h, h', mul_comm]

private lemma minkowskiMetric4_decomp (p : SpacetimePt4) (μ ν : Fin 4) :
    minkowskiMetric4 p μ ν =
      -ksTimeCov4 μ * ksTimeCov4 ν + ksUnitNormal4 p μ * ksUnitNormal4 p ν + ksAngProj4 p μ ν := by
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowskiMetric4, ksTimeCov4, ksUnitNormal4, ksAngProj4]

private lemma kronecker4_decomp (p : SpacetimePt4) (μ ν : Fin 4) :
    (if μ = ν then (1 : ℝ) else 0) =
      ksTimeCov4 μ * ksTimeCov4 ν + ksUnitNormal4 p μ * ksUnitNormal4 p ν + ksAngProj4 p μ ν := by
  fin_cases μ <;> fin_cases ν <;>
    simp [ksTimeCov4, ksUnitNormal4, ksAngProj4]

private lemma sum_ksTimeCov4_mul_ksTimeCov4 :
    (∑ μ : Fin 4, ksTimeCov4 μ * ksTimeCov4 μ) = 1 := by
  simp [ksTimeCov4]

private lemma sum_ksTimeCov4_mul_ksTimeCon4 :
    (∑ μ : Fin 4, ksTimeCov4 μ * ksTimeCon4 μ) = -1 := by
  simp [ksTimeCov4, ksTimeCon4]

private lemma sum_ksTimeCov4_mul_ksUnitNormal4 (p : SpacetimePt4) :
    (∑ μ : Fin 4, ksTimeCov4 μ * ksUnitNormal4 p μ) = 0 := by
  simp [Fin.sum_univ_four, ksTimeCov4, ksUnitNormal4]

private lemma sum_ksTimeCon4_mul_ksUnitNormal4 (p : SpacetimePt4) :
    (∑ μ : Fin 4, ksTimeCon4 μ * ksUnitNormal4 p μ) = 0 := by
  simp [Fin.sum_univ_four, ksTimeCon4, ksUnitNormal4]

private lemma sum_ksAngProj4_mul_ksTimeCov4 (p : SpacetimePt4) (α : Fin 4) :
    (∑ μ : Fin 4, ksAngProj4 p α μ * ksTimeCov4 μ) = 0 := by
  fin_cases α <;> simp [ksAngProj4, ksTimeCov4, ksUnitNormal4]

private lemma sum_ksAngProj4_mul_ksTimeCon4 (p : SpacetimePt4) (α : Fin 4) :
    (∑ μ : Fin 4, ksAngProj4 p α μ * ksTimeCon4 μ) = 0 := by
  fin_cases α <;> simp [ksAngProj4, ksTimeCon4, ksUnitNormal4]

private lemma sum_ksAngProj4_mul_ksUnitNormal4 {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4)
    (α : Fin 4) :
    (∑ μ : Fin 4, ksAngProj4 p α μ * ksUnitNormal4 p μ) = 0 := by
  have hn := ksUnitNormal4_123_sq hp
  have h0 : ksUnitNormal4 p 0 = 0 := by simp [ksUnitNormal4]
  fin_cases α <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four, ksAngProj4,
      Fin.isValue, Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false,
      false_and, ↓reduceIte, h0]
  · ring
  · linear_combination -(ksUnitNormal4 p 1) * hn
  · linear_combination -(ksUnitNormal4 p 2) * hn
  · linear_combination -(ksUnitNormal4 p 3) * hn

private lemma sum_ksAngProj4_mul_ksAngProj4 {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4)
    (α β : Fin 4) :
    (∑ μ : Fin 4, ksAngProj4 p α μ * ksAngProj4 p μ β) = ksAngProj4 p α β := by
  have hn := ksUnitNormal4_123_sq hp
  have h0 : ksUnitNormal4 p 0 = 0 := by simp [ksUnitNormal4]
  have hid :
      (∑ μ : Fin 4, ksAngProj4 p α μ * ksAngProj4 p μ β) =
        ksAngProj4 p α β +
          ksUnitNormal4 p α * ksUnitNormal4 p β *
            ((ksUnitNormal4 p 1) ^ 2 + (ksUnitNormal4 p 2) ^ 2 + (ksUnitNormal4 p 3) ^ 2 - 1) := by
    fin_cases α <;> fin_cases β <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four, ksAngProj4,
        Fin.isValue, Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true, and_self,
        and_false, false_and, ↓reduceIte, h0] <;>
      ring
  rw [hid, hn]; ring

private lemma sum_ksAngProj4_diag {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    (∑ μ : Fin 4, ksAngProj4 p μ μ) = 2 := by
  have hn := ksUnitNormal4_123_sq hp
  have h0 : ksUnitNormal4 p 0 = 0 := by simp [ksUnitNormal4]
  simp only [Fin.sum_univ_four, ksAngProj4, h0]
  norm_num
  linarith

/-- Exact inverse identity `(kerrSchildMetric4 M p)⁻¹ = kerrSchildInvMatrix4 M p` on `{r > 0}`. -/
lemma inv_kerrSchildMetric4 {M : ℝ} {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    (kerrSchildMetric4 M p)⁻¹ = kerrSchildInvMatrix4 M p := by
  apply Matrix.inv_eq_right_inv
  have hn := ksUnitNormal4_123_sq hp
  have h0 : ksUnitNormal4 p 0 = 0 := by simp [ksUnitNormal4]
  ext μ ν
  have hid :
      (kerrSchildMetric4 M p * kerrSchildInvMatrix4 M p) μ ν =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) μ ν -
          (2 * M / ksRadius4 p) ^ 2 * ksNullCov4 p μ * ksNullCon4 p ν *
            ((ksUnitNormal4 p 1) ^ 2 + (ksUnitNormal4 p 2) ^ 2 + (ksUnitNormal4 p 3) ^ 2 - 1) := by
    fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Matrix.one_apply,
        kerrSchildMetric4, kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4,
        Matrix.diagonal_apply, ksNullCov4, ksNullCon4, ksTimeCov4, ksTimeCon4, Fin.sum_univ_four,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, h0] <;>
      ring
  rw [hid, hn]; ring

/-- Unit Lorentzian determinant `det(kerrSchildMetric4 M p) = -1` everywhere on `{r > 0}`. -/
lemma det_kerrSchildMetric4 {M : ℝ} {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    (kerrSchildMetric4 M p).det = -1 := by
  have hn := ksUnitNormal4_123_sq hp
  have h0 : ksUnitNormal4 p 0 = 0 := by simp [ksUnitNormal4]
  have hid :
      (kerrSchildMetric4 M p).det =
        -1 + (2 * M / ksRadius4 p) *
          (1 - ((ksUnitNormal4 p 1) ^ 2 + (ksUnitNormal4 p 2) ^ 2 + (ksUnitNormal4 p 3) ^ 2)) := by
    have hs2 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
    have hc0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
    have hc2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, hs2, Fin.succAbove, Fin.lt_def,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, hc0, Fin.castSucc_one, hc2,
      Nat.reduceAdd, kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply,
      ksNullCov4, ksTimeCov4, Fin.isValue, Fin.reduceEq, h0]
    ring
  rw [hid, hn]; ring

/-- Genuine `(-, +, +, +)` Lorentzian signature of `kerrSchildMetric4 M` on `kerrSchildDomain4`
for `M ≥ 0` (including inside, on, and outside the event horizon `r = 2 M`). -/
lemma isLorentzianMetric4_kerrSchildMetric4 {M : ℝ} (hM : 0 ≤ M) :
    IsLorentzianMetric4 (kerrSchildMetric4 M) kerrSchildDomain4 where
  symm p _ := by
    ext μ ν
    simp only [Matrix.transpose_apply, kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4,
      Matrix.diagonal_apply]
    by_cases h : μ = ν
    · subst h; ring
    · have h' : ¬(ν = μ) := fun hνμ => h hνμ.symm
      simp [h, h', mul_comm, mul_left_comm]
  det_neg p hp := by
    rw [det_kerrSchildMetric4 hp]; norm_num
  exists_timelike p hp := by
    let a : ℝ := M / ksRadius4 p
    let v : Fin 4 → ℝ := fun μ => if μ = 0 then 1 + a else -(a * ksUnitNormal4 p μ)
    refine ⟨v, ?_⟩
    have hn := ksUnitNormal4_123_sq hp

    have h0 : ksUnitNormal4 p 0 = 0 := by simp [ksUnitNormal4]
    have h2a : 2 * M / ksRadius4 p = 2 * a := by dsimp [a]; ring
    simp only [dotProduct, Matrix.mulVec, kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4,
      Matrix.diagonal_apply, ksNullCov4, ksTimeCov4, Fin.sum_univ_four, v, h0, h2a]
    norm_num
    have hval :
        (1 + a) * ((-1 + 2 * a) * (1 + a) + 2 * a * ksUnitNormal4 p 1 * -(a * ksUnitNormal4 p 1) +
            2 * a * ksUnitNormal4 p 2 * -(a * ksUnitNormal4 p 2) +
            2 * a * ksUnitNormal4 p 3 * -(a * ksUnitNormal4 p 3)) +
          -(a * ksUnitNormal4 p 1) *
            (2 * a * ksUnitNormal4 p 1 * (1 + a) +
              (1 + 2 * a * ksUnitNormal4 p 1 * ksUnitNormal4 p 1) * -(a * ksUnitNormal4 p 1) +
              2 * a * ksUnitNormal4 p 1 * ksUnitNormal4 p 2 * -(a * ksUnitNormal4 p 2) +
              2 * a * ksUnitNormal4 p 1 * ksUnitNormal4 p 3 * -(a * ksUnitNormal4 p 3)) +
          -(a * ksUnitNormal4 p 2) *
            (2 * a * ksUnitNormal4 p 2 * (1 + a) +
              2 * a * ksUnitNormal4 p 2 * ksUnitNormal4 p 1 * -(a * ksUnitNormal4 p 1) +
              (1 + 2 * a * ksUnitNormal4 p 2 * ksUnitNormal4 p 2) * -(a * ksUnitNormal4 p 2) +
              2 * a * ksUnitNormal4 p 2 * ksUnitNormal4 p 3 * -(a * ksUnitNormal4 p 3)) +
          -(a * ksUnitNormal4 p 3) *
            (2 * a * ksUnitNormal4 p 3 * (1 + a) +
              2 * a * ksUnitNormal4 p 3 * ksUnitNormal4 p 1 * -(a * ksUnitNormal4 p 1) +
              2 * a * ksUnitNormal4 p 3 * ksUnitNormal4 p 2 * -(a * ksUnitNormal4 p 2) +
              (1 + 2 * a * ksUnitNormal4 p 3 * ksUnitNormal4 p 3) * -(a * ksUnitNormal4 p 3)) =
        -1 := by
      have hfactor :
          (1 + a) * ((-1 + 2 * a) * (1 + a) + 2 * a * ksUnitNormal4 p 1 * -(a * ksUnitNormal4 p 1) +
              2 * a * ksUnitNormal4 p 2 * -(a * ksUnitNormal4 p 2) +
              2 * a * ksUnitNormal4 p 3 * -(a * ksUnitNormal4 p 3)) +
            -(a * ksUnitNormal4 p 1) *
              (2 * a * ksUnitNormal4 p 1 * (1 + a) +
                (1 + 2 * a * ksUnitNormal4 p 1 * ksUnitNormal4 p 1) * -(a * ksUnitNormal4 p 1) +
                2 * a * ksUnitNormal4 p 1 * ksUnitNormal4 p 2 * -(a * ksUnitNormal4 p 2) +
                2 * a * ksUnitNormal4 p 1 * ksUnitNormal4 p 3 * -(a * ksUnitNormal4 p 3)) +
            -(a * ksUnitNormal4 p 2) *
              (2 * a * ksUnitNormal4 p 2 * (1 + a) +
                2 * a * ksUnitNormal4 p 2 * ksUnitNormal4 p 1 * -(a * ksUnitNormal4 p 1) +
                (1 + 2 * a * ksUnitNormal4 p 2 * ksUnitNormal4 p 2) * -(a * ksUnitNormal4 p 2) +
                2 * a * ksUnitNormal4 p 2 * ksUnitNormal4 p 3 * -(a * ksUnitNormal4 p 3)) +
            -(a * ksUnitNormal4 p 3) *
              (2 * a * ksUnitNormal4 p 3 * (1 + a) +
                2 * a * ksUnitNormal4 p 3 * ksUnitNormal4 p 1 * -(a * ksUnitNormal4 p 1) +
                2 * a * ksUnitNormal4 p 3 * ksUnitNormal4 p 2 * -(a * ksUnitNormal4 p 2) +
                (1 + 2 * a * ksUnitNormal4 p 3 * ksUnitNormal4 p 3) * -(a * ksUnitNormal4 p 3)) =
          -(1 + a) ^ 2 + 2 * a * (1 + a) ^ 2 -
            (4 * a ^ 2 * (1 + a) - a ^ 2) *
              ((ksUnitNormal4 p 1) ^ 2 + (ksUnitNormal4 p 2) ^ 2 + (ksUnitNormal4 p 3) ^ 2) +
            2 * a ^ 3 *
              ((ksUnitNormal4 p 1) ^ 2 + (ksUnitNormal4 p 2) ^ 2 + (ksUnitNormal4 p 3) ^ 2) ^ 2 := by
        ring
      rw [hfactor, hn]
      ring
    linarith
  spatial_posDef p hp := by
    have hr_pos : 0 < ksRadius4 p := ksRadius4_pos hp
    have hH_nn : 0 ≤ 2 * M / ksRadius4 p := div_nonneg (by linarith) (le_of_lt hr_pos)
    let E : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun μ i => if μ.val = i.val + 1 then 1 else 0
    refine ⟨E, ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [E, Matrix.mul_apply, Matrix.transpose_apply, kerrSchildMetric4, Matrix.of_apply,
          minkowskiMetric4, Matrix.diagonal_apply, ksNullCov4, ksTimeCov4, Fin.sum_univ_four] <;>
        norm_num <;> ring
    · simp only [star_trivial, dotProduct, Matrix.mulVec, E, Matrix.mul_apply,
        Matrix.transpose_apply, kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4,
        Matrix.diagonal_apply, ksNullCov4, ksTimeCov4, Fin.sum_univ_three, Fin.sum_univ_four]
      norm_num
      have hquad :
          w 0 * ((1 + 2 * M / ksRadius4 p * ksUnitNormal4 p 1 * ksUnitNormal4 p 1) * w 0 +
              2 * M / ksRadius4 p * ksUnitNormal4 p 1 * ksUnitNormal4 p 2 * w 1 +
              2 * M / ksRadius4 p * ksUnitNormal4 p 1 * ksUnitNormal4 p 3 * w 2) +
            w 1 * (2 * M / ksRadius4 p * ksUnitNormal4 p 2 * ksUnitNormal4 p 1 * w 0 +
              (1 + 2 * M / ksRadius4 p * ksUnitNormal4 p 2 * ksUnitNormal4 p 2) * w 1 +
              2 * M / ksRadius4 p * ksUnitNormal4 p 2 * ksUnitNormal4 p 3 * w 2) +
            w 2 * (2 * M / ksRadius4 p * ksUnitNormal4 p 3 * ksUnitNormal4 p 1 * w 0 +
              2 * M / ksRadius4 p * ksUnitNormal4 p 3 * ksUnitNormal4 p 2 * w 1 +
              (1 + 2 * M / ksRadius4 p * ksUnitNormal4 p 3 * ksUnitNormal4 p 3) * w 2) =
          (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 +
            (2 * M / ksRadius4 p) *
              (ksUnitNormal4 p 1 * w 0 + ksUnitNormal4 p 2 * w 1 + ksUnitNormal4 p 3 * w 2) ^ 2 := by
        ring
      rw [hquad]
      have hextra : 0 ≤ (2 * M / ksRadius4 p) *
          (ksUnitNormal4 p 1 * w 0 + ksUnitNormal4 p 2 * w 1 + ksUnitNormal4 p 3 * w 2) ^ 2 :=
        mul_nonneg hH_nn (sq_nonneg _)
      by_contra hle
      push Not at hle
      have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      apply hw; ext i; fin_cases i <;> assumption

lemma IsLorentzianMetric4.mono {g4 : Sym2Field4} {U₁ U₂ : Set SpacetimePt4}
    (h : IsLorentzianMetric4 g4 U₂) (hsub : U₁ ⊆ U₂) :
    IsLorentzianMetric4 g4 U₁ where
  symm p hp := h.symm p (hsub hp)
  det_neg p hp := h.det_neg p (hsub hp)
  exists_timelike p hp := h.exists_timelike p (hsub hp)
  spatial_posDef p hp := h.spatial_posDef p (hsub hp)

lemma SatisfiesEinsteinVacuum4.mono {g4 : Sym2Field4} {U₁ U₂ : Set SpacetimePt4}
    (h : SatisfiesEinsteinVacuum4 g4 U₂) (hsub : U₁ ⊆ U₂) :
    SatisfiesEinsteinVacuum4 g4 U₁ where
  lorentzian := h.lorentzian.mono hsub
  ricci_eq_zero p hp := h.ricci_eq_zero p (hsub hp)

/-! ### 2. Exact 4D Christoffel symbols, Riemann tensor, vacuum equations, and Kretschmann blowup -/

private lemma isOpen_kerrSchildDomain4 : IsOpen kerrSchildDomain4 := by
  have hcont : Continuous (fun p : SpacetimePt4 => (ksRadius4 p) ^ 2) := by
    have hfn : (fun p : SpacetimePt4 => (ksRadius4 p) ^ 2) =
        fun p => (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 := funext ksRadius4_sq
    rw [hfn]
    exact (((coordCLM4 1).continuous.pow 2).add ((coordCLM4 2).continuous.pow 2)).add
      ((coordCLM4 3).continuous.pow 2)
  have hset : kerrSchildDomain4 = {p : SpacetimePt4 | (ksRadius4 p) ^ 2 ≠ 0} := by
    ext p
    simp only [kerrSchildDomain4, Set.mem_ofPred, ksRadius4, ne_eq, sq_eq_zero_iff, norm_eq_zero]
  rw [hset]
  exact isOpen_compl_singleton.preimage hcont

private lemma hasFDerivAt_inv_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hne : f x ≠ 0) :
    HasFDerivAt (fun y => (f y)⁻¹) ((-(1 / (f x) ^ 2)) • f') x := by
  refine ((hasDerivAt_inv hne).comp_hasFDerivAt x hf).congr_fderiv ?_
  ext v
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_ksRadius4 {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    HasFDerivAt ksRadius4
      (∑ μ : Fin 4, ksUnitNormal4 p μ • coordCLM4 μ) p := by
  have hr_pos : 0 < ksRadius4 p := ksRadius4_pos hp
  have hr_ne : ksRadius4 p ≠ 0 := ne_of_gt hr_pos
  have hrsq_ne : (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 ≠ 0 := by
    rw [← ksRadius4_sq]; exact pow_ne_zero 2 hr_ne
  have hfn : ksRadius4 = fun q : SpacetimePt4 => Real.sqrt ((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) := by
    ext q
    rw [← ksRadius4_sq, Real.sqrt_sq (by unfold ksRadius4; exact norm_nonneg _)]
  rw [hfn]
  have hd1 : HasFDerivAt (fun q : SpacetimePt4 => (q 1) ^ 2) ((2 * p 1) • coordCLM4 1) p := by
    simpa [two_mul, smul_smul, mul_comm] using (coordCLM4 1).hasFDerivAt.pow 2
  have hd2 : HasFDerivAt (fun q : SpacetimePt4 => (q 2) ^ 2) ((2 * p 2) • coordCLM4 2) p := by
    simpa [two_mul, smul_smul, mul_comm] using (coordCLM4 2).hasFDerivAt.pow 2
  have hd3 : HasFDerivAt (fun q : SpacetimePt4 => (q 3) ^ 2) ((2 * p 3) • coordCLM4 3) p := by
    simpa [two_mul, smul_smul, mul_comm] using (coordCLM4 3).hasFDerivAt.pow 2
  have hds := ((hd1.fun_add hd2).fun_add hd3).sqrt hrsq_ne
  have hsqrt_eq : Real.sqrt ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) = ksRadius4 p := by
    rw [← ksRadius4_sq, Real.sqrt_sq (le_of_lt hr_pos)]
  rw [hsqrt_eq] at hds
  refine hds.congr_fderiv ?_
  ext q
  simp only [Fin.sum_univ_four, _root_.add_apply, _root_.smul_apply,
    coordCLM4_apply, smul_eq_mul, ksUnitNormal4]
  norm_num
  field_simp [hr_ne]

private lemma hasFDerivAt_ksUnitNormal4 {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4)
    (μ : Fin 4) :
    HasFDerivAt (fun q => ksUnitNormal4 q μ)
      (∑ α : Fin 4, (ksAngProj4 p α μ / ksRadius4 p) • coordCLM4 α) p := by
  have hr_ne : ksRadius4 p ≠ 0 := ksRadius4_ne_zero hp
  by_cases hμ : μ = 0
  · subst hμ
    have hfn : (fun q : SpacetimePt4 => ksUnitNormal4 q 0) = fun _ => 0 := by
      ext q; simp [ksUnitNormal4]
    rw [hfn]
    refine (hasFDerivAt_const (0 : ℝ) p).congr_fderiv ?_
    ext q
    simp [ksAngProj4, ksUnitNormal4]
  · have hfn : (fun q : SpacetimePt4 => ksUnitNormal4 q μ) =
        fun q : SpacetimePt4 => q μ * (ksRadius4 q)⁻¹ := by
      ext q; simp [ksUnitNormal4, hμ, div_eq_mul_inv]
    rw [hfn]
    have hdiv := (coordCLM4 μ).hasFDerivAt.fun_mul
      (hasFDerivAt_inv_real (hasFDerivAt_ksRadius4 hp) hr_ne)
    refine hdiv.congr_fderiv ?_
    ext q
    simp only [Fin.sum_univ_four, _root_.add_apply, _root_.smul_apply,
      coordCLM4_apply, smul_eq_mul]
    fin_cases μ
    · exact (hμ rfl).elim
    · simp only [ksAngProj4, ksUnitNormal4]; norm_num; field_simp [hr_ne]; ring
    · simp only [ksAngProj4, ksUnitNormal4]; norm_num; field_simp [hr_ne]; ring
    · simp only [ksAngProj4, ksUnitNormal4]; norm_num; field_simp [hr_ne]; ring

private lemma pderivE4_kerrSchildMetric4 {M : ℝ} {p : SpacetimePt4}
    (hp : p ∈ kerrSchildDomain4) (γ μ ν : Fin 4) :
    pderivE4 γ (fun q => kerrSchildMetric4 M q μ ν) p =
      (2 * M / (ksRadius4 p) ^ 2) *
        (-ksUnitNormal4 p γ * ksNullCov4 p μ * ksNullCov4 p ν +
          ksAngProj4 p γ μ * ksNullCov4 p ν +
          ksNullCov4 p μ * ksAngProj4 p γ ν) := by
  have hr_ne : ksRadius4 p ≠ 0 := ksRadius4_ne_zero hp
  have hdr := hasFDerivAt_ksRadius4 hp
  have hd_inv : HasFDerivAt (fun q => 2 * M / ksRadius4 q)
      ((-2 * M / (ksRadius4 p) ^ 2) • (∑ α : Fin 4, ksUnitNormal4 p α • coordCLM4 α)) p := by
    have hfn_inv : (fun q => 2 * M / ksRadius4 q) = fun q => (2 * M) * (ksRadius4 q)⁻¹ := by
      ext q; rw [div_eq_mul_inv]
    rw [hfn_inv]
    refine ((hasFDerivAt_inv_real hdr hr_ne).const_mul (2 * M)).congr_fderiv ?_
    ext q
    simp only [_root_.smul_apply, smul_eq_mul]
    field_simp [hr_ne]
  have hdl_μ : HasFDerivAt (fun q => ksNullCov4 q μ)
      (∑ α : Fin 4, (ksAngProj4 p α μ / ksRadius4 p) • coordCLM4 α) p := by
    unfold ksNullCov4
    simpa using (hasFDerivAt_const (ksTimeCov4 μ) p).fun_add (hasFDerivAt_ksUnitNormal4 hp μ)
  have hdl_ν : HasFDerivAt (fun q => ksNullCov4 q ν)
      (∑ α : Fin 4, (ksAngProj4 p α ν / ksRadius4 p) • coordCLM4 α) p := by
    unfold ksNullCov4
    simpa using (hasFDerivAt_const (ksTimeCov4 ν) p).fun_add (hasFDerivAt_ksUnitNormal4 hp ν)
  have hd_prod := ((hd_inv.fun_mul hdl_μ).fun_mul hdl_ν)
  have hfn : (fun q : SpacetimePt4 => kerrSchildMetric4 M q μ ν) =
      fun q : SpacetimePt4 =>
        (if μ = ν then (if μ = 0 then (-1 : ℝ) else 1) else 0) +
          ((2 * M / ksRadius4 q) * ksNullCov4 q μ) * ksNullCov4 q ν := by
    ext q
    simp [kerrSchildMetric4, minkowskiMetric4, Matrix.diagonal_apply]
  rw [hfn]
  have hd_all := (hasFDerivAt_const (if μ = ν then (if μ = 0 then (-1 : ℝ) else 1) else 0) p).fun_add hd_prod
  unfold pderivE4
  rw [hd_all.fderiv]
  simp only [_root_.add_apply, zero_add, _root_.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, coordCLM4_apply, smul_eq_mul]
  have heval_n : (∑ x : Fin 4, ksUnitNormal4 p x * basisE4 γ x) = ksUnitNormal4 p γ := by
    fin_cases γ <;> simp
  have heval_μ : (∑ x : Fin 4, ksAngProj4 p x μ / ksRadius4 p * basisE4 γ x) =
      ksAngProj4 p γ μ / ksRadius4 p := by
    fin_cases γ <;> simp
  have heval_ν : (∑ x : Fin 4, ksAngProj4 p x ν / ksRadius4 p * basisE4 γ x) =
      ksAngProj4 p γ ν / ksRadius4 p := by
    fin_cases γ <;> simp
  rw [heval_n, heval_μ, heval_ν]
  field_simp [hr_ne]
  ring

/-- Universal closed-form Cartesian Christoffel symbols `Γ^ρ_{αβ}(p)` of `kerrSchildMetric4 M`. -/
def kerrSchildChristoffelFormula4 (M : ℝ) (p : SpacetimePt4) (ρ α β : Fin 4) : ℝ :=
  -(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCon4 p ρ * ksNullCov4 p α * ksNullCov4 p β +
  (M / (ksRadius4 p) ^ 2) *
    (ksUnitNormal4 p ρ * ksTimeCov4 α * ksTimeCov4 β -
     ksTimeCon4 ρ *
       (ksTimeCov4 α * ksUnitNormal4 p β +
        ksUnitNormal4 p α * ksTimeCov4 β +
        ksUnitNormal4 p α * ksUnitNormal4 p β) -
     ksNullCon4 p ρ * ksUnitNormal4 p α * ksUnitNormal4 p β +
     2 * ksNullCon4 p ρ * ksAngProj4 p α β)

/-- Exact closed-form 4D Christoffel theorem on `kerrSchildDomain4` (proved unconditionally for all
64 components via index-free `(u, n, P)` contraction). -/
theorem christoffel4_kerrSchildMetric4 {M : ℝ} {p : SpacetimePt4}
    (hp : p ∈ kerrSchildDomain4) (ρ α β : Fin 4) :
    christoffel4 (kerrSchildMetric4 M) p ρ α β =
      kerrSchildChristoffelFormula4 M p ρ α β := by
  have hr_ne : ksRadius4 p ≠ 0 := ksRadius4_ne_zero hp
  unfold christoffel4
  rw [inv_kerrSchildMetric4 hp]
  let cu : ℝ :=
    -ksUnitNormal4 p α * ksNullCov4 p β - ksUnitNormal4 p β * ksNullCov4 p α + 2 * ksAngProj4 p α β
  let cn : ℝ := cu + ksNullCov4 p α * ksNullCov4 p β
  have hK : ∀ σ : Fin 4,
      pderivE4 α (fun q => kerrSchildMetric4 M q β σ) p +
      pderivE4 β (fun q => kerrSchildMetric4 M q α σ) p -
      pderivE4 σ (fun q => kerrSchildMetric4 M q α β) p =
        (2 * M / (ksRadius4 p) ^ 2) * (cu * ksTimeCov4 σ + cn * ksUnitNormal4 p σ) := by
    intro σ
    rw [pderivE4_kerrSchildMetric4 hp α β σ,
        pderivE4_kerrSchildMetric4 hp β α σ,
        pderivE4_kerrSchildMetric4 hp σ α β]
    have hs1 : ksAngProj4 p σ α = ksAngProj4 p α σ := ksAngProj4_symm p σ α
    have hs2 : ksAngProj4 p σ β = ksAngProj4 p β σ := ksAngProj4_symm p σ β
    have hs3 : ksAngProj4 p β α = ksAngProj4 p α β := ksAngProj4_symm p β α
    rw [hs1, hs2, hs3]
    dsimp [cu, cn, ksNullCov4]
    ring
  simp_rw [hK]
  have hsum :
      (∑ σ : Fin 4, kerrSchildInvMatrix4 M p ρ σ *
        ((2 * M / (ksRadius4 p) ^ 2) * (cu * ksTimeCov4 σ + cn * ksUnitNormal4 p σ))) =
      (2 * M / (ksRadius4 p) ^ 2) *
        (cu * ksTimeCon4 ρ + cn * ksUnitNormal4 p ρ -
          (2 * M / ksRadius4 p) * ksNullCon4 p ρ * (-cu + cn)) := by
    have h1 : ∀ σ : Fin 4,
        kerrSchildInvMatrix4 M p ρ σ *
          ((2 * M / (ksRadius4 p) ^ 2) * (cu * ksTimeCov4 σ + cn * ksUnitNormal4 p σ)) =
        (2 * M / (ksRadius4 p) ^ 2) *
          (cu * (-ksTimeCov4 ρ * (ksTimeCov4 σ * ksTimeCov4 σ) +
              ksUnitNormal4 p ρ * (ksTimeCov4 σ * ksUnitNormal4 p σ) +
              ksAngProj4 p ρ σ * ksTimeCov4 σ) +
           cn * (-ksTimeCov4 ρ * (ksTimeCov4 σ * ksUnitNormal4 p σ) +
              ksUnitNormal4 p ρ * (ksUnitNormal4 p σ) ^ 2 +
              ksAngProj4 p ρ σ * ksUnitNormal4 p σ) -
           (2 * M / ksRadius4 p) * ksNullCon4 p ρ *
             (cu * (ksTimeCon4 σ * ksTimeCov4 σ + ksTimeCov4 σ * ksUnitNormal4 p σ) +
              cn * (ksTimeCon4 σ * ksUnitNormal4 p σ + (ksUnitNormal4 p σ) ^ 2))) := by
      intro σ
      simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4_decomp p ρ σ, ksNullCon4]
      ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    congr 1
    have hnn := sum_ksUnitNormal4_sq hp
    have htt := sum_ksTimeCov4_mul_ksTimeCov4
    have htc : (∑ σ : Fin 4, ksTimeCon4 σ * ksTimeCov4 σ) = -1 := by
      simp_rw [mul_comm (ksTimeCon4 _)]; exact sum_ksTimeCov4_mul_ksTimeCon4
    have htn := sum_ksTimeCov4_mul_ksUnitNormal4 p
    have htcn := sum_ksTimeCon4_mul_ksUnitNormal4 p
    have hPt := sum_ksAngProj4_mul_ksTimeCov4 p ρ
    have hPn := sum_ksAngProj4_mul_ksUnitNormal4 hp ρ
    have hu_neg := ksTimeCon4_eq_neg ρ
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htt, hnn, htc, htn, htcn, hPt, hPn, hu_neg]
    ring
  rw [hsum]
  unfold kerrSchildChristoffelFormula4
  have hu_neg := ksTimeCon4_eq_neg ρ
  dsimp [cu, cn, ksNullCon4, ksNullCov4]
  rw [hu_neg]
  field_simp [hr_ne]
  ring

/-- Exact derivative formula `∂_γ Γ^ρ_{αβ}(p)` of `kerrSchildChristoffelFormula4` on `{r > 0}`. -/
private def kerrSchildChristoffelDeriv4 (M : ℝ) (p : SpacetimePt4) (γ ρ α β : Fin 4) : ℝ :=
  let r := ksRadius4 p
  let S := ksUnitNormal4 p ρ * ksTimeCov4 α * ksTimeCov4 β -
    ksTimeCon4 ρ * (ksTimeCov4 α * ksUnitNormal4 p β + ksUnitNormal4 p α * ksTimeCov4 β) -
    (ksTimeCon4 ρ + ksNullCon4 p ρ) * ksUnitNormal4 p α * ksUnitNormal4 p β +
    2 * ksNullCon4 p ρ * ksAngProj4 p α β
  let dS := (1 / r) *
    (ksAngProj4 p γ ρ * ksTimeCov4 α * ksTimeCov4 β -
     ksTimeCon4 ρ * (ksTimeCov4 α * ksAngProj4 p γ β + ksAngProj4 p γ α * ksTimeCov4 β) -
     ksAngProj4 p γ ρ * ksUnitNormal4 p α * ksUnitNormal4 p β -
     (ksTimeCon4 ρ + ksNullCon4 p ρ) *
       (ksAngProj4 p γ α * ksUnitNormal4 p β + ksUnitNormal4 p α * ksAngProj4 p γ β) +
     2 * ksAngProj4 p γ ρ * ksAngProj4 p α β -
     2 * ksNullCon4 p ρ *
       (ksAngProj4 p γ α * ksUnitNormal4 p β + ksUnitNormal4 p α * ksAngProj4 p γ β))
  (-2 * M ^ 2) *
    ((-3 * ksUnitNormal4 p γ / r ^ 4) * ksNullCon4 p ρ * ksNullCov4 p α * ksNullCov4 p β +
     (1 / r ^ 4) *
       (ksAngProj4 p γ ρ * ksNullCov4 p α * ksNullCov4 p β +
        ksNullCon4 p ρ * ksAngProj4 p γ α * ksNullCov4 p β +
        ksNullCon4 p ρ * ksNullCov4 p α * ksAngProj4 p γ β)) +
  M * ((-2 * ksUnitNormal4 p γ / r ^ 3) * S + (1 / r ^ 2) * dS)

private lemma hasDeriv_eval_pderivE4 {f : SpacetimePt4 → ℝ} {p : SpacetimePt4}
    {L : SpacetimePt4 →L[ℝ] ℝ} (hf : HasFDerivAt f L p) (γ : Fin 4) :
    pderivE4 γ f p = L (basisE4 γ) := by
  unfold pderivE4; rw [hf.fderiv]

private lemma pderivE4_christoffel4_kerrSchildMetric4 {M : ℝ} {p : SpacetimePt4}
    (hp : p ∈ kerrSchildDomain4) (γ ρ α β : Fin 4) :
    pderivE4 γ (fun q => christoffel4 (kerrSchildMetric4 M) q ρ α β) p =
      kerrSchildChristoffelDeriv4 M p γ ρ α β := by
  have hev : (fun q => christoffel4 (kerrSchildMetric4 M) q ρ α β) =ᶠ[𝓝 p]
      (fun q => kerrSchildChristoffelFormula4 M q ρ α β) :=
    Filter.eventually_of_mem (isOpen_kerrSchildDomain4.mem_nhds hp) fun q hq =>
      christoffel4_kerrSchildMetric4 hq ρ α β
  have hpeq : pderivE4 γ (fun q => christoffel4 (kerrSchildMetric4 M) q ρ α β) p =
      pderivE4 γ (fun q => kerrSchildChristoffelFormula4 M q ρ α β) p := by
    unfold pderivE4; rw [hev.fderiv_eq]
  rw [hpeq]
  have hr_ne : ksRadius4 p ≠ 0 := ksRadius4_ne_zero hp
  have hdr := hasFDerivAt_ksRadius4 hp
  have hd_n : ∀ μ : Fin 4, HasFDerivAt (fun q => ksUnitNormal4 q μ) _ p :=
    hasFDerivAt_ksUnitNormal4 hp
  have hdr_ev : (∑ μ : Fin 4, ksUnitNormal4 p μ • coordCLM4 μ) (basisE4 γ) = ksUnitNormal4 p γ := by
    fin_cases γ <;> simp [Fin.sum_univ_four]
  have hdn_ev : ∀ μ : Fin 4,
      (∑ x : Fin 4, (ksAngProj4 p x μ / ksRadius4 p) • coordCLM4 x) (basisE4 γ) =
        ksAngProj4 p γ μ / ksRadius4 p := by
    intro μ; fin_cases γ <;> simp [Fin.sum_univ_four]
  have hd_lcov : ∀ μ : Fin 4, HasFDerivAt (fun q => ksNullCov4 q μ)
      (∑ x : Fin 4, (ksAngProj4 p x μ / ksRadius4 p) • coordCLM4 x) p := fun μ => by
    unfold ksNullCov4
    simpa using (hasFDerivAt_const (ksTimeCov4 μ) p).fun_add (hd_n μ)
  have hd_lcon : ∀ μ : Fin 4, HasFDerivAt (fun q => ksNullCon4 q μ)
      (∑ x : Fin 4, (ksAngProj4 p x μ / ksRadius4 p) • coordCLM4 x) p := fun μ => by
    unfold ksNullCon4
    simpa using (hasFDerivAt_const (ksTimeCon4 μ) p).fun_add (hd_n μ)
  have hd_P : ∀ μ ν : Fin 4, HasFDerivAt (fun q => ksAngProj4 q μ ν)
      (-((ksUnitNormal4 p ν) • (∑ x : Fin 4, (ksAngProj4 p x μ / ksRadius4 p) • coordCLM4 x) +
         (ksUnitNormal4 p μ) • (∑ x : Fin 4, (ksAngProj4 p x ν / ksRadius4 p) • coordCLM4 x))) p := by
    intro μ ν
    have hmul := (hd_n μ).fun_mul (hd_n ν)
    have hfnP : (fun q => ksAngProj4 q μ ν) =
        fun q => (if μ = ν ∧ μ ≠ 0 then (1 : ℝ) else 0) - ksUnitNormal4 q μ * ksUnitNormal4 q ν := rfl
    rw [hfnP]
    refine ((hasFDerivAt_const (if μ = ν ∧ μ ≠ 0 then (1 : ℝ) else 0) p).fun_sub hmul).congr_fderiv ?_
    ext q
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, zero_sub, smul_eq_mul]
    ring
  have hd_r3_inv : HasFDerivAt (fun q => ((ksRadius4 q) ^ 3)⁻¹)
      ((-3 / (ksRadius4 p) ^ 4) • (∑ μ : Fin 4, ksUnitNormal4 p μ • coordCLM4 μ)) p := by
    have hpow := hdr.pow 3
    have h3ne : (ksRadius4 p) ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
    refine (hasFDerivAt_inv_real hpow h3ne).congr_fderiv ?_
    ext q
    simp only [_root_.smul_apply, smul_eq_mul]
    norm_num
    field_simp [hr_ne]
  have hd_r2_inv : HasFDerivAt (fun q => ((ksRadius4 q) ^ 2)⁻¹)
      ((-2 / (ksRadius4 p) ^ 3) • (∑ μ : Fin 4, ksUnitNormal4 p μ • coordCLM4 μ)) p := by
    have hpow := hdr.pow 2
    have h2ne : (ksRadius4 p) ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
    refine (hasFDerivAt_inv_real hpow h2ne).congr_fderiv ?_
    ext q
    simp only [_root_.smul_apply, smul_eq_mul]
    norm_num
    field_simp [hr_ne]
  let S_fn : SpacetimePt4 → ℝ := fun q =>
    ksUnitNormal4 q ρ * (ksTimeCov4 α * ksTimeCov4 β) -
    ksTimeCon4 ρ * (ksTimeCov4 α * ksUnitNormal4 q β + ksUnitNormal4 q α * ksTimeCov4 β) -
    ((ksTimeCon4 ρ + ksNullCon4 q ρ) * ksUnitNormal4 q α) * ksUnitNormal4 q β +
    2 * (ksNullCon4 q ρ * ksAngProj4 q α β)
  have hG_eq : (fun q => kerrSchildChristoffelFormula4 M q ρ α β) =
      fun q =>
        (-2 * M ^ 2) * ((((ksRadius4 q) ^ 3)⁻¹ * ksNullCon4 q ρ) * ksNullCov4 q α * ksNullCov4 q β) +
        M * (((ksRadius4 q) ^ 2)⁻¹ * S_fn q) := by
    ext q
    unfold kerrSchildChristoffelFormula4
    dsimp [S_fn]
    ring
  rw [hG_eq]
  have hd_S1 := (hd_n ρ).mul_const (ksTimeCov4 α * ksTimeCov4 β)
  have hd_S2 := (((hd_n β).const_mul (ksTimeCov4 α)).fun_add
    ((hd_n α).mul_const (ksTimeCov4 β))).const_mul (ksTimeCon4 ρ)
  have hd_S3 := (((hasFDerivAt_const (ksTimeCon4 ρ) p).fun_add (hd_lcon ρ)).fun_mul
    (hd_n α)).fun_mul (hd_n β)
  have hd_S4 := ((hd_lcon ρ).fun_mul (hd_P α β)).const_mul (2 : ℝ)
  have hd_S : HasFDerivAt S_fn _ p := ((hd_S1.fun_sub hd_S2).fun_sub hd_S3).fun_add hd_S4
  have hd_term1 := ((((hd_r3_inv.fun_mul (hd_lcon ρ)).fun_mul (hd_lcov α)).fun_mul (hd_lcov β)).const_mul (-2 * M ^ 2))
  have hd_term2 := ((hd_r2_inv.fun_mul hd_S).const_mul M)
  rw [hasDeriv_eval_pderivE4 (hd_term1.fun_add hd_term2) γ]
  simp [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, _root_.neg_apply,
    smul_eq_mul, hdr_ev, hdn_ev]
  unfold kerrSchildChristoffelDeriv4
  dsimp [S_fn]
  field_simp [hr_ne]
  ring

/-- Universal 2-plane antisymmetric covector `A_{αβ}(p) = u_α n_β(p) - n_α(p) u_β`. -/
def ksRadTimeBivectorCov4 (p : SpacetimePt4) (α β : Fin 4) : ℝ :=
  ksTimeCov4 α * ksUnitNormal4 p β - ksUnitNormal4 p α * ksTimeCov4 β

/-- Mixed `(1, 1)` radial-time bivector `A^ρ_σ(p) = u^ρ n_σ - n^ρ u_σ + (2 M / r) ℓ^ρ ℓ_σ`. -/
def ksRadTimeBivectorMix4 (M : ℝ) (p : SpacetimePt4) (ρ σ : Fin 4) : ℝ :=
  ksTimeCon4 ρ * ksUnitNormal4 p σ - ksUnitNormal4 p ρ * ksTimeCov4 σ +
    (2 * M / ksRadius4 p) * ksNullCon4 p ρ * ksNullCov4 p σ

/-- Raised `(2, 0)` radial-time bivector `A^{τσ}(p) = u^τ n^σ - n^τ u^σ` (independent of `M`). -/
def ksRadTimeBivectorCon4 (p : SpacetimePt4) (τ σ : Fin 4) : ℝ :=
  ksTimeCon4 τ * ksUnitNormal4 p σ - ksUnitNormal4 p τ * ksTimeCon4 σ

/-- Radial-time `2 × 2` metric block `Q_{μν}(p) = g_M(p)_{μν} - P_{μν}(p)`. -/
def ksRadTimeMetric4 (M : ℝ) (p : SpacetimePt4) (μ ν : Fin 4) : ℝ :=
  kerrSchildMetric4 M p μ ν - ksAngProj4 p μ ν

/-- Contravariant radial-time `2 × 2` metric block `Q^{μν}(p) = g_M^{-1}(p)^{μν} - P^{μν}(p)`. -/
def ksRadTimeInvMetric4 (M : ℝ) (p : SpacetimePt4) (μ ν : Fin 4) : ℝ :=
  kerrSchildInvMatrix4 M p μ ν - ksAngProj4 p μ ν

/-- Universal closed-form `(1, 3)` Riemann curvature tensor `R^ρ_{σαβ}(p)` of `kerrSchildMetric4 M`. -/
def kerrSchildRiemannFormula4 (M : ℝ) (p : SpacetimePt4) (ρ σ α β : Fin 4) : ℝ :=
  (M / (ksRadius4 p) ^ 3) *
    (-2 * ksRadTimeBivectorMix4 M p ρ σ * ksRadTimeBivectorCov4 p α β +
     3 * (ksAngProj4 p ρ α * ksAngProj4 p σ β - ksAngProj4 p ρ β * ksAngProj4 p σ α) -
     (if ρ = α then 1 else 0) * ksAngProj4 p σ β +
     (if ρ = β then 1 else 0) * ksAngProj4 p σ α +
     ksRadTimeMetric4 M p σ α * ksAngProj4 p ρ β -
     ksRadTimeMetric4 M p σ β * ksAngProj4 p ρ α)

/-- Universal closed-form lowered `(0, 4)` Riemann tensor `R_{τσαβ}(p)` of `kerrSchildMetric4 M`. -/
def kerrSchildRiemannLowerFormula4 (M : ℝ) (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  (M / (ksRadius4 p) ^ 3) *
    (-2 * ksRadTimeBivectorCov4 p τ σ * ksRadTimeBivectorCov4 p α β +
     2 * (ksAngProj4 p τ α * ksAngProj4 p σ β - ksAngProj4 p τ β * ksAngProj4 p σ α) -
     (ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β -
      ksRadTimeMetric4 M p τ β * ksAngProj4 p σ α -
      ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β +
      ksRadTimeMetric4 M p σ β * ksAngProj4 p τ α))

/-- Exact closed-form 4D Riemann curvature theorem on `kerrSchildDomain4` (all 256 components
proved simultaneously via index-free rank-2 Christoffel contraction and one `ring` identity). -/
theorem riemann4_kerrSchildMetric4 {M : ℝ} {p : SpacetimePt4}
    (hp : p ∈ kerrSchildDomain4) (ρ σ α β : Fin 4) :
    riemann4 (kerrSchildMetric4 M) p ρ σ α β =
      kerrSchildRiemannFormula4 M p ρ σ α β := by
  have hr_ne : ksRadius4 p ≠ 0 := ksRadius4_ne_zero hp
  unfold riemann4
  rw [pderivE4_christoffel4_kerrSchildMetric4 hp α ρ β σ,
      pderivE4_christoffel4_kerrSchildMetric4 hp β ρ α σ]
  simp_rw [christoffel4_kerrSchildMetric4 hp]
  have hcontract : ∀ γ δ : Fin 4,
      (∑ μ : Fin 4,
        kerrSchildChristoffelFormula4 M p ρ γ μ * kerrSchildChristoffelFormula4 M p μ δ σ) =
      ((2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCon4 p ρ * ksNullCov4 p γ +
        (M / (ksRadius4 p) ^ 2) * (-ksUnitNormal4 p ρ * ksTimeCov4 γ +
          ksTimeCon4 ρ * ksUnitNormal4 p γ)) *
        (-(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCov4 p δ * ksNullCov4 p σ +
          (M / (ksRadius4 p) ^ 2) *
            (-(ksTimeCov4 δ * ksUnitNormal4 p σ + ksUnitNormal4 p δ * ksTimeCov4 σ +
                2 * ksUnitNormal4 p δ * ksUnitNormal4 p σ) + 2 * ksAngProj4 p δ σ)) +
      (-(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCon4 p ρ * ksNullCov4 p γ +
        (M / (ksRadius4 p) ^ 2) *
          (-ksTimeCon4 ρ * (ksTimeCov4 γ + ksUnitNormal4 p γ) -
            ksNullCon4 p ρ * ksUnitNormal4 p γ)) *
        (-(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCov4 p δ * ksNullCov4 p σ +
          (M / (ksRadius4 p) ^ 2) *
            (ksTimeCov4 δ * ksTimeCov4 σ - ksUnitNormal4 p δ * ksUnitNormal4 p σ +
              2 * ksAngProj4 p δ σ)) := by
    intro γ δ
    let Gu : ℝ :=
      -(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCov4 p δ * ksNullCov4 p σ +
      (M / (ksRadius4 p) ^ 2) *
        (-(ksTimeCov4 δ * ksUnitNormal4 p σ + ksUnitNormal4 p δ * ksTimeCov4 σ +
            2 * ksUnitNormal4 p δ * ksUnitNormal4 p σ) + 2 * ksAngProj4 p δ σ)
    let Gn : ℝ :=
      -(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCov4 p δ * ksNullCov4 p σ +
      (M / (ksRadius4 p) ^ 2) *
        (ksTimeCov4 δ * ksTimeCov4 σ - ksUnitNormal4 p δ * ksUnitNormal4 p σ +
          2 * ksAngProj4 p δ σ)
    have hsplit_right : ∀ μ : Fin 4,
        kerrSchildChristoffelFormula4 M p μ δ σ =
          ksTimeCon4 μ * Gu + ksUnitNormal4 p μ * Gn := by
      intro μ
      unfold kerrSchildChristoffelFormula4
      dsimp [Gu, Gn, ksNullCon4]
      ring
    simp_rw [hsplit_right]
    have hexp :
        (∑ μ : Fin 4, kerrSchildChristoffelFormula4 M p ρ γ μ *
          (ksTimeCon4 μ * Gu + ksUnitNormal4 p μ * Gn)) =
        (∑ μ : Fin 4, kerrSchildChristoffelFormula4 M p ρ γ μ * ksTimeCon4 μ) * Gu +
        (∑ μ : Fin 4, kerrSchildChristoffelFormula4 M p ρ γ μ * ksUnitNormal4 p μ) * Gn := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hexp]
    have hdot_u :
        (∑ μ : Fin 4, kerrSchildChristoffelFormula4 M p ρ γ μ * ksTimeCon4 μ) =
          (2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCon4 p ρ * ksNullCov4 p γ +
          (M / (ksRadius4 p) ^ 2) *
            (-ksUnitNormal4 p ρ * ksTimeCov4 γ + ksTimeCon4 ρ * ksUnitNormal4 p γ) := by
      have hPu := sum_ksAngProj4_mul_ksTimeCon4 p γ
      have htu := sum_ksTimeCov4_mul_ksTimeCon4
      have hnu : (∑ μ : Fin 4, ksUnitNormal4 p μ * ksTimeCon4 μ) = 0 := by
        simp_rw [mul_comm (ksUnitNormal4 p _)]; exact sum_ksTimeCon4_mul_ksUnitNormal4 p
      have h1 : ∀ μ : Fin 4,
          kerrSchildChristoffelFormula4 M p ρ γ μ * ksTimeCon4 μ =
            (-(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCon4 p ρ * ksNullCov4 p γ +
              (M / (ksRadius4 p) ^ 2) *
                (ksUnitNormal4 p ρ * ksTimeCov4 γ - ksTimeCon4 ρ * ksUnitNormal4 p γ)) *
              (ksTimeCov4 μ * ksTimeCon4 μ) +
            (-(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCon4 p ρ * ksNullCov4 p γ +
              (M / (ksRadius4 p) ^ 2) *
                (-ksTimeCon4 ρ * (ksTimeCov4 γ + ksUnitNormal4 p γ) -
                  ksNullCon4 p ρ * ksUnitNormal4 p γ)) *
              (ksUnitNormal4 p μ * ksTimeCon4 μ) +
            (2 * M / (ksRadius4 p) ^ 2 * ksNullCon4 p ρ) *
              (ksAngProj4 p γ μ * ksTimeCon4 μ) := by
        intro μ
        unfold kerrSchildChristoffelFormula4
        dsimp [ksNullCov4]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [htu, hnu, hPu]
      ring
    have hdot_n :
        (∑ μ : Fin 4, kerrSchildChristoffelFormula4 M p ρ γ μ * ksUnitNormal4 p μ) =
          -(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCon4 p ρ * ksNullCov4 p γ +
          (M / (ksRadius4 p) ^ 2) *
            (-ksTimeCon4 ρ * (ksTimeCov4 γ + ksUnitNormal4 p γ) -
              ksNullCon4 p ρ * ksUnitNormal4 p γ) := by
      have hPn := sum_ksAngProj4_mul_ksUnitNormal4 hp γ
      have htn := sum_ksTimeCov4_mul_ksUnitNormal4 p
      have hnn := sum_ksUnitNormal4_sq hp
      have h1 : ∀ μ : Fin 4,
          kerrSchildChristoffelFormula4 M p ρ γ μ * ksUnitNormal4 p μ =
            (-(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCon4 p ρ * ksNullCov4 p γ +
              (M / (ksRadius4 p) ^ 2) *
                (ksUnitNormal4 p ρ * ksTimeCov4 γ - ksTimeCon4 ρ * ksUnitNormal4 p γ)) *
              (ksTimeCov4 μ * ksUnitNormal4 p μ) +
            (-(2 * M ^ 2 / (ksRadius4 p) ^ 3) * ksNullCon4 p ρ * ksNullCov4 p γ +
              (M / (ksRadius4 p) ^ 2) *
                (-ksTimeCon4 ρ * (ksTimeCov4 γ + ksUnitNormal4 p γ) -
                  ksNullCon4 p ρ * ksUnitNormal4 p γ)) *
              ((ksUnitNormal4 p μ) ^ 2) +
            (2 * M / (ksRadius4 p) ^ 2 * ksNullCon4 p ρ) *
              (ksAngProj4 p γ μ * ksUnitNormal4 p μ) := by
        intro μ
        unfold kerrSchildChristoffelFormula4
        dsimp [ksNullCov4]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [htn, hnn, hPn]
      ring
    rw [hdot_u, hdot_n]
  rw [Finset.sum_sub_distrib, hcontract α β, hcontract β α]
  unfold kerrSchildChristoffelDeriv4 kerrSchildRiemannFormula4
    ksRadTimeBivectorMix4 ksRadTimeBivectorCov4 ksRadTimeMetric4
  simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4_decomp p σ α,
    minkowskiMetric4_decomp p σ β, kronecker4_decomp p ρ α, kronecker4_decomp p ρ β,
    ksTimeCon4_eq_neg ρ, ksNullCon4, ksNullCov4,
    ksAngProj4_symm p α ρ, ksAngProj4_symm p β ρ, ksAngProj4_symm p α σ,
    ksAngProj4_symm p β σ, ksAngProj4_symm p β α]
  field_simp [hr_ne]
  ring

/-- **Exact nonlinear 4D Einstein vacuum theorem (`Ric^{(4)} = 0`)** for the horizon-penetrating
Cartesian Kerr–Schild spacetime `kerrSchildMetric4 M` on `kerrSchildDomain4 = {r > 0}`. -/
theorem satisfiesEinsteinVacuum4_kerrSchildMetric4 {M : ℝ} (hM : 0 ≤ M) :
    SatisfiesEinsteinVacuum4 (kerrSchildMetric4 M) kerrSchildDomain4 where
  lorentzian := isLorentzianMetric4_kerrSchildMetric4 hM
  ricci_eq_zero p hp σ β := by
    unfold ricci4
    have hR : ∀ ρ : Fin 4,
        riemann4 (kerrSchildMetric4 M) p ρ σ ρ β = kerrSchildRiemannFormula4 M p ρ σ ρ β :=
      fun ρ => riemann4_kerrSchildMetric4 hp ρ σ ρ β
    simp_rw [hR]
    unfold kerrSchildRiemannFormula4
    rw [← Finset.mul_sum]
    suffices h0 :
        (∑ ρ : Fin 4,
          (-2 * ksRadTimeBivectorMix4 M p ρ σ * ksRadTimeBivectorCov4 p ρ β +
           3 * (ksAngProj4 p ρ ρ * ksAngProj4 p σ β - ksAngProj4 p ρ β * ksAngProj4 p σ ρ) -
           (if ρ = ρ then 1 else 0) * ksAngProj4 p σ β +
           (if ρ = β then 1 else 0) * ksAngProj4 p σ ρ +
           ksRadTimeMetric4 M p σ ρ * ksAngProj4 p ρ β -
           ksRadTimeMetric4 M p σ β * ksAngProj4 p ρ ρ)) = 0 by
      rw [h0, mul_zero]
    have htrP : (∑ ρ : Fin 4, ksAngProj4 p ρ ρ) = 2 := sum_ksAngProj4_diag hp
    have hPP : (∑ ρ : Fin 4, ksAngProj4 p ρ β * ksAngProj4 p σ ρ) = ksAngProj4 p σ β := by
      calc (∑ ρ : Fin 4, ksAngProj4 p ρ β * ksAngProj4 p σ ρ)
          = ∑ ρ : Fin 4, ksAngProj4 p σ ρ * ksAngProj4 p ρ β :=
            Finset.sum_congr rfl fun ρ _ => mul_comm _ _
        _ = ksAngProj4 p σ β := sum_ksAngProj4_mul_ksAngProj4 hp σ β
    have hQP : (∑ ρ : Fin 4, ksRadTimeMetric4 M p σ ρ * ksAngProj4 p ρ β) = 0 := by
      have h1 : ∀ ρ : Fin 4,
          ksRadTimeMetric4 M p σ ρ * ksAngProj4 p ρ β =
            (-ksTimeCov4 σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ) *
              (ksAngProj4 p β ρ * ksTimeCov4 ρ) +
            (ksUnitNormal4 p σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ) *
              (ksAngProj4 p β ρ * ksUnitNormal4 p ρ) := by
        intro ρ
        unfold ksRadTimeMetric4
        simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4_decomp p σ ρ, ksNullCov4,
          ksAngProj4_symm p ρ β]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_ksAngProj4_mul_ksTimeCov4 p β, sum_ksAngProj4_mul_ksUnitNormal4 hp β]
      ring
    have hAA : (∑ ρ : Fin 4, ksRadTimeBivectorMix4 M p ρ σ * ksRadTimeBivectorCov4 p ρ β) =
        -ksRadTimeMetric4 M p σ β := by
      have h1 : ∀ ρ : Fin 4,
          ksRadTimeBivectorMix4 M p ρ σ * ksRadTimeBivectorCov4 p ρ β =
            (ksUnitNormal4 p σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ) * ksUnitNormal4 p β *
              (ksTimeCov4 ρ * ksTimeCon4 ρ) +
            (ksTimeCov4 σ - (2 * M / ksRadius4 p) * ksNullCov4 p σ) * ksTimeCov4 β *
              ((ksUnitNormal4 p ρ) ^ 2) +
            ((ksUnitNormal4 p σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ) * ksTimeCov4 β -
              (ksTimeCov4 σ - (2 * M / ksRadius4 p) * ksNullCov4 p σ) * ksUnitNormal4 p β) *
              (ksTimeCov4 ρ * ksUnitNormal4 p ρ) := by
        intro ρ
        unfold ksRadTimeBivectorMix4 ksRadTimeBivectorCov4
        simp only [ksNullCon4, ksTimeCon4_eq_neg ρ]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_ksTimeCov4_mul_ksTimeCon4, sum_ksUnitNormal4_sq hp,
          sum_ksTimeCov4_mul_ksUnitNormal4 p]
      unfold ksRadTimeMetric4
      simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4_decomp p σ β, ksNullCov4]
      ring
    have hsplit :
        (∑ ρ : Fin 4,
          (-2 * ksRadTimeBivectorMix4 M p ρ σ * ksRadTimeBivectorCov4 p ρ β +
           3 * (ksAngProj4 p ρ ρ * ksAngProj4 p σ β - ksAngProj4 p ρ β * ksAngProj4 p σ ρ) -
           (if ρ = ρ then 1 else 0) * ksAngProj4 p σ β +
           (if ρ = β then 1 else 0) * ksAngProj4 p σ ρ +
           ksRadTimeMetric4 M p σ ρ * ksAngProj4 p ρ β -
           ksRadTimeMetric4 M p σ β * ksAngProj4 p ρ ρ)) =
        -2 * (∑ ρ : Fin 4, ksRadTimeBivectorMix4 M p ρ σ * ksRadTimeBivectorCov4 p ρ β) +
        3 * ((∑ ρ : Fin 4, ksAngProj4 p ρ ρ) * ksAngProj4 p σ β -
             (∑ ρ : Fin 4, ksAngProj4 p ρ β * ksAngProj4 p σ ρ)) -
        4 * ksAngProj4 p σ β +
        (∑ ρ : Fin 4, (if ρ = β then (1 : ℝ) else 0) * ksAngProj4 p σ ρ) +
        (∑ ρ : Fin 4, ksRadTimeMetric4 M p σ ρ * ksAngProj4 p ρ β) -
        ksRadTimeMetric4 M p σ β * (∑ ρ : Fin 4, ksAngProj4 p ρ ρ) := by
      simp only [Fin.sum_univ_four]
      norm_num
      ring
    rw [hsplit, hAA, htrP, hPP, hQP]
    have hdelta : (∑ ρ : Fin 4, (if ρ = β then (1 : ℝ) else 0) * ksAngProj4 p σ ρ) =
        ksAngProj4 p σ β := by simp
    rw [hdelta]
    ring

/-- Closed-form lowered `(0, 4)` Riemann tensor `R_{τσαβ}(p)` of `kerrSchildMetric4 M`. -/
lemma riemannLower4_kerrSchildMetric4 {M : ℝ} {p : SpacetimePt4}
    (hp : p ∈ kerrSchildDomain4) (τ σ α β : Fin 4) :
    riemannLower4 (kerrSchildMetric4 M) p τ σ α β =
      kerrSchildRiemannLowerFormula4 M p τ σ α β := by
  unfold riemannLower4
  simp_rw [riemann4_kerrSchildMetric4 hp, kerrSchildRiemannFormula4]
  have hgP : ∀ γ : Fin 4,
      (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * ksAngProj4 p ρ γ) = ksAngProj4 p τ γ := by
    intro γ
    have h1 : ∀ ρ : Fin 4,
        kerrSchildMetric4 M p τ ρ * ksAngProj4 p ρ γ =
          (-ksTimeCov4 τ + (2 * M / ksRadius4 p) * ksNullCov4 p τ) *
            (ksAngProj4 p γ ρ * ksTimeCov4 ρ) +
          (ksUnitNormal4 p τ + (2 * M / ksRadius4 p) * ksNullCov4 p τ) *
            (ksAngProj4 p γ ρ * ksUnitNormal4 p ρ) +
          ksAngProj4 p τ ρ * ksAngProj4 p ρ γ := by
      intro ρ
      simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4_decomp p τ ρ, ksNullCov4,
        ksAngProj4_symm p ρ γ]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ksAngProj4_mul_ksTimeCov4 p γ, sum_ksAngProj4_mul_ksUnitNormal4 hp γ,
        sum_ksAngProj4_mul_ksAngProj4 hp τ γ]
    ring
  have hgA :
      (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * ksRadTimeBivectorMix4 M p ρ σ) =
        ksRadTimeBivectorCov4 p τ σ := by
    have h1 : ∀ ρ : Fin 4,
        kerrSchildMetric4 M p τ ρ * ksRadTimeBivectorMix4 M p ρ σ =
          (-ksTimeCov4 τ + (2 * M / ksRadius4 p) * ksNullCov4 p τ) *
            (ksUnitNormal4 p σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ) *
              (ksTimeCov4 ρ * ksTimeCon4 ρ) +
          (ksUnitNormal4 p τ + (2 * M / ksRadius4 p) * ksNullCov4 p τ) *
            (-ksTimeCov4 σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ) *
              ((ksUnitNormal4 p ρ) ^ 2) +
          ((-ksTimeCov4 τ + (2 * M / ksRadius4 p) * ksNullCov4 p τ) *
              (-ksTimeCov4 σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ) -
            (ksUnitNormal4 p τ + (2 * M / ksRadius4 p) * ksNullCov4 p τ) *
              (ksUnitNormal4 p σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ)) *
            (ksTimeCov4 ρ * ksUnitNormal4 p ρ) +
          (ksUnitNormal4 p σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ) *
            (ksAngProj4 p τ ρ * ksTimeCon4 ρ) +
          (-ksTimeCov4 σ + (2 * M / ksRadius4 p) * ksNullCov4 p σ) *
            (ksAngProj4 p τ ρ * ksUnitNormal4 p ρ) := by
      intro ρ
      unfold ksRadTimeBivectorMix4
      simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4_decomp p τ ρ, ksNullCov4,
        ksNullCon4, ksTimeCon4_eq_neg ρ]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ksTimeCov4_mul_ksTimeCon4, sum_ksUnitNormal4_sq hp,
        sum_ksTimeCov4_mul_ksUnitNormal4 p, sum_ksAngProj4_mul_ksTimeCon4 p τ,
        sum_ksAngProj4_mul_ksUnitNormal4 hp τ]
    unfold ksRadTimeBivectorCov4
    dsimp [ksNullCov4]
    ring
  have hg_delta : ∀ γ : Fin 4,
      (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * (if ρ = γ then (1 : ℝ) else 0)) =
        ksRadTimeMetric4 M p τ γ + ksAngProj4 p τ γ := by
    intro γ; simp [ksRadTimeMetric4]
  have hpull :
      (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ *
        ((M / (ksRadius4 p) ^ 3) *
          (-2 * ksRadTimeBivectorMix4 M p ρ σ * ksRadTimeBivectorCov4 p α β +
           3 * (ksAngProj4 p ρ α * ksAngProj4 p σ β - ksAngProj4 p ρ β * ksAngProj4 p σ α) -
           (if ρ = α then 1 else 0) * ksAngProj4 p σ β +
           (if ρ = β then 1 else 0) * ksAngProj4 p σ α +
           ksRadTimeMetric4 M p σ α * ksAngProj4 p ρ β -
           ksRadTimeMetric4 M p σ β * ksAngProj4 p ρ α))) =
      (M / (ksRadius4 p) ^ 3) *
        (-2 * (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * ksRadTimeBivectorMix4 M p ρ σ) *
            ksRadTimeBivectorCov4 p α β +
         3 * ((∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * ksAngProj4 p ρ α) * ksAngProj4 p σ β -
              (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * ksAngProj4 p ρ β) * ksAngProj4 p σ α) -
         (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * (if ρ = α then 1 else 0)) * ksAngProj4 p σ β +
         (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * (if ρ = β then 1 else 0)) * ksAngProj4 p σ α +
         ksRadTimeMetric4 M p σ α * (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * ksAngProj4 p ρ β) -
         ksRadTimeMetric4 M p σ β * (∑ ρ : Fin 4, kerrSchildMetric4 M p τ ρ * ksAngProj4 p ρ α)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hpull, hgA, hgP α, hgP β, hg_delta α, hg_delta β]
  unfold kerrSchildRiemannLowerFormula4
  ring

private lemma inv_raise_ksAngProj4 {M : ℝ} {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4)
    (μ α : Fin 4) :
    (∑ μ' : Fin 4, kerrSchildInvMatrix4 M p μ μ' * ksAngProj4 p μ' α) = ksAngProj4 p μ α := by
  have h1 : ∀ μ' : Fin 4,
      kerrSchildInvMatrix4 M p μ μ' * ksAngProj4 p μ' α =
        (-ksTimeCov4 μ + (2 * M / ksRadius4 p) * ksNullCon4 p μ) *
          (ksAngProj4 p α μ' * ksTimeCov4 μ') +
        (ksUnitNormal4 p μ - (2 * M / ksRadius4 p) * ksNullCon4 p μ) *
          (ksAngProj4 p α μ' * ksUnitNormal4 p μ') +
        ksAngProj4 p μ μ' * ksAngProj4 p μ' α := by
    intro μ'
    simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4_decomp p μ μ', ksNullCon4,
      ksTimeCon4_eq_neg, ksAngProj4_symm p μ' α]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_ksAngProj4_mul_ksTimeCov4 p α, sum_ksAngProj4_mul_ksUnitNormal4 hp α,
      sum_ksAngProj4_mul_ksAngProj4 hp μ α]
  ring

private lemma inv_raise2_ksRadTimeBivectorCov4 {M : ℝ} {p : SpacetimePt4}
    (hp : p ∈ kerrSchildDomain4) (τ σ : Fin 4) :
    (∑ τ' : Fin 4, ∑ σ' : Fin 4,
      kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
        ksRadTimeBivectorCov4 p τ' σ') =
    ksRadTimeBivectorCon4 p τ σ := by
  have h1 : ∀ μ : Fin 4,
      (∑ μ' : Fin 4, kerrSchildInvMatrix4 M p μ μ' * ksTimeCov4 μ') =
        ksTimeCon4 μ + (2 * M / ksRadius4 p) * ksNullCon4 p μ := by
    intro μ
    have heq : ∀ μ' : Fin 4,
        kerrSchildInvMatrix4 M p μ μ' * ksTimeCov4 μ' =
          (-ksTimeCov4 μ + (2 * M / ksRadius4 p) * ksNullCon4 p μ) *
            (ksTimeCov4 μ' * ksTimeCov4 μ') +
          (ksUnitNormal4 p μ - (2 * M / ksRadius4 p) * ksNullCon4 p μ) *
            (ksTimeCov4 μ' * ksUnitNormal4 p μ') +
          ksAngProj4 p μ μ' * ksTimeCov4 μ' := by
      intro μ'
      simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4_decomp p μ μ',
        ksNullCon4, ksTimeCon4_eq_neg]
      ring
    simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ksTimeCov4_mul_ksTimeCov4, sum_ksTimeCov4_mul_ksUnitNormal4 p,
        sum_ksAngProj4_mul_ksTimeCov4 p μ, ksTimeCon4_eq_neg μ]
    ring
  have h2 : ∀ μ : Fin 4,
      (∑ μ' : Fin 4, kerrSchildInvMatrix4 M p μ μ' * ksUnitNormal4 p μ') =
        ksUnitNormal4 p μ - (2 * M / ksRadius4 p) * ksNullCon4 p μ := by
    intro μ
    have heq : ∀ μ' : Fin 4,
        kerrSchildInvMatrix4 M p μ μ' * ksUnitNormal4 p μ' =
          (-ksTimeCov4 μ + (2 * M / ksRadius4 p) * ksNullCon4 p μ) *
            (ksTimeCov4 μ' * ksUnitNormal4 p μ') +
          (ksUnitNormal4 p μ - (2 * M / ksRadius4 p) * ksNullCon4 p μ) *
            ((ksUnitNormal4 p μ') ^ 2) +
          ksAngProj4 p μ μ' * ksUnitNormal4 p μ' := by
      intro μ'
      simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4_decomp p μ μ',
        ksNullCon4, ksTimeCon4_eq_neg]
      ring
    simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ksTimeCov4_mul_ksUnitNormal4 p, sum_ksUnitNormal4_sq hp,
        sum_ksAngProj4_mul_ksUnitNormal4 hp μ]
    ring
  have hfact :
      (∑ τ' : Fin 4, ∑ σ' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
          ksRadTimeBivectorCov4 p τ' σ') =
      (∑ τ' : Fin 4, kerrSchildInvMatrix4 M p τ τ' * ksTimeCov4 τ') *
        (∑ σ' : Fin 4, kerrSchildInvMatrix4 M p σ σ' * ksUnitNormal4 p σ') -
      (∑ τ' : Fin 4, kerrSchildInvMatrix4 M p τ τ' * ksUnitNormal4 p τ') *
        (∑ σ' : Fin 4, kerrSchildInvMatrix4 M p σ σ' * ksTimeCov4 σ') := by
    unfold ksRadTimeBivectorCov4; simp only [Fin.sum_univ_four]; ring
  rw [hfact, h1 τ, h2 σ, h2 τ, h1 σ]
  unfold ksRadTimeBivectorCon4 ksNullCon4
  ring

private lemma inv_raise2_ksRadTimeMetric4 {M : ℝ} {p : SpacetimePt4}
    (hp : p ∈ kerrSchildDomain4) (τ α : Fin 4) :
    (∑ τ' : Fin 4, ∑ α' : Fin 4,
      kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p α α' *
        ksRadTimeMetric4 M p τ' α') =
    ksRadTimeInvMetric4 M p τ α := by
  have hdet : IsUnit (kerrSchildMetric4 M p).det := by
    rw [det_kerrSchildMetric4 hp]; norm_num
  have hinv_mul : ∀ μ ν : Fin 4,
      (∑ γ : Fin 4, kerrSchildInvMatrix4 M p μ γ * kerrSchildMetric4 M p γ ν) =
        if μ = ν then 1 else 0 := by
    intro μ ν
    rw [← inv_kerrSchildMetric4 hp]
    have := congrFun (congrFun (Matrix.nonsing_inv_mul (kerrSchildMetric4 M p) hdet) μ) ν
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hstep1 : ∀ τ' : Fin 4,
      (∑ α' : Fin 4, kerrSchildInvMatrix4 M p α α' * ksRadTimeMetric4 M p τ' α') =
        (if α = τ' then 1 else 0) - ksAngProj4 p α τ' := by
    intro τ'
    unfold ksRadTimeMetric4
    have hgsym : ∀ α' : Fin 4, kerrSchildMetric4 M p τ' α' = kerrSchildMetric4 M p α' τ' := by
      intro α'
      simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply]
      by_cases h : τ' = α'
      · subst h; ring
      · have h' : ¬(α' = τ') := fun h2 => h h2.symm
        simp [h, h', mul_comm, mul_left_comm]
    have : (∑ α' : Fin 4, kerrSchildInvMatrix4 M p α α' *
          (kerrSchildMetric4 M p τ' α' - ksAngProj4 p τ' α')) =
        (∑ α' : Fin 4, kerrSchildInvMatrix4 M p α α' * kerrSchildMetric4 M p α' τ') -
        (∑ α' : Fin 4, kerrSchildInvMatrix4 M p α α' * ksAngProj4 p α' τ') := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α' _ => by
        rw [hgsym α', ksAngProj4_symm p τ' α', mul_sub]
    rw [this, hinv_mul α τ', inv_raise_ksAngProj4 hp α τ']
  have houter :
      (∑ τ' : Fin 4, ∑ α' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p α α' *
          ksRadTimeMetric4 M p τ' α') =
      ∑ τ' : Fin 4, kerrSchildInvMatrix4 M p τ τ' *
        (∑ α' : Fin 4, kerrSchildInvMatrix4 M p α α' * ksRadTimeMetric4 M p τ' α') := by
    refine Finset.sum_congr rfl fun τ' _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ => by ring
  rw [houter]
  simp_rw [hstep1]
  have hfinal :
      (∑ τ' : Fin 4, kerrSchildInvMatrix4 M p τ τ' *
        ((if α = τ' then (1 : ℝ) else 0) - ksAngProj4 p α τ')) =
      (∑ τ' : Fin 4, kerrSchildInvMatrix4 M p τ τ' * (if α = τ' then (1 : ℝ) else 0)) -
      (∑ τ' : Fin 4, kerrSchildInvMatrix4 M p τ τ' * ksAngProj4 p τ' α) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ' _ => by rw [ksAngProj4_symm p α τ', mul_sub]
  rw [hfinal, inv_raise_ksAngProj4 hp τ α]
  simp [ksRadTimeInvMetric4]

private def ksT1Low4 (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  -2 * ksRadTimeBivectorCov4 p τ σ * ksRadTimeBivectorCov4 p α β

private def ksT2Low4 (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  2 * (ksAngProj4 p τ α * ksAngProj4 p σ β - ksAngProj4 p τ β * ksAngProj4 p σ α)

private def ksT3Low4 (M : ℝ) (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  -(ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β -
    ksRadTimeMetric4 M p τ β * ksAngProj4 p σ α -
    ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β +
    ksRadTimeMetric4 M p σ β * ksAngProj4 p τ α)

private def ksT1Up4 (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  -2 * ksRadTimeBivectorCon4 p τ σ * ksRadTimeBivectorCon4 p α β

private def ksT3Up4 (M : ℝ) (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  -(ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β -
    ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α -
    ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β +
    ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α)

private lemma sum4_const_mul (c : ℝ) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, c * f τ σ α β) =
      c * (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, f τ σ α β) := by
  simp only [← Finset.mul_sum]

private lemma sum4_add6 (f1 f2 f3 f4 f5 f6 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (f1 τ σ α β + f2 τ σ α β + f3 τ σ α β + f4 τ σ α β + f5 τ σ α β + f6 τ σ α β)) =
    (∑ τ, ∑ σ, ∑ α, ∑ β, f1 τ σ α β) + (∑ τ, ∑ σ, ∑ α, ∑ β, f2 τ σ α β) +
    (∑ τ, ∑ σ, ∑ α, ∑ β, f3 τ σ α β) + (∑ τ, ∑ σ, ∑ α, ∑ β, f4 τ σ α β) +
    (∑ τ, ∑ σ, ∑ α, ∑ β, f5 τ σ α β) + (∑ τ, ∑ σ, ∑ α, ∑ β, f6 τ σ α β) := by
  simp only [Finset.sum_add_distrib]

private lemma ks_raise_riemannLower4 {M : ℝ} {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    ∀ τ σ α β : Fin 4,
    (∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
      kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
        kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' *
        kerrSchildRiemannLowerFormula4 M p τ' σ' α' β') =
    (M / (ksRadius4 p) ^ 3) *
      (-2 * ksRadTimeBivectorCon4 p τ σ * ksRadTimeBivectorCon4 p α β +
       2 * (ksAngProj4 p τ α * ksAngProj4 p σ β - ksAngProj4 p τ β * ksAngProj4 p σ α) -
       (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β -
        ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α -
        ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β +
        ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α)) := by
  intro τ σ α β
  have hA_ts := inv_raise2_ksRadTimeBivectorCov4 (M := M) hp τ σ
  have hA_ab := inv_raise2_ksRadTimeBivectorCov4 (M := M) hp α β
  have hQ_ta := inv_raise2_ksRadTimeMetric4 (M := M) hp τ α
  have hQ_tb := inv_raise2_ksRadTimeMetric4 (M := M) hp τ β
  have hQ_sa := inv_raise2_ksRadTimeMetric4 (M := M) hp σ α
  have hQ_sb := inv_raise2_ksRadTimeMetric4 (M := M) hp σ β
  have hP2 : ∀ μ ν : Fin 4,
      (∑ μ' : Fin 4, ∑ ν' : Fin 4,
        kerrSchildInvMatrix4 M p μ μ' * kerrSchildInvMatrix4 M p ν ν' * ksAngProj4 p μ' ν') =
      ksAngProj4 p μ ν := by
    intro μ ν
    have h1 :
        (∑ μ' : Fin 4, ∑ ν' : Fin 4,
          kerrSchildInvMatrix4 M p μ μ' * kerrSchildInvMatrix4 M p ν ν' * ksAngProj4 p μ' ν') =
        ∑ μ' : Fin 4, kerrSchildInvMatrix4 M p μ μ' *
          (∑ ν' : Fin 4, kerrSchildInvMatrix4 M p ν ν' * ksAngProj4 p ν' μ') := by
      refine Finset.sum_congr rfl fun μ' _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν' _ => by rw [ksAngProj4_symm p μ' ν']; ring
    rw [h1]
    simp_rw [inv_raise_ksAngProj4 hp ν, ksAngProj4_symm p ν]
    exact inv_raise_ksAngProj4 hp μ ν
  unfold kerrSchildRiemannLowerFormula4
  have hpair : ∀ (F G : Fin 4 → Fin 4 → ℝ),
      (∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
          kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' *
          (F τ' σ' * G α' β')) =
      (∑ τ' : Fin 4, ∑ σ' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' * F τ' σ') *
      (∑ α' : Fin 4, ∑ β' : Fin 4,
        kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' * G α' β') := by
    intro F G
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' _ => by ring
  have hpair_ac : ∀ (F G : Fin 4 → Fin 4 → ℝ),
      (∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
          kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' *
          (F τ' α' * G σ' β')) =
      (∑ τ' : Fin 4, ∑ α' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p α α' * F τ' α') *
      (∑ σ' : Fin 4, ∑ β' : Fin 4,
        kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p β β' * G σ' β') := by
    intro F G
    trans (∑ τ' : Fin 4, ∑ α' : Fin 4, ∑ σ' : Fin 4, ∑ β' : Fin 4,
      kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p α α' *
        kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p β β' *
        (F τ' α' * G σ' β'))
    · refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun σ' _ =>
        Finset.sum_congr rfl fun β' _ => by ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β' _ => by ring
  have hpair_ad : ∀ (F G : Fin 4 → Fin 4 → ℝ),
      (∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
          kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' *
          (F τ' β' * G σ' α')) =
      (∑ τ' : Fin 4, ∑ β' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p β β' * F τ' β') *
      (∑ σ' : Fin 4, ∑ α' : Fin 4,
        kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p α α' * G σ' α') := by
    intro F G
    trans (∑ τ' : Fin 4, ∑ β' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4,
      kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p β β' *
        kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p α α' *
        (F τ' β' * G σ' α'))
    · refine Finset.sum_congr rfl fun τ' _ => ?_
      trans (∑ σ' : Fin 4, ∑ β' : Fin 4, ∑ α' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
          kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' *
          (F τ' β' * G σ' α'))
      · refine Finset.sum_congr rfl fun σ' _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun σ' _ =>
          Finset.sum_congr rfl fun α' _ => by ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α' _ => by ring
  have hdecomp :
      (∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
        kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
          kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' *
          ((M / (ksRadius4 p) ^ 3) *
            (-2 * ksRadTimeBivectorCov4 p τ' σ' * ksRadTimeBivectorCov4 p α' β' +
             2 * (ksAngProj4 p τ' α' * ksAngProj4 p σ' β' -
                  ksAngProj4 p τ' β' * ksAngProj4 p σ' α') -
             (ksRadTimeMetric4 M p τ' α' * ksAngProj4 p σ' β' -
              ksRadTimeMetric4 M p τ' β' * ksAngProj4 p σ' α' -
              ksRadTimeMetric4 M p σ' α' * ksAngProj4 p τ' β' +
              ksRadTimeMetric4 M p σ' β' * ksAngProj4 p τ' α')))) =
      (M / (ksRadius4 p) ^ 3) *
        (-2 * ((∑ τ' : Fin 4, ∑ σ' : Fin 4,
            kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
              ksRadTimeBivectorCov4 p τ' σ') *
          (∑ α' : Fin 4, ∑ β' : Fin 4,
            kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' *
              ksRadTimeBivectorCov4 p α' β')) +
         2 * ((∑ τ' : Fin 4, ∑ α' : Fin 4,
              kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p α α' *
                ksAngProj4 p τ' α') *
            (∑ σ' : Fin 4, ∑ β' : Fin 4,
              kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p β β' *
                ksAngProj4 p σ' β') -
           (∑ τ' : Fin 4, ∑ β' : Fin 4,
              kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p β β' *
                ksAngProj4 p τ' β') *
            (∑ σ' : Fin 4, ∑ α' : Fin 4,
              kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p α α' *
                ksAngProj4 p σ' α')) -
         ((∑ τ' : Fin 4, ∑ α' : Fin 4,
              kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p α α' *
                ksRadTimeMetric4 M p τ' α') *
            (∑ σ' : Fin 4, ∑ β' : Fin 4,
              kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p β β' *
                ksAngProj4 p σ' β') -
          (∑ τ' : Fin 4, ∑ β' : Fin 4,
              kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p β β' *
                ksRadTimeMetric4 M p τ' β') *
            (∑ σ' : Fin 4, ∑ α' : Fin 4,
              kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p α α' *
                ksAngProj4 p σ' α') -
          (∑ τ' : Fin 4, ∑ β' : Fin 4,
              kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p β β' *
                ksAngProj4 p τ' β') *
            (∑ σ' : Fin 4, ∑ α' : Fin 4,
              kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p α α' *
                ksRadTimeMetric4 M p σ' α') +
          (∑ τ' : Fin 4, ∑ α' : Fin 4,
              kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p α α' *
                ksAngProj4 p τ' α') *
            (∑ σ' : Fin 4, ∑ β' : Fin 4,
              kerrSchildInvMatrix4 M p σ σ' * kerrSchildInvMatrix4 M p β β' *
                ksRadTimeMetric4 M p σ' β'))) := by
    rw [← hpair (ksRadTimeBivectorCov4 p) (ksRadTimeBivectorCov4 p),
        ← hpair_ac (ksAngProj4 p) (ksAngProj4 p),
        ← hpair_ad (ksAngProj4 p) (ksAngProj4 p),
        ← hpair_ac (ksRadTimeMetric4 M p) (ksAngProj4 p),
        ← hpair_ad (ksRadTimeMetric4 M p) (ksAngProj4 p),
        ← hpair_ad (ksAngProj4 p) (ksRadTimeMetric4 M p),
        ← hpair_ac (ksAngProj4 p) (ksRadTimeMetric4 M p)]
    clear hpair hpair_ac hpair_ad
    simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun σ' _ =>
      Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => by ring
  rw [hdecomp, hA_ts, hA_ab, hP2 τ α, hP2 σ β, hP2 τ β, hP2 σ α,
      hQ_ta, hQ_tb, hQ_sa, hQ_sb]
  ring

private lemma ks_kretschmann_diag_sums4 {M : ℝ} {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      ksT1Low4 p τ σ α β * ksT1Up4 p τ σ α β) = 16 ∧
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      ksT2Low4 p τ σ α β * ksT2Low4 p τ σ α β) = 16 ∧
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      ksT3Low4 M p τ σ α β * ksT3Up4 M p τ σ α β) = 16 := by
  have hIP_AA :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ksRadTimeBivectorCov4 p μ ν * ksRadTimeBivectorCon4 p μ ν) = -2 := by
    have hn := ksUnitNormal4_123_sq hp
    have h0 : ksUnitNormal4 p 0 = 0 := by simp [ksUnitNormal4]
    simp only [Fin.sum_univ_four, ksRadTimeBivectorCov4, ksRadTimeBivectorCon4,
      ksTimeCov4, ksTimeCon4, h0]
    norm_num; linarith
  have hIP_PP :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p μ ν) = 2 := by
    trans (∑ μ : Fin 4, (∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p ν μ))
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        rw [ksAngProj4_symm p ν μ]
    · simp_rw [sum_ksAngProj4_mul_ksAngProj4 hp]; exact sum_ksAngProj4_diag hp
  have hIP_QQ :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ksRadTimeMetric4 M p μ ν * ksRadTimeInvMetric4 M p μ ν) = 2 := by
    have hdet : IsUnit (kerrSchildMetric4 M p).det := by
      rw [det_kerrSchildMetric4 hp]; norm_num
    have hmul : ∀ μ : Fin 4,
        (∑ ν : Fin 4, ksRadTimeMetric4 M p μ ν * ksRadTimeInvMetric4 M p μ ν) =
          1 - ksAngProj4 p μ μ := by
      intro μ
      unfold ksRadTimeMetric4 ksRadTimeInvMetric4
      have hInv_sym : ∀ ν : Fin 4, kerrSchildInvMatrix4 M p μ ν = kerrSchildInvMatrix4 M p ν μ := by
        intro ν
        simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply]
        by_cases h : μ = ν
        · subst h; ring
        · have h' : ¬(ν = μ) := fun h2 => h h2.symm
          simp [h, h', mul_comm, mul_left_comm]
      have hg_inv : (∑ ν : Fin 4, kerrSchildMetric4 M p μ ν * kerrSchildInvMatrix4 M p μ ν) = 1 := by
        simp_rw [hInv_sym, ← inv_kerrSchildMetric4 hp]
        have := congrFun (congrFun (Matrix.mul_nonsing_inv (kerrSchildMetric4 M p) hdet) μ) μ
        simpa [Matrix.mul_apply] using this
      have hgP : (∑ ν : Fin 4, kerrSchildMetric4 M p μ ν * ksAngProj4 p μ ν) = ksAngProj4 p μ μ := by
        have h1 : ∀ ν : Fin 4,
            kerrSchildMetric4 M p μ ν * ksAngProj4 p μ ν =
              (-ksTimeCov4 μ + (2 * M / ksRadius4 p) * ksNullCov4 p μ) *
                (ksAngProj4 p μ ν * ksTimeCov4 ν) +
              (ksUnitNormal4 p μ + (2 * M / ksRadius4 p) * ksNullCov4 p μ) *
                (ksAngProj4 p μ ν * ksUnitNormal4 p ν) +
              ksAngProj4 p μ ν * ksAngProj4 p ν μ := by
          intro ν
          simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4_decomp p μ ν,
            ksNullCov4, ksAngProj4_symm p ν μ]
          ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [sum_ksAngProj4_mul_ksTimeCov4 p μ, sum_ksAngProj4_mul_ksUnitNormal4 hp μ,
            sum_ksAngProj4_mul_ksAngProj4 hp μ μ]
        ring
      have hinvP :
          (∑ ν : Fin 4, kerrSchildInvMatrix4 M p μ ν * ksAngProj4 p μ ν) = ksAngProj4 p μ μ := by
        trans (∑ ν : Fin 4, kerrSchildInvMatrix4 M p μ ν * ksAngProj4 p ν μ)
        · refine Finset.sum_congr rfl fun ν _ => by rw [ksAngProj4_symm p μ ν]
        · exact inv_raise_ksAngProj4 hp μ μ
      have hPP : (∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p μ ν) = ksAngProj4 p μ μ := by
        trans (∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p ν μ)
        · refine Finset.sum_congr rfl fun ν _ => by rw [ksAngProj4_symm p μ ν]
        · exact sum_ksAngProj4_mul_ksAngProj4 hp μ μ
      have hexp :
          (∑ ν : Fin 4, (kerrSchildMetric4 M p μ ν - ksAngProj4 p μ ν) *
            (kerrSchildInvMatrix4 M p μ ν - ksAngProj4 p μ ν)) =
          (∑ ν : Fin 4, kerrSchildMetric4 M p μ ν * kerrSchildInvMatrix4 M p μ ν) -
          (∑ ν : Fin 4, kerrSchildMetric4 M p μ ν * ksAngProj4 p μ ν) -
          (∑ ν : Fin 4, kerrSchildInvMatrix4 M p μ ν * ksAngProj4 p μ ν) +
          (∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p μ ν) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hexp, hg_inv, hgP, hinvP, hPP]; ring
    simp_rw [hmul, Finset.sum_sub_distrib, sum_ksAngProj4_diag hp]
    simp; norm_num
  have hPA_cov : ∀ α β : Fin 4, (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeBivectorCov4 p μ β) = 0 := by
    intro α β
    have : (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeBivectorCov4 p μ β) =
        ksUnitNormal4 p β * (∑ μ : Fin 4, ksAngProj4 p α μ * ksTimeCov4 μ) -
        ksTimeCov4 β * (∑ μ : Fin 4, ksAngProj4 p α μ * ksUnitNormal4 p μ) := by
      unfold ksRadTimeBivectorCov4; simp only [Fin.sum_univ_four]; ring
    rw [this, sum_ksAngProj4_mul_ksTimeCov4 p α, sum_ksAngProj4_mul_ksUnitNormal4 hp α]; ring
  have hPA_con : ∀ α β : Fin 4, (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeBivectorCon4 p μ β) = 0 := by
    intro α β
    have : (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeBivectorCon4 p μ β) =
        ksUnitNormal4 p β * (∑ μ : Fin 4, ksAngProj4 p α μ * ksTimeCon4 μ) -
        ksTimeCon4 β * (∑ μ : Fin 4, ksAngProj4 p α μ * ksUnitNormal4 p μ) := by
      unfold ksRadTimeBivectorCon4; simp only [Fin.sum_univ_four]; ring
    rw [this, sum_ksAngProj4_mul_ksTimeCon4 p α, sum_ksAngProj4_mul_ksUnitNormal4 hp α]; ring
  have hPQ_cov : ∀ α β : Fin 4, (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeMetric4 M p μ β) = 0 := by
    intro α β
    have h1 : ∀ μ : Fin 4,
        ksAngProj4 p α μ * ksRadTimeMetric4 M p μ β =
          (-ksTimeCov4 β + (2 * M / ksRadius4 p) * ksNullCov4 p β) *
            (ksAngProj4 p α μ * ksTimeCov4 μ) +
          (ksUnitNormal4 p β + (2 * M / ksRadius4 p) * ksNullCov4 p β) *
            (ksAngProj4 p α μ * ksUnitNormal4 p μ) := by
      intro μ
      unfold ksRadTimeMetric4
      simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4_decomp p μ β, ksNullCov4]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ksAngProj4_mul_ksTimeCov4 p α, sum_ksAngProj4_mul_ksUnitNormal4 hp α]; ring
  have hPQ_con : ∀ α β : Fin 4, (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeInvMetric4 M p μ β) = 0 := by
    intro α β
    have h1 : ∀ μ : Fin 4,
        ksAngProj4 p α μ * ksRadTimeInvMetric4 M p μ β =
          (-ksTimeCov4 β + (2 * M / ksRadius4 p) * ksNullCon4 p β) *
            (ksAngProj4 p α μ * ksTimeCov4 μ) +
          (ksUnitNormal4 p β - (2 * M / ksRadius4 p) * ksNullCon4 p β) *
            (ksAngProj4 p α μ * ksUnitNormal4 p μ) := by
      intro μ
      unfold ksRadTimeInvMetric4
      simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4_decomp p μ β,
        ksNullCon4, ksTimeCon4_eq_neg]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ksAngProj4_mul_ksTimeCov4 p α, sum_ksAngProj4_mul_ksUnitNormal4 hp α]; ring
  have hQ_sym : ∀ μ ν : Fin 4, ksRadTimeMetric4 M p μ ν = ksRadTimeMetric4 M p ν μ := by
    intro μ ν
    unfold ksRadTimeMetric4
    rw [ksAngProj4_symm p μ ν]
    congr 1
    simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply]
    by_cases h : μ = ν
    · subst h; ring
    · have h' : ¬(ν = μ) := fun h2 => h h2.symm
      simp [h, h', mul_comm, mul_left_comm]
  have hQup_sym : ∀ μ ν : Fin 4, ksRadTimeInvMetric4 M p μ ν = ksRadTimeInvMetric4 M p ν μ := by
    intro μ ν
    unfold ksRadTimeInvMetric4
    rw [ksAngProj4_symm p μ ν]
    congr 1
    simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply]
    by_cases h : μ = ν
    · subst h; ring
    · have h' : ¬(ν = μ) := fun h2 => h h2.symm
      simp [h, h', mul_comm, mul_left_comm]
  have hA_skew : ∀ μ ν : Fin 4, ksRadTimeBivectorCov4 p μ ν = -ksRadTimeBivectorCov4 p ν μ := by
    intro μ ν; unfold ksRadTimeBivectorCov4; ring
  have hAup_skew : ∀ μ ν : Fin 4, ksRadTimeBivectorCon4 p μ ν = -ksRadTimeBivectorCon4 p ν μ := by
    intro μ ν; unfold ksRadTimeBivectorCon4; ring
  have h11 : (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (ksT1Low4 p) τ σ α β * (ksT1Up4 p) τ σ α β) = 16 := by
    have : (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (ksT1Low4 p) τ σ α β * (ksT1Up4 p) τ σ α β) =
      4 * ((∑ τ : Fin 4, ∑ σ : Fin 4, ksRadTimeBivectorCov4 p τ σ * ksRadTimeBivectorCon4 p τ σ) *
        (∑ α : Fin 4, ∑ β : Fin 4, ksRadTimeBivectorCov4 p α β * ksRadTimeBivectorCon4 p α β)) := by
      dsimp [ksT1Low4, ksT1Up4]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    rw [this, hIP_AA]; norm_num
  have h22 : (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (ksT2Low4 p) τ σ α β * (ksT2Low4 p) τ σ α β) = 16 := by
    have hdiag_sq :
        (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          ksAngProj4 p τ α * ksAngProj4 p σ β * (ksAngProj4 p τ α * ksAngProj4 p σ β)) = 4 := by
      trans ((∑ τ : Fin 4, ∑ α : Fin 4, ksAngProj4 p τ α * ksAngProj4 p τ α) *
             (∑ σ : Fin 4, ∑ β : Fin 4, ksAngProj4 p σ β * ksAngProj4 p σ β))
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      · rw [hIP_PP]; norm_num
    have hswap_sq :
        (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          ksAngProj4 p τ β * ksAngProj4 p σ α * (ksAngProj4 p τ β * ksAngProj4 p σ α)) = 4 := by
      trans (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4,
        ksAngProj4 p τ β * ksAngProj4 p σ α * (ksAngProj4 p τ β * ksAngProj4 p σ α))
      · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      · exact hdiag_sq
    have hcross_P :
        (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          ksAngProj4 p τ α * ksAngProj4 p σ β * (ksAngProj4 p τ β * ksAngProj4 p σ α)) = 2 := by
      have hstep :
          (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            ksAngProj4 p τ α * ksAngProj4 p σ β * (ksAngProj4 p τ β * ksAngProj4 p σ α)) =
          ∑ τ : Fin 4, ∑ σ : Fin 4,
            (∑ α : Fin 4, ksAngProj4 p τ α * ksAngProj4 p α σ) *
            (∑ β : Fin 4, ksAngProj4 p σ β * ksAngProj4 p β τ) := by
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by
          rw [ksAngProj4_symm p σ α, ksAngProj4_symm p τ β]; ring
      rw [hstep]
      refine Eq.trans ?_ hIP_PP
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      rw [sum_ksAngProj4_mul_ksAngProj4 hp τ σ, sum_ksAngProj4_mul_ksAngProj4 hp σ τ,
          ksAngProj4_symm p σ τ]
    have hexp :
        (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, (ksT2Low4 p) τ σ α β * (ksT2Low4 p) τ σ α β) =
        4 * (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              ksAngProj4 p τ α * ksAngProj4 p σ β * (ksAngProj4 p τ α * ksAngProj4 p σ β)) -
        8 * (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              ksAngProj4 p τ α * ksAngProj4 p σ β * (ksAngProj4 p τ β * ksAngProj4 p σ α)) +
        4 * (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              ksAngProj4 p τ β * ksAngProj4 p σ α * (ksAngProj4 p τ β * ksAngProj4 p σ α)) := by
      dsimp [ksT2Low4]
      trans (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (4 * (ksAngProj4 p τ α * ksAngProj4 p σ β * (ksAngProj4 p τ α * ksAngProj4 p σ β)) -
         8 * (ksAngProj4 p τ α * ksAngProj4 p σ β * (ksAngProj4 p τ β * ksAngProj4 p σ α)) +
         4 * (ksAngProj4 p τ β * ksAngProj4 p σ α * (ksAngProj4 p τ β * ksAngProj4 p σ α))))
      · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hdiag_sq, hcross_P, hswap_sq]; norm_num
  have h33 : (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (ksT3Low4 M p) τ σ α β * (ksT3Up4 M p) τ σ α β) = 16 := by
    have hinner_ab : ∀ τ σ : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4, (ksT3Low4 M p) τ σ α β * (ksT3Up4 M p) τ σ α β) =
          (∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p τ α) * ksAngProj4 p σ σ +
          (∑ β : Fin 4, ksRadTimeMetric4 M p τ β * ksRadTimeInvMetric4 M p τ β) * ksAngProj4 p σ σ +
          (∑ α : Fin 4, ksRadTimeMetric4 M p σ α * ksRadTimeInvMetric4 M p σ α) * ksAngProj4 p τ τ +
          (∑ β : Fin 4, ksRadTimeMetric4 M p σ β * ksRadTimeInvMetric4 M p σ β) * ksAngProj4 p τ τ -
          2 * (∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p σ α) * ksAngProj4 p τ σ -
          2 * (∑ β : Fin 4, ksRadTimeMetric4 M p τ β * ksRadTimeInvMetric4 M p σ β) * ksAngProj4 p τ σ := by
      intro τ σ
      have hPP_ss : (∑ m : Fin 4, ksAngProj4 p σ m * ksAngProj4 p σ m) = ksAngProj4 p σ σ := by
        trans (∑ m : Fin 4, ksAngProj4 p σ m * ksAngProj4 p m σ)
        · refine Finset.sum_congr rfl fun m _ => by rw [ksAngProj4_symm p m σ]
        · exact sum_ksAngProj4_mul_ksAngProj4 hp σ σ
      have hPP_tt : (∑ m : Fin 4, ksAngProj4 p τ m * ksAngProj4 p τ m) = ksAngProj4 p τ τ := by
        trans (∑ m : Fin 4, ksAngProj4 p τ m * ksAngProj4 p m τ)
        · refine Finset.sum_congr rfl fun m _ => by rw [ksAngProj4_symm p m τ]
        · exact sum_ksAngProj4_mul_ksAngProj4 hp τ τ
      have hPP_ts : (∑ m : Fin 4, ksAngProj4 p σ m * ksAngProj4 p τ m) = ksAngProj4 p τ σ := by
        trans (∑ m : Fin 4, ksAngProj4 p τ m * ksAngProj4 p m σ)
        · refine Finset.sum_congr rfl fun m _ => by rw [ksAngProj4_symm p m σ, mul_comm]
        · exact sum_ksAngProj4_mul_ksAngProj4 hp τ σ
      have hPP_st : (∑ m : Fin 4, ksAngProj4 p τ m * ksAngProj4 p σ m) = ksAngProj4 p τ σ := by
        rw [← hPP_ts]; refine Finset.sum_congr rfl fun m _ => mul_comm _ _
      have hprod : ∀ (A1 B1 A2 B2 : Fin 4 → ℝ),
          (∑ α : Fin 4, ∑ β : Fin 4, (A1 α * B1 β) * (A2 α * B2 β)) =
            (∑ α : Fin 4, A1 α * A2 α) * (∑ β : Fin 4, B1 β * B2 β) := by
        intro A1 B1 A2 B2
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => by ring
      dsimp [ksT3Low4, ksT3Up4]
      have hrew : ∀ α β : Fin 4,
          -(ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β -
            ksRadTimeMetric4 M p τ β * ksAngProj4 p σ α -
            ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β +
            ksRadTimeMetric4 M p σ β * ksAngProj4 p τ α) *
          -(ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β -
            ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α -
            ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β +
            ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α) =
          (ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β) * (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β) -
          (ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β) * (ksAngProj4 p σ α * ksRadTimeInvMetric4 M p τ β) -
          (ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β) * (ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β) +
          (ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β) * (ksAngProj4 p τ α * ksRadTimeInvMetric4 M p σ β) -
          (ksAngProj4 p σ α * ksRadTimeMetric4 M p τ β) * (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β) +
          (ksAngProj4 p σ α * ksRadTimeMetric4 M p τ β) * (ksAngProj4 p σ α * ksRadTimeInvMetric4 M p τ β) +
          (ksAngProj4 p σ α * ksRadTimeMetric4 M p τ β) * (ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β) -
          (ksAngProj4 p σ α * ksRadTimeMetric4 M p τ β) * (ksAngProj4 p τ α * ksRadTimeInvMetric4 M p σ β) -
          (ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β) * (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β) +
          (ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β) * (ksAngProj4 p σ α * ksRadTimeInvMetric4 M p τ β) +
          (ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β) * (ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β) -
          (ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β) * (ksAngProj4 p τ α * ksRadTimeInvMetric4 M p σ β) +
          (ksAngProj4 p τ α * ksRadTimeMetric4 M p σ β) * (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β) -
          (ksAngProj4 p τ α * ksRadTimeMetric4 M p σ β) * (ksAngProj4 p σ α * ksRadTimeInvMetric4 M p τ β) -
          (ksAngProj4 p τ α * ksRadTimeMetric4 M p σ β) * (ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β) +
          (ksAngProj4 p τ α * ksRadTimeMetric4 M p σ β) * (ksAngProj4 p τ α * ksRadTimeInvMetric4 M p σ β) := by
        intro α β; ring
      simp_rw [hrew]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod]
      have hz1 : (∑ x : Fin 4, ksRadTimeMetric4 M p τ x * ksAngProj4 p σ x) = 0 := by
        trans (∑ x : Fin 4, ksAngProj4 p σ x * ksRadTimeMetric4 M p x τ)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQ_sym τ x, mul_comm]
        · exact hPQ_cov σ τ
      have hz2 : (∑ x : Fin 4, ksRadTimeMetric4 M p τ x * ksAngProj4 p τ x) = 0 := by
        trans (∑ x : Fin 4, ksAngProj4 p τ x * ksRadTimeMetric4 M p x τ)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQ_sym τ x, mul_comm]
        · exact hPQ_cov τ τ
      have hz3 : (∑ x : Fin 4, ksRadTimeMetric4 M p σ x * ksAngProj4 p σ x) = 0 := by
        trans (∑ x : Fin 4, ksAngProj4 p σ x * ksRadTimeMetric4 M p x σ)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQ_sym σ x, mul_comm]
        · exact hPQ_cov σ σ
      have hz4 : (∑ x : Fin 4, ksRadTimeMetric4 M p σ x * ksAngProj4 p τ x) = 0 := by
        trans (∑ x : Fin 4, ksAngProj4 p τ x * ksRadTimeMetric4 M p x σ)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQ_sym σ x, mul_comm]
        · exact hPQ_cov τ σ
      have hz5 : (∑ x : Fin 4, ksAngProj4 p σ x * ksRadTimeInvMetric4 M p τ x) = 0 := by
        trans (∑ x : Fin 4, ksAngProj4 p σ x * ksRadTimeInvMetric4 M p x τ)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQup_sym τ x]
        · exact hPQ_con σ τ
      have hz6 : (∑ x : Fin 4, ksAngProj4 p σ x * ksRadTimeInvMetric4 M p σ x) = 0 := by
        trans (∑ x : Fin 4, ksAngProj4 p σ x * ksRadTimeInvMetric4 M p x σ)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQup_sym σ x]
        · exact hPQ_con σ σ
      have hz7 : (∑ x : Fin 4, ksAngProj4 p τ x * ksRadTimeInvMetric4 M p τ x) = 0 := by
        trans (∑ x : Fin 4, ksAngProj4 p τ x * ksRadTimeInvMetric4 M p x τ)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQup_sym τ x]
        · exact hPQ_con τ τ
      have hz8 : (∑ x : Fin 4, ksAngProj4 p τ x * ksRadTimeInvMetric4 M p σ x) = 0 := by
        trans (∑ x : Fin 4, ksAngProj4 p τ x * ksRadTimeInvMetric4 M p x σ)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQup_sym σ x]
        · exact hPQ_con τ σ
      have hsym_ts :
          (∑ x : Fin 4, ksRadTimeMetric4 M p σ x * ksRadTimeInvMetric4 M p τ x) =
          (∑ x : Fin 4, ksRadTimeMetric4 M p τ x * ksRadTimeInvMetric4 M p σ x) := by
        have hdet : IsUnit (kerrSchildMetric4 M p).det := by
          rw [det_kerrSchildMetric4 hp]; norm_num
        have hQQ_entry : ∀ u v : Fin 4,
            (∑ x : Fin 4, ksRadTimeMetric4 M p u x * ksRadTimeInvMetric4 M p v x) =
              (if u = v then 1 else 0) - ksAngProj4 p u v := by
          intro u v
          unfold ksRadTimeMetric4 ksRadTimeInvMetric4
          have hg_i : (∑ x : Fin 4, kerrSchildMetric4 M p u x * kerrSchildInvMatrix4 M p v x) =
              if u = v then 1 else 0 := by
            have hIs : ∀ x : Fin 4, kerrSchildInvMatrix4 M p v x = (kerrSchildMetric4 M p)⁻¹ x v := by
              intro x; rw [inv_kerrSchildMetric4 hp]
              simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply]
              by_cases h : v = x
              · subst h; ring
              · have h' : ¬(x = v) := fun h2 => h h2.symm
                simp [h, h', mul_comm, mul_left_comm]
            simp_rw [hIs]
            have := congrFun (congrFun (Matrix.mul_nonsing_inv (kerrSchildMetric4 M p) hdet) u) v
            simpa [Matrix.mul_apply, Matrix.one_apply] using this
          have hgP_uv : (∑ x : Fin 4, kerrSchildMetric4 M p u x * ksAngProj4 p v x) =
              ksAngProj4 p u v := by
            trans (∑ x : Fin 4, ksAngProj4 p v x * (ksRadTimeMetric4 M p x u + ksAngProj4 p x u))
            · refine Finset.sum_congr rfl fun x _ => by
                unfold ksRadTimeMetric4; rw [ksAngProj4_symm p x u]
                have hgs : kerrSchildMetric4 M p u x = kerrSchildMetric4 M p x u := by
                  have := hQ_sym u x; unfold ksRadTimeMetric4 at this
                  linarith [ksAngProj4_symm p u x]
                rw [hgs]; ring
            · simp only [mul_add, Finset.sum_add_distrib, hPQ_cov v u, zero_add,
                sum_ksAngProj4_mul_ksAngProj4 hp v u, ksAngProj4_symm p v u]
          have hiP_uv : (∑ x : Fin 4, ksAngProj4 p u x * kerrSchildInvMatrix4 M p v x) =
              ksAngProj4 p u v := by
            trans (∑ x : Fin 4, ksAngProj4 p u x * (ksRadTimeInvMetric4 M p x v + ksAngProj4 p x v))
            · refine Finset.sum_congr rfl fun x _ => by
                unfold ksRadTimeInvMetric4; rw [ksAngProj4_symm p x v]
                have his : kerrSchildInvMatrix4 M p v x = kerrSchildInvMatrix4 M p x v := by
                  have := hQup_sym v x; unfold ksRadTimeInvMetric4 at this
                  linarith [ksAngProj4_symm p v x]
                rw [his]; ring
            · simp only [mul_add, Finset.sum_add_distrib, hPQ_con u v, zero_add,
                sum_ksAngProj4_mul_ksAngProj4 hp u v]
          have hPP_uv : (∑ x : Fin 4, ksAngProj4 p u x * ksAngProj4 p v x) = ksAngProj4 p u v := by
            trans (∑ x : Fin 4, ksAngProj4 p u x * ksAngProj4 p x v)
            · refine Finset.sum_congr rfl fun x _ => by rw [ksAngProj4_symm p v x]
            · exact sum_ksAngProj4_mul_ksAngProj4 hp u v
          have hexp :
              (∑ x : Fin 4, (kerrSchildMetric4 M p u x - ksAngProj4 p u x) *
                (kerrSchildInvMatrix4 M p v x - ksAngProj4 p v x)) =
              (∑ x : Fin 4, kerrSchildMetric4 M p u x * kerrSchildInvMatrix4 M p v x) -
              (∑ x : Fin 4, kerrSchildMetric4 M p u x * ksAngProj4 p v x) -
              (∑ x : Fin 4, ksAngProj4 p u x * kerrSchildInvMatrix4 M p v x) +
              (∑ x : Fin 4, ksAngProj4 p u x * ksAngProj4 p v x) := by
            simp only [Fin.sum_univ_four]; ring
          rw [hexp, hg_i, hgP_uv, hiP_uv, hPP_uv]; ring
        rw [hQQ_entry σ τ, hQQ_entry τ σ, ksAngProj4_symm p σ τ]
        by_cases h : σ = τ
        · subst h; ring
        · have h' : ¬(τ = σ) := fun h2 => h h2.symm
          simp [h, h']
      rw [hPP_ss, hPP_tt, hPP_ts, hPP_st, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hsym_ts]
      ring
    simp_rw [hinner_ab]
    have hQQ_P_zero :
        (∑ τ : Fin 4, ∑ σ : Fin 4,
          (∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p σ α) *
            ksAngProj4 p τ σ) = 0 := by
      have hswap :
          (∑ τ : Fin 4, ∑ σ : Fin 4,
            (∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p σ α) *
              ksAngProj4 p τ σ) =
          ∑ τ : Fin 4, ∑ α : Fin 4, ksRadTimeMetric4 M p τ α *
            (∑ σ : Fin 4, ksAngProj4 p τ σ * ksRadTimeInvMetric4 M p σ α) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        trans (∑ σ : Fin 4, ∑ α : Fin 4,
          ksRadTimeMetric4 M p τ α * (ksAngProj4 p τ σ * ksRadTimeInvMetric4 M p σ α))
        · refine Finset.sum_congr rfl fun σ _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
      rw [hswap]
      simp_rw [hPQ_con, mul_zero, Finset.sum_const_zero]
    have hdiag_sum1 :
        (∑ τ : Fin 4, ∑ σ : Fin 4,
          (∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p τ α) *
            ksAngProj4 p σ σ) = 4 := by
      have : (∑ τ : Fin 4, ∑ σ : Fin 4,
          (∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p τ α) *
            ksAngProj4 p σ σ) =
        (∑ τ : Fin 4, ∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p τ α) *
          (∑ σ : Fin 4, ksAngProj4 p σ σ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => by rw [Finset.mul_sum]
      rw [this, hIP_QQ, sum_ksAngProj4_diag hp]; norm_num
    have hdiag_sum2 :
        (∑ τ : Fin 4, ∑ σ : Fin 4,
          (∑ α : Fin 4, ksRadTimeMetric4 M p σ α * ksRadTimeInvMetric4 M p σ α) *
            ksAngProj4 p τ τ) = 4 := by
      rw [Finset.sum_comm]; exact hdiag_sum1
    have hlin_ts :
        (∑ τ : Fin 4, ∑ σ : Fin 4,
          ((∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p τ α) * ksAngProj4 p σ σ +
           (∑ β : Fin 4, ksRadTimeMetric4 M p τ β * ksRadTimeInvMetric4 M p τ β) * ksAngProj4 p σ σ +
           (∑ α : Fin 4, ksRadTimeMetric4 M p σ α * ksRadTimeInvMetric4 M p σ α) * ksAngProj4 p τ τ +
           (∑ β : Fin 4, ksRadTimeMetric4 M p σ β * ksRadTimeInvMetric4 M p σ β) * ksAngProj4 p τ τ -
           2 * (∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p σ α) * ksAngProj4 p τ σ -
           2 * (∑ β : Fin 4, ksRadTimeMetric4 M p τ β * ksRadTimeInvMetric4 M p σ β) * ksAngProj4 p τ σ)) =
        2 * (∑ τ : Fin 4, ∑ σ : Fin 4,
              (∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p τ α) * ksAngProj4 p σ σ) +
        2 * (∑ τ : Fin 4, ∑ σ : Fin 4,
              (∑ α : Fin 4, ksRadTimeMetric4 M p σ α * ksRadTimeInvMetric4 M p σ α) * ksAngProj4 p τ τ) -
        4 * (∑ τ : Fin 4, ∑ σ : Fin 4,
              (∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p σ α) * ksAngProj4 p τ σ) := by
      trans (∑ τ : Fin 4, ∑ σ : Fin 4,
        (2 * ((∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p τ α) * ksAngProj4 p σ σ) +
         2 * ((∑ α : Fin 4, ksRadTimeMetric4 M p σ α * ksRadTimeInvMetric4 M p σ α) * ksAngProj4 p τ τ) -
         4 * ((∑ α : Fin 4, ksRadTimeMetric4 M p τ α * ksRadTimeInvMetric4 M p σ α) * ksAngProj4 p τ σ)))
      · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => by ring
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlin_ts, hdiag_sum1, hdiag_sum2, hQQ_P_zero]; norm_num
  exact ⟨h11, h22, h33⟩

private lemma ks_kretschmann_cross_sums4 {M : ℝ} {p : SpacetimePt4} (hp : p ∈ kerrSchildDomain4) :
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (ksT1Low4 p τ σ α β * ksT2Low4 p τ σ α β + ksT2Low4 p τ σ α β * ksT1Up4 p τ σ α β)) = 0 ∧
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (ksT1Low4 p τ σ α β * ksT3Up4 M p τ σ α β + ksT3Low4 M p τ σ α β * ksT1Up4 p τ σ α β)) = 0 ∧
    (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (ksT2Low4 p τ σ α β * ksT3Up4 M p τ σ α β + ksT3Low4 M p τ σ α β * ksT2Low4 p τ σ α β)) = 0 := by
  have hIP_AA :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ksRadTimeBivectorCov4 p μ ν * ksRadTimeBivectorCon4 p μ ν) = -2 := by
    have hn := ksUnitNormal4_123_sq hp
    have h0 : ksUnitNormal4 p 0 = 0 := by simp [ksUnitNormal4]
    simp only [Fin.sum_univ_four, ksRadTimeBivectorCov4, ksRadTimeBivectorCon4,
      ksTimeCov4, ksTimeCon4, h0]
    norm_num; linarith
  have hIP_PP :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p μ ν) = 2 := by
    trans (∑ μ : Fin 4, (∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p ν μ))
    · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        rw [ksAngProj4_symm p ν μ]
    · simp_rw [sum_ksAngProj4_mul_ksAngProj4 hp]; exact sum_ksAngProj4_diag hp
  have hIP_QQ :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ksRadTimeMetric4 M p μ ν * ksRadTimeInvMetric4 M p μ ν) = 2 := by
    have hdet : IsUnit (kerrSchildMetric4 M p).det := by
      rw [det_kerrSchildMetric4 hp]; norm_num
    have hmul : ∀ μ : Fin 4,
        (∑ ν : Fin 4, ksRadTimeMetric4 M p μ ν * ksRadTimeInvMetric4 M p μ ν) =
          1 - ksAngProj4 p μ μ := by
      intro μ
      unfold ksRadTimeMetric4 ksRadTimeInvMetric4
      have hInv_sym : ∀ ν : Fin 4, kerrSchildInvMatrix4 M p μ ν = kerrSchildInvMatrix4 M p ν μ := by
        intro ν
        simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply]
        by_cases h : μ = ν
        · subst h; ring
        · have h' : ¬(ν = μ) := fun h2 => h h2.symm
          simp [h, h', mul_comm, mul_left_comm]
      have hg_inv : (∑ ν : Fin 4, kerrSchildMetric4 M p μ ν * kerrSchildInvMatrix4 M p μ ν) = 1 := by
        simp_rw [hInv_sym, ← inv_kerrSchildMetric4 hp]
        have := congrFun (congrFun (Matrix.mul_nonsing_inv (kerrSchildMetric4 M p) hdet) μ) μ
        simpa [Matrix.mul_apply] using this
      have hgP : (∑ ν : Fin 4, kerrSchildMetric4 M p μ ν * ksAngProj4 p μ ν) = ksAngProj4 p μ μ := by
        have h1 : ∀ ν : Fin 4,
            kerrSchildMetric4 M p μ ν * ksAngProj4 p μ ν =
              (-ksTimeCov4 μ + (2 * M / ksRadius4 p) * ksNullCov4 p μ) *
                (ksAngProj4 p μ ν * ksTimeCov4 ν) +
              (ksUnitNormal4 p μ + (2 * M / ksRadius4 p) * ksNullCov4 p μ) *
                (ksAngProj4 p μ ν * ksUnitNormal4 p ν) +
              ksAngProj4 p μ ν * ksAngProj4 p ν μ := by
          intro ν
          simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4_decomp p μ ν,
            ksNullCov4, ksAngProj4_symm p ν μ]
          ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [sum_ksAngProj4_mul_ksTimeCov4 p μ, sum_ksAngProj4_mul_ksUnitNormal4 hp μ,
            sum_ksAngProj4_mul_ksAngProj4 hp μ μ]
        ring
      have hinvP :
          (∑ ν : Fin 4, kerrSchildInvMatrix4 M p μ ν * ksAngProj4 p μ ν) = ksAngProj4 p μ μ := by
        trans (∑ ν : Fin 4, kerrSchildInvMatrix4 M p μ ν * ksAngProj4 p ν μ)
        · refine Finset.sum_congr rfl fun ν _ => by rw [ksAngProj4_symm p μ ν]
        · exact inv_raise_ksAngProj4 hp μ μ
      have hPP : (∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p μ ν) = ksAngProj4 p μ μ := by
        trans (∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p ν μ)
        · refine Finset.sum_congr rfl fun ν _ => by rw [ksAngProj4_symm p μ ν]
        · exact sum_ksAngProj4_mul_ksAngProj4 hp μ μ
      have hexp :
          (∑ ν : Fin 4, (kerrSchildMetric4 M p μ ν - ksAngProj4 p μ ν) *
            (kerrSchildInvMatrix4 M p μ ν - ksAngProj4 p μ ν)) =
          (∑ ν : Fin 4, kerrSchildMetric4 M p μ ν * kerrSchildInvMatrix4 M p μ ν) -
          (∑ ν : Fin 4, kerrSchildMetric4 M p μ ν * ksAngProj4 p μ ν) -
          (∑ ν : Fin 4, kerrSchildInvMatrix4 M p μ ν * ksAngProj4 p μ ν) +
          (∑ ν : Fin 4, ksAngProj4 p μ ν * ksAngProj4 p μ ν) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hexp, hg_inv, hgP, hinvP, hPP]; ring
    simp_rw [hmul, Finset.sum_sub_distrib, sum_ksAngProj4_diag hp]
    simp; norm_num
  have hPA_cov : ∀ α β : Fin 4, (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeBivectorCov4 p μ β) = 0 := by
    intro α β
    have : (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeBivectorCov4 p μ β) =
        ksUnitNormal4 p β * (∑ μ : Fin 4, ksAngProj4 p α μ * ksTimeCov4 μ) -
        ksTimeCov4 β * (∑ μ : Fin 4, ksAngProj4 p α μ * ksUnitNormal4 p μ) := by
      unfold ksRadTimeBivectorCov4; simp only [Fin.sum_univ_four]; ring
    rw [this, sum_ksAngProj4_mul_ksTimeCov4 p α, sum_ksAngProj4_mul_ksUnitNormal4 hp α]; ring
  have hPA_con : ∀ α β : Fin 4, (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeBivectorCon4 p μ β) = 0 := by
    intro α β
    have : (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeBivectorCon4 p μ β) =
        ksUnitNormal4 p β * (∑ μ : Fin 4, ksAngProj4 p α μ * ksTimeCon4 μ) -
        ksTimeCon4 β * (∑ μ : Fin 4, ksAngProj4 p α μ * ksUnitNormal4 p μ) := by
      unfold ksRadTimeBivectorCon4; simp only [Fin.sum_univ_four]; ring
    rw [this, sum_ksAngProj4_mul_ksTimeCon4 p α, sum_ksAngProj4_mul_ksUnitNormal4 hp α]; ring
  have hPQ_cov : ∀ α β : Fin 4, (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeMetric4 M p μ β) = 0 := by
    intro α β
    have h1 : ∀ μ : Fin 4,
        ksAngProj4 p α μ * ksRadTimeMetric4 M p μ β =
          (-ksTimeCov4 β + (2 * M / ksRadius4 p) * ksNullCov4 p β) *
            (ksAngProj4 p α μ * ksTimeCov4 μ) +
          (ksUnitNormal4 p β + (2 * M / ksRadius4 p) * ksNullCov4 p β) *
            (ksAngProj4 p α μ * ksUnitNormal4 p μ) := by
      intro μ
      unfold ksRadTimeMetric4
      simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4_decomp p μ β, ksNullCov4]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ksAngProj4_mul_ksTimeCov4 p α, sum_ksAngProj4_mul_ksUnitNormal4 hp α]; ring
  have hPQ_con : ∀ α β : Fin 4, (∑ μ : Fin 4, ksAngProj4 p α μ * ksRadTimeInvMetric4 M p μ β) = 0 := by
    intro α β
    have h1 : ∀ μ : Fin 4,
        ksAngProj4 p α μ * ksRadTimeInvMetric4 M p μ β =
          (-ksTimeCov4 β + (2 * M / ksRadius4 p) * ksNullCon4 p β) *
            (ksAngProj4 p α μ * ksTimeCov4 μ) +
          (ksUnitNormal4 p β - (2 * M / ksRadius4 p) * ksNullCon4 p β) *
            (ksAngProj4 p α μ * ksUnitNormal4 p μ) := by
      intro μ
      unfold ksRadTimeInvMetric4
      simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4_decomp p μ β,
        ksNullCon4, ksTimeCon4_eq_neg]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_ksAngProj4_mul_ksTimeCov4 p α, sum_ksAngProj4_mul_ksUnitNormal4 hp α]; ring
  have hQ_sym : ∀ μ ν : Fin 4, ksRadTimeMetric4 M p μ ν = ksRadTimeMetric4 M p ν μ := by
    intro μ ν
    unfold ksRadTimeMetric4
    rw [ksAngProj4_symm p μ ν]
    congr 1
    simp only [kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply]
    by_cases h : μ = ν
    · subst h; ring
    · have h' : ¬(ν = μ) := fun h2 => h h2.symm
      simp [h, h', mul_comm, mul_left_comm]
  have hQup_sym : ∀ μ ν : Fin 4, ksRadTimeInvMetric4 M p μ ν = ksRadTimeInvMetric4 M p ν μ := by
    intro μ ν
    unfold ksRadTimeInvMetric4
    rw [ksAngProj4_symm p μ ν]
    congr 1
    simp only [kerrSchildInvMatrix4, Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply]
    by_cases h : μ = ν
    · subst h; ring
    · have h' : ¬(ν = μ) := fun h2 => h h2.symm
      simp [h, h', mul_comm, mul_left_comm]
  have hA_skew : ∀ μ ν : Fin 4, ksRadTimeBivectorCov4 p μ ν = -ksRadTimeBivectorCov4 p ν μ := by
    intro μ ν; unfold ksRadTimeBivectorCov4; ring
  have hAup_skew : ∀ μ ν : Fin 4, ksRadTimeBivectorCon4 p μ ν = -ksRadTimeBivectorCon4 p ν μ := by
    intro μ ν; unfold ksRadTimeBivectorCon4; ring
  have h12 : (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      ((ksT1Low4 p) τ σ α β * (ksT2Low4 p) τ σ α β + (ksT2Low4 p) τ σ α β * (ksT1Up4 p) τ σ α β)) = 0 := by
    have hinner : ∀ τ σ : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          ((ksT1Low4 p) τ σ α β * (ksT2Low4 p) τ σ α β + (ksT2Low4 p) τ σ α β * (ksT1Up4 p) τ σ α β)) = 0 := by
      intro τ σ
      dsimp [ksT1Low4, ksT1Up4, ksT2Low4]
      have hcov1 : (∑ α : Fin 4, ∑ β : Fin 4,
          ksRadTimeBivectorCov4 p α β * (ksAngProj4 p τ α * ksAngProj4 p σ β)) = 0 := by
        have : (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCov4 p α β * (ksAngProj4 p τ α * ksAngProj4 p σ β)) =
          ∑ β : Fin 4, ksAngProj4 p σ β *
            (∑ α : Fin 4, ksAngProj4 p τ α * ksRadTimeBivectorCov4 p α β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
        rw [this]; simp [hPA_cov]
      have hcov2 : (∑ α : Fin 4, ∑ β : Fin 4,
          ksRadTimeBivectorCov4 p α β * (ksAngProj4 p τ β * ksAngProj4 p σ α)) = 0 := by
        have : (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCov4 p α β * (ksAngProj4 p τ β * ksAngProj4 p σ α)) =
          ∑ β : Fin 4, ksAngProj4 p τ β *
            (∑ α : Fin 4, ksAngProj4 p σ α * ksRadTimeBivectorCov4 p α β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
        rw [this]; simp [hPA_cov]
      have hcon1 : (∑ α : Fin 4, ∑ β : Fin 4,
          ksRadTimeBivectorCon4 p α β * (ksAngProj4 p τ α * ksAngProj4 p σ β)) = 0 := by
        have : (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCon4 p α β * (ksAngProj4 p τ α * ksAngProj4 p σ β)) =
          ∑ β : Fin 4, ksAngProj4 p σ β *
            (∑ α : Fin 4, ksAngProj4 p τ α * ksRadTimeBivectorCon4 p α β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
        rw [this]; simp [hPA_con]
      have hcon2 : (∑ α : Fin 4, ∑ β : Fin 4,
          ksRadTimeBivectorCon4 p α β * (ksAngProj4 p τ β * ksAngProj4 p σ α)) = 0 := by
        have : (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCon4 p α β * (ksAngProj4 p τ β * ksAngProj4 p σ α)) =
          ∑ β : Fin 4, ksAngProj4 p τ β *
            (∑ α : Fin 4, ksAngProj4 p σ α * ksRadTimeBivectorCon4 p α β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
        rw [this]; simp [hPA_con]
      have hrew :
          (∑ α : Fin 4, ∑ β : Fin 4,
            (-2 * ksRadTimeBivectorCov4 p τ σ * ksRadTimeBivectorCov4 p α β *
              (2 * (ksAngProj4 p τ α * ksAngProj4 p σ β - ksAngProj4 p τ β * ksAngProj4 p σ α)) +
             2 * (ksAngProj4 p τ α * ksAngProj4 p σ β - ksAngProj4 p τ β * ksAngProj4 p σ α) *
              (-2 * ksRadTimeBivectorCon4 p τ σ * ksRadTimeBivectorCon4 p α β))) =
          (-4 * ksRadTimeBivectorCov4 p τ σ) *
            ((∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCov4 p α β * (ksAngProj4 p τ α * ksAngProj4 p σ β)) -
             (∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCov4 p α β * (ksAngProj4 p τ β * ksAngProj4 p σ α))) +
          (-4 * ksRadTimeBivectorCon4 p τ σ) *
            ((∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCon4 p α β * (ksAngProj4 p τ α * ksAngProj4 p σ β)) -
             (∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCon4 p α β * (ksAngProj4 p τ β * ksAngProj4 p σ α))) := by
        trans (∑ α : Fin 4, ∑ β : Fin 4,
          ((-4 * ksRadTimeBivectorCov4 p τ σ) *
             (ksRadTimeBivectorCov4 p α β * (ksAngProj4 p τ α * ksAngProj4 p σ β) -
              ksRadTimeBivectorCov4 p α β * (ksAngProj4 p τ β * ksAngProj4 p σ α)) +
           (-4 * ksRadTimeBivectorCon4 p τ σ) *
             (ksRadTimeBivectorCon4 p α β * (ksAngProj4 p τ α * ksAngProj4 p σ β) -
              ksRadTimeBivectorCon4 p α β * (ksAngProj4 p τ β * ksAngProj4 p σ α))))
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
        · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hrew, hcov1, hcov2, hcon1, hcon2]; ring
    simp [hinner]
  have h13 : (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      ((ksT1Low4 p) τ σ α β * (ksT3Up4 M p) τ σ α β + (ksT3Low4 M p) τ σ α β * (ksT1Up4 p) τ σ α β)) = 0 := by
    have hinner : ∀ τ σ : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          ((ksT1Low4 p) τ σ α β * (ksT3Up4 M p) τ σ α β + (ksT3Low4 M p) τ σ α β * (ksT1Up4 p) τ σ α β)) = 0 := by
      intro τ σ
      have hcov_b : ∀ u v : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p u α * ksAngProj4 p v β)) = 0 := by
        intro u v
        have : (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p u α * ksAngProj4 p v β)) =
          -(∑ α : Fin 4, ksRadTimeInvMetric4 M p u α *
              (∑ β : Fin 4, ksAngProj4 p v β * ksRadTimeBivectorCov4 p β α)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun β _ => by rw [hA_skew α β]; ring
        rw [this]; simp [hPA_cov]
      have hcov_a : ∀ u v : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p u β * ksAngProj4 p v α)) = 0 := by
        intro u v
        have : (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p u β * ksAngProj4 p v α)) =
          ∑ β : Fin 4, ksRadTimeInvMetric4 M p u β *
            (∑ α : Fin 4, ksAngProj4 p v α * ksRadTimeBivectorCov4 p α β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
        rw [this]; simp [hPA_cov]
      have hcon_b : ∀ u v : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p u α * ksAngProj4 p v β)) = 0 := by
        intro u v
        have : (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p u α * ksAngProj4 p v β)) =
          -(∑ α : Fin 4, ksRadTimeMetric4 M p u α *
              (∑ β : Fin 4, ksAngProj4 p v β * ksRadTimeBivectorCon4 p β α)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun β _ => by rw [hAup_skew α β]; ring
        rw [this]; simp [hPA_con]
      have hcon_a : ∀ u v : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p u β * ksAngProj4 p v α)) = 0 := by
        intro u v
        have : (∑ α : Fin 4, ∑ β : Fin 4,
            ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p u β * ksAngProj4 p v α)) =
          ∑ β : Fin 4, ksRadTimeMetric4 M p u β *
            (∑ α : Fin 4, ksAngProj4 p v α * ksRadTimeBivectorCon4 p α β) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
        rw [this]; simp [hPA_con]
      dsimp [ksT1Low4, ksT1Up4, ksT3Low4, ksT3Up4]
      have hrew :
          (∑ α : Fin 4, ∑ β : Fin 4,
            (-2 * ksRadTimeBivectorCov4 p τ σ * ksRadTimeBivectorCov4 p α β *
              -(ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β -
                ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α -
                ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β +
                ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α) +
             -(ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β -
               ksRadTimeMetric4 M p τ β * ksAngProj4 p σ α -
               ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β +
               ksRadTimeMetric4 M p σ β * ksAngProj4 p τ α) *
              (-2 * ksRadTimeBivectorCon4 p τ σ * ksRadTimeBivectorCon4 p α β))) =
          (2 * ksRadTimeBivectorCov4 p τ σ) *
            ((∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β)) -
             (∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α)) -
             (∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β)) +
             (∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α))) +
          (2 * ksRadTimeBivectorCon4 p τ σ) *
            ((∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β)) -
             (∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p τ β * ksAngProj4 p σ α)) -
             (∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β)) +
             (∑ α : Fin 4, ∑ β : Fin 4,
                ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p σ β * ksAngProj4 p τ α))) := by
        trans (∑ α : Fin 4, ∑ β : Fin 4,
          ((2 * ksRadTimeBivectorCov4 p τ σ) *
             (ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β) -
              ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α) -
              ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β) +
              ksRadTimeBivectorCov4 p α β * (ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α)) +
           (2 * ksRadTimeBivectorCon4 p τ σ) *
             (ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β) -
              ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p τ β * ksAngProj4 p σ α) -
              ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β) +
              ksRadTimeBivectorCon4 p α β * (ksRadTimeMetric4 M p σ β * ksAngProj4 p τ α))))
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
        · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hrew, hcov_b, hcov_a, hcov_b, hcov_a, hcon_b, hcon_a, hcon_b, hcon_a]; ring
    simp [hinner]
  have h23 : (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      ((ksT2Low4 p) τ σ α β * (ksT3Up4 M p) τ σ α β + (ksT3Low4 M p) τ σ α β * (ksT2Low4 p) τ σ α β)) = 0 := by
    have hinner : ∀ τ σ : Fin 4,
        (∑ α : Fin 4, ∑ β : Fin 4,
          ((ksT2Low4 p) τ σ α β * (ksT3Up4 M p) τ σ α β + (ksT3Low4 M p) τ σ α β * (ksT2Low4 p) τ σ α β)) = 0 := by
      intro τ σ
      have hQ1 : ∀ u v : Fin 4, (∑ x : Fin 4, ksAngProj4 p u x * ksRadTimeInvMetric4 M p v x) = 0 := by
        intro u v
        trans (∑ x : Fin 4, ksAngProj4 p u x * ksRadTimeInvMetric4 M p x v)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQup_sym v x]
        · exact hPQ_con u v
      have hQ2 : ∀ u v : Fin 4, (∑ x : Fin 4, ksAngProj4 p u x * ksRadTimeMetric4 M p v x) = 0 := by
        intro u v
        trans (∑ x : Fin 4, ksAngProj4 p u x * ksRadTimeMetric4 M p x v)
        · refine Finset.sum_congr rfl fun x _ => by rw [hQ_sym v x]
        · exact hPQ_cov u v
      have h8_up : ∀ u1 u2 v1 v2 : Fin 4,
          (∑ α : Fin 4, ∑ β : Fin 4,
            (ksAngProj4 p u1 α * ksAngProj4 p u2 β) *
            (ksRadTimeInvMetric4 M p v1 α * ksAngProj4 p v2 β)) = 0 ∧
          (∑ α : Fin 4, ∑ β : Fin 4,
            (ksAngProj4 p u1 α * ksAngProj4 p u2 β) *
            (ksRadTimeInvMetric4 M p v1 β * ksAngProj4 p v2 α)) = 0 ∧
          (∑ α : Fin 4, ∑ β : Fin 4,
            (ksAngProj4 p u1 α * ksAngProj4 p u2 β) *
            (ksRadTimeMetric4 M p v1 α * ksAngProj4 p v2 β)) = 0 ∧
          (∑ α : Fin 4, ∑ β : Fin 4,
            (ksAngProj4 p u1 α * ksAngProj4 p u2 β) *
            (ksRadTimeMetric4 M p v1 β * ksAngProj4 p v2 α)) = 0 := by
        intro u1 u2 v1 v2
        refine ⟨?_, ?_, ?_, ?_⟩
        · have : (∑ α : Fin 4, ∑ β : Fin 4,
              (ksAngProj4 p u1 α * ksAngProj4 p u2 β) *
              (ksRadTimeInvMetric4 M p v1 α * ksAngProj4 p v2 β)) =
            (∑ α : Fin 4, ksAngProj4 p u1 α * ksRadTimeInvMetric4 M p v1 α) *
              (∑ β : Fin 4, ksAngProj4 p u2 β * ksAngProj4 p v2 β) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
          rw [this, hQ1 u1 v1, zero_mul]
        · have : (∑ α : Fin 4, ∑ β : Fin 4,
              (ksAngProj4 p u1 α * ksAngProj4 p u2 β) *
              (ksRadTimeInvMetric4 M p v1 β * ksAngProj4 p v2 α)) =
            (∑ α : Fin 4, ksAngProj4 p u1 α * ksAngProj4 p v2 α) *
              (∑ β : Fin 4, ksAngProj4 p u2 β * ksRadTimeInvMetric4 M p v1 β) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
          rw [this, hQ1 u2 v1, mul_zero]
        · have : (∑ α : Fin 4, ∑ β : Fin 4,
              (ksAngProj4 p u1 α * ksAngProj4 p u2 β) *
              (ksRadTimeMetric4 M p v1 α * ksAngProj4 p v2 β)) =
            (∑ α : Fin 4, ksAngProj4 p u1 α * ksRadTimeMetric4 M p v1 α) *
              (∑ β : Fin 4, ksAngProj4 p u2 β * ksAngProj4 p v2 β) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
          rw [this, hQ2 u1 v1, zero_mul]
        · have : (∑ α : Fin 4, ∑ β : Fin 4,
              (ksAngProj4 p u1 α * ksAngProj4 p u2 β) *
              (ksRadTimeMetric4 M p v1 β * ksAngProj4 p v2 α)) =
            (∑ α : Fin 4, ksAngProj4 p u1 α * ksAngProj4 p v2 α) *
              (∑ β : Fin 4, ksAngProj4 p u2 β * ksRadTimeMetric4 M p v1 β) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
          rw [this, hQ2 u2 v1, mul_zero]
      dsimp [ksT2Low4, ksT3Low4, ksT3Up4]
      have hsplit16 : ∀ α β : Fin 4,
          (2 * (ksAngProj4 p τ α * ksAngProj4 p σ β - ksAngProj4 p τ β * ksAngProj4 p σ α) *
            -(ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β -
              ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α -
              ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β +
              ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α) +
           -(ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β -
             ksRadTimeMetric4 M p τ β * ksAngProj4 p σ α -
             ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β +
             ksRadTimeMetric4 M p σ β * ksAngProj4 p τ α) *
            (2 * (ksAngProj4 p τ α * ksAngProj4 p σ β - ksAngProj4 p τ β * ksAngProj4 p σ α))) =
          (-2) * ((ksAngProj4 p τ α * ksAngProj4 p σ β) * (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β) -
                  (ksAngProj4 p τ α * ksAngProj4 p σ β) * (ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α) -
                  (ksAngProj4 p τ α * ksAngProj4 p σ β) * (ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β) +
                  (ksAngProj4 p τ α * ksAngProj4 p σ β) * (ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α) -
                  (ksAngProj4 p σ α * ksAngProj4 p τ β) * (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β) +
                  (ksAngProj4 p σ α * ksAngProj4 p τ β) * (ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α) +
                  (ksAngProj4 p σ α * ksAngProj4 p τ β) * (ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β) -
                  (ksAngProj4 p σ α * ksAngProj4 p τ β) * (ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α) +
                  (ksAngProj4 p τ α * ksAngProj4 p σ β) * (ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β) -
                  (ksAngProj4 p τ α * ksAngProj4 p σ β) * (ksRadTimeMetric4 M p τ β * ksAngProj4 p σ α) -
                  (ksAngProj4 p τ α * ksAngProj4 p σ β) * (ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β) +
                  (ksAngProj4 p τ α * ksAngProj4 p σ β) * (ksRadTimeMetric4 M p σ β * ksAngProj4 p τ α) -
                  (ksAngProj4 p σ α * ksAngProj4 p τ β) * (ksRadTimeMetric4 M p τ α * ksAngProj4 p σ β) +
                  (ksAngProj4 p σ α * ksAngProj4 p τ β) * (ksRadTimeMetric4 M p τ β * ksAngProj4 p σ α) +
                  (ksAngProj4 p σ α * ksAngProj4 p τ β) * (ksRadTimeMetric4 M p σ α * ksAngProj4 p τ β) -
                  (ksAngProj4 p σ α * ksAngProj4 p τ β) * (ksRadTimeMetric4 M p σ β * ksAngProj4 p τ α)) := by
        intro α β; ring
      simp_rw [hsplit16, ← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        (h8_up τ σ τ σ).1, (h8_up τ σ τ σ).2.1, (h8_up τ σ σ τ).1, (h8_up τ σ σ τ).2.1,
        (h8_up σ τ τ σ).1, (h8_up σ τ τ σ).2.1, (h8_up σ τ σ τ).1, (h8_up σ τ σ τ).2.1,
        (h8_up τ σ τ σ).2.2.1, (h8_up τ σ τ σ).2.2.2, (h8_up τ σ σ τ).2.2.1, (h8_up τ σ σ τ).2.2.2,
        (h8_up σ τ τ σ).2.2.1, (h8_up σ τ τ σ).2.2.2, (h8_up σ τ σ τ).2.2.1, (h8_up σ τ σ τ).2.2.2]
      ring
    simp [hinner]
  exact ⟨h12, h13, h23⟩

/-- **Exact coordinate-invariant 4D Kretschmann curvature scalar** of `kerrSchildMetric4 M`:
`K^{(4)}(p) = 48 M² / r(p)⁶` for all `p ∈ kerrSchildDomain4`, diverging to `+∞` as `r(p) → 0⁺`. -/
theorem kretschmann4_kerrSchildMetric4 {M : ℝ} {p : SpacetimePt4}
    (hp : p ∈ kerrSchildDomain4) :
    kretschmann4 (kerrSchildMetric4 M) p = 48 * M ^ 2 / (ksRadius4 p) ^ 6 := by
  have hr_ne : ksRadius4 p ≠ 0 := ksRadius4_ne_zero hp
  have hraise_R := ks_raise_riemannLower4 (M := M) hp
  rcases ks_kretschmann_diag_sums4 (M := M) hp with ⟨h11, h22, h33⟩
  rcases ks_kretschmann_cross_sums4 (M := M) hp with ⟨h12, h13, h23⟩
  unfold kretschmann4
  simp_rw [inv_kerrSchildMetric4 hp, riemannLower4_kerrSchildMetric4 hp]
  have hpull_low :
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        ∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
          kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
            kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' *
            kerrSchildRiemannLowerFormula4 M p τ σ α β *
            kerrSchildRiemannLowerFormula4 M p τ' σ' α' β') =
      ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        kerrSchildRiemannLowerFormula4 M p τ σ α β *
          (∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
            kerrSchildInvMatrix4 M p τ τ' * kerrSchildInvMatrix4 M p σ σ' *
              kerrSchildInvMatrix4 M p α α' * kerrSchildInvMatrix4 M p β β' *
              kerrSchildRiemannLowerFormula4 M p τ' σ' α' β') := by
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' _ => by ring
  rw [hpull_low]
  simp_rw [hraise_R]
  have hcombine :
      (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        kerrSchildRiemannLowerFormula4 M p τ σ α β *
          ((M / (ksRadius4 p) ^ 3) *
            (-2 * ksRadTimeBivectorCon4 p τ σ * ksRadTimeBivectorCon4 p α β +
             2 * (ksAngProj4 p τ α * ksAngProj4 p σ β - ksAngProj4 p τ β * ksAngProj4 p σ α) -
             (ksRadTimeInvMetric4 M p τ α * ksAngProj4 p σ β -
              ksRadTimeInvMetric4 M p τ β * ksAngProj4 p σ α -
              ksRadTimeInvMetric4 M p σ α * ksAngProj4 p τ β +
              ksRadTimeInvMetric4 M p σ β * ksAngProj4 p τ α)))) =
      ((M / (ksRadius4 p) ^ 3) ^ 2) *
        ((∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ksT1Low4 p τ σ α β * ksT1Up4 p τ σ α β) +
         (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ksT2Low4 p τ σ α β * ksT2Low4 p τ σ α β) +
         (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ksT3Low4 M p τ σ α β * ksT3Up4 M p τ σ α β) +
         (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            (ksT1Low4 p τ σ α β * ksT2Low4 p τ σ α β + ksT2Low4 p τ σ α β * ksT1Up4 p τ σ α β)) +
         (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            (ksT1Low4 p τ σ α β * ksT3Up4 M p τ σ α β + ksT3Low4 M p τ σ α β * ksT1Up4 p τ σ α β)) +
         (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            (ksT2Low4 p τ σ α β * ksT3Up4 M p τ σ α β + ksT3Low4 M p τ σ α β * ksT2Low4 p τ σ α β))) := by
    trans (∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      ((M / (ksRadius4 p) ^ 3) ^ 2) *
        ((ksT1Low4 p τ σ α β * ksT1Up4 p τ σ α β) +
         (ksT2Low4 p τ σ α β * ksT2Low4 p τ σ α β) +
         (ksT3Low4 M p τ σ α β * ksT3Up4 M p τ σ α β) +
         (ksT1Low4 p τ σ α β * ksT2Low4 p τ σ α β + ksT2Low4 p τ σ α β * ksT1Up4 p τ σ α β) +
         (ksT1Low4 p τ σ α β * ksT3Up4 M p τ σ α β + ksT3Low4 M p τ σ α β * ksT1Up4 p τ σ α β) +
         (ksT2Low4 p τ σ α β * ksT3Up4 M p τ σ α β + ksT3Low4 M p τ σ α β * ksT2Low4 p τ σ α β)))
    · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      unfold kerrSchildRiemannLowerFormula4 ksT1Low4 ksT2Low4 ksT3Low4 ksT1Up4 ksT3Up4
      ring
    · rw [sum4_const_mul]
      congr 1
      exact sum4_add6
        (fun τ σ α β => ksT1Low4 p τ σ α β * ksT1Up4 p τ σ α β)
        (fun τ σ α β => ksT2Low4 p τ σ α β * ksT2Low4 p τ σ α β)
        (fun τ σ α β => ksT3Low4 M p τ σ α β * ksT3Up4 M p τ σ α β)
        (fun τ σ α β => ksT1Low4 p τ σ α β * ksT2Low4 p τ σ α β + ksT2Low4 p τ σ α β * ksT1Up4 p τ σ α β)
        (fun τ σ α β => ksT1Low4 p τ σ α β * ksT3Up4 M p τ σ α β + ksT3Low4 M p τ σ α β * ksT1Up4 p τ σ α β)
        (fun τ σ α β => ksT2Low4 p τ σ α β * ksT3Up4 M p τ σ α β + ksT3Low4 M p τ σ α β * ksT2Low4 p τ σ α β)
  rw [hcombine, h11, h22, h33, h12, h13, h23]
  field_simp [hr_ne]
  ring

/-! ### 3. Event-horizon causal censorship & interior curvature-blowup null geodesics -/

private lemma ks_radial_velocity_le_of_causal
    {M : ℝ} (hM : 0 < M) {p : SpacetimePt4} (hp : 2 * M < ksRadius4 p)
    {v : Fin 4 → ℝ} (hv0 : 0 ≤ v 0)
    (hcausal : ∑ α : Fin 4, ∑ β : Fin 4, kerrSchildMetric4 M p α β * v α * v β ≤ 0) :
    ksUnitNormal4 p 1 * v 1 + ksUnitNormal4 p 2 * v 2 + ksUnitNormal4 p 3 * v 3 ≤
      ((ksRadius4 p - 2 * M) / (2 * M)) * v 0 := by
  have hr_pos : 0 < ksRadius4 p := by linarith
  have hp_dom : p ∈ kerrSchildDomain4 := by
    change spatialPart4 p ≠ 0
    exact norm_ne_zero_iff.mp (ne_of_gt hr_pos)
  have hn := ksUnitNormal4_123_sq hp_dom
  have h0 : ksUnitNormal4 p 0 = 0 := by simp [ksUnitNormal4]
  let vr : ℝ := ksUnitNormal4 p 1 * v 1 + ksUnitNormal4 p 2 * v 2 + ksUnitNormal4 p 3 * v 3
  change vr ≤ ((ksRadius4 p - 2 * M) / (2 * M)) * v 0
  have hquad :
      (∑ α : Fin 4, ∑ β : Fin 4, kerrSchildMetric4 M p α β * v α * v β) =
        (v 0 + vr) * ((2 * M / ksRadius4 p - 1) * v 0 + (2 * M / ksRadius4 p + 1) * vr) +
        ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 - vr ^ 2) := by
    simp only [Fin.sum_univ_four, kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4,
      Matrix.diagonal_apply, ksNullCov4, ksTimeCov4, h0]
    dsimp [vr]
    norm_num
    ring
  have hcs_id :
      (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 - vr ^ 2 =
        (1 - ((ksUnitNormal4 p 1) ^ 2 + (ksUnitNormal4 p 2) ^ 2 + (ksUnitNormal4 p 3) ^ 2)) *
          ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) +
        (ksUnitNormal4 p 1 * v 2 - ksUnitNormal4 p 2 * v 1) ^ 2 +
        (ksUnitNormal4 p 2 * v 3 - ksUnitNormal4 p 3 * v 2) ^ 2 +
        (ksUnitNormal4 p 3 * v 1 - ksUnitNormal4 p 1 * v 3) ^ 2 := by
    dsimp [vr]; ring
  rw [hn] at hcs_id
  have hcs : 0 ≤ (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 - vr ^ 2 := by
    rw [hcs_id]; positivity
  by_contra hgt
  push Not at hgt
  have hcoef_nn : 0 ≤ ((ksRadius4 p - 2 * M) / (2 * M)) * v 0 :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) hv0
  have hvr_pos : 0 < vr := lt_of_le_of_lt hcoef_nn hgt
  have hv0r_pos : 0 < v 0 + vr := by linarith
  let B : ℝ := (2 * M / ksRadius4 p - 1) * v 0 + (2 * M / ksRadius4 p + 1) * vr
  have hrB : ksRadius4 p * B = (2 * M - ksRadius4 p) * v 0 + (2 * M + ksRadius4 p) * vr := by
    dsimp [B]; field_simp [ne_of_gt hr_pos]
  have h2Mr_pos : 0 < 2 * M + ksRadius4 p := by linarith
  have hmul_gt :
      (2 * M + ksRadius4 p) * (((ksRadius4 p - 2 * M) / (2 * M)) * v 0) <
        (2 * M + ksRadius4 p) * vr :=
    mul_lt_mul_of_pos_left hgt h2Mr_pos
  have hbase_id :
      (2 * M - ksRadius4 p) * v 0 +
        (2 * M + ksRadius4 p) * (((ksRadius4 p - 2 * M) / (2 * M)) * v 0) =
      ((ksRadius4 p - 2 * M) * ksRadius4 p / (2 * M)) * v 0 := by
    field_simp [ne_of_gt hM]; ring
  have hbase_nn : 0 ≤ ((ksRadius4 p - 2 * M) * ksRadius4 p / (2 * M)) * v 0 :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) (le_of_lt hr_pos)) (by linarith)) hv0
  have hrB_pos : 0 < ksRadius4 p * B := by linarith
  have hB_pos : 0 < B := (mul_pos_iff_of_pos_left hr_pos).mp hrB_pos
  have hprod_pos : 0 < (v 0 + vr) * B := mul_pos hv0r_pos hB_pos
  linarith [hcausal, hquad, hcs, hprod_pos]

/-- **Event-horizon causal censorship theorem**:
Every future-directed causal curve `γ : ℝ → SpacetimePt4` on `[a, b]` (`a ≤ b`) in the
horizon-penetrating Kerr–Schild vacuum spacetime `kerrSchildMetric4 M` (`M > 0`) that starts in the
black-hole / horizon region `{‖spatialPart4 p‖ ≤ 2 M}` remains confined to `{‖spatialPart4 p‖ ≤ 2 M}`
at `b` (and hence can never reach the exterior region `kerrSchildExterior4 M = {‖spatialPart4 p‖ > 2 M}`). -/
theorem kerrSchild_horizon_causal_censorship4
    {M a b : ℝ} (hM : 0 < M) (hab : a ≤ b)
    {γ : ℝ → SpacetimePt4}
    (hcont : ∀ μ : Fin 4, ContinuousOn (fun s => γ s μ) (Icc a b))
    (hdiff : ∀ s ∈ Ioo a b, ∀ μ : Fin 4, DifferentiableAt ℝ (fun τ => γ τ μ) s)
    (hfut : ∀ s ∈ Ioo a b, 0 ≤ deriv (fun τ => γ τ 0) s)
    (hcausal : ∀ s ∈ Ioo a b,
      ∑ α : Fin 4, ∑ β : Fin 4,
        kerrSchildMetric4 M (γ s) α β *
          deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s ≤ 0)
    (ha : ‖spatialPart4 (γ a)‖ ≤ 2 * M) :
    ‖spatialPart4 (γ b)‖ ≤ 2 * M := by
  have hr_eq : ∀ s : ℝ, ksRadius4 (γ s) =
      Real.sqrt ((γ s 1) ^ 2 + (γ s 2) ^ 2 + (γ s 3) ^ 2) := by
    intro s
    rw [← ksRadius4_sq (γ s), Real.sqrt_sq (by unfold ksRadius4; exact norm_nonneg _)]
  have hcont_r : ContinuousOn (fun s => ksRadius4 (γ s)) (Icc a b) := by
    have hfn : (fun s => ksRadius4 (γ s)) =
        fun s => Real.sqrt ((γ s 1) ^ 2 + (γ s 2) ^ 2 + (γ s 3) ^ 2) := funext hr_eq
    rw [hfn]
    exact Real.continuous_sqrt.comp_continuousOn
      ((((hcont 1).pow 2).add ((hcont 2).pow 2)).add ((hcont 3).pow 2))
  let E : Set ℝ := {s ∈ Icc a b | ksRadius4 (γ s) ≤ 2 * M}
  have haE : a ∈ E := ⟨⟨le_rfl, hab⟩, ha⟩
  have hE_ne : E.Nonempty := ⟨a, haE⟩
  have hE_bdd : BddAbove E := ⟨b, fun s hs => hs.1.2⟩
  let s0 : ℝ := sSup E
  have ha_le_s0 : a ≤ s0 := le_csSup hE_bdd haE
  have hs0_le_b : s0 ≤ b := csSup_le hE_ne fun s hs => hs.1.2
  have hs0_mem : s0 ∈ Icc a b := ⟨ha_le_s0, hs0_le_b⟩
  have hrs0_le : ksRadius4 (γ s0) ≤ 2 * M := by
    by_contra hgt
    push Not at hgt
    have ha_lt_s0 : a < s0 := by
      refine lt_of_le_of_ne ha_le_s0 ?_
      intro heq
      rw [← heq] at hgt
      change 2 * M < ‖spatialPart4 (γ a)‖ at hgt
      linarith
    have hcw : ContinuousWithinAt (fun s => ksRadius4 (γ s)) (Icc a b) s0 :=
      hcont_r s0 hs0_mem
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp hcw ((ksRadius4 (γ s0) - 2 * M) / 2) (by linarith)
    let c : ℝ := max a (s0 - δ / 2)
    have hc_lt : c < s0 := max_lt ha_lt_s0 (by linarith)
    have hE_le_c : ∀ s ∈ E, s ≤ c := by
      intro s hs
      have hs_le_s0 : s ≤ s0 := le_csSup hE_bdd hs
      by_contra hgt_c
      push Not at hgt_c
      have hs_gt : s0 - δ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hgt_c
      have hdist : dist s s0 < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith
      have hval := hδ hs.1 hdist
      rw [Real.dist_eq] at hval
      have hlow := (abs_lt.mp hval).1
      linarith [hs.2]
    have hs0_le_c : s0 ≤ c := csSup_le hE_ne hE_le_c
    linarith
  by_contra hb_gt
  push Not at hb_gt
  change 2 * M < ksRadius4 (γ b) at hb_gt
  have hs0_lt_b : s0 < b := by
    refine lt_of_le_of_ne hs0_le_b ?_
    intro heq
    rw [heq] at hrs0_le
    linarith
  have hr_gt_on : ∀ s ∈ Ioo s0 b, 2 * M < ksRadius4 (γ s) := by
    intro s hs
    have hs_ab : s ∈ Icc a b := ⟨le_trans ha_le_s0 (le_of_lt hs.1), le_of_lt hs.2⟩
    by_contra hle
    push Not at hle
    have hsE : s ∈ E := ⟨hs_ab, hle⟩
    have : s ≤ s0 := le_csSup hE_bdd hsE
    linarith [hs.1]
  let Φ : ℝ → ℝ := fun s => (ksRadius4 (γ s) - 2 * M) * Real.exp (-(γ s 0) / (2 * M))
  let Φ' : ℝ → ℝ := fun s =>
    ((ksUnitNormal4 (γ s) 1 * deriv (fun τ => γ τ 1) s +
      ksUnitNormal4 (γ s) 2 * deriv (fun τ => γ τ 2) s +
      ksUnitNormal4 (γ s) 3 * deriv (fun τ => γ τ 3) s) -
     ((ksRadius4 (γ s) - 2 * M) / (2 * M)) * deriv (fun τ => γ τ 0) s) *
      Real.exp (-(γ s 0) / (2 * M))
  have hsub_ab : Icc s0 b ⊆ Icc a b := fun s hs => ⟨le_trans ha_le_s0 hs.1, hs.2⟩
  have hΦ_cont : ContinuousOn Φ (Icc s0 b) := by
    refine ((hcont_r.mono hsub_ab).sub continuousOn_const).mul ?_
    exact Real.continuous_exp.comp_continuousOn (((hcont 0).mono hsub_ab).neg.div_const (2 * M))
  have hΦ_deriv : ∀ s ∈ Ioo s0 b, HasDerivAt Φ (Φ' s) s := by
    intro s hs
    have hs_oo : s ∈ Ioo a b := ⟨lt_of_le_of_lt ha_le_s0 hs.1, hs.2⟩
    have hr_gt : 2 * M < ksRadius4 (γ s) := hr_gt_on s hs
    have hr_pos : 0 < ksRadius4 (γ s) := by linarith
    have hr_ne : ksRadius4 (γ s) ≠ 0 := ne_of_gt hr_pos
    have hd0 := (hdiff s hs_oo 0).hasDerivAt
    have hd1 := (hdiff s hs_oo 1).hasDerivAt
    have hd2 := (hdiff s hs_oo 2).hasDerivAt
    have hd3 := (hdiff s hs_oo 3).hasDerivAt
    have hrsq_ne : (γ s 1) ^ 2 + (γ s 2) ^ 2 + (γ s 3) ^ 2 ≠ 0 := by
      rw [← ksRadius4_sq (γ s)]; exact pow_ne_zero 2 hr_ne
    have hdr_sq : HasDerivAt (fun τ => (γ τ 1) ^ 2 + (γ τ 2) ^ 2 + (γ τ 3) ^ 2)
        (2 * γ s 1 * deriv (fun τ => γ τ 1) s +
         2 * γ s 2 * deriv (fun τ => γ τ 2) s +
         2 * γ s 3 * deriv (fun τ => γ τ 3) s) s := by
      have h1 : HasDerivAt (fun τ => (γ τ 1) ^ 2) (2 * γ s 1 * deriv (fun τ => γ τ 1) s) s := by
        have hsq : (fun τ => (γ τ 1) ^ 2) = fun τ => γ τ 1 * γ τ 1 := by ext τ; ring
        rw [hsq]; exact (hd1.mul hd1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun τ => (γ τ 2) ^ 2) (2 * γ s 2 * deriv (fun τ => γ τ 2) s) s := by
        have hsq : (fun τ => (γ τ 2) ^ 2) = fun τ => γ τ 2 * γ τ 2 := by ext τ; ring
        rw [hsq]; exact (hd2.mul hd2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun τ => (γ τ 3) ^ 2) (2 * γ s 3 * deriv (fun τ => γ τ 3) s) s := by
        have hsq : (fun τ => (γ τ 3) ^ 2) = fun τ => γ τ 3 * γ τ 3 := by ext τ; ring
        rw [hsq]; exact (hd3.mul hd3).congr_deriv (by ring)
      exact (h1.add h2).add h3
    have hdr : HasDerivAt (fun τ => ksRadius4 (γ τ))
        (ksUnitNormal4 (γ s) 1 * deriv (fun τ => γ τ 1) s +
         ksUnitNormal4 (γ s) 2 * deriv (fun τ => γ τ 2) s +
         ksUnitNormal4 (γ s) 3 * deriv (fun τ => γ τ 3) s) s := by
      have hfn : (fun τ => ksRadius4 (γ τ)) =
          fun τ => Real.sqrt ((γ τ 1) ^ 2 + (γ τ 2) ^ 2 + (γ τ 3) ^ 2) := funext hr_eq
      rw [hfn]
      refine (hdr_sq.sqrt hrsq_ne).congr_deriv ?_
      rw [← hr_eq s]
      simp only [ksUnitNormal4, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      field_simp [hr_ne]
    have hd_exp : HasDerivAt (fun τ => Real.exp (-(γ τ 0) / (2 * M)))
        (Real.exp (-(γ s 0) / (2 * M)) * (-(deriv (fun τ => γ τ 0) s) / (2 * M))) s :=
      ((hd0.neg).div_const (2 * M)).exp
    refine ((hdr.sub_const (2 * M)).mul hd_exp).congr_deriv ?_
    dsimp [Φ']
    ring
  have hΦ'_nonpos : ∀ s ∈ Ioo s0 b, Φ' s ≤ 0 := by
    intro s hs
    have hs_oo : s ∈ Ioo a b := ⟨lt_of_le_of_lt ha_le_s0 hs.1, hs.2⟩
    have hv_le := ks_radial_velocity_le_of_causal hM (hr_gt_on s hs)
      (hfut s hs_oo) (hcausal s hs_oo)
    dsimp [Φ']
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
  obtain ⟨c, hc_mem, hc_slope⟩ :=
    exists_hasDerivAt_eq_slope Φ Φ' hs0_lt_b hΦ_cont hΦ_deriv
  have hΦ_s0 : Φ s0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
  have hΦ_b : 0 < Φ b :=
    mul_pos (by linarith) (Real.exp_pos _)
  have hslope_pos : 0 < (Φ b - Φ s0) / (b - s0) :=
    div_pos (by linarith) (by linarith)
  linarith [hΦ'_nonpos c hc_mem, hc_slope]

/-- Corollary for `IsFutureCausalGeodesic4`: any future causal geodesic on `[0, L)` starting in
`{‖spatialPart4 p‖ ≤ 2 M}` never enters `kerrSchildExterior4 M = {‖spatialPart4 p‖ > 2 M}`. -/
lemma IsFutureCausalGeodesic4.not_mem_kerrSchildExterior4
    {M L : ℝ} (hM : 0 < M) {γ : ℝ → SpacetimePt4}
    (hgeo : IsFutureCausalGeodesic4 (kerrSchildMetric4 M) kerrSchildDomain4 γ (Ico 0 L))
    (h0 : ‖spatialPart4 (γ 0)‖ ≤ 2 * M) :
    ∀ s ∈ Ico 0 L, γ s ∉ kerrSchildExterior4 M := by
  intro s hs hext
  change 2 * M < ‖spatialPart4 (γ s)‖ at hext
  have hsub : Icc 0 s ⊆ Ico 0 L := fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩
  have hcont : ∀ μ : Fin 4, ContinuousOn (fun τ => γ τ μ) (Icc 0 s) := fun μ =>
    ((hgeo.contDiff μ).continuousOn).mono hsub
  have hdiff : ∀ τ ∈ Ioo 0 s, ∀ μ : Fin 4, DifferentiableAt ℝ (fun u => γ u μ) τ := by
    intro τ hτ μ
    have hnhds : Ico 0 L ∈ 𝓝 τ := Ico_mem_nhds hτ.1 (lt_trans hτ.2 hs.2)
    exact ((hgeo.contDiff μ).contDiffAt hnhds).differentiableAt (by decide)
  have hle := kerrSchild_horizon_causal_censorship4 hM hs.1 hcont hdiff
    (fun τ hτ => le_of_lt (hgeo.future_directed τ (hsub ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩)))
    (fun τ hτ => hgeo.causal τ (hsub ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩))
    h0
  linarith

/-- Principal affine ingoing radial Kerr–Schild null ray
`τ ↦ (t₀ + λ τ, (r₀ - λ τ) e₁)` along the `+x¹` axis (`λ > 0`). -/
def kerrSchildIngoingRay4 (t₀ r₀ lam : ℝ) (τ : ℝ) : SpacetimePt4 :=
  mkSpacetimePt4 (t₀ + lam * τ) ((r₀ - lam * τ) • basisVec3 0)

@[simp] private lemma kerrSchildIngoingRay4_apply_zero (t₀ r₀ lam τ : ℝ) :
    kerrSchildIngoingRay4 t₀ r₀ lam τ 0 = t₀ + lam * τ := rfl

@[simp] private lemma kerrSchildIngoingRay4_apply_one (t₀ r₀ lam τ : ℝ) :
    kerrSchildIngoingRay4 t₀ r₀ lam τ 1 = r₀ - lam * τ :=
  (mkSpacetimePt4_succ (t₀ + lam * τ) ((r₀ - lam * τ) • basisVec3 0) 0).trans
    (by simp [basisVec3_apply])

@[simp] private lemma kerrSchildIngoingRay4_apply_two (t₀ r₀ lam τ : ℝ) :
    kerrSchildIngoingRay4 t₀ r₀ lam τ 2 = 0 :=
  (mkSpacetimePt4_succ (t₀ + lam * τ) ((r₀ - lam * τ) • basisVec3 0) 1).trans
    (by simp [basisVec3_apply])

@[simp] private lemma kerrSchildIngoingRay4_apply_three (t₀ r₀ lam τ : ℝ) :
    kerrSchildIngoingRay4 t₀ r₀ lam τ 3 = 0 :=
  (mkSpacetimePt4_succ (t₀ + lam * τ) ((r₀ - lam * τ) • basisVec3 0) 2).trans
    (by simp [basisVec3_apply])

lemma ksRadius4_kerrSchildIngoingRay4 {t₀ r₀ lam τ : ℝ} (hpos : 0 < r₀ - lam * τ) :
    ksRadius4 (kerrSchildIngoingRay4 t₀ r₀ lam τ) = r₀ - lam * τ := by
  have hsq := ksRadius4_sq (kerrSchildIngoingRay4 t₀ r₀ lam τ)
  simp only [kerrSchildIngoingRay4_apply_one, kerrSchildIngoingRay4_apply_two,
    kerrSchildIngoingRay4_apply_three] at hsq
  have hnn : 0 ≤ ksRadius4 (kerrSchildIngoingRay4 t₀ r₀ lam τ) := by
    unfold ksRadius4; exact norm_nonneg _
  nlinarith

lemma kerrSchildIngoingRay4_mem_domain {t₀ r₀ lam τ : ℝ} (hpos : 0 < r₀ - lam * τ) :
    kerrSchildIngoingRay4 t₀ r₀ lam τ ∈ kerrSchildDomain4 := by
  change spatialPart4 (kerrSchildIngoingRay4 t₀ r₀ lam τ) ≠ 0
  have hr := ksRadius4_kerrSchildIngoingRay4 (t₀ := t₀) hpos
  unfold ksRadius4 at hr
  exact norm_ne_zero_iff.mp (by linarith)

/-- Universal affine ingoing null geodesic lemma for `kerrSchildIngoingRay4` on any open/target
subdomain `U` of `kerrSchildDomain4`. -/
lemma isFutureNullGeodesicOn4_kerrSchildIngoingRay4_on
    (M : ℝ) {U : Set SpacetimePt4} {t₀ r₀ lam L : ℝ}
    (hL : 0 < L) (hlam : 0 < lam)
    (hpos : ∀ τ ∈ Ico 0 L, 0 < r₀ - lam * τ)
    (hmaps : MapsTo (kerrSchildIngoingRay4 t₀ r₀ lam) (Ico 0 L) U) :
    IsFutureNullGeodesicOn4 (kerrSchildMetric4 M) U
      (kerrSchildIngoingRay4 t₀ r₀ lam) L := by
  have hd0 : deriv (fun τ : ℝ => kerrSchildIngoingRay4 t₀ r₀ lam τ 0) = fun _ => lam := by
    ext τ
    simp only [kerrSchildIngoingRay4_apply_zero]
    exact (((hasDerivAt_id τ).const_mul lam).const_add t₀ |>.congr_deriv (by ring)).deriv
  have hd1 : deriv (fun τ : ℝ => kerrSchildIngoingRay4 t₀ r₀ lam τ 1) = fun _ => -lam := by
    ext τ
    simp only [kerrSchildIngoingRay4_apply_one]
    exact ((hasDerivAt_const τ r₀).sub ((hasDerivAt_id τ).const_mul lam)
      |>.congr_deriv (by ring)).deriv
  have hd2 : deriv (fun τ : ℝ => kerrSchildIngoingRay4 t₀ r₀ lam τ 2) = fun _ => 0 := by
    ext τ; simp
  have hd3 : deriv (fun τ : ℝ => kerrSchildIngoingRay4 t₀ r₀ lam τ 3) = fun _ => 0 := by
    ext τ; simp
  have hnull : ∀ s ∈ Ico 0 L,
      ∑ α : Fin 4, ∑ β : Fin 4,
        kerrSchildMetric4 M (kerrSchildIngoingRay4 t₀ r₀ lam s) α β *
          deriv (fun τ => kerrSchildIngoingRay4 t₀ r₀ lam τ α) s *
          deriv (fun τ => kerrSchildIngoingRay4 t₀ r₀ lam τ β) s = 0 := by
    intro s hs
    have hrs_pos : 0 < r₀ - lam * s := hpos s hs
    have hrs_ne : r₀ - lam * s ≠ 0 := ne_of_gt hrs_pos
    have hr_eq := ksRadius4_kerrSchildIngoingRay4 (t₀ := t₀) hrs_pos
    have hn1 : ksUnitNormal4 (kerrSchildIngoingRay4 t₀ r₀ lam s) 1 = 1 := by
      simp [ksUnitNormal4, hr_eq, div_self hrs_ne]
    have hn0 : ksUnitNormal4 (kerrSchildIngoingRay4 t₀ r₀ lam s) 0 = 0 := by simp [ksUnitNormal4]
    simp only [Fin.sum_univ_four, hd0, hd1, hd2, hd3, kerrSchildMetric4, Matrix.of_apply,
      minkowskiMetric4, Matrix.diagonal_apply, ksNullCov4, ksTimeCov4, hn0, hn1]
    norm_num
    ring
  refine ⟨hL, ⟨hmaps, ?_, ?_, ?_, ?_⟩, hnull⟩
  · intro μ
    fin_cases μ
    · simp only [Fin.zero_eta, kerrSchildIngoingRay4_apply_zero]
      exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
    · simp only [Fin.mk_one, kerrSchildIngoingRay4_apply_one]
      exact (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn
    · simp only [Fin.reduceFinMk, kerrSchildIngoingRay4_apply_two]
      exact contDiff_const.contDiffOn
    · simp only [Fin.reduceFinMk, kerrSchildIngoingRay4_apply_three]
      exact contDiff_const.contDiffOn
  · intro s _; rw [hd0]; exact hlam
  · intro s hs; linarith [hnull s hs]
  · intro s hs ρ
    have hrs_pos : 0 < r₀ - lam * s := hpos s hs
    have hrs_ne : r₀ - lam * s ≠ 0 := ne_of_gt hrs_pos
    have hp_dom := kerrSchildIngoingRay4_mem_domain (t₀ := t₀) hrs_pos
    have hr_eq := ksRadius4_kerrSchildIngoingRay4 (t₀ := t₀) hrs_pos
    have hn0 : ksUnitNormal4 (kerrSchildIngoingRay4 t₀ r₀ lam s) 0 = 0 := by simp [ksUnitNormal4]
    have hn1 : ksUnitNormal4 (kerrSchildIngoingRay4 t₀ r₀ lam s) 1 = 1 := by
      simp [ksUnitNormal4, hr_eq, div_self hrs_ne]
    have hP00 : ksAngProj4 (kerrSchildIngoingRay4 t₀ r₀ lam s) 0 0 = 0 := by
      simp [ksAngProj4, hn0]
    have hP01 : ksAngProj4 (kerrSchildIngoingRay4 t₀ r₀ lam s) 0 1 = 0 := by
      simp [ksAngProj4, hn0]
    have hP10 : ksAngProj4 (kerrSchildIngoingRay4 t₀ r₀ lam s) 1 0 = 0 := by
      simp [ksAngProj4, hn0]
    have hP11 : ksAngProj4 (kerrSchildIngoingRay4 t₀ r₀ lam s) 1 1 = 0 := by
      simp [ksAngProj4, hn1]
    have hdd : deriv (deriv (fun τ => kerrSchildIngoingRay4 t₀ r₀ lam τ ρ)) s = 0 := by
      fin_cases ρ
      · rw [Fin.zero_eta, hd0]; simp
      · rw [Fin.mk_one, hd1]; simp
      · change deriv (deriv (fun τ => kerrSchildIngoingRay4 t₀ r₀ lam τ 2)) s = 0; rw [hd2]; simp
      · change deriv (deriv (fun τ => kerrSchildIngoingRay4 t₀ r₀ lam τ 3)) s = 0; rw [hd3]; simp
    rw [hdd, zero_add]
    simp_rw [christoffel4_kerrSchildMetric4 hp_dom]
    simp only [Fin.sum_univ_four, hd0, hd1, hd2, hd3, mul_zero, zero_mul, add_zero, zero_add,
      kerrSchildChristoffelFormula4, ksNullCon4, ksNullCov4, ksTimeCov4, hn0, hn1,
      hP00, hP01, hP10, hP11, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring

/-- **Interior finite-affine-time curvature-singularity null geodesic theorem**:
For every `M > 0`, `t₀ : ℝ`, and initial interior/horizon radius `r₀ ∈ (0, 2 M]`, the ray
`γ = kerrSchildIngoingRay4 t₀ r₀ 1` is an exact future-directed affine null geodesic on `[0, r₀)`
confined inside `{‖spatialPart4 p‖ ≤ 2 M}` whose coordinate-invariant 4D Kretschmann scalar satisfies
`K^{(4)}(γ(τ)) = 48 M² / (r₀ - τ)⁶ → +∞` as `τ → r₀⁻` (finite affine time `r₀ ≤ 2 M`). -/
theorem isFutureNullGeodesicOn4_kerrSchildIngoingRay4
    {M r₀ : ℝ} (_hM : 0 < M) (t₀ : ℝ) (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 2 * M) :
    IsFutureNullGeodesicOn4 (kerrSchildMetric4 M) kerrSchildDomain4
      (kerrSchildIngoingRay4 t₀ r₀ 1) r₀ ∧
    (∀ τ ∈ Ico 0 r₀,
      ‖spatialPart4 (kerrSchildIngoingRay4 t₀ r₀ 1 τ)‖ ≤ 2 * M ∧
      kretschmann4 (kerrSchildMetric4 M) (kerrSchildIngoingRay4 t₀ r₀ 1 τ) =
        48 * M ^ 2 / (r₀ - τ) ^ 6) := by
  have hpos : ∀ τ ∈ Ico 0 r₀, 0 < r₀ - 1 * τ := fun τ hτ => by linarith [hτ.2]
  refine ⟨isFutureNullGeodesicOn4_kerrSchildIngoingRay4_on M hr₀_pos zero_lt_one hpos
    (fun τ hτ => kerrSchildIngoingRay4_mem_domain (hpos τ hτ)), fun τ hτ => ⟨?_, ?_⟩⟩
  · have hr := ksRadius4_kerrSchildIngoingRay4 (t₀ := t₀) (hpos τ hτ)
    unfold ksRadius4 at hr
    rw [hr]
    linarith [hτ.1]
  · have hp_dom := kerrSchildIngoingRay4_mem_domain (t₀ := t₀) (hpos τ hτ)
    rw [kretschmann4_kerrSchildMetric4 hp_dom, ksRadius4_kerrSchildIngoingRay4 (hpos τ hτ)]
    ring_nf


/-! ### 4. Constant-`t` slice data & sharp interior-trapping vs. exterior-barrier dichotomy -/

/-- General `3 + 1` slice induction on `{t = t₀} × Ω`: `g` is the induced spatial metric on the
constant-`t₀` slice, `N : Vec3 → (Fin 4 → ℝ)` is the future-directed unit timelike normal to
`{t = t₀}` (`N^0 > 0`, `g^{(4)}(N, N) = -1`, `g^{(4)}(N, ∂_{i+1}) = 0`), and `k` is the exact
second fundamental form `k_{ij} = g^{(4)}(∇^{(4)}_{∂_{i+1}} N, ∂_{j+1}) =
- ∑_{μ,ν} g^{(4)}_{μν} N^μ Γ^{(4)ν}_{i+1, j+1}`. -/
structure InducesGeneralSliceData3 (g4 : Sym2Field4) (t₀ : ℝ)
    (N : Vec3 → Fin 4 → ℝ) (g k : Sym2Field3) (Ω : Set Vec3) : Prop where
  future_directed : ∀ x ∈ Ω, 0 < N x 0
  unit_timelike : ∀ x ∈ Ω,
    ∑ α : Fin 4, ∑ β : Fin 4, g4 (mkSpacetimePt4 t₀ x) α β * N x α * N x β = -1
  normal_orth : ∀ x ∈ Ω, ∀ i : Fin 3,
    ∑ α : Fin 4, g4 (mkSpacetimePt4 t₀ x) α ⟨i.val + 1, by omega⟩ * N x α = 0
  metric_eq : ∀ x ∈ Ω, ∀ i j : Fin 3,
    g4 (mkSpacetimePt4 t₀ x) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = g x i j
  secondFund_eq : ∀ x ∈ Ω, ∀ i j : Fin 3,
    -(∑ μ : Fin 4, ∑ ν : Fin 4,
        g4 (mkSpacetimePt4 t₀ x) μ ν * N x μ *
          christoffel4 g4 (mkSpacetimePt4 t₀ x) ν ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) =
      k x i j

/-- Induced spatial Riemannian metric `g_{ij}(x) = δ_{ij} + (2 M / ‖x‖) (x_i / ‖x‖) (x_j / ‖x‖)`
on any constant-`t` slice `{t = t₀} × {x ≠ 0}` of `kerrSchildMetric4 M`. -/
def kerrSchildSliceMetric3 (M : ℝ) : Sym2Field3 :=
  fun x => Matrix.of fun i j =>
    (if i = j then 1 else 0) + (2 * M / ‖x‖) * (x i / ‖x‖) * (x j / ‖x‖)

/-- Explicit inverse matrix `g^{ij}(x) = δ_{ij} - (2 M / (‖x‖ + 2 M)) (x_i / ‖x‖) (x_j / ‖x‖)` of
`kerrSchildSliceMetric3 M x` on `{x ≠ 0}`. -/
def kerrSchildSliceInvMatrix3 (M : ℝ) (x : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) - (2 * M / (‖x‖ + 2 * M)) * (x i / ‖x‖) * (x j / ‖x‖)

/-- Future-directed unit timelike normal `N^μ(x)` to `{t = t₀}` in `kerrSchildMetric4 M`. -/
def kerrSchildSliceUnitNormal4 (M : ℝ) (x : Vec3) (μ : Fin 4) : ℝ :=
  if _ : μ = 0 then (‖x‖ + 2 * M) / Real.sqrt (‖x‖ * (‖x‖ + 2 * M))
  else -(2 * M / Real.sqrt (‖x‖ * (‖x‖ + 2 * M))) * (x ⟨μ.val - 1, by omega⟩ / ‖x‖)

/-- Induced second fundamental form `k_{ij}(x)` of any constant-`t` slice `{t = t₀} × {x ≠ 0}`
in `kerrSchildMetric4 M` with respect to `kerrSchildSliceUnitNormal4 M`. -/
def kerrSchildSliceSecondFund3 (M : ℝ) : Sym2Field3 :=
  fun x => Matrix.of fun i j =>
    (2 * M / (‖x‖ * Real.sqrt (‖x‖ * (‖x‖ + 2 * M)))) *
      ((2 + M / ‖x‖) * (x i / ‖x‖) * (x j / ‖x‖) - (if i = j then 1 else 0))

private lemma unit_vec3_sq {x : Vec3} (hx : x ≠ 0) :
    (x 0 / ‖x‖) ^ 2 + (x 1 / ‖x‖) ^ 2 + (x 2 / ‖x‖) ^ 2 = 1 := by
  have hr_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq := norm_sq_eq_sum_fin3 x
  field_simp [hr_ne]
  linarith

private lemma ks_lower_sliceUnitNormal4 {M : ℝ} (hM : 0 ≤ M) (t₀ : ℝ)
    {x : Vec3} (hx : x ≠ 0) (ν : Fin 4) :
    (∑ μ : Fin 4,
      kerrSchildMetric4 M (mkSpacetimePt4 t₀ x) μ ν * kerrSchildSliceUnitNormal4 M x μ) =
    if ν = 0 then -(‖x‖ / Real.sqrt (‖x‖ * (‖x‖ + 2 * M))) else 0 := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_ne : ‖x‖ ≠ 0 := ne_of_gt hr_pos
  let S : ℝ := Real.sqrt (‖x‖ * (‖x‖ + 2 * M))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hr_pos (by linarith))
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have hnorm_sq := norm_sq_eq_sum_fin3 x
  have hrad : ksRadius4 (mkSpacetimePt4 t₀ x) = ‖x‖ := by
    unfold ksRadius4; rw [spatialPart4_mkSpacetimePt4]
  have hp1 : mkSpacetimePt4 t₀ x 1 = x 0 := mkSpacetimePt4_succ t₀ x 0
  have hp2 : mkSpacetimePt4 t₀ x 2 = x 1 := mkSpacetimePt4_succ t₀ x 1
  have hp3 : mkSpacetimePt4 t₀ x 3 = x 2 := mkSpacetimePt4_succ t₀ x 2
  have hN0 : kerrSchildSliceUnitNormal4 M x 0 = (‖x‖ + 2 * M) / S := rfl
  have hN1 : kerrSchildSliceUnitNormal4 M x 1 = -(2 * M / S) * (x 0 / ‖x‖) := rfl
  have hN2 : kerrSchildSliceUnitNormal4 M x 2 = -(2 * M / S) * (x 1 / ‖x‖) := rfl
  have hN3 : kerrSchildSliceUnitNormal4 M x 3 = -(2 * M / S) * (x 2 / ‖x‖) := rfl
  change _ = if ν = 0 then -(‖x‖ / S) else 0
  fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_four, kerrSchildMetric4,
      Matrix.of_apply, minkowskiMetric4, Matrix.diagonal_apply, ksNullCov4, ksTimeCov4,
      ksUnitNormal4, hrad, hp1, hp2, hp3, hN0, hN1, hN2, hN3, Fin.isValue, Fin.reduceEq,
      ↓reduceIte] <;>
    field_simp [hr_ne, hS_ne]
  · linear_combination (4 * M ^ 2) * hnorm_sq
  · linear_combination (4 * M ^ 2 * x 0) * hnorm_sq
  · linear_combination (4 * M ^ 2 * x 1) * hnorm_sq
  · linear_combination (4 * M ^ 2 * x 2) * hnorm_sq

/-- Every constant-`t₀` slice `{t = t₀} × {x ≠ 0}` of `kerrSchildMetric4 M` (`M ≥ 0`) induces the
exact `3 + 1` geometric data `(kerrSchildSliceMetric3 M, kerrSchildSliceSecondFund3 M)`. -/
theorem inducesGeneralSliceData3_kerrSchildMetric4 {M : ℝ} (hM : 0 ≤ M) (t₀ : ℝ) :
    InducesGeneralSliceData3 (kerrSchildMetric4 M) t₀
      (kerrSchildSliceUnitNormal4 M)
      (kerrSchildSliceMetric3 M) (kerrSchildSliceSecondFund3 M)
      {x : Vec3 | x ≠ 0} where
  future_directed x hx := by
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [kerrSchildSliceUnitNormal4, ↓reduceDIte]
    exact div_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos hr_pos (by linarith)))
  unit_timelike x hx := by
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hprod_pos : 0 < ‖x‖ * (‖x‖ + 2 * M) := mul_pos hr_pos (by linarith)
    let S : ℝ := Real.sqrt (‖x‖ * (‖x‖ + 2 * M))
    have hS_sq : S ^ 2 = ‖x‖ * (‖x‖ + 2 * M) := Real.sq_sqrt (le_of_lt hprod_pos)
    have hS_ne : S ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hprod_pos)
    trans (∑ β : Fin 4,
      (∑ α : Fin 4,
        kerrSchildMetric4 M (mkSpacetimePt4 t₀ x) α β * kerrSchildSliceUnitNormal4 M x α) *
        kerrSchildSliceUnitNormal4 M x β)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => by rw [Finset.sum_mul]
    · simp_rw [ks_lower_sliceUnitNormal4 hM t₀ hx]
      have hN0 : kerrSchildSliceUnitNormal4 M x 0 = (‖x‖ + 2 * M) / S := rfl
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, hN0]
      change -(‖x‖ / S) * ((‖x‖ + 2 * M) / S) = -1
      field_simp [hS_ne]
      linarith [hS_sq]
  normal_orth x hx i := by
    rw [ks_lower_sliceUnitNormal4 hM t₀ hx]
    have hne : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ 0 := by intro h; cases h
    simp [hne]
  metric_eq x _ i j := by
    have hrad : ksRadius4 (mkSpacetimePt4 t₀ x) = ‖x‖ := by
      unfold ksRadius4; rw [spatialPart4_mkSpacetimePt4]
    have hi0 : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ 0 := by intro h; cases h
    have hj0 : (⟨j.val + 1, by omega⟩ : Fin 4) ≠ 0 := by intro h; cases h
    have hij : (⟨i.val + 1, by omega⟩ : Fin 4) = ⟨j.val + 1, by omega⟩ ↔ i = j := by
      constructor
      · intro h; ext; injection h; omega
      · intro h; subst h; rfl
    simp [kerrSchildMetric4, kerrSchildSliceMetric3, Matrix.of_apply, minkowskiMetric4,
      Matrix.diagonal_apply, ksNullCov4, ksTimeCov4, ksUnitNormal4, hrad, hi0, hj0, hij]
  secondFund_eq x hx i j := by
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hr_ne : ‖x‖ ≠ 0 := ne_of_gt hr_pos
    have hS_ne : Real.sqrt (‖x‖ * (‖x‖ + 2 * M)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hr_pos (by linarith)))
    have hp_dom : mkSpacetimePt4 t₀ x ∈ kerrSchildDomain4 := by
      change spatialPart4 (mkSpacetimePt4 t₀ x) ≠ 0
      simpa using hx
    have hrad : ksRadius4 (mkSpacetimePt4 t₀ x) = ‖x‖ := by
      unfold ksRadius4; rw [spatialPart4_mkSpacetimePt4]
    have hswap :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          kerrSchildMetric4 M (mkSpacetimePt4 t₀ x) μ ν * kerrSchildSliceUnitNormal4 M x μ *
            christoffel4 (kerrSchildMetric4 M) (mkSpacetimePt4 t₀ x) ν
              ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) =
        ∑ ν : Fin 4,
          (∑ μ : Fin 4,
            kerrSchildMetric4 M (mkSpacetimePt4 t₀ x) μ ν * kerrSchildSliceUnitNormal4 M x μ) *
          christoffel4 (kerrSchildMetric4 M) (mkSpacetimePt4 t₀ x) ν
            ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => by rw [Finset.sum_mul]
    rw [hswap]
    simp_rw [ks_lower_sliceUnitNormal4 hM t₀ hx]
    simp only [Fin.sum_univ_four, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_mul, add_zero]
    rw [christoffel4_kerrSchildMetric4 hp_dom]
    have hi0 : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ 0 := by intro h; cases h
    have hj0 : (⟨j.val + 1, by omega⟩ : Fin 4) ≠ 0 := by intro h; cases h
    have hij : (⟨i.val + 1, by omega⟩ : Fin 4) = ⟨j.val + 1, by omega⟩ ↔ i = j := by
      constructor
      · intro h; ext; injection h; omega
      · intro h; subst h; rfl
    unfold kerrSchildChristoffelFormula4 kerrSchildSliceSecondFund3
    simp only [Matrix.of_apply, ksNullCon4, ksNullCov4, ksTimeCon4, ksTimeCov4, ksUnitNormal4,
      ksAngProj4, hrad, hi0, hj0, hij, ne_eq, not_false_eq_true, and_true, ↓reduceIte,
      mkSpacetimePt4_succ]
    field_simp [hr_ne, hS_ne]
    ring

lemma isRiemannianMetric3_kerrSchildSliceMetric3 {M : ℝ} (hM : 0 ≤ M)
    {Ω : Set Vec3} (hΩ : Ω ⊆ {x : Vec3 | x ≠ 0}) :
    IsRiemannianMetric3 (kerrSchildSliceMetric3 M) Ω := by
  intro x hx
  have hx0 : x ≠ 0 := hΩ hx
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hH_nn : 0 ≤ 2 * M / ‖x‖ := div_nonneg (by linarith) (le_of_lt hr_pos)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, kerrSchildSliceMetric3, Matrix.of_apply]
    by_cases h : i = j
    · subst h; ring
    · have h' : ¬(j = i) := fun h2 => h h2.symm
      simp [h, h', mul_comm, mul_left_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, kerrSchildSliceMetric3, Matrix.of_apply,
      Fin.sum_univ_three]
    norm_num
    have hquad :
        v 0 * ((1 + 2 * M / ‖x‖ * (x 0 / ‖x‖) * (x 0 / ‖x‖)) * v 0 +
            2 * M / ‖x‖ * (x 0 / ‖x‖) * (x 1 / ‖x‖) * v 1 +
            2 * M / ‖x‖ * (x 0 / ‖x‖) * (x 2 / ‖x‖) * v 2) +
          v 1 * (2 * M / ‖x‖ * (x 1 / ‖x‖) * (x 0 / ‖x‖) * v 0 +
            (1 + 2 * M / ‖x‖ * (x 1 / ‖x‖) * (x 1 / ‖x‖)) * v 1 +
            2 * M / ‖x‖ * (x 1 / ‖x‖) * (x 2 / ‖x‖) * v 2) +
          v 2 * (2 * M / ‖x‖ * (x 2 / ‖x‖) * (x 0 / ‖x‖) * v 0 +
            2 * M / ‖x‖ * (x 2 / ‖x‖) * (x 1 / ‖x‖) * v 1 +
            (1 + 2 * M / ‖x‖ * (x 2 / ‖x‖) * (x 2 / ‖x‖)) * v 2) =
        (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 +
          (2 * M / ‖x‖) *
            ((x 0 / ‖x‖) * v 0 + (x 1 / ‖x‖) * v 1 + (x 2 / ‖x‖) * v 2) ^ 2 := by
      ring
    rw [hquad]
    have hextra : 0 ≤ (2 * M / ‖x‖) *
        ((x 0 / ‖x‖) * v 0 + (x 1 / ‖x‖) * v 1 + (x 2 / ‖x‖) * v 2) ^ 2 :=
      mul_nonneg hH_nn (sq_nonneg _)
    by_contra hle
    push Not at hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    apply hv; ext i; fin_cases i <;> assumption

lemma inv_kerrSchildSliceMetric3 {M : ℝ} (hM : 0 ≤ M) {x : Vec3} (hx : x ≠ 0) :
    (kerrSchildSliceMetric3 M x)⁻¹ = kerrSchildSliceInvMatrix3 M x := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_ne : ‖x‖ ≠ 0 := ne_of_gt hr_pos
  have hr2M_ne : ‖x‖ + 2 * M ≠ 0 := ne_of_gt (by linarith)
  have hnorm_sq := norm_sq_eq_sum_fin3 x
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Matrix.one_apply,
      kerrSchildSliceMetric3, kerrSchildSliceInvMatrix3, Matrix.of_apply, Fin.sum_univ_three,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hr_ne, hr2M_ne]
  · linear_combination (4 * M ^ 2 * (x 0) ^ 2) * hnorm_sq
  · linear_combination (4 * M ^ 2 * x 0 * x 1) * hnorm_sq
  · linear_combination (4 * M ^ 2 * x 0 * x 2) * hnorm_sq
  · linear_combination (4 * M ^ 2 * x 1 * x 0) * hnorm_sq
  · linear_combination (4 * M ^ 2 * (x 1) ^ 2) * hnorm_sq
  · linear_combination (4 * M ^ 2 * x 1 * x 2) * hnorm_sq
  · linear_combination (4 * M ^ 2 * x 2 * x 0) * hnorm_sq
  · linear_combination (4 * M ^ 2 * x 2 * x 1) * hnorm_sq
  · linear_combination (4 * M ^ 2 * (x 2) ^ 2) * hnorm_sq

private lemma hasFDerivAt_norm_vec3 {x : Vec3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Vec3 => ‖y‖)
      (∑ i : Fin 3, (x i / ‖x‖) • coordCLM3 i) x := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_ne : ‖x‖ ≠ 0 := ne_of_gt hr_pos
  have hrsq_ne : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≠ 0 := by
    rw [← norm_sq_eq_sum_fin3 x]; exact pow_ne_zero 2 hr_ne
  have hfn : (fun y : Vec3 => ‖y‖) =
      fun y : Vec3 => Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2) := by
    ext y; rw [← norm_sq_eq_sum_fin3 y, Real.sqrt_sq (norm_nonneg y)]
  rw [hfn]
  have hd0 : HasFDerivAt (fun y : Vec3 => (y 0) ^ 2) ((2 * x 0) • coordCLM3 0) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 0 x).pow 2
  have hd1 : HasFDerivAt (fun y : Vec3 => (y 1) ^ 2) ((2 * x 1) • coordCLM3 1) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 1 x).pow 2
  have hd2 : HasFDerivAt (fun y : Vec3 => (y 2) ^ 2) ((2 * x 2) • coordCLM3 2) x := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 2 x).pow 2
  have hds := ((hd0.fun_add hd1).fun_add hd2).sqrt hrsq_ne
  have hsqrt_eq : Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) = ‖x‖ := by
    rw [← norm_sq_eq_sum_fin3 x, Real.sqrt_sq (le_of_lt hr_pos)]
  rw [hsqrt_eq] at hds
  refine hds.congr_fderiv ?_
  ext v
  simp only [Fin.sum_univ_three, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  field_simp [hr_ne]

private lemma pderiv3_kerrSchildSliceMetric3 {M : ℝ} {x : Vec3} (hx : x ≠ 0)
    (a b d : Fin 3) :
    pderiv3 a (fun y => kerrSchildSliceMetric3 M y b d) x =
      (2 * M / ‖x‖ ^ 2) *
        ((if b = a then 1 else 0) * (x d / ‖x‖) +
         (x b / ‖x‖) * (if d = a then 1 else 0) -
         3 * (x a / ‖x‖) * (x b / ‖x‖) * (x d / ‖x‖)) := by
  have hr_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hev : (fun y : Vec3 => kerrSchildSliceMetric3 M y b d) =ᶠ[𝓝 x]
      fun y : Vec3 => (if b = d then (1 : ℝ) else 0) + (2 * M * y b * y d) * (‖y‖ ^ 3)⁻¹ := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hy_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    simp only [kerrSchildSliceMetric3, Matrix.of_apply]
    field_simp [hy_ne]
  have hpeq : pderiv3 a (fun y => kerrSchildSliceMetric3 M y b d) x =
      pderiv3 a (fun y : Vec3 =>
        (if b = d then (1 : ℝ) else 0) + (2 * M * y b * y d) * (‖y‖ ^ 3)⁻¹) x := by
    unfold pderiv3; rw [hev.fderiv_eq]
  rw [hpeq]
  have hdn := hasFDerivAt_norm_vec3 hx
  have hd_num : HasFDerivAt (fun y : Vec3 => 2 * M * y b * y d)
      ((2 * M * x d) • coordCLM3 b + (2 * M * x b) • coordCLM3 d) x := by
    have h1 := ((hasFDerivAt_coord3 b x).const_mul (2 * M)).fun_mul (hasFDerivAt_coord3 d x)
    refine h1.congr_fderiv ?_
    ext v
    change 2 * M * x b * v d + x d * (2 * M * v b) = 2 * M * x d * v b + 2 * M * x b * v d
    ring
  have hd_inv : HasFDerivAt (fun y : Vec3 => (‖y‖ ^ 3)⁻¹)
      ((-3 / ‖x‖ ^ 4) • (∑ i : Fin 3, (x i / ‖x‖) • coordCLM3 i)) x := by
    have h3ne : ‖x‖ ^ 3 ≠ 0 := pow_ne_zero 3 hr_ne
    refine (hasFDerivAt_inv_real (hdn.pow 3) h3ne).congr_fderiv ?_
    ext v
    simp only [_root_.smul_apply, smul_eq_mul]
    norm_num
    field_simp [hr_ne]
  have hd_all := (hasFDerivAt_const (if b = d then (1 : ℝ) else 0) x).fun_add
    (hd_num.fun_mul hd_inv)
  unfold pderiv3
  rw [hd_all.fderiv]
  simp only [_root_.add_apply, zero_add, _root_.smul_apply, smul_eq_mul]
  change (2 * M * x b * x d) *
      ((-3 / ‖x‖ ^ 4) * (∑ i : Fin 3, (x i / ‖x‖) * basisVec3 a i)) +
      (‖x‖ ^ 3)⁻¹ * ((2 * M * x d) * basisVec3 a b + (2 * M * x b) * basisVec3 a d) = _
  have hev_a : (∑ i : Fin 3, (x i / ‖x‖) * basisVec3 a i) = x a / ‖x‖ := by
    fin_cases a <;> simp [basisVec3_apply]
  rw [hev_a, basisVec3_apply a b, basisVec3_apply a d]
  field_simp [hr_ne]
  ring

/-- Exact 3D Levi-Civita Christoffel symbols `Γ^{(3)c}_{ab}(x)` of `kerrSchildSliceMetric3 M`. -/
theorem christoffel3_kerrSchildSliceMetric3 {M : ℝ} (hM : 0 ≤ M) {x : Vec3} (hx : x ≠ 0)
    (c a b : Fin 3) :
    christoffel3 (kerrSchildSliceMetric3 M) x c a b =
      (M / (‖x‖ * (‖x‖ + 2 * M))) * (x c / ‖x‖) *
        (2 * (if a = b then 1 else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖)) := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_ne : ‖x‖ ≠ 0 := ne_of_gt hr_pos
  have hr2M_ne : ‖x‖ + 2 * M ≠ 0 := ne_of_gt (by linarith)
  have hnorm_sq := norm_sq_eq_sum_fin3 x
  unfold christoffel3
  rw [inv_kerrSchildSliceMetric3 hM hx]
  have hK : ∀ d : Fin 3,
      pderiv3 a (fun y => kerrSchildSliceMetric3 M y b d) x +
      pderiv3 b (fun y => kerrSchildSliceMetric3 M y a d) x -
      pderiv3 d (fun y => kerrSchildSliceMetric3 M y a b) x =
        ((2 * M / ‖x‖ ^ 2) *
          (2 * (if a = b then 1 else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖))) * (x d / ‖x‖) := by
    intro d
    rw [pderiv3_kerrSchildSliceMetric3 hx a b d,
        pderiv3_kerrSchildSliceMetric3 hx b a d,
        pderiv3_kerrSchildSliceMetric3 hx d a b]
    have hba : (if b = a then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
      by_cases h : a = b
      · subst h; rfl
      · have h' : ¬(b = a) := fun h2 => h h2.symm; simp [h, h']
    have hda : (if d = a then (1 : ℝ) else 0) = if a = d then 1 else 0 := by
      by_cases h : a = d
      · subst h; rfl
      · have h' : ¬(d = a) := fun h2 => h h2.symm; simp [h, h']
    have hdb : (if d = b then (1 : ℝ) else 0) = if b = d then 1 else 0 := by
      by_cases h : b = d
      · subst h; rfl
      · have h' : ¬(d = b) := fun h2 => h h2.symm; simp [h, h']
    rw [hba, hda, hdb]
    ring
  simp_rw [hK]
  have hdot :
      (∑ d : Fin 3, kerrSchildSliceInvMatrix3 M x c d * (x d / ‖x‖)) =
        (‖x‖ / (‖x‖ + 2 * M)) * (x c / ‖x‖) := by
    fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, kerrSchildSliceInvMatrix3,
        Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [hr_ne, hr2M_ne]
    · linear_combination (2 * M * x 0) * hnorm_sq
    · linear_combination (2 * M * x 1) * hnorm_sq
    · linear_combination (2 * M * x 2) * hnorm_sq
  have hpull :
      (∑ d : Fin 3, kerrSchildSliceInvMatrix3 M x c d *
        (((2 * M / ‖x‖ ^ 2) *
          (2 * (if a = b then 1 else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖))) * (x d / ‖x‖))) =
      ((2 * M / ‖x‖ ^ 2) *
        (2 * (if a = b then 1 else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖))) *
        (∑ d : Fin 3, kerrSchildSliceInvMatrix3 M x c d * (x d / ‖x‖)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hpull, hdot]
  field_simp [hr_ne, hr2M_ne]

/-- Universal radial level-set trace and mean-curvature formulas on `(kerrSchildSliceMetric3 M,
kerrSchildSliceSecondFund3 M)` for any `F : Vec3 → ℝ` satisfying `∂_i F(x) = 2 x_i` and
`∂_a ∂_b F(x) = 2 δ_{ab}` (applicable simultaneously to `roundSphereDefiningFn3 r` and `normSq3`). -/
lemma kerrSchildSlice_radial_expansions3
    {M : ℝ} (hM : 0 ≤ M) {x : Vec3} (hx : x ≠ 0) {F : Vec3 → ℝ}
    (hF1 : ∀ i : Fin 3, pderiv3 i F x = 2 * x i)
    (hF2 : ∀ a b : Fin 3, pderiv3 a (pderiv3 b F) x = if b = a then 2 else 0) :
    surfaceTrace3 (kerrSchildSliceMetric3 M) (kerrSchildSliceSecondFund3 M) F x =
      -4 * M / (‖x‖ * Real.sqrt (‖x‖ * (‖x‖ + 2 * M))) ∧
    meanCurvature3 (kerrSchildSliceMetric3 M) F x =
      2 * ‖x‖ / (‖x‖ * Real.sqrt (‖x‖ * (‖x‖ + 2 * M))) := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr_ne : ‖x‖ ≠ 0 := ne_of_gt hr_pos
  have hr2M_pos : 0 < ‖x‖ + 2 * M := by linarith
  have hr2M_ne : ‖x‖ + 2 * M ≠ 0 := ne_of_gt hr2M_pos
  let S : ℝ := Real.sqrt (‖x‖ * (‖x‖ + 2 * M))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hr_pos hr2M_pos)
  have hS_ne : S ≠ 0 := ne_of_gt hS_pos
  have hS_sq : S ^ 2 = ‖x‖ * (‖x‖ + 2 * M) := Real.sq_sqrt (le_of_lt (mul_pos hr_pos hr2M_pos))
  let n : Fin 3 → ℝ := fun i => x i / ‖x‖
  have hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := unit_vec3_sq hx
  have hx_eq : ∀ i : Fin 3, x i = ‖x‖ * n i := fun i => (mul_div_cancel₀ (x i) hr_ne).symm
  have hF1' : ∀ i : Fin 3, pderiv3 i F x = 2 * ‖x‖ * n i := fun i => by
    rw [hF1 i, hx_eq i]; ring
  have hgrad : gradNorm3 (kerrSchildSliceMetric3 M) F x = 2 * ‖x‖ ^ 2 / S := by
    unfold gradNorm3
    rw [inv_kerrSchildSliceMetric3 hM hx]
    have hsum :
        (∑ a : Fin 3, ∑ b : Fin 3,
          kerrSchildSliceInvMatrix3 M x a b * pderiv3 a F x * pderiv3 b F x) =
        (2 * ‖x‖ ^ 2 / S) ^ 2 := by
      have hid :
          (∑ a : Fin 3, ∑ b : Fin 3,
            kerrSchildSliceInvMatrix3 M x a b * pderiv3 a F x * pderiv3 b F x) =
          4 * ‖x‖ ^ 2 * ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2) -
            4 * ‖x‖ ^ 2 * (2 * M / (‖x‖ + 2 * M)) *
              ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2) ^ 2 := by
        simp only [hF1', kerrSchildSliceInvMatrix3, Matrix.of_apply, Fin.sum_univ_three]
        norm_num
        dsimp [n]
        ring
      rw [hid, hn]
      field_simp [hr2M_ne, hS_ne]
      rw [hS_sq]
      ring
    rw [hsum, Real.sqrt_sq (by positivity)]
  have hN : ∀ a : Fin 3,
      unitNormal3 (kerrSchildSliceMetric3 M) F x a = (S / (‖x‖ + 2 * M)) * n a := by
    intro a
    unfold unitNormal3
    rw [hgrad, inv_kerrSchildSliceMetric3 hM hx]
    have hnum : (∑ b : Fin 3, kerrSchildSliceInvMatrix3 M x a b * pderiv3 b F x) =
        2 * ‖x‖ * n a * (1 - (2 * M / (‖x‖ + 2 * M)) * ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2)) := by
      fin_cases a <;>
        simp only [hF1', kerrSchildSliceInvMatrix3, Matrix.of_apply, Fin.sum_univ_three] <;>
        norm_num <;>
        (dsimp [n]; ring)
    rw [hnum, hn]
    field_simp [hr_ne, hr2M_ne, hS_ne]
    ring
  have hP : ∀ a b : Fin 3,
      tangentialProj3 (kerrSchildSliceMetric3 M) F x a b =
        (if a = b then 1 else 0) - n a * n b := by
    intro a b
    unfold tangentialProj3
    rw [inv_kerrSchildSliceMetric3 hM hx, hN a, hN b]
    simp only [kerrSchildSliceInvMatrix3, Matrix.of_apply]
    dsimp [n]
    field_simp [hr_ne, hr2M_ne]
    rw [hS_sq]
    ring
  refine ⟨?_, ?_⟩
  · unfold surfaceTrace3
    simp_rw [hP, kerrSchildSliceSecondFund3]
    have htr_id :
        (∑ a : Fin 3, ∑ b : Fin 3,
          ((if a = b then (1 : ℝ) else 0) - n a * n b) *
            ((2 * M / (‖x‖ * S)) * ((2 + M / ‖x‖) * n a * n b - (if a = b then 1 else 0)))) =
        (2 * M / (‖x‖ * S)) *
          ((2 + M / ‖x‖) *
            (((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2) - ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2) ^ 2) -
           (3 - ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2))) := by
      simp only [Fin.sum_univ_three]; norm_num; ring
    change (∑ a : Fin 3, ∑ b : Fin 3,
      ((if a = b then (1 : ℝ) else 0) - n a * n b) *
        ((2 * M / (‖x‖ * S)) * ((2 + M / ‖x‖) * n a * n b - (if a = b then 1 else 0)))) =
      -4 * M / (‖x‖ * S)
    rw [htr_id, hn]
    ring
  · unfold meanCurvature3
    rw [hgrad]
    simp_rw [hP, christoffel3_kerrSchildSliceMetric3 hM hx, hF1', hF2]
    have hH_id :
        (∑ a : Fin 3, ∑ b : Fin 3,
          ((if a = b then (1 : ℝ) else 0) - n a * n b) *
            ((if b = a then (2 : ℝ) else 0) -
              ∑ c : Fin 3,
                ((M / (‖x‖ * (‖x‖ + 2 * M))) * (x c / ‖x‖) *
                  (2 * (if a = b then 1 else 0) - 3 * (x a / ‖x‖) * (x b / ‖x‖))) *
                (2 * ‖x‖ * n c))) =
        2 * (3 - ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2)) -
          2 * ‖x‖ * (M / (‖x‖ * (‖x‖ + 2 * M))) * ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2) *
            (2 * (3 - ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2)) -
             3 * (((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2) -
                  ((n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2) ^ 2)) := by
      simp only [Fin.sum_univ_three]; norm_num; dsimp [n]; ring
    change (2 * ‖x‖ ^ 2 / S)⁻¹ * _ = 2 * ‖x‖ / (‖x‖ * S)
    rw [hH_id, hn]
    field_simp [hr_ne, hr2M_ne, hS_ne]
    rw [hS_sq]
    ring

/-- **Interior compact trapped surfaces**: on every constant-`t` slice of `kerrSchildMetric4 M`
(`M > 0`), every round `2`-sphere of radius `0 < r < 2 M` is an exact compact trapped surface
`IsTrappedSurface3`. -/
theorem isTrappedSurface3_kerrSchildSlice_interior
    {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (hr_lt : r < 2 * M)
    {Ω : Set Vec3} (hsub : (roundSphere3 r hr).carrier ⊆ Ω) :
    IsTrappedSurface3 (kerrSchildSliceMetric3 M) (kerrSchildSliceSecondFund3 M)
      (roundSphere3 r hr) Ω := by
  refine ⟨hsub, fun x hx => ?_⟩
  have hnorm_sq : ‖x‖ ^ 2 = r ^ 2 := by
    change roundSphereDefiningFn3 r x = 0 at hx
    unfold roundSphereDefiningFn3 at hx
    linarith
  have hnorm_eq : ‖x‖ = r := by
    nlinarith [norm_nonneg x]
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hF1 : ∀ i : Fin 3, pderiv3 i (roundSphere3 r hr).definingFn x = 2 * x i :=
    fun i => pderiv3_norm_sq_sub i (r ^ 2) x
  have hF2 : ∀ a b : Fin 3,
      pderiv3 a (pderiv3 b (roundSphere3 r hr).definingFn) x = if b = a then 2 else 0 :=
    fun a b => pderiv3_pderiv3_norm_sq_sub a b (r ^ 2) x
  obtain ⟨htr, hH⟩ := kerrSchildSlice_radial_expansions3 (le_of_lt hM) hx_ne hF1 hF2
  rw [htr, hH, hnorm_eq]
  have hden_pos : 0 < r * Real.sqrt (r * (r + 2 * M)) :=
    mul_pos hr (Real.sqrt_pos.mpr (mul_pos hr (by linarith)))
  have hplus :
      -4 * M / (r * Real.sqrt (r * (r + 2 * M))) +
        2 * r / (r * Real.sqrt (r * (r + 2 * M))) =
      (2 * r - 4 * M) / (r * Real.sqrt (r * (r + 2 * M))) := by ring
  have hminus :
      -4 * M / (r * Real.sqrt (r * (r + 2 * M))) -
        2 * r / (r * Real.sqrt (r * (r + 2 * M))) =
      -(2 * r + 4 * M) / (r * Real.sqrt (r * (r + 2 * M))) := by ring
  rw [hplus, hminus]
  exact ⟨div_neg_of_neg_of_pos (by linarith) hden_pos,
         div_neg_of_neg_of_pos (by linarith) hden_pos⟩

lemma roundSphere3_carrier_subset_nonzero {r : ℝ} (hr : 0 < r) :
    (roundSphere3 r hr).carrier ⊆ {x : Vec3 | x ≠ 0} := by
  intro x hx h0
  change roundSphereDefiningFn3 r x = 0 at hx
  unfold roundSphereDefiningFn3 at hx
  rw [h0, norm_zero] at hx
  nlinarith

/-- **Universal exterior non-trapping theorem**: on `{2 M ≤ ‖x‖}` (and any subset `Ω` thereof),
`(kerrSchildSliceMetric3 M, kerrSchildSliceSecondFund3 M)` (`M > 0`) contains *no* compact
embedded `C²` trapped `2`-surface `S : ClosedSurface3` of *any* topology, genus, or shape. -/
theorem no_trapped_surface_kerrSchildSlice_exterior
    {M : ℝ} (hM : 0 < M) {Ω : Set Vec3} (hΩ : Ω ⊆ {x : Vec3 | 2 * M ≤ ‖x‖})
    (S : ClosedSurface3) :
    ¬ IsTrappedSurface3 (kerrSchildSliceMetric3 M) (kerrSchildSliceSecondFund3 M) S Ω := by
  have hΩ_ne : Ω ⊆ {x : Vec3 | x ≠ 0} := by
    intro x hx h0
    have hle : 2 * M ≤ ‖x‖ := hΩ hx
    rw [h0, norm_zero] at hle
    linarith
  refine no_trapped_surface_of_radial_barrier3
    (isRiemannianMetric3_kerrSchildSliceMetric3 (le_of_lt hM) hΩ_ne)
    (fun p hpΩ hp_ne => ?_) S
  have hp_ge : 2 * M ≤ ‖p‖ := hΩ hpΩ
  obtain ⟨htr, hH⟩ := kerrSchildSlice_radial_expansions3 (le_of_lt hM) hp_ne
    (fun i => pderiv3_normSq3 i p) (fun a b => pderiv3_pderiv3_normSq3 a b p)
  rw [htr, hH]
  have hsum :
      -4 * M / (‖p‖ * Real.sqrt (‖p‖ * (‖p‖ + 2 * M))) +
        2 * ‖p‖ / (‖p‖ * Real.sqrt (‖p‖ * (‖p‖ + 2 * M))) =
      (2 * ‖p‖ - 4 * M) / (‖p‖ * Real.sqrt (‖p‖ * (‖p‖ + 2 * M))) := by ring
  rw [hsum]
  have hr_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hden_pos : 0 < ‖p‖ * Real.sqrt (‖p‖ * (‖p‖ + 2 * M)) :=
    mul_pos hr_pos (Real.sqrt_pos.mpr (mul_pos hr_pos (by linarith)))
  exact div_nonneg (by linarith) (le_of_lt hden_pos)

/-! ### 5. Christodoulou future null infinity (`ℐ⁺`) completeness on `kerrSchildExterior4 M` -/

/-- Outgoing future-complete radial null generator
`p_M(s) = (s + 4 M log((2 M + s) / (2 M)), (4 M + s) e₁)` in `kerrSchildExterior4 M` (`s ≥ 0`). -/
def kerrSchildOutgoingGenerator4 (M : ℝ) (s : ℝ) : SpacetimePt4 :=
  mkSpacetimePt4 (s + 4 * M * Real.log ((2 * M + s) / (2 * M))) ((4 * M + s) • basisVec3 0)

/-- Parallel-transported normalized ingoing null transversal
`Lbar_M(s) = ((2 M + s) / (4 M + s)) (e₀ - e₁)` along `kerrSchildOutgoingGenerator4 M`. -/
def kerrSchildIngoingTransversal4 (M : ℝ) (s : ℝ) : SpacetimePt4 :=
  ((2 * M + s) / (4 * M + s)) • (basisE4 0 - basisE4 1)

@[simp] private lemma kerrSchildOutgoingGenerator4_zero (M s : ℝ) :
    kerrSchildOutgoingGenerator4 M s 0 = s + 4 * M * Real.log ((2 * M + s) / (2 * M)) := rfl

@[simp] private lemma kerrSchildOutgoingGenerator4_one (M s : ℝ) :
    kerrSchildOutgoingGenerator4 M s 1 = 4 * M + s :=
  (mkSpacetimePt4_succ _ ((4 * M + s) • basisVec3 0) 0).trans (by simp [basisVec3_apply])

@[simp] private lemma kerrSchildOutgoingGenerator4_two (M s : ℝ) :
    kerrSchildOutgoingGenerator4 M s 2 = 0 :=
  (mkSpacetimePt4_succ _ ((4 * M + s) • basisVec3 0) 1).trans (by simp [basisVec3_apply])

@[simp] private lemma kerrSchildOutgoingGenerator4_three (M s : ℝ) :
    kerrSchildOutgoingGenerator4 M s 3 = 0 :=
  (mkSpacetimePt4_succ _ ((4 * M + s) • basisVec3 0) 2).trans (by simp [basisVec3_apply])

@[simp] private lemma kerrSchildIngoingTransversal4_zero (M s : ℝ) :
    kerrSchildIngoingTransversal4 M s 0 = (2 * M + s) / (4 * M + s) := by
  simp [kerrSchildIngoingTransversal4, basisE4]

@[simp] private lemma kerrSchildIngoingTransversal4_one (M s : ℝ) :
    kerrSchildIngoingTransversal4 M s 1 = -((2 * M + s) / (4 * M + s)) := by
  simp [kerrSchildIngoingTransversal4, basisE4]

@[simp] private lemma kerrSchildIngoingTransversal4_two (M s : ℝ) :
    kerrSchildIngoingTransversal4 M s 2 = 0 := by
  simp [kerrSchildIngoingTransversal4, basisE4]

@[simp] private lemma kerrSchildIngoingTransversal4_three (M s : ℝ) :
    kerrSchildIngoingTransversal4 M s 3 = 0 := by
  simp [kerrSchildIngoingTransversal4, basisE4]

private lemma ksRadius4_kerrSchildOutgoingGenerator4 {M s : ℝ} (hM : 0 < M) (hs : -2 * M < s) :
    ksRadius4 (kerrSchildOutgoingGenerator4 M s) = 4 * M + s := by
  have hsq := ksRadius4_sq (kerrSchildOutgoingGenerator4 M s)
  simp only [kerrSchildOutgoingGenerator4_one, kerrSchildOutgoingGenerator4_two,
    kerrSchildOutgoingGenerator4_three] at hsq
  have hnn : 0 ≤ ksRadius4 (kerrSchildOutgoingGenerator4 M s) := by
    unfold ksRadius4; exact norm_nonneg _
  nlinarith

private lemma hasDerivAt_ksOutgoing_zero {M s : ℝ} (hM : 0 < M) (hs : -2 * M < s) :
    HasDerivAt (fun τ => kerrSchildOutgoingGenerator4 M τ 0)
      ((6 * M + s) / (2 * M + s)) s := by
  have h2M_pos : 0 < 2 * M := by linarith
  have h2Ms_pos : 0 < 2 * M + s := by linarith
  have h2M_ne : 2 * M ≠ 0 := ne_of_gt h2M_pos
  have h2Ms_ne : 2 * M + s ≠ 0 := ne_of_gt h2Ms_pos
  have hrat_ne : (2 * M + s) / (2 * M) ≠ 0 := div_ne_zero h2Ms_ne h2M_ne
  have hlin : HasDerivAt (fun τ : ℝ => (2 * M + τ) / (2 * M)) (1 / (2 * M)) s := by
    simpa using ((hasDerivAt_id' s).const_add (2 * M)).div_const (2 * M)
  have hlog := hlin.log hrat_ne
  have hall := (hasDerivAt_id' s).add (hlog.const_mul (4 * M))
  change HasDerivAt (fun τ : ℝ => τ + 4 * M * Real.log ((2 * M + τ) / (2 * M)))
    ((6 * M + s) / (2 * M + s)) s
  refine hall.congr_deriv ?_
  set u : ℝ := 2 * M + s
  have hu_pos : 0 < u := h2Ms_pos
  have h6 : 6 * M + s = 4 * M + u := by dsimp [u]; ring
  change 1 + 4 * M * (1 / (2 * M) / (u / (2 * M))) = (6 * M + s) / u
  rw [h6]
  field_simp
  ring

private lemma deriv2_ksOutgoing_zero {M s : ℝ} (hM : 0 < M) (hs : -2 * M < s) :
    deriv (deriv (fun τ => kerrSchildOutgoingGenerator4 M τ 0)) s =
      -4 * M / (2 * M + s) ^ 2 := by
  have h2Ms_ne : 2 * M + s ≠ 0 := ne_of_gt (by linarith)
  have hopen : IsOpen {τ : ℝ | -2 * M < τ} := isOpen_lt continuous_const continuous_id
  have hev : deriv (fun τ => kerrSchildOutgoingGenerator4 M τ 0) =ᶠ[𝓝 s]
      fun τ => (6 * M + τ) / (2 * M + τ) := by
    filter_upwards [hopen.mem_nhds hs] with τ hτ
    exact (hasDerivAt_ksOutgoing_zero hM hτ).deriv
  rw [hev.deriv_eq]
  have hd_num : HasDerivAt (fun τ : ℝ => 6 * M + τ) 1 s := by
    simpa using (hasDerivAt_id' s).const_add (6 * M)
  have hd_den : HasDerivAt (fun τ : ℝ => 2 * M + τ) 1 s := by
    simpa using (hasDerivAt_id' s).const_add (2 * M)
  refine (hd_num.div hd_den h2Ms_ne |>.congr_deriv ?_).deriv
  field_simp [h2Ms_ne]
  ring

/-- **Exterior Christodoulou future null infinity (`ℐ⁺`) completeness theorem**:
For every mass parameter `M > 0`, the exterior asymptotically flat region
`kerrSchildExterior4 M = {p ∈ ℝ^{1+3} | 2 M < ‖spatialPart4 p‖}` of `kerrSchildMetric4 M` satisfies
Christodoulou's future null infinity completeness criterion
`HasCompleteFutureNullInfinityAlongGenerator4` along `kerrSchildOutgoingGenerator4 M` with
parallel-transported ingoing transversal `kerrSchildIngoingTransversal4 M`. -/
theorem hasCompleteFutureNullInfinityAlongGenerator4_kerrSchildExterior4
    {M : ℝ} (hM : 0 < M) :
    HasCompleteFutureNullInfinityAlongGenerator4 (kerrSchildMetric4 M)
      (kerrSchildExterior4 M)
      (kerrSchildOutgoingGenerator4 M) (kerrSchildIngoingTransversal4 M) := by
  have h2M_ne : 2 * M ≠ 0 := ne_of_gt (by linarith)
  have hd1 : ∀ s : ℝ, deriv (fun τ => kerrSchildOutgoingGenerator4 M τ 1) s = 1 := by
    intro s
    have hfn : (fun τ => kerrSchildOutgoingGenerator4 M τ 1) = fun τ => 4 * M + τ := by
      ext τ; simp
    rw [hfn]
    exact ((hasDerivAt_id' s).const_add (4 * M)).deriv
  have hd2 : ∀ s : ℝ, deriv (fun τ => kerrSchildOutgoingGenerator4 M τ 2) s = 0 := by
    intro s; simp
  have hd3 : ∀ s : ℝ, deriv (fun τ => kerrSchildOutgoingGenerator4 M τ 3) s = 0 := by
    intro s; simp
  refine
    { outgoing_complete := ?_
      transversal_null := ?_
      cross_norm := ?_
      parallel_transport := ?_
      ingoing_arbitrarily_long := ?_ }
  · intro T hT
    have hmaps : MapsTo (kerrSchildOutgoingGenerator4 M) (Ico 0 T) (kerrSchildExterior4 M) := by
      intro s hs
      change 2 * M < ksRadius4 (kerrSchildOutgoingGenerator4 M s)
      rw [ksRadius4_kerrSchildOutgoingGenerator4 hM (by linarith [hs.1])]
      linarith [hs.1]
    have hnull : ∀ s ∈ Ico 0 T,
        ∑ α : Fin 4, ∑ β : Fin 4,
          kerrSchildMetric4 M (kerrSchildOutgoingGenerator4 M s) α β *
            deriv (fun τ => kerrSchildOutgoingGenerator4 M τ α) s *
            deriv (fun τ => kerrSchildOutgoingGenerator4 M τ β) s = 0 := by
      intro s hs
      have hs_nn : 0 ≤ s := hs.1
      have hs_gt : -2 * M < s := by linarith [hs_nn]
      have h2Ms_pos : 0 < 2 * M + s := by linarith [hs.1]
      have h4Ms_pos : 0 < 4 * M + s := by linarith [hs.1]
      have h4Ms_ne : 4 * M + s ≠ 0 := ne_of_gt h4Ms_pos
      have hr_eq := ksRadius4_kerrSchildOutgoingGenerator4 hM hs_gt
      have hd0_s := (hasDerivAt_ksOutgoing_zero hM hs_gt).deriv
      have hn0 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 0 = 0 := by simp [ksUnitNormal4]
      have hn1 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 1 = 1 := by
        simp [ksUnitNormal4, hr_eq, div_self h4Ms_ne]
      simp only [Fin.sum_univ_four, hd0_s, hd1 s, hd2 s, hd3 s, kerrSchildMetric4, Matrix.of_apply,
        minkowskiMetric4, Matrix.diagonal_apply, ksNullCov4, ksTimeCov4, hr_eq, hn0, hn1,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      field_simp
      ring
    refine ⟨hT, ⟨hmaps, ?_, ?_, ?_, ?_⟩, hnull⟩
    · intro μ
      fin_cases μ
      · intro s hs
        have h2Ms_ne : 2 * M + s ≠ 0 := ne_of_gt (by linarith [hs.1])
        have hrat_ne : (2 * M + s) / (2 * M) ≠ 0 := div_ne_zero h2Ms_ne h2M_ne
        have hcd : ContDiffAt ℝ 2
            (fun τ : ℝ => τ + 4 * M * Real.log ((2 * M + τ) / (2 * M))) s :=
          contDiffAt_id.add (contDiffAt_const.mul
            (((contDiffAt_const.add contDiffAt_id).div_const (2 * M)).log hrat_ne))
        exact hcd.contDiffWithinAt
      · simp only [Fin.mk_one, kerrSchildOutgoingGenerator4_one]
        exact (contDiff_const.add contDiff_id).contDiffOn
      · simp only [Fin.reduceFinMk, kerrSchildOutgoingGenerator4_two]
        exact contDiff_const.contDiffOn
      · simp only [Fin.reduceFinMk, kerrSchildOutgoingGenerator4_three]
        exact contDiff_const.contDiffOn
    · intro s hs
      rw [(hasDerivAt_ksOutgoing_zero hM (by linarith [hs.1])).deriv]
      exact div_pos (by linarith [hs.1]) (by linarith [hs.1])
    · intro s hs; linarith [hnull s hs]
    · intro s hs ρ
      have hs_nn : 0 ≤ s := hs.1
      have hs_gt : -2 * M < s := by linarith [hs_nn]
      have h2Ms_pos : 0 < 2 * M + s := by linarith [hs.1]
      have h4Ms_pos : 0 < 4 * M + s := by linarith [hs.1]
      have h2Ms_ne : 2 * M + s ≠ 0 := ne_of_gt h2Ms_pos
      have h4Ms_ne : 4 * M + s ≠ 0 := ne_of_gt h4Ms_pos
      have hp_dom : kerrSchildOutgoingGenerator4 M s ∈ kerrSchildDomain4 :=
        kerrSchildExterior4_subset_domain (le_of_lt hM) (hmaps hs)
      have hr_eq := ksRadius4_kerrSchildOutgoingGenerator4 hM hs_gt
      have hd0_s := (hasDerivAt_ksOutgoing_zero hM hs_gt).deriv
      have hn0 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 0 = 0 := by simp [ksUnitNormal4]
      have hn1 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 1 = 1 := by
        simp [ksUnitNormal4, hr_eq, div_self h4Ms_ne]
      have hn2 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 2 = 0 := by simp [ksUnitNormal4]
      have hn3 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 3 = 0 := by simp [ksUnitNormal4]
      have hP00 : ksAngProj4 (kerrSchildOutgoingGenerator4 M s) 0 0 = 0 := by simp [ksAngProj4, hn0]
      have hP01 : ksAngProj4 (kerrSchildOutgoingGenerator4 M s) 0 1 = 0 := by simp [ksAngProj4, hn0]
      have hP10 : ksAngProj4 (kerrSchildOutgoingGenerator4 M s) 1 0 = 0 := by simp [ksAngProj4, hn0]
      have hP11 : ksAngProj4 (kerrSchildOutgoingGenerator4 M s) 1 1 = 0 := by simp [ksAngProj4, hn1]
      simp_rw [christoffel4_kerrSchildMetric4 hp_dom]
      simp only [Fin.sum_univ_four, hd0_s, hd1 s, hd2 s, hd3 s, mul_zero, zero_mul, add_zero,
        zero_add, kerrSchildChristoffelFormula4, ksNullCon4, ksNullCov4, ksTimeCov4, hr_eq,
        hn0, hn1, hP00, hP01, hP10, hP11, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      fin_cases ρ
      · simp only [Fin.zero_eta, deriv2_ksOutgoing_zero hM hs_gt, ksTimeCon4, hn0, ↓reduceIte]
        field_simp
        ring
      · have hdd1 : deriv (deriv (fun τ => kerrSchildOutgoingGenerator4 M τ 1)) s = 0 := by
          have : deriv (fun τ => kerrSchildOutgoingGenerator4 M τ 1) = fun _ => 1 := funext hd1
          rw [this]; simp
        simp only [Fin.mk_one, hdd1, ksTimeCon4, hn1, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        field_simp
        ring
      · simp [ksTimeCon4, hn2]
      · simp [ksTimeCon4, hn3]
  · intro s hs
    have hs_gt : -2 * M < s := by linarith
    have h4Ms_ne : 4 * M + s ≠ 0 := ne_of_gt (by linarith)
    have hr_eq := ksRadius4_kerrSchildOutgoingGenerator4 hM hs_gt
    have hn0 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 0 = 0 := by simp [ksUnitNormal4]
    have hn1 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 1 = 1 := by
      simp [ksUnitNormal4, hr_eq, div_self h4Ms_ne]
    refine ⟨?_, ?_⟩
    · rw [kerrSchildIngoingTransversal4_zero]
      exact div_pos (by linarith) (by linarith)
    · simp only [Fin.sum_univ_four, kerrSchildIngoingTransversal4_zero,
        kerrSchildIngoingTransversal4_one, kerrSchildIngoingTransversal4_two,
        kerrSchildIngoingTransversal4_three, kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4,
        Matrix.diagonal_apply, ksNullCov4, ksTimeCov4, hn0, hn1, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      ring
  · intro s hs
    have hs_gt : -2 * M < s := by linarith
    have h2Ms_ne : 2 * M + s ≠ 0 := ne_of_gt (by linarith)
    have h4Ms_ne : 4 * M + s ≠ 0 := ne_of_gt (by linarith)
    have hr_eq := ksRadius4_kerrSchildOutgoingGenerator4 hM hs_gt
    have hd0_s := (hasDerivAt_ksOutgoing_zero hM hs_gt).deriv
    have hn0 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 0 = 0 := by simp [ksUnitNormal4]
    have hn1 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 1 = 1 := by
      simp [ksUnitNormal4, hr_eq, div_self h4Ms_ne]
    simp only [Fin.sum_univ_four, hd0_s, hd1 s, hd2 s, hd3 s, kerrSchildIngoingTransversal4_zero,
      kerrSchildIngoingTransversal4_one, kerrSchildIngoingTransversal4_two,
      kerrSchildIngoingTransversal4_three, kerrSchildMetric4, Matrix.of_apply, minkowskiMetric4,
      Matrix.diagonal_apply, ksNullCov4, ksTimeCov4, hr_eq, hn0, hn1, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [h2Ms_ne, h4Ms_ne]
    ring
  · intro s hs ρ
    have hs_gt : -2 * M < s := by linarith
    have h2Ms_ne : 2 * M + s ≠ 0 := ne_of_gt (by linarith)
    have h4Ms_ne : 4 * M + s ≠ 0 := ne_of_gt (by linarith)
    have hp_ext : kerrSchildOutgoingGenerator4 M s ∈ kerrSchildExterior4 M := by
      change 2 * M < ksRadius4 (kerrSchildOutgoingGenerator4 M s)
      rw [ksRadius4_kerrSchildOutgoingGenerator4 hM hs_gt]; linarith
    have hp_dom := kerrSchildExterior4_subset_domain (le_of_lt hM) hp_ext
    have hr_eq := ksRadius4_kerrSchildOutgoingGenerator4 hM hs_gt
    have hd0_s := (hasDerivAt_ksOutgoing_zero hM hs_gt).deriv
    have hn0 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 0 = 0 := by simp [ksUnitNormal4]
    have hn1 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 1 = 1 := by
      simp [ksUnitNormal4, hr_eq, div_self h4Ms_ne]
    have hn2 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 2 = 0 := by simp [ksUnitNormal4]
    have hn3 : ksUnitNormal4 (kerrSchildOutgoingGenerator4 M s) 3 = 0 := by simp [ksUnitNormal4]
    have hP00 : ksAngProj4 (kerrSchildOutgoingGenerator4 M s) 0 0 = 0 := by simp [ksAngProj4, hn0]
    have hP01 : ksAngProj4 (kerrSchildOutgoingGenerator4 M s) 0 1 = 0 := by simp [ksAngProj4, hn0]
    have hP10 : ksAngProj4 (kerrSchildOutgoingGenerator4 M s) 1 0 = 0 := by simp [ksAngProj4, hn0]
    have hP11 : ksAngProj4 (kerrSchildOutgoingGenerator4 M s) 1 1 = 0 := by simp [ksAngProj4, hn1]
    have hd_lam : HasDerivAt (fun τ : ℝ => (2 * M + τ) / (4 * M + τ))
        (2 * M / (4 * M + s) ^ 2) s := by
      have hnum : HasDerivAt (fun τ : ℝ => 2 * M + τ) 1 s := by
        simpa using (hasDerivAt_id' s).const_add (2 * M)
      have hden : HasDerivAt (fun τ : ℝ => 4 * M + τ) 1 s := by
        simpa using (hasDerivAt_id' s).const_add (4 * M)
      refine (hnum.div hden h4Ms_ne).congr_deriv ?_
      field_simp [h4Ms_ne]; ring
    simp_rw [christoffel4_kerrSchildMetric4 hp_dom]
    simp only [Fin.sum_univ_four, hd0_s, hd1 s, hd2 s, hd3 s, kerrSchildIngoingTransversal4_zero,
      kerrSchildIngoingTransversal4_one, kerrSchildIngoingTransversal4_two,
      kerrSchildIngoingTransversal4_three, kerrSchildChristoffelFormula4, ksNullCon4, ksNullCov4,
      ksTimeCov4, hr_eq, hn0, hn1, hP00, hP01, hP10, hP11, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add]
    fin_cases ρ
    · simp only [Fin.zero_eta, kerrSchildIngoingTransversal4_zero, ksTimeCon4, hn0, ↓reduceIte]
      rw [hd_lam.deriv]
      field_simp
      ring
    · simp only [Fin.mk_one, kerrSchildIngoingTransversal4_one, ksTimeCon4, hn1, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
      have hd_neg : deriv (fun τ : ℝ => -((2 * M + τ) / (4 * M + τ))) s =
          -(2 * M / (4 * M + s) ^ 2) := hd_lam.neg.deriv
      rw [hd_neg]
      field_simp
      ring
    · simp [ksTimeCon4, hn2]
    · simp [ksTimeCon4, hn3]
  · intro A₀ hA₀
    refine ⟨A₀, le_of_lt hA₀, fun s hs => ?_⟩
    have hs_nn : 0 ≤ s := le_trans (le_of_lt hA₀) hs
    let t_s : ℝ := s + 4 * M * Real.log ((2 * M + s) / (2 * M))
    let r_s : ℝ := 4 * M + s
    let lam_s : ℝ := (2 * M + s) / (4 * M + s)
    have hlam_pos : 0 < lam_s := div_pos (by linarith) (by linarith)
    have hlam_le1 : lam_s ≤ 1 := by
      dsimp [lam_s]; rw [div_le_one (by linarith)]; linarith
    refine ⟨kerrSchildIngoingRay4 t_s r_s lam_s, ?_, ?_, ?_⟩
    · ext μ
      fin_cases μ <;> simp [kerrSchildIngoingRay4, kerrSchildOutgoingGenerator4, t_s, r_s]
    · intro μ
      fin_cases μ
      · simp only [Fin.zero_eta, kerrSchildIngoingRay4_apply_zero,
          kerrSchildIngoingTransversal4_zero]
        exact (((hasDerivAt_id' (0 : ℝ)).const_mul lam_s).const_add t_s
          |>.congr_deriv (by dsimp [lam_s]; ring)).deriv
      · simp only [Fin.mk_one, kerrSchildIngoingRay4_apply_one,
          kerrSchildIngoingTransversal4_one]
        exact ((hasDerivAt_const (0 : ℝ) r_s).sub ((hasDerivAt_id' (0 : ℝ)).const_mul lam_s)
          |>.congr_deriv (by dsimp [lam_s]; ring)).deriv
      · simp
      · simp
    · have hgt_2M : ∀ τ ∈ Ico 0 A₀, 2 * M < r_s - lam_s * τ := by
        intro τ hτ
        have hmul_le : lam_s * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right hlam_le1 hτ.1
        dsimp [r_s]
        linarith [hτ.2]
      refine isFutureNullGeodesicOn4_kerrSchildIngoingRay4_on M hA₀ hlam_pos
        (fun τ hτ => by linarith [hgt_2M τ hτ]) ?_
      intro τ hτ
      change 2 * M < ksRadius4 (kerrSchildIngoingRay4 t_s r_s lam_s τ)
      rw [ksRadius4_kerrSchildIngoingRay4 (by linarith [hgt_2M τ hτ])]
      exact hgt_2M τ hτ

/-! ### 6. Unified coexistence theorem for Weak Cosmic Censorship in 4D vacuum gravity -/

/-- **Coexistence of exterior Christodoulou `ℐ⁺` completeness, interior compact trapped surfaces,
curvature-singularity null geodesic incompleteness, and event-horizon causal censorship in 4D
Lorentzian Einstein vacuum gravity**:
For every positive mass parameter `M > 0`, the horizon-penetrating 4D Cartesian Kerr–Schild
spacetime `kerrSchildMetric4 M` simultaneously satisfies:
1. **Exact 4D Einstein vacuum equations (`Ric^{(4)} = 0`)**: genuine `(-, +, +, +)` Lorentzian
   signature and identically vanishing 4D Ricci tensor across the full horizon-penetrating domain
   `kerrSchildDomain4 = {r > 0}` (and on `kerrSchildExterior4 M = {r > 2 M}`);
2. **Christodoulou future null infinity (`ℐ⁺`) completeness**: the exterior asymptotically flat
   region `kerrSchildExterior4 M = {‖spatialPart4 p‖ > 2 M}` satisfies
   `HasCompleteFutureNullInfinityAlongGenerator4` along `kerrSchildOutgoingGenerator4 M`;
3. **Sharp constant-`t` slice trapping dichotomy**: on every constant-`t₀` slice `{t = t₀} × {x ≠ 0}`,
   the induced `3 + 1` geometric data `(kerrSchildSliceMetric3 M, kerrSchildSliceSecondFund3 M)`
   contain smooth compact trapped round `2`-spheres at *every* interior radius `0 < r < 2 M`, while
   *no* compact embedded `C²` closed `2`-surface `S : ClosedSurface3` of *any* topology, genus, or
   shape in `{2 M ≤ ‖x‖}` is trapped;
4. **Interior finite-affine-time curvature blowup**: every interior/horizon radius `r₀ ∈ (0, 2 M]`
   launches an exact future-directed affine null geodesic `kerrSchildIngoingRay4 t₀ r₀ 1` on
   `[0, r₀)` reaching unbounded coordinate-invariant Kretschmann curvature
   `K^{(4)}(γ(τ)) = 48 M² / (r₀ - τ)⁶ → +∞` in finite affine parameter `r₀ ≤ 2 M`;
5. **Event-horizon causal censorship**: no future-directed causal geodesic starting in the
   trapped/horizon region `{‖spatialPart4 p‖ ≤ 2 M}` ever enters `kerrSchildExterior4 M`. -/
theorem coexistence_interior_trapping_censorship_and_complete_null_infinity4
    {M : ℝ} (hM : 0 < M) :
    SatisfiesEinsteinVacuum4 (kerrSchildMetric4 M) kerrSchildDomain4 ∧
    SatisfiesEinsteinVacuum4 (kerrSchildMetric4 M) (kerrSchildExterior4 M) ∧
    HasCompleteFutureNullInfinityAlongGenerator4 (kerrSchildMetric4 M)
      (kerrSchildExterior4 M)
      (kerrSchildOutgoingGenerator4 M) (kerrSchildIngoingTransversal4 M) ∧
    (∀ t₀ : ℝ,
      InducesGeneralSliceData3 (kerrSchildMetric4 M) t₀
        (kerrSchildSliceUnitNormal4 M)
        (kerrSchildSliceMetric3 M) (kerrSchildSliceSecondFund3 M)
        {x : Vec3 | x ≠ 0}) ∧
    (∀ (r : ℝ) (hr : 0 < r), r < 2 * M →
      IsTrappedSurface3 (kerrSchildSliceMetric3 M) (kerrSchildSliceSecondFund3 M)
        (roundSphere3 r hr) {x : Vec3 | x ≠ 0}) ∧
    (∀ S : ClosedSurface3,
      ¬ IsTrappedSurface3 (kerrSchildSliceMetric3 M) (kerrSchildSliceSecondFund3 M)
          S {x : Vec3 | 2 * M ≤ ‖x‖}) ∧
    (∀ (t₀ r₀ : ℝ), 0 < r₀ → r₀ ≤ 2 * M →
      IsFutureNullGeodesicOn4 (kerrSchildMetric4 M) kerrSchildDomain4
        (kerrSchildIngoingRay4 t₀ r₀ 1) r₀ ∧
      ∀ τ ∈ Ico 0 r₀,
        ‖spatialPart4 (kerrSchildIngoingRay4 t₀ r₀ 1 τ)‖ ≤ 2 * M ∧
        kretschmann4 (kerrSchildMetric4 M) (kerrSchildIngoingRay4 t₀ r₀ 1 τ) =
          48 * M ^ 2 / (r₀ - τ) ^ 6) ∧
    (∀ {L : ℝ} {γ : ℝ → SpacetimePt4},
      IsFutureCausalGeodesic4 (kerrSchildMetric4 M) kerrSchildDomain4 γ (Ico 0 L) →
      ‖spatialPart4 (γ 0)‖ ≤ 2 * M →
      ∀ s ∈ Ico 0 L, γ s ∉ kerrSchildExterior4 M) :=
  ⟨satisfiesEinsteinVacuum4_kerrSchildMetric4 (le_of_lt hM),
   (satisfiesEinsteinVacuum4_kerrSchildMetric4 (le_of_lt hM)).mono
     (kerrSchildExterior4_subset_domain (le_of_lt hM)),
   hasCompleteFutureNullInfinityAlongGenerator4_kerrSchildExterior4 hM,
   inducesGeneralSliceData3_kerrSchildMetric4 (le_of_lt hM),
   fun _ hr hr_lt =>
     isTrappedSurface3_kerrSchildSlice_interior hM hr hr_lt (roundSphere3_carrier_subset_nonzero hr),
   no_trapped_surface_kerrSchildSlice_exterior hM Subset.rfl,
   fun t₀ _ hr₀_pos hr₀_le =>
     isFutureNullGeodesicOn4_kerrSchildIngoingRay4 hM t₀ hr₀_pos hr₀_le,
   fun hgeo h0 => hgeo.not_mem_kerrSchildExterior4 hM h0⟩

end TruthMines.WeakCosmicCensorship
