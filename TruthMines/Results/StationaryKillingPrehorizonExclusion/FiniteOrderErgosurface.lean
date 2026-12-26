/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StationaryKillingPrehorizonExclusion.PrehorizonQuasiHorizonBridge
public import TruthMines.Results.StationaryKillingPrehorizonExclusion.TwistAndTemporalShear
public import TruthMines.Results.StationaryKillingPrehorizonExclusion.HorizontalDisk
public import TruthMines.Results.StationaryPrehorizonClosure.Limit
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Unconditional Finite-Order Vanishing of the Stationary Killing Norm `g(T, T)`

Proves `Claim.stationary_killing_norm_finite_order_vanishing` in smooth (`C^∞`, without real
analyticity) four-dimensional globally hyperbolic `O₂(r⁻¹)` asymptotically flat stationary
pure-vacuum (`Ric(g) = 0`, `Λ = 0`) domains of outer communications `(E = ℝ × Q, g, T = ∂₀)`:

1. **Infinite-Order Jet & 1D Curve Flatness Algebra**: establishes closure of `IsFlatAt`
   (`∀ m : ℕ, iteratedFDeriv ℝ m f x = 0`) and `IsFlat1D` (`∀ m : ℕ, iteratedDeriv m f 0 = 0`)
   under smooth composition, products, linear maps, square-roots of flat squares (`isFlat1D_of_sq`),
   and coupled radial transport ODEs (`isFlat1D_coupled_radial`).
2. **Closed-Form Algebraic `C^∞` Null-Adapted Frame & Kostant Wave Contraction**: constructs an
   explicit smooth oriented null-adapted frame `algNullFrame4` near any null point `X(p') = 0` with
   `g'_{30}(p') > 0`, and combines `vacuum_stationary_killingNorm_wave_eq`,
   `wave_quadratic_null_frame_eq`, and `twistOneForm4_null_frame_eq` to deduce 1D infinite-order
   vanishing of all Ernst twist 1-form components `ω_σ` along every smooth curve through `p'`.
3. **Log-Polar Carleman Flatness & Prehorizon Contradiction**: shows that infinite-order vanishing
   of `X = g(T, T)` at `p ∈ E` forces uniform rapid exponential decay (`HorizontalDisk.Cylinder.Flat`)
   of the horizontal Vekua state and graph-defect fields on a horizontal disk around `(0, q₀)`,
   yielding a local stationary Killing prehorizon germ via `HorizontalDisk.Cylinder.flat_solution_zero`
   and `Stationary.prehorizon_of_germ` in contradiction to `S.no_closed_invariant_quasi_horizon`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset Matrix Metric Set
open scoped ContDiff Nat Real Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.StationaryKillingPrehorizonExclusion

/-! ### 1. Infinite-Order Fréchet Flatness (`IsFlatAt`) and 1D Curve Flatness (`IsFlat1D`) -/

/-- A map `f : E → F` vanishes to infinite Fréchet order at `x : E`. -/
def IsFlatAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) : Prop :=
  ∀ m : ℕ, iteratedFDeriv ℝ m f x = 0

/-- A curve `f : ℝ → F` vanishes to infinite 1D order at `0 : ℝ`. -/
def IsFlat1D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) : Prop :=
  ∀ m : ℕ, iteratedDeriv m f 0 = 0

lemma exists_global_contDiff_nat_eq_near {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (m : ℕ) :
    ∃ f_glob : E → F, ContDiff ℝ (m : ℕ∞) f_glob ∧ f_glob =ᶠ[𝓝 x] f := by
  have hfm : ContDiffAt ℝ (m : ℕ∞) f x := hf.of_le (by simp)
  obtain ⟨u, hu, h'u⟩ := hfm.contDiffOn (m := (m : ℕ∞)) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp hu with ⟨v, hvu, hv_open, hxv⟩
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (m : ℕ∞) f y := by
    filter_upwards [hv_open.mem_nhds hxv] with y hy
    exact (h'u.mono hvu y hy).contDiffAt (hv_open.mem_nhds hy)
  obtain ⟨fc, hfc_cd, hfc_prop, hfc_id⟩ :=
    TruthMines.Results.StationaryPrehorizonClosure.clip hev
  refine ⟨f ∘ fc, contDiff_iff_contDiffAt.mpr fun y => ?_, ?_⟩
  · exact (hfc_prop y).comp y (hfc_cd.contDiffAt.of_le (by simp))
  · filter_upwards [hfc_id] with y hy
    change f (fc y) = f y
    rw [hy]; rfl

lemma IsFlatAt.congr {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (hf : IsFlatAt f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsFlatAt g x := by
  intro m
  rw [← (hfg.iteratedFDeriv ℝ m).eq_of_nhds]
  exact hf m

lemma IsFlatAt.eval_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : IsFlatAt f x) : f x = 0 := by
  have h0 := norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f) (x := x)
  rw [hf 0, norm_zero] at h0
  exact norm_eq_zero.mp h0.symm

lemma isFlatAt_const_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) :
    IsFlatAt (fun _ : E => (0 : F)) x := by
  intro m
  cases m with
  | zero =>
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero, norm_zero]
  | succ k =>
    simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

lemma IsFlatAt.add {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E}
    (hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (hf : IsFlatAt f x) (hg : IsFlatAt g x) :
    IsFlatAt (fun y => f y + g y) x := by
  intro m
  change iteratedFDeriv ℝ m (f + g) x = 0
  rw [iteratedFDeriv_add_apply (hf_cd.of_le (by simp)) (hg_cd.of_le (by simp)),
      hf m, hg m, add_zero]

lemma IsFlatAt.neg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : IsFlatAt f x) :
    IsFlatAt (fun y => -f y) x := by
  intro m
  change iteratedFDeriv ℝ m (-f) x = 0
  rw [iteratedFDeriv_neg_apply, hf m, neg_zero]

lemma IsFlatAt.sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E}
    (hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (hf : IsFlatAt f x) (hg : IsFlatAt g x) :
    IsFlatAt (fun y => f y - g y) x := by
  have hfn : (fun y => f y - g y) = fun y => f y + (-g y) := by
    funext y; exact sub_eq_add_neg (f y) (g y)
  rw [hfn]
  exact hf.add hf_cd hg_cd.neg hg.neg

lemma IsFlatAt.finset_sum {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) {f : ι → E → F} {x : E}
    (hcd : ∀ i ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) (f i) x)
    (hfl : ∀ i ∈ s, IsFlatAt (f i) x) :
    IsFlatAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isFlatAt_const_zero (F := F) x
  | insert a s ha ih =>
    have hfn : (fun y => ∑ i ∈ insert a s, f i y) =
        fun y => f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hfn]
    refine (hfl a (Finset.mem_insert_self a s)).add
      (hcd a (Finset.mem_insert_self a s))
      (ContDiffAt.sum fun i hi => hcd i (Finset.mem_insert_of_mem hi))
      (ih (fun i hi => hcd i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfl i (Finset.mem_insert_of_mem hi)))

lemma IsFlatAt.fderiv_flat {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : IsFlatAt f x) :
    IsFlatAt (fderiv ℝ f) x := by
  intro m
  apply norm_eq_zero.mp
  rw [norm_iteratedFDeriv_fderiv, hf (m + 1), norm_zero]

lemma IsFlatAt.clm_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {x : E}
    (hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hf : IsFlatAt f x) :
    IsFlatAt (fun y => L (f y)) x := by
  intro m
  change iteratedFDeriv ℝ m (L ∘ f) x = 0
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  have hb := L.norm_iteratedFDeriv_comp_left (n := m) (N := (m : ℕ∞ω))
    (hf_cd.of_le (by simp)) le_rfl
  simpa [hf m] using hb

lemma IsFlatAt.pderiv4_e4 {f : Vec4 → ℝ} {x : Vec4}
    (hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hf : IsFlatAt f x) (μ : Fin 4) :
    IsFlatAt (pderiv4 μ f) x := by
  have hfd_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) x :=
    hf_cd.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  exact hf.fderiv_flat.clm_comp (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)) hfd_cd

lemma IsFlatAt.mul_left {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {x : E}
    (hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (hf : IsFlatAt f x) :
    IsFlatAt (fun y => f y * g y) x := by
  intro m
  obtain ⟨fg, hfg_cd, hfg_ev⟩ := exists_global_contDiff_nat_eq_near hf_cd m
  obtain ⟨gg, hgg_cd, hgg_ev⟩ := exists_global_contDiff_nat_eq_near hg_cd m
  have hmul_ev : (fun y => fg y * gg y) =ᶠ[𝓝 x] (fun y => f y * g y) := by
    filter_upwards [hfg_ev, hgg_ev] with y h1 h2
    rw [h1, h2]
  rw [← (hmul_ev.iteratedFDeriv ℝ m).eq_of_nhds]
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  refine (norm_iteratedFDeriv_mul_le (N := (m : ℕ∞ω)) hfg_cd hgg_cd x le_rfl).trans ?_
  have hzero : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i fg x‖ * ‖iteratedFDeriv ℝ (m - i) gg x‖ = 0 := by
    intro i _
    rw [(hfg_ev.iteratedFDeriv ℝ i).eq_of_nhds, hf i, norm_zero, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero hzero]

lemma IsFlatAt.mul_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {x : E}
    (hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g x)
    (hg : IsFlatAt g x) :
    IsFlatAt (fun y => f y * g y) x := by
  have hfn : (fun y => f y * g y) = fun y => g y * f y := by funext y; ring
  rw [hfn]
  exact hg.mul_left hg_cd hf_cd

lemma IsFlatAt.comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E}
    (hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g (f x))
    (hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hg : IsFlatAt g (f x)) :
    IsFlatAt (fun y => g (f y)) x := by
  intro m
  obtain ⟨gg, hgg_cd, hgg_ev⟩ := exists_global_contDiff_nat_eq_near hg_cd m
  obtain ⟨fg, hfg_cd, hfg_ev⟩ := exists_global_contDiff_nat_eq_near hf_cd m
  have hfg_x : fg x = f x := hfg_ev.eq_of_nhds
  have hcomp_ev : (gg ∘ fg) =ᶠ[𝓝 x] (fun y => g (f y)) := by
    have hf_lim : Tendsto f (𝓝 x) (𝓝 (f x)) := hf_cd.continuousAt.tendsto
    filter_upwards [hfg_ev, hf_lim.eventually hgg_ev] with y hy1 hy2
    change gg (fg y) = g (f y)
    rw [hy1, hy2]
  rw [← (hcomp_ev.iteratedFDeriv ℝ m).eq_of_nhds]
  let D : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j fg x‖
  have hD_ge1 : 1 ≤ D := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j fg x‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [D]; linarith
  have hC : ∀ i ≤ m, ‖iteratedFDeriv ℝ i gg (fg x)‖ ≤ (0 : ℝ) := by
    intro i _
    rw [hfg_x, (hgg_ev.iteratedFDeriv ℝ i).eq_of_nhds, hg i, norm_zero]
  have hD : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i fg x‖ ≤ D ^ i := by
    intro i hi1 him
    have hle_sum : ‖iteratedFDeriv ℝ i fg x‖ ≤
        ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j fg x‖ :=
      Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j fg x‖)
        (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
    have hle_D : ‖iteratedFDeriv ℝ i fg x‖ ≤ D := by dsimp [D]; linarith
    exact hle_D.trans (le_self_pow₀ hD_ge1 (Nat.ne_of_gt hi1))
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  have hb := norm_iteratedFDeriv_comp_le (N := (m : ℕ∞ω)) hgg_cd hfg_cd le_rfl x hC hD
  simpa using hb

lemma isFlat1D_iff_isFlatAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    IsFlat1D f ↔ IsFlatAt f 0 := by
  constructor <;> intro h m
  · apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h m, norm_zero]
  · apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h m, norm_zero]

lemma isFlat1D_of_sq {f : ℝ → ℝ} (hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) f 0)
    (hsq : IsFlat1D (fun s => (f s) ^ 2)) :
    IsFlat1D f := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let m2 : ℕ := 2 * m
    have h2m : iteratedDeriv m2 (fun s => f s * f s) 0 = 0 := by
      have hfn : (fun s => f s * f s) = fun s => (f s) ^ 2 := by funext s; ring
      rw [hfn]; exact hsq m2
    have hf_2m : ContDiffAt ℝ (m2 : ℕ∞) f 0 := hf_cd.of_le (by simp)
    rw [iteratedDeriv_fun_mul hf_2m hf_2m] at h2m
    dsimp only [m2] at h2m
    have hsingle : (∑ i ∈ Finset.range (2 * m + 1),
        ((2 * m).choose i : ℝ) * iteratedDeriv i f 0 * iteratedDeriv (2 * m - i) f 0) =
        ((2 * m).choose m : ℝ) * iteratedDeriv m f 0 * iteratedDeriv m f 0 := by
      rw [Finset.sum_eq_single m]
      · have hsub : 2 * m - m = m := by omega
        rw [hsub]
      · intro i hi hne
        have hi_le : i < 2 * m + 1 := Finset.mem_range.mp hi
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ih i hlt, mul_zero, zero_mul]
        · rw [ih (2 * m - i) (by omega), mul_zero]
      · intro hm_not
        exact False.elim (hm_not (Finset.mem_range.mpr (by omega)))
    rw [hsingle] at h2m
    have hch_ne : ((2 * m).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rcases mul_eq_zero.mp h2m with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_left hch_ne
    · exact h2

lemma iteratedDeriv_id_mul_zero {g : ℝ → ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) g 0) :
    iteratedDeriv (m + 1) (fun s : ℝ => s * g s) 0 =
      ((m + 1 : ℕ) : ℝ) * iteratedDeriv m g 0 := by
  have hid : ContDiffAt ℝ (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => s) 0 :=
    contDiff_id.contDiffAt
  rw [iteratedDeriv_fun_mul hid hg]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero, Nat.choose_one_right]
  · intro i _ hne
    simp [iteratedDeriv_fun_id_zero, hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

lemma isFlat1D_coupled_radial {α β K P₁ P₂ : ℝ → ℝ} (c₁ c₂ : ℝ)
    (hα_cd : ContDiffAt ℝ (⊤ : ℕ∞) α 0)
    (hβ_cd : ContDiffAt ℝ (⊤ : ℕ∞) β 0)
    (hK_cd : ContDiffAt ℝ (⊤ : ℕ∞) K 0)
    (hP₁_cd : ContDiffAt ℝ (⊤ : ℕ∞) P₁ 0)
    (hP₂_cd : ContDiffAt ℝ (⊤ : ℕ∞) P₂ 0)
    (hK_flat : IsFlat1D K)
    (hode₁ : deriv (fun s => s * α s) =ᶠ[𝓝 0]
      fun s => s * (c₁ * (K s + α s * P₂ s - β s * P₁ s)))
    (hode₂ : deriv (fun s => s * β s) =ᶠ[𝓝 0]
      fun s => s * (c₂ * (K s + α s * P₂ s - β s * P₁ s))) :
    IsFlat1D α ∧ IsFlat1D β := by
  let R : ℝ → ℝ := fun s => K s + α s * P₂ s - β s * P₁ s
  have hR_cd : ContDiffAt ℝ (⊤ : ℕ∞) R 0 :=
    (hK_cd.add (hα_cd.mul hP₂_cd)).sub (hβ_cd.mul hP₁_cd)
  have hmain : ∀ m : ℕ, iteratedDeriv m α 0 = 0 ∧ iteratedDeriv m β 0 = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hα_lhs : ((m + 1 : ℕ) : ℝ) * iteratedDeriv m α 0 =
          iteratedDeriv m (fun s => s * (c₁ * R s)) 0 := by
        rw [← iteratedDeriv_id_mul_zero (hα_cd.of_le (by simp)),
            iteratedDeriv_succ', hode₁.iteratedDeriv_eq m]
      have hβ_lhs : ((m + 1 : ℕ) : ℝ) * iteratedDeriv m β 0 =
          iteratedDeriv m (fun s => s * (c₂ * R s)) 0 := by
        rw [← iteratedDeriv_id_mul_zero (hβ_cd.of_le (by simp)),
            iteratedDeriv_succ', hode₂.iteratedDeriv_eq m]
      cases m with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_one, one_mul, iteratedDeriv_zero, zero_mul] at hα_lhs hβ_lhs
        exact ⟨hα_lhs, hβ_lhs⟩
      | succ k =>
        have hR_k : iteratedDeriv k R 0 = 0 := by
          obtain ⟨αg, hαg_cd, hαg_ev⟩ := exists_global_contDiff_nat_eq_near hα_cd k
          obtain ⟨βg, hβg_cd, hβg_ev⟩ := exists_global_contDiff_nat_eq_near hβ_cd k
          obtain ⟨Kg, hKg_cd, hKg_ev⟩ := exists_global_contDiff_nat_eq_near hK_cd k
          obtain ⟨P₁g, hP₁g_cd, hP₁g_ev⟩ := exists_global_contDiff_nat_eq_near hP₁_cd k
          obtain ⟨P₂g, hP₂g_cd, hP₂g_ev⟩ := exists_global_contDiff_nat_eq_near hP₂_cd k
          have hαP₂ : iteratedDeriv k (fun s => α s * P₂ s) 0 = 0 := by
            have hev : (fun s => αg s * P₂g s) =ᶠ[𝓝 0] (fun s => α s * P₂ s) := by
              filter_upwards [hαg_ev, hP₂g_ev] with s h1 h2; rw [h1, h2]
            rw [← hev.iteratedDeriv_eq k,
                iteratedDeriv_fun_mul hαg_cd.contDiffAt hP₂g_cd.contDiffAt]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [hαg_ev.iteratedDeriv_eq i, (ih i (Nat.lt_succ_of_le hik)).1, mul_zero, zero_mul]
          have hβP₁ : iteratedDeriv k (fun s => β s * P₁ s) 0 = 0 := by
            have hev : (fun s => βg s * P₁g s) =ᶠ[𝓝 0] (fun s => β s * P₁ s) := by
              filter_upwards [hβg_ev, hP₁g_ev] with s h1 h2; rw [h1, h2]
            rw [← hev.iteratedDeriv_eq k,
                iteratedDeriv_fun_mul hβg_cd.contDiffAt hP₁g_cd.contDiffAt]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [hβg_ev.iteratedDeriv_eq i, (ih i (Nat.lt_succ_of_le hik)).2, mul_zero, zero_mul]
          have hadd_eq : iteratedDeriv k R 0 =
              (iteratedDeriv k K 0 + iteratedDeriv k (fun s => α s * P₂ s) 0) -
                iteratedDeriv k (fun s => β s * P₁ s) 0 := by
            let fg1 : ℝ → ℝ := fun s => αg s * P₂g s
            let fg2 : ℝ → ℝ := fun s => βg s * P₁g s
            have hev : (Kg + fg1 - fg2) =ᶠ[𝓝 0] R := by
              filter_upwards [hKg_ev, hαg_ev, hP₂g_ev, hβg_ev, hP₁g_ev] with s h1 h2 h3 h4 h5
              change (Kg s + αg s * P₂g s) - βg s * P₁g s = R s
              dsimp [R]; rw [h1, h2, h3, h4, h5]
            have hfg1_cd : ContDiff ℝ (k : ℕ∞) fg1 := hαg_cd.mul hP₂g_cd
            have h1 : ContDiff ℝ (k : ℕ∞) (Kg + fg1) := hKg_cd.add hfg1_cd
            have h2 : ContDiff ℝ (k : ℕ∞) fg2 := hβg_cd.mul hP₁g_cd
            rw [← hev.iteratedDeriv_eq k]
            simp only [iteratedDeriv_eq_iteratedFDeriv]
            rw [iteratedFDeriv_sub_apply h1.contDiffAt h2.contDiffAt,
                iteratedFDeriv_add_apply hKg_cd.contDiffAt hfg1_cd.contDiffAt]
            have hev1 : fg1 =ᶠ[𝓝 0] (fun s => α s * P₂ s) := by
              filter_upwards [hαg_ev, hP₂g_ev] with s ha hp; dsimp [fg1]; rw [ha, hp]
            have hev2 : fg2 =ᶠ[𝓝 0] (fun s => β s * P₁ s) := by
              filter_upwards [hβg_ev, hP₁g_ev] with s hb hp; dsimp [fg2]; rw [hb, hp]
            simp only [_root_.sub_apply, _root_.add_apply,
              (hKg_ev.iteratedFDeriv ℝ k).eq_of_nhds,
              (hev1.iteratedFDeriv ℝ k).eq_of_nhds,
              (hev2.iteratedFDeriv ℝ k).eq_of_nhds]
          rw [hadd_eq, hK_flat k, hαP₂, hβP₁]; ring
        have hc₁R : iteratedDeriv (k + 1) (fun s => s * (c₁ * R s)) 0 = 0 := by
          rw [iteratedDeriv_id_mul_zero ((contDiffAt_const.mul hR_cd).of_le (by simp))]
          change ((k + 1 : ℕ) : ℝ) * iteratedDeriv k (fun x => c₁ • R x) 0 = 0
          rw [iteratedDeriv_fun_const_smul_field c₁ R, smul_eq_mul, hR_k, mul_zero, mul_zero]
        have hc₂R : iteratedDeriv (k + 1) (fun s => s * (c₂ * R s)) 0 = 0 := by
          rw [iteratedDeriv_id_mul_zero ((contDiffAt_const.mul hR_cd).of_le (by simp))]
          change ((k + 1 : ℕ) : ℝ) * iteratedDeriv k (fun x => c₂ • R x) 0 = 0
          rw [iteratedDeriv_fun_const_smul_field c₂ R, smul_eq_mul, hR_k, mul_zero, mul_zero]
        rw [hc₁R] at hα_lhs
        rw [hc₂R] at hβ_lhs
        have hne : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact ⟨(mul_eq_zero.mp hα_lhs).resolve_left hne,
               (mul_eq_zero.mp hβ_lhs).resolve_left hne⟩
  exact ⟨fun m => (hmain m).1, fun m => (hmain m).2⟩

/-! ### 2. Closed-Form Algebraic `C^∞` Null-Adapted Frame and Kostant Wave Curve Flatness -/

def nfA1 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := -M 1 0 / M 3 0
def nfA2 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := -M 2 0 / M 3 0

def nfG11 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  M 1 1 + nfA1 M * M 3 1 + nfA1 M * M 1 3 + nfA1 M * nfA1 M * M 3 3

def nfG12 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  M 1 2 + nfA1 M * M 3 2 + nfA2 M * M 1 3 + nfA1 M * nfA2 M * M 3 3

def nfG22 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  M 2 2 + nfA2 M * M 3 2 + nfA2 M * M 2 3 + nfA2 M * nfA2 M * M 3 3

def nfDiscr (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  nfG11 M * nfG22 M - (nfG12 M) ^ 2

def nfBilin (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, u μ * M μ ν * v ν

def nfCol0 : Fin 4 → ℝ := ![1, 0, 0, 0]
def nfH1 (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ := ![0, 1, 0, nfA1 M]
def nfH2 (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ := ![0, 0, 1, nfA2 M]

def nfCol3 (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ :=
  fun μ => -(Real.sqrt (nfG22 M))⁻¹ * nfH2 M μ

def nfCol2 (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ :=
  fun μ => (Real.sqrt (nfG22 M) * Real.sqrt (nfDiscr M))⁻¹ *
    (nfG22 M * nfH1 M μ - nfG12 M * nfH2 M μ)

def nfV1 (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ :=
  ![0, 0, 0, -(M 3 0)⁻¹]

def nfBeta2 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  nfBilin M (nfV1 M) (nfCol2 M)

def nfBeta3 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  nfBilin M (nfV1 M) (nfCol3 M)

def nfW1 (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ :=
  fun μ => nfV1 M μ - nfBeta2 M * nfCol2 M μ - nfBeta3 M * nfCol3 M μ

def nfS1 (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  nfBilin M (nfW1 M) (nfW1 M)

def nfRad (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  1 - M 0 0 * nfS1 M

def nfU (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Real.sqrt (nfRad M)

def nfCol1 (M : Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → ℝ :=
  fun μ => (nfU M)⁻¹ * nfW1 M μ + (nfS1 M / (nfU M * (nfU M + 1))) * nfCol0 μ

/-- Explicit closed-form oriented `4 × 4` null-adapted frame matrix `[ẽ₀ | ẽ₁ | ẽ₂ | ẽ₃]`
associated to a symmetric matrix `M` with `M 3 0 > 0`, `nfG22 M > 0`, `nfDiscr M > 0`, and
`nfRad M > 0`. -/
def algNullFrame4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ A => ![nfCol0 μ, nfCol1 M μ, nfCol2 M μ, nfCol3 M μ] A

lemma nfBilin_symm {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) (u v : Fin 4 → ℝ) :
    nfBilin M u v = nfBilin M v u := by
  have hsym : ∀ μ ν : Fin 4, M μ ν = M ν μ := fun μ ν =>
    (by simpa [Matrix.transpose_apply] using congrFun (congrFun hM μ) ν : M ν μ = M μ ν).symm
  unfold nfBilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [hsym μ ν]; ring

lemma nfBilin_add_left (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Fin 4 → ℝ) :
    nfBilin M (fun μ => u₁ μ + u₂ μ) v = nfBilin M u₁ v + nfBilin M u₂ v := by
  unfold nfBilin
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

lemma nfBilin_sub_left (M : Matrix (Fin 4) (Fin 4) ℝ) (u₁ u₂ v : Fin 4 → ℝ) :
    nfBilin M (fun μ => u₁ μ - u₂ μ) v = nfBilin M u₁ v - nfBilin M u₂ v := by
  unfold nfBilin
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

lemma nfBilin_smul_left (M : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) (u v : Fin 4 → ℝ) :
    nfBilin M (fun μ => a * u μ) v = a * nfBilin M u v := by
  unfold nfBilin
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

lemma nfBilin_add_right (M : Matrix (Fin 4) (Fin 4) ℝ) (u v₁ v₂ : Fin 4 → ℝ) :
    nfBilin M u (fun ν => v₁ ν + v₂ ν) = nfBilin M u v₁ + nfBilin M u v₂ := by
  unfold nfBilin
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

lemma nfBilin_sub_right (M : Matrix (Fin 4) (Fin 4) ℝ) (u v₁ v₂ : Fin 4 → ℝ) :
    nfBilin M u (fun ν => v₁ ν - v₂ ν) = nfBilin M u v₁ - nfBilin M u v₂ := by
  unfold nfBilin
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

lemma nfBilin_smul_right (M : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ) (u v : Fin 4 → ℝ) :
    nfBilin M u (fun ν => a * v ν) = a * nfBilin M u v := by
  unfold nfBilin
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

lemma algNullFrame4_col0 (M : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) :
    algNullFrame4 M μ 0 = if μ = 0 then 1 else 0 := by
  fin_cases μ <;> rfl

lemma algNullFrame4_det_pos {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hc : 0 < M 3 0) (hG22 : 0 < nfG22 M) (hD : 0 < nfDiscr M) (hRad : 0 < nfRad M) :
    0 < (algNullFrame4 M).det := by
  let s22 : ℝ := Real.sqrt (nfG22 M)
  let sD : ℝ := Real.sqrt (nfDiscr M)
  let u : ℝ := nfU M
  have hs22_pos : 0 < s22 := Real.sqrt_pos.mpr hG22
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hRad
  have hs22_sq : s22 ^ 2 = nfG22 M := Real.sq_sqrt hG22.le
  have hdet_eq : (algNullFrame4 M).det = (u * M 3 0 * sD)⁻¹ := by
    rw [TruthMines.DegenerateErgoregionKillingExtension.det_fin4_expand]
    dsimp [algNullFrame4, Matrix.of_apply, nfCol0, nfCol1, nfW1, nfV1, nfCol2, nfCol3, nfH1, nfH2]
    dsimp [s22, sD, u] at hs22_pos hsD_pos hu_pos hs22_sq ⊢
    field_simp [hc.ne', hs22_pos.ne', hsD_pos.ne', hu_pos.ne', (by positivity : nfU M + 1 ≠ 0)]
    linear_combination -(Real.sqrt (nfG22 M) * Real.sqrt (nfDiscr M) * (1 + nfU M)) * hs22_sq
  rw [hdet_eq]
  exact inv_pos.mpr (mul_pos (mul_pos hu_pos hc) hsD_pos)

lemma algNullFrame4_gram {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M.IsSymm) (hc : 0 < M 3 0) (hG22 : 0 < nfG22 M)
    (hD : 0 < nfDiscr M) (hRad : 0 < nfRad M) :
    (algNullFrame4 M)ᵀ * M * algNullFrame4 M = nullAdaptedGram4 (M 0 0) := by
  have hsym : ∀ μ ν : Fin 4, M μ ν = M ν μ := fun μ ν =>
    (by simpa [Matrix.transpose_apply] using congrFun (congrFun hM μ) ν : M ν μ = M μ ν).symm
  have h00 : nfBilin M nfCol0 nfCol0 = M 0 0 := by
    unfold nfBilin nfCol0; simp [Fin.sum_univ_four]
  have h0H1 : nfBilin M nfCol0 (nfH1 M) = 0 := by
    unfold nfBilin nfCol0 nfH1 nfA1
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsym 0 1, hsym 0 3]
    field_simp [hc.ne']; ring
  have h0H2 : nfBilin M nfCol0 (nfH2 M) = 0 := by
    unfold nfBilin nfCol0 nfH2 nfA2
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsym 0 2, hsym 0 3]
    field_simp [hc.ne']; ring
  have hH11 : nfBilin M (nfH1 M) (nfH1 M) = nfG11 M := by
    unfold nfBilin nfH1 nfG11
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hH12 : nfBilin M (nfH1 M) (nfH2 M) = nfG12 M := by
    unfold nfBilin nfH1 nfH2 nfG12
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hH21 : nfBilin M (nfH2 M) (nfH1 M) = nfG12 M := by
    rw [nfBilin_symm hM, hH12]
  have hH22 : nfBilin M (nfH2 M) (nfH2 M) = nfG22 M := by
    unfold nfBilin nfH2 nfG22
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h0V1 : nfBilin M nfCol0 (nfV1 M) = -1 := by
    unfold nfBilin nfCol0 nfV1
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hsym 0 3]
    field_simp [hc.ne']; ring
  let s22 : ℝ := Real.sqrt (nfG22 M)
  let sD : ℝ := Real.sqrt (nfDiscr M)
  have hs22_pos : 0 < s22 := Real.sqrt_pos.mpr hG22
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD
  have hs22_sq : s22 ^ 2 = nfG22 M := Real.sq_sqrt hG22.le
  have hsD_sq : sD ^ 2 = nfDiscr M := Real.sq_sqrt hD.le
  have h0C3 : nfBilin M nfCol0 (nfCol3 M) = 0 := by
    unfold nfCol3; rw [nfBilin_smul_right, h0H2, mul_zero]
  have h0C2 : nfBilin M nfCol0 (nfCol2 M) = 0 := by
    unfold nfCol2
    rw [nfBilin_smul_right, nfBilin_sub_right, nfBilin_smul_right, nfBilin_smul_right,
        h0H1, h0H2]
    ring
  have hC33 : nfBilin M (nfCol3 M) (nfCol3 M) = 1 := by
    unfold nfCol3
    rw [nfBilin_smul_left, nfBilin_smul_right, hH22]
    change -(s22⁻¹) * (-(s22⁻¹) * nfG22 M) = 1
    rw [← hs22_sq]; field_simp [hs22_pos.ne']
  have hC23 : nfBilin M (nfCol2 M) (nfCol3 M) = 0 := by
    unfold nfCol2 nfCol3
    rw [nfBilin_smul_left, nfBilin_smul_right, nfBilin_sub_left,
        nfBilin_smul_left, nfBilin_smul_left, hH12, hH22]
    ring
  have hC32 : nfBilin M (nfCol3 M) (nfCol2 M) = 0 := by
    rw [nfBilin_symm hM, hC23]
  have hC22 : nfBilin M (nfCol2 M) (nfCol2 M) = 1 := by
    unfold nfCol2
    rw [nfBilin_smul_left, nfBilin_smul_right, nfBilin_sub_left,
        nfBilin_sub_right, nfBilin_sub_right,
        nfBilin_smul_left, nfBilin_smul_left, nfBilin_smul_left, nfBilin_smul_left,
        nfBilin_smul_right, nfBilin_smul_right, nfBilin_smul_right, nfBilin_smul_right,
        hH11, hH12, hH21, hH22]
    change (s22 * sD)⁻¹ * ((s22 * sD)⁻¹ * _) = 1
    field_simp [hs22_pos.ne', hsD_pos.ne']
    rw [hs22_sq, hsD_sq]
    unfold nfDiscr; ring
  have h0W1 : nfBilin M nfCol0 (nfW1 M) = -1 := by
    unfold nfW1
    rw [nfBilin_sub_right, nfBilin_sub_right, nfBilin_smul_right, nfBilin_smul_right,
        h0V1, h0C2, h0C3]
    ring
  have hW1C2 : nfBilin M (nfW1 M) (nfCol2 M) = 0 := by
    unfold nfW1
    rw [nfBilin_sub_left, nfBilin_sub_left, nfBilin_smul_left, nfBilin_smul_left,
        hC22, hC32]
    unfold nfBeta2; ring
  have hW1C3 : nfBilin M (nfW1 M) (nfCol3 M) = 0 := by
    unfold nfW1
    rw [nfBilin_sub_left, nfBilin_sub_left, nfBilin_smul_left, nfBilin_smul_left,
        hC23, hC33]
    unfold nfBeta3; ring
  let u : ℝ := nfU M
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hRad
  have hu1_pos : 0 < u + 1 := by linarith
  have hu_sq : u ^ 2 = 1 - M 0 0 * nfS1 M := Real.sq_sqrt hRad.le
  have h0C1 : nfBilin M nfCol0 (nfCol1 M) = -1 := by
    unfold nfCol1
    rw [nfBilin_add_right, nfBilin_smul_right, nfBilin_smul_right, h0W1, h00]
    change u⁻¹ * (-1) + nfS1 M / (u * (u + 1)) * M 0 0 = -1
    field_simp [hu_pos.ne', hu1_pos.ne']
    linarith [hu_sq]
  have hC1C2 : nfBilin M (nfCol1 M) (nfCol2 M) = 0 := by
    unfold nfCol1
    rw [nfBilin_add_left, nfBilin_smul_left, nfBilin_smul_left, hW1C2, h0C2]
    ring
  have hC1C3 : nfBilin M (nfCol1 M) (nfCol3 M) = 0 := by
    unfold nfCol1
    rw [nfBilin_add_left, nfBilin_smul_left, nfBilin_smul_left, hW1C3, h0C3]
    ring
  have hC11 : nfBilin M (nfCol1 M) (nfCol1 M) = 0 := by
    unfold nfCol1
    rw [nfBilin_add_left, nfBilin_add_right, nfBilin_add_right,
        nfBilin_smul_left, nfBilin_smul_left, nfBilin_smul_left, nfBilin_smul_left,
        nfBilin_smul_right, nfBilin_smul_right, nfBilin_smul_right, nfBilin_smul_right,
        nfBilin_symm hM (nfW1 M) nfCol0, h0W1, h00]
    change u⁻¹ * (u⁻¹ * nfS1 M) + u⁻¹ * (nfS1 M / (u * (u + 1)) * (-1)) +
      (nfS1 M / (u * (u + 1)) * (u⁻¹ * (-1)) +
       nfS1 M / (u * (u + 1)) * (nfS1 M / (u * (u + 1)) * M 0 0)) = 0
    field_simp [hu_pos.ne', hu1_pos.ne']
    linear_combination (nfS1 M) * hu_sq
  have hentry : ∀ A B : Fin 4,
      ((algNullFrame4 M)ᵀ * M * algNullFrame4 M) A B =
        nfBilin M (fun μ => algNullFrame4 M μ A) (fun ν => algNullFrame4 M ν B) := by
    intro A B
    unfold nfBilin
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  ext A B
  rw [hentry A B]
  fin_cases A <;> fin_cases B <;>
    dsimp [algNullFrame4, nullAdaptedGram4]
  · exact h00
  · exact h0C1
  · exact h0C2
  · exact h0C3
  · rw [nfBilin_symm hM]; exact h0C1
  · exact hC11
  · exact hC1C2
  · exact hC1C3
  · rw [nfBilin_symm hM]; exact h0C2
  · rw [nfBilin_symm hM]; exact hC1C2
  · exact hC22
  · exact hC23
  · rw [nfBilin_symm hM]; exact h0C3
  · rw [nfBilin_symm hM]; exact hC1C3
  · exact hC32
  · exact hC33

lemma contDiffAt_algNullFrame4_entry {g' : Sym2Field4} {p' : Vec4}
    (hg_cd : ∀ μ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => g' x μ ν) p')
    (hc : 0 < g' p' 3 0) (hG22 : 0 < nfG22 (g' p'))
    (hD : 0 < nfDiscr (g' p')) (hRad : 0 < nfRad (g' p'))
    (μ A : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => algNullFrame4 (g' x) μ A) p' := by
  have hA1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfA1 (g' x)) p' :=
    (hg_cd 1 0).neg.div (hg_cd 3 0) hc.ne'
  have hA2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfA2 (g' x)) p' :=
    (hg_cd 2 0).neg.div (hg_cd 3 0) hc.ne'
  have hG11_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfG11 (g' x)) p' := by
    unfold nfG11
    exact (((hg_cd 1 1).add (hA1.mul (hg_cd 3 1))).add (hA1.mul (hg_cd 1 3))).add
      ((hA1.mul hA1).mul (hg_cd 3 3))
  have hG12_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfG12 (g' x)) p' := by
    unfold nfG12
    exact (((hg_cd 1 2).add (hA1.mul (hg_cd 3 2))).add (hA2.mul (hg_cd 1 3))).add
      ((hA1.mul hA2).mul (hg_cd 3 3))
  have hG22_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfG22 (g' x)) p' := by
    unfold nfG22
    exact (((hg_cd 2 2).add (hA2.mul (hg_cd 3 2))).add (hA2.mul (hg_cd 2 3))).add
      ((hA2.mul hA2).mul (hg_cd 3 3))
  have hD_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfDiscr (g' x)) p' :=
    (hG11_cd.mul hG22_cd).sub (hG12_cd.pow 2)
  have hs22_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Real.sqrt (nfG22 (g' x))) p' :=
    hG22_cd.sqrt hG22.ne'
  have hsD_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Real.sqrt (nfDiscr (g' x))) p' :=
    hD_cd.sqrt hD.ne'
  have hs22_ne : Real.sqrt (nfG22 (g' p')) ≠ 0 := (Real.sqrt_pos.mpr hG22).ne'
  have hsD_ne : Real.sqrt (nfDiscr (g' p')) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hH1_cd : ∀ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfH1 (g' x) ν) p' := by
    intro ν; fin_cases ν <;> dsimp [nfH1]
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact hA1
  have hH2_cd : ∀ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfH2 (g' x) ν) p' := by
    intro ν; fin_cases ν <;> dsimp [nfH2]
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact hA2
  have hC3_cd : ∀ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfCol3 (g' x) ν) p' :=
    fun ν => (hs22_cd.inv hs22_ne).neg.mul (hH2_cd ν)
  have hC2_cd : ∀ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfCol2 (g' x) ν) p' :=
    fun ν => ((hs22_cd.mul hsD_cd).inv (mul_ne_zero hs22_ne hsD_ne)).mul
      ((hG22_cd.mul (hH1_cd ν)).sub (hG12_cd.mul (hH2_cd ν)))
  have hV1_cd : ∀ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfV1 (g' x) ν) p' := by
    intro ν; fin_cases ν <;> dsimp [nfV1]
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact ((hg_cd 3 0).inv hc.ne').neg
  have hbil_cd : ∀ {u v : Vec4 → Fin 4 → ℝ},
      (∀ α, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => u x α) p') →
      (∀ α, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => v x α) p') →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfBilin (g' x) (u x) (v x)) p' := by
    intro u v hu hv
    unfold nfBilin
    exact ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ =>
      ((hu α).mul (hg_cd α β)).mul (hv β)
  have hb2_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfBeta2 (g' x)) p' :=
    hbil_cd hV1_cd hC2_cd
  have hb3_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfBeta3 (g' x)) p' :=
    hbil_cd hV1_cd hC3_cd
  have hW1_cd : ∀ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfW1 (g' x) ν) p' :=
    fun ν => ((hV1_cd ν).sub (hb2_cd.mul (hC2_cd ν))).sub (hb3_cd.mul (hC3_cd ν))
  have hS1_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfS1 (g' x)) p' :=
    hbil_cd hW1_cd hW1_cd
  have hRad_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfRad (g' x)) p' :=
    contDiffAt_const.sub ((hg_cd 0 0).mul hS1_cd)
  have hU_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfU (g' x)) p' :=
    hRad_cd.sqrt hRad.ne'
  have hu_pos : 0 < nfU (g' p') := Real.sqrt_pos.mpr hRad
  have hC1_cd : ∀ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfCol1 (g' x) ν) p' :=
    fun ν => ((hU_cd.inv hu_pos.ne').mul (hW1_cd ν)).add
      ((hS1_cd.div (hU_cd.mul (hU_cd.add contDiffAt_const))
        (mul_pos hu_pos (by linarith)).ne').mul contDiffAt_const)
  fin_cases A <;> dsimp [algNullFrame4]
  · exact contDiffAt_const
  · exact hC1_cd μ
  · exact hC2_cd μ
  · exact hC3_cd μ

/-- Along any smooth curve `γ : ℝ → Vec4` through a null stationary point `p' ∈ U'` with
`0 < g' p' 3 0`, infinite-order Fréchet vanishing of `X' = g'(T, T)` at `p'` implies 1D
infinite-order vanishing (`IsFlat1D`) of all four Ernst twist 1-form components
`s ↦ twistOneForm4 g' stationaryVec4 (γ s) σ` at `s = 0`. -/
lemma isFlat1D_twistOneForm4_along_curve
    {g' : Sym2Field4} {U' : Set Vec4} {p' : Vec4}
    (hvac : SatisfiesEinsteinVacuum4 g' U')
    (hkill : IsKillingField4 stationaryVec4 g' U')
    (hp' : p' ∈ U')
    (hc_pos : 0 < g' p' 3 0)
    (hG22_pos : 0 < nfG22 (g' p'))
    (hD_pos : 0 < nfDiscr (g' p'))
    (hX_flat : IsFlatAt (killingNorm4 stationaryVec4 g') p')
    {γ : ℝ → Vec4} (hγ_cd : ContDiffAt ℝ (⊤ : ℕ∞) γ 0) (hγ0 : γ 0 = p') :
    ∀ σ : Fin 4, IsFlat1D (fun s => twistOneForm4 g' stationaryVec4 (γ s) σ) := by
  have hg_cd : ∀ μ ν : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => g' x μ ν) p' :=
    fun μ ν => (hvac.smooth μ ν).contDiffAt (hvac.isOpen_domain.mem_nhds hp')
  have hX_eq_g00 : killingNorm4 stationaryVec4 g' = fun x => g' x 0 0 := by
    funext x; unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
    simp [basisVec4_coord_ite]
  have hg00_flat : IsFlatAt (fun x => g' x 0 0) p' := hX_eq_g00 ▸ hX_flat
  have hg00_p' : g' p' 0 0 = 0 := hg00_flat.eval_zero
  have hRad_pos : 0 < nfRad (g' p') := by unfold nfRad; rw [hg00_p', zero_mul, sub_zero]; norm_num
  -- Smoothness of metric inverse, Christoffel symbols, F_mat, and algNullFrame4 at p'
  have hdet_U' : ∀ z ∈ U', (g' z).det ≠ 0 := fun z hz => (hvac.lorentzian z hz).det_neg.ne
  have hginv_cd : ∀ a b : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (g' x)⁻¹ a b) p' :=
    fun a b => (contDiffOn_matrix4_inv hvac.smooth hdet_U' a b).contDiffAt
      (hvac.isOpen_domain.mem_nhds hp')
  have hchr_cd : ∀ σ a b : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => christoffel4 g' x σ a b) p' :=
    fun σ a b => (contDiffOn_christoffel4 hvac.isOpen_domain hvac.smooth hdet_U' σ a b).contDiffAt
      (hvac.isOpen_domain.mem_nhds hp')
  have hF_cd : ∀ a b : Fin 4,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x => covDerivCovec4 g' stationaryVec4 x a b) p' := by
    intro a b
    have hXb : ∀ δ : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g' stationaryVec4 z δ) U' :=
      fun δ => ContDiffOn.sum fun μ _ => (hvac.smooth δ μ).mul contDiffOn_const
    have hon : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivCovec4 g' stationaryVec4 z a b) U' := by
      unfold covDerivCovec4 pderiv4
      refine ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 a)).contDiff.comp_contDiffOn
        ((hXb b).fderiv_of_isOpen hvac.isOpen_domain (by simp))).sub
        (ContDiffOn.sum fun σ _ =>
          (contDiffOn_christoffel4 hvac.isOpen_domain hvac.smooth hdet_U' σ a b).mul (hXb σ))
    exact hon.contDiffAt (hvac.isOpen_domain.mem_nhds hp')
  have hE_cd : ∀ μ A : Fin 4,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x => algNullFrame4 (g' x) μ A) p' :=
    fun μ A => contDiffAt_algNullFrame4_entry hg_cd hc_pos hG22_pos hD_pos hRad_pos μ A
  let F_E : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
    (algNullFrame4 (g' x))ᵀ * Matrix.of (covDerivCovec4 g' stationaryVec4 x) * algNullFrame4 (g' x)
  have hFE_cd : ∀ A B : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => F_E x A B) p' := by
    intro A B
    have hfn : (fun x => F_E x A B) = fun x =>
        ∑ γ : Fin 4, ∑ δ : Fin 4,
          algNullFrame4 (g' x) γ A * covDerivCovec4 g' stationaryVec4 x γ δ *
            algNullFrame4 (g' x) δ B := by
      funext x
      dsimp [F_E]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    exact (ContDiffAt.sum fun γ _ => ContDiffAt.sum fun δ _ =>
      ((hE_cd γ A).mul (hF_cd γ δ)).mul (hE_cd δ B))
  -- Flatness of ∂_a X', ∂_a ∂_b X', dAlembertian4 g' X', and F_E(·) A 0 at p'
  have hpX_cd : ∀ a : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 a (killingNorm4 stationaryVec4 g')) p' := by
    intro a
    rw [hX_eq_g00]
    exact (contDiffOn_pderiv4_of_isOpen hvac.isOpen_domain (hvac.smooth 0 0) a).contDiffAt
      (hvac.isOpen_domain.mem_nhds hp')
  have hpX_flat : ∀ a : Fin 4, IsFlatAt (pderiv4 a (killingNorm4 stationaryVec4 g')) p' :=
    fun a => hX_flat.pderiv4_e4 (hX_eq_g00 ▸ hg_cd 0 0) a
  have hppX_cd : ∀ a b : Fin 4,
      ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 a (pderiv4 b (killingNorm4 stationaryVec4 g'))) p' := by
    intro a b
    rw [hX_eq_g00]
    exact (contDiffOn_pderiv4_of_isOpen hvac.isOpen_domain
      (contDiffOn_pderiv4_of_isOpen hvac.isOpen_domain (hvac.smooth 0 0) b) a).contDiffAt
      (hvac.isOpen_domain.mem_nhds hp')
  have hppX_flat : ∀ a b : Fin 4,
      IsFlatAt (pderiv4 a (pderiv4 b (killingNorm4 stationaryVec4 g'))) p' :=
    fun a b => (hpX_flat b).pderiv4_e4 (hpX_cd b) a
  have hdAlemb_cd : ContDiffAt ℝ (⊤ : ℕ∞)
      (dAlembertian4 g' (killingNorm4 stationaryVec4 g')) p' := by
    unfold dAlembertian4
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      (hginv_cd a b).mul ((hppX_cd a b).sub
        (ContDiffAt.sum fun σ _ => (hchr_cd σ a b).mul (hpX_cd σ)))
  have hdAlemb_flat : IsFlatAt (dAlembertian4 g' (killingNorm4 stationaryVec4 g')) p' := by
    unfold dAlembertian4
    refine IsFlatAt.finset_sum Finset.univ
      (fun a _ => ContDiffAt.sum fun b _ =>
        (hginv_cd a b).mul ((hppX_cd a b).sub
          (ContDiffAt.sum fun σ _ => (hchr_cd σ a b).mul (hpX_cd σ))))
      fun a _ => IsFlatAt.finset_sum Finset.univ
        (fun b _ => (hginv_cd a b).mul ((hppX_cd a b).sub
          (ContDiffAt.sum fun σ _ => (hchr_cd σ a b).mul (hpX_cd σ))))
        fun b _ => IsFlatAt.mul_right (hginv_cd a b)
          ((hppX_cd a b).sub (ContDiffAt.sum fun σ _ => (hchr_cd σ a b).mul (hpX_cd σ))) ?_
    refine (hppX_flat a b).sub (hppX_cd a b)
      (ContDiffAt.sum fun σ _ => (hchr_cd σ a b).mul (hpX_cd σ)) ?_
    exact IsFlatAt.finset_sum Finset.univ
      (fun σ _ => (hchr_cd σ a b).mul (hpX_cd σ))
      fun σ _ => (hpX_flat σ).mul_right (hchr_cd σ a b) (hpX_cd σ)
  have hF0_flat : ∀ γ : Fin 4,
      IsFlatAt (fun x => covDerivCovec4 g' stationaryVec4 x γ 0) p' := by
    intro γ
    have hev : (fun x => (1 / 2 : ℝ) * pderiv4 γ (killingNorm4 stationaryVec4 g') x) =ᶠ[𝓝 p']
        fun x => covDerivCovec4 g' stationaryVec4 x γ 0 := by
      filter_upwards [hvac.isOpen_domain.mem_nhds hp'] with x hx
      rw [pderiv4_killingNorm_stationary_eq_two_F hvac.lorentzian hkill hx γ]
      ring
    exact ((hpX_flat γ).mul_right contDiffAt_const (hpX_cd γ)).congr hev
  have hFE0_flat : ∀ A : Fin 4, IsFlatAt (fun x => F_E x A 0) p' := by
    intro A
    have hfn : (fun x => F_E x A 0) = fun x =>
        ∑ γ : Fin 4, algNullFrame4 (g' x) γ A * covDerivCovec4 g' stationaryVec4 x γ 0 := by
      funext x
      dsimp [F_E]
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, algNullFrame4_col0]
    rw [hfn]
    exact IsFlatAt.finset_sum Finset.univ
      (fun γ _ => (hE_cd γ A).mul (hF_cd γ 0))
      fun γ _ => (hF0_flat γ).mul_right (hE_cd γ A) (hF_cd γ 0)
  -- Open neighborhood around p' where algNullFrame4 positivity conditions hold
  have hev_frame : ∀ᶠ x in 𝓝 p',
      x ∈ U' ∧ 0 < g' x 3 0 ∧ 0 < nfG22 (g' x) ∧ 0 < nfDiscr (g' x) ∧ 0 < nfRad (g' x) := by
    have hA1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfA1 (g' x)) p' :=
      (hg_cd 1 0).neg.div (hg_cd 3 0) hc_pos.ne'
    have hA2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => nfA2 (g' x)) p' :=
      (hg_cd 2 0).neg.div (hg_cd 3 0) hc_pos.ne'
    have hG11_c : ContinuousAt (fun x => nfG11 (g' x)) p' :=
      ((((hg_cd 1 1).add (hA1.mul (hg_cd 3 1))).add (hA1.mul (hg_cd 1 3))).add
        ((hA1.mul hA1).mul (hg_cd 3 3))).continuousAt
    have hG12_c : ContinuousAt (fun x => nfG12 (g' x)) p' :=
      ((((hg_cd 1 2).add (hA1.mul (hg_cd 3 2))).add (hA2.mul (hg_cd 1 3))).add
        ((hA1.mul hA2).mul (hg_cd 3 3))).continuousAt
    have hG22_c : ContinuousAt (fun x => nfG22 (g' x)) p' :=
      ((((hg_cd 2 2).add (hA2.mul (hg_cd 3 2))).add (hA2.mul (hg_cd 2 3))).add
        ((hA2.mul hA2).mul (hg_cd 3 3))).continuousAt
    have hD_c : ContinuousAt (fun x => nfDiscr (g' x)) p' :=
      ((hG11_c.mul hG22_c).sub (hG12_c.pow 2))
    -- nfRad continuity via algNullFrame4/nfS1 continuity at p'
    have hRad_c : ContinuousAt (fun x => nfRad (g' x)) p' := by
      have hs22_ne : Real.sqrt (nfG22 (g' p')) ≠ 0 := (Real.sqrt_pos.mpr hG22_pos).ne'
      have hsD_ne : Real.sqrt (nfDiscr (g' p')) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
      have hs22_c : ContinuousAt (fun x => Real.sqrt (nfG22 (g' x))) p' :=
        (Real.continuous_sqrt.continuousAt).comp hG22_c
      have hsD_c : ContinuousAt (fun x => Real.sqrt (nfDiscr (g' x))) p' :=
        (Real.continuous_sqrt.continuousAt).comp hD_c
      have hH1_c : ∀ ν : Fin 4, ContinuousAt (fun x => nfH1 (g' x) ν) p' := by
        intro ν; fin_cases ν <;> dsimp [nfH1]
        · exact continuousAt_const
        · exact continuousAt_const
        · exact continuousAt_const
        · exact hA1.continuousAt
      have hH2_c : ∀ ν : Fin 4, ContinuousAt (fun x => nfH2 (g' x) ν) p' := by
        intro ν; fin_cases ν <;> dsimp [nfH2]
        · exact continuousAt_const
        · exact continuousAt_const
        · exact continuousAt_const
        · exact hA2.continuousAt
      have hC3_c : ∀ ν : Fin 4, ContinuousAt (fun x => nfCol3 (g' x) ν) p' :=
        fun ν => ((hs22_c.inv₀ hs22_ne).neg).mul (hH2_c ν)
      have hC2_c : ∀ ν : Fin 4, ContinuousAt (fun x => nfCol2 (g' x) ν) p' :=
        fun ν => ((hs22_c.mul hsD_c).inv₀ (mul_ne_zero hs22_ne hsD_ne)).mul
          ((hG22_c.mul (hH1_c ν)).sub (hG12_c.mul (hH2_c ν)))
      have hV1_c : ∀ ν : Fin 4, ContinuousAt (fun x => nfV1 (g' x) ν) p' := by
        intro ν; fin_cases ν <;> dsimp [nfV1]
        · exact continuousAt_const
        · exact continuousAt_const
        · exact continuousAt_const
        · exact ((hg_cd 3 0).continuousAt.inv₀ hc_pos.ne').neg
      have hbil_c : ∀ {u v : Vec4 → Fin 4 → ℝ},
          (∀ α, ContinuousAt (fun x => u x α) p') →
          (∀ α, ContinuousAt (fun x => v x α) p') →
          ContinuousAt (fun x => nfBilin (g' x) (u x) (v x)) p' := by
        intro u v hu hv
        unfold nfBilin
        exact tendsto_finsetSum Finset.univ fun α _ => tendsto_finsetSum Finset.univ fun β _ =>
          ((hu α).mul (hg_cd α β).continuousAt).mul (hv β)
      have hb2_c := hbil_c hV1_c hC2_c
      have hb3_c := hbil_c hV1_c hC3_c
      have hW1_c : ∀ ν : Fin 4, ContinuousAt (fun x => nfW1 (g' x) ν) p' :=
        fun ν => ((hV1_c ν).sub (hb2_c.mul (hC2_c ν))).sub (hb3_c.mul (hC3_c ν))
      exact continuousAt_const.sub ((hg_cd 0 0).continuousAt.mul (hbil_c hW1_c hW1_c))
    filter_upwards [hvac.isOpen_domain.mem_nhds hp',
      (hg_cd 3 0).continuousAt.eventually (lt_mem_nhds hc_pos),
      hG22_c.eventually (lt_mem_nhds hG22_pos),
      hD_c.eventually (lt_mem_nhds hD_pos),
      hRad_c.eventually (lt_mem_nhds hRad_pos)] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  -- Deduce `IsFlatAt (fun x => (F_E x 2 3) ^ 2) p'` from the Kostant wave identity
  have hFE23_sq_flat : IsFlatAt (fun x => (F_E x 2 3) ^ 2) p' := by
    let rhs : Vec4 → ℝ := fun x =>
      (1 / 4 : ℝ) * (dAlembertian4 g' (killingNorm4 stationaryVec4 g') x +
        4 * g' x 0 0 * ((F_E x 1 2) ^ 2 + (F_E x 1 3) ^ 2) -
        8 * (F_E x 1 2 * F_E x 2 0 + F_E x 1 3 * F_E x 3 0) +
        4 * (F_E x 1 0 * F_E x 1 0))
    have hev_eq : rhs =ᶠ[𝓝 p'] fun x => (F_E x 2 3) ^ 2 := by
      filter_upwards [hev_frame] with x ⟨hxU, hxc, hxG22, hxD, hxRad⟩
      have hwave := vacuum_stationary_killingNorm_wave_eq hvac hkill hxU
      have hdet_pos := algNullFrame4_det_pos hxc hxG22 hxD hxRad
      have hgram := algNullFrame4_gram (hvac.lorentzian x hxU).isSymm hxc hxG22 hxD hxRad
      have hskew := covDerivCovec4_stationary_skew hvac.lorentzian hkill hxU
      have hquad := wave_quadratic_null_frame_eq hdet_pos.ne' hgram hskew
      dsimp [F_E, rhs] at hquad ⊢
      linarith
    have ht1_cd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x => 4 * g' x 0 0 * ((F_E x 1 2) ^ 2 + (F_E x 1 3) ^ 2)) p' :=
      (contDiffAt_const.mul (hg_cd 0 0)).mul (((hFE_cd 1 2).pow 2).add ((hFE_cd 1 3).pow 2))
    have ht1_fl : IsFlatAt
        (fun x => 4 * g' x 0 0 * ((F_E x 1 2) ^ 2 + (F_E x 1 3) ^ 2)) p' :=
      (hg00_flat.mul_right contDiffAt_const (hg_cd 0 0)).mul_left
        (contDiffAt_const.mul (hg_cd 0 0)) (((hFE_cd 1 2).pow 2).add ((hFE_cd 1 3).pow 2))
    have ht2_cd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x => 8 * (F_E x 1 2 * F_E x 2 0 + F_E x 1 3 * F_E x 3 0)) p' :=
      contDiffAt_const.mul (((hFE_cd 1 2).mul (hFE_cd 2 0)).add ((hFE_cd 1 3).mul (hFE_cd 3 0)))
    have ht2_fl : IsFlatAt
        (fun x => 8 * (F_E x 1 2 * F_E x 2 0 + F_E x 1 3 * F_E x 3 0)) p' :=
      (((hFE0_flat 2).mul_right (hFE_cd 1 2) (hFE_cd 2 0)).add
        ((hFE_cd 1 2).mul (hFE_cd 2 0)) ((hFE_cd 1 3).mul (hFE_cd 3 0))
        ((hFE0_flat 3).mul_right (hFE_cd 1 3) (hFE_cd 3 0))).mul_right
        contDiffAt_const (((hFE_cd 1 2).mul (hFE_cd 2 0)).add ((hFE_cd 1 3).mul (hFE_cd 3 0)))
    have ht3_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => 4 * (F_E x 1 0 * F_E x 1 0)) p' :=
      contDiffAt_const.mul ((hFE_cd 1 0).mul (hFE_cd 1 0))
    have ht3_fl : IsFlatAt (fun x => 4 * (F_E x 1 0 * F_E x 1 0)) p' :=
      ((hFE0_flat 1).mul_left (hFE_cd 1 0) (hFE_cd 1 0)).mul_right
        contDiffAt_const ((hFE_cd 1 0).mul (hFE_cd 1 0))
    have hrhs_fl : IsFlatAt rhs p' := by
      dsimp [rhs]
      refine IsFlatAt.mul_right contDiffAt_const
        (((hdAlemb_cd.add ht1_cd).sub ht2_cd).add ht3_cd) ?_
      exact (((hdAlemb_flat.add hdAlemb_cd ht1_cd ht1_fl).sub
        (hdAlemb_cd.add ht1_cd) ht2_cd ht2_fl).add
        ((hdAlemb_cd.add ht1_cd).sub ht2_cd) ht3_cd ht3_fl)
    exact hrhs_fl.congr hev_eq
  -- Pull back along γ : ℝ → Vec4 (`γ 0 = p'`) and extract 1D flatness of `F_E (γ s) 2 3`
  have hFE23_γ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => F_E (γ s) 2 3) 0 :=
    (hγ0.symm ▸ hFE_cd 2 3).comp 0 hγ_cd
  have hFE23_sq_γ_fl : IsFlat1D (fun s => (F_E (γ s) 2 3) ^ 2) := by
    rw [isFlat1D_iff_isFlatAt]
    exact IsFlatAt.comp (f := γ) (g := fun x => (F_E x 2 3) ^ 2)
      (by rw [hγ0]; exact (hFE_cd 2 3).pow 2) hγ_cd
      (by rw [hγ0]; exact hFE23_sq_flat)
  have hFE23_γ_fl : IsFlat1D (fun s => F_E (γ s) 2 3) :=
    isFlat1D_of_sq hFE23_γ_cd hFE23_sq_γ_fl
  -- All 4 frame contractions `v_ω(s, D) := ∑ τ, E(γ s) τ D * ω(γ s) τ` are `IsFlat1D`
  let v_ω : ℝ → Fin 4 → ℝ := fun s D =>
    ∑ τ : Fin 4, algNullFrame4 (g' (γ s)) τ D * twistOneForm4 g' stationaryVec4 (γ s) τ
  have htw_cd : ∀ τ : Fin 4,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x => twistOneForm4 g' stationaryVec4 x τ) p' :=
    fun τ => (contDiffOn_twistOneForm4_e4 hvac.isOpen_domain hvac.smooth hvac.lorentzian
      contDiffOn_const hkill τ).contDiffAt (hvac.isOpen_domain.mem_nhds hp')
  have hvω_cd : ∀ D : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun s => v_ω s D) 0 :=
    fun D => ContDiffAt.sum fun τ _ =>
      ((hγ0.symm ▸ hE_cd τ D).comp 0 hγ_cd).mul ((hγ0.symm ▸ htw_cd τ).comp 0 hγ_cd)
  have hvω_fl : ∀ D : Fin 4, IsFlatAt (fun s => v_ω s D) 0 := by
    have hev_γ : ∀ᶠ s in 𝓝 (0 : ℝ),
        γ s ∈ U' ∧ 0 < g' (γ s) 3 0 ∧ 0 < nfG22 (g' (γ s)) ∧
          0 < nfDiscr (g' (γ s)) ∧ 0 < nfRad (g' (γ s)) :=
      hγ_cd.continuousAt.tendsto.eventually (hγ0.symm ▸ hev_frame)
    have hX_γ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => g' (γ s) 0 0) 0 :=
      (hγ0.symm ▸ hg_cd 0 0).comp 0 hγ_cd
    have hX_γ_fl : IsFlatAt (fun s => g' (γ s) 0 0) 0 :=
      IsFlatAt.comp (f := γ) (g := fun x => g' x 0 0)
        (hγ0.symm ▸ hg_cd 0 0) hγ_cd (hγ0.symm ▸ hg00_flat)
    have hFE_γ_cd : ∀ A B : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun s => F_E (γ s) A B) 0 :=
      fun A B => (hγ0.symm ▸ hFE_cd A B).comp 0 hγ_cd
    have hFE0_γ_fl : ∀ A : Fin 4, IsFlatAt (fun s => F_E (γ s) A 0) 0 :=
      fun A => IsFlatAt.comp (f := γ) (g := fun x => F_E x A 0)
        (hγ0.symm ▸ hFE_cd A 0) hγ_cd (hγ0.symm ▸ hFE0_flat A)
    have hFE23_at0 : IsFlatAt (fun s => F_E (γ s) 2 3) 0 :=
      (isFlat1D_iff_isFlatAt _).mp hFE23_γ_fl
    intro D
    fin_cases D
    · refine (isFlatAt_const_zero (F := ℝ) (0 : ℝ)).congr ?_
      filter_upwards [hev_γ] with s ⟨hsU, hsc, hsG22, hsD, hsRad⟩
      exact ((twistOneForm4_null_frame_eq
        (algNullFrame4_det_pos hsc hsG22 hsD hsRad)
        (algNullFrame4_col0 (g' (γ s)))
        (algNullFrame4_gram (hvac.lorentzian (γ s) hsU).isSymm hsc hsG22 hsD hsRad)
        (covDerivCovec4_stationary_skew hvac.lorentzian hkill hsU)).1).symm
    · refine (hFE23_at0.mul_right (contDiffAt_const (c := (-2 : ℝ))) hFE23_γ_cd).congr ?_
      filter_upwards [hev_γ] with s ⟨hsU, hsc, hsG22, hsD, hsRad⟩
      exact ((twistOneForm4_null_frame_eq
        (algNullFrame4_det_pos hsc hsG22 hsD hsRad)
        (algNullFrame4_col0 (g' (γ s)))
        (algNullFrame4_gram (hvac.lorentzian (γ s) hsU).isSymm hsc hsG22 hsD hsRad)
        (covDerivCovec4_stationary_skew hvac.lorentzian hkill hsU)).2.1).symm
    · have h1_fl : IsFlatAt (fun s => 2 * F_E (γ s) 3 0) 0 :=
        (hFE0_γ_fl 3).mul_right contDiffAt_const (hFE_γ_cd 3 0)
      have h2_fl : IsFlatAt (fun s => 2 * g' (γ s) 0 0 * F_E (γ s) 1 3) 0 :=
        (hX_γ_fl.mul_right contDiffAt_const hX_γ_cd).mul_left
          (contDiffAt_const.mul hX_γ_cd) (hFE_γ_cd 1 3)
      refine (h1_fl.sub (contDiffAt_const.mul (hFE_γ_cd 3 0))
        ((contDiffAt_const.mul hX_γ_cd).mul (hFE_γ_cd 1 3)) h2_fl).congr ?_
      filter_upwards [hev_γ] with s ⟨hsU, hsc, hsG22, hsD, hsRad⟩
      exact ((twistOneForm4_null_frame_eq
        (algNullFrame4_det_pos hsc hsG22 hsD hsRad)
        (algNullFrame4_col0 (g' (γ s)))
        (algNullFrame4_gram (hvac.lorentzian (γ s) hsU).isSymm hsc hsG22 hsD hsRad)
        (covDerivCovec4_stationary_skew hvac.lorentzian hkill hsU)).2.2.1).symm
    · have h1_fl : IsFlatAt (fun s => (-2 : ℝ) * F_E (γ s) 2 0) 0 :=
        (hFE0_γ_fl 2).mul_right contDiffAt_const (hFE_γ_cd 2 0)
      have h2_fl : IsFlatAt (fun s => 2 * g' (γ s) 0 0 * F_E (γ s) 1 2) 0 :=
        (hX_γ_fl.mul_right contDiffAt_const hX_γ_cd).mul_left
          (contDiffAt_const.mul hX_γ_cd) (hFE_γ_cd 1 2)
      refine (h1_fl.add (contDiffAt_const.mul (hFE_γ_cd 2 0))
        ((contDiffAt_const.mul hX_γ_cd).mul (hFE_γ_cd 1 2)) h2_fl).congr ?_
      filter_upwards [hev_γ] with s ⟨hsU, hsc, hsG22, hsD, hsRad⟩
      have h4 := (twistOneForm4_null_frame_eq
        (algNullFrame4_det_pos hsc hsG22 hsD hsRad)
        (algNullFrame4_col0 (g' (γ s)))
        (algNullFrame4_gram (hvac.lorentzian (γ s) hsU).isSymm hsc hsG22 hsD hsRad)
        (covDerivCovec4_stationary_skew hvac.lorentzian hkill hsU)).2.2.2
      dsimp [v_ω]; linarith
  -- Invert `E(γ s)ᵀ` near `s = 0` (`ω σ = ∑ D, (E(γ s))⁻¹ D σ * v_ω s D`)
  intro σ
  rw [isFlat1D_iff_isFlatAt]
  have hEinv_cd : ∀ D τ : Fin 4,
      ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (algNullFrame4 (g' (γ s)))⁻¹ D τ) 0 := by
    intro D τ
    let E_γ : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s => algNullFrame4 (g' (γ s))
    have hEγ_cd : ∀ a b : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun s => E_γ s a b) 0 :=
      fun a b => (hγ0.symm ▸ hE_cd a b).comp 0 hγ_cd
    have hdet_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (E_γ s).det) 0 := by
      have hfn : (fun s => (E_γ s).det) = fun s =>
          ∑ σp : Equiv.Perm (Fin 4), (Equiv.Perm.sign σp : ℝ) * ∏ i : Fin 4, E_γ s (σp i) i := by
        funext s
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σp _ => ?_
        simp [Units.smul_def]
      rw [hfn]
      exact ContDiffAt.sum fun σp _ => contDiffAt_const.mul
        (by
          simp only [Fin.prod_univ_four]
          exact (((hEγ_cd _ 0).mul (hEγ_cd _ 1)).mul (hEγ_cd _ 2)).mul (hEγ_cd _ 3))
    have hdet0_ne : (E_γ 0).det ≠ 0 := by
      dsimp [E_γ]; rw [hγ0]
      exact (algNullFrame4_det_pos hc_pos hG22_pos hD_pos hRad_pos).ne'
    have hadj_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (E_γ s).adjugate D τ) 0 := by
      have hfn_adj : (fun s => (E_γ s).adjugate D τ) = fun s =>
          ((E_γ s).updateRow τ (Pi.single D 1)).det := by
        funext s
        exact Matrix.adjugate_apply (E_γ s) D τ
      rw [hfn_adj]
      have hfn3 : (fun s => ((E_γ s).updateRow τ (Pi.single D 1)).det) = fun s =>
          ∑ σp : Equiv.Perm (Fin 4), (Equiv.Perm.sign σp : ℝ) *
            ∏ i : Fin 4, (if σp i = τ then (if i = D then (1 : ℝ) else 0) else E_γ s (σp i) i) := by
        funext s
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σp _ => ?_
        simp only [Units.smul_def, zsmul_eq_mul]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases h1 : σp i = τ
        · simp [Matrix.updateRow_apply, h1, Pi.single_apply]
        · simp [Matrix.updateRow_apply, h1]
      rw [hfn3]
      exact ContDiffAt.sum fun σp _ => contDiffAt_const.mul
        (by
          simp only [Fin.prod_univ_four]
          have hc_factor : ∀ i : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞)
              (fun s => if σp i = τ then (if i = D then (1 : ℝ) else 0) else E_γ s (σp i) i) 0 := by
            intro i
            by_cases h1 : σp i = τ
            · simp [h1]; exact contDiffAt_const
            · simp [h1]; exact hEγ_cd (σp i) i
          exact (((hc_factor 0).mul (hc_factor 1)).mul (hc_factor 2)).mul (hc_factor 3))
    have hinv_fn : (fun s => (E_γ s)⁻¹ D τ) =
        fun s => ((E_γ s).det)⁻¹ * (E_γ s).adjugate D τ := by
      funext s; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    change ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (E_γ s)⁻¹ D τ) 0
    rw [hinv_fn]
    exact (hdet_cd.inv hdet0_ne).mul hadj_cd
  have hev_inv_eq : (fun s => ∑ D : Fin 4, (algNullFrame4 (g' (γ s)))⁻¹ D σ * v_ω s D) =ᶠ[𝓝 0]
      fun s => twistOneForm4 g' stationaryVec4 (γ s) σ := by
    have hev_γ : ∀ᶠ s in 𝓝 (0 : ℝ),
        γ s ∈ U' ∧ 0 < g' (γ s) 3 0 ∧ 0 < nfG22 (g' (γ s)) ∧
          0 < nfDiscr (g' (γ s)) ∧ 0 < nfRad (g' (γ s)) :=
      hγ_cd.continuousAt.tendsto.eventually (hγ0.symm ▸ hev_frame)
    filter_upwards [hev_γ] with s ⟨_, hsc, hsG22, hsD, hsRad⟩
    have huE : IsUnit (algNullFrame4 (g' (γ s))).det :=
      isUnit_iff_ne_zero.mpr (algNullFrame4_det_pos hsc hsG22 hsD hsRad).ne'
    have hmul := Matrix.mul_nonsing_inv (algNullFrame4 (g' (γ s))) huE
    dsimp [v_ω]
    calc ∑ D : Fin 4, (algNullFrame4 (g' (γ s)))⁻¹ D σ *
            ∑ τ : Fin 4, algNullFrame4 (g' (γ s)) τ D * twistOneForm4 g' stationaryVec4 (γ s) τ
        = ∑ τ : Fin 4,
            (∑ D : Fin 4, algNullFrame4 (g' (γ s)) τ D * (algNullFrame4 (g' (γ s)))⁻¹ D σ) *
              twistOneForm4 g' stationaryVec4 (γ s) τ := by
            simp only [Fin.sum_univ_four]; ring
      _ = ∑ τ : Fin 4, (if τ = σ then (1 : ℝ) else 0) *
            twistOneForm4 g' stationaryVec4 (γ s) τ := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            have h1 := congrFun (congrFun hmul τ) σ
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congrArg (· * twistOneForm4 g' stationaryVec4 (γ s) τ) h1
      _ = twistOneForm4 g' stationaryVec4 (γ s) σ := by simp
  refine (IsFlatAt.finset_sum Finset.univ
    (fun D _ => (hEinv_cd D σ).mul (hvω_cd D))
    fun D _ => (hvω_fl D).mul_right (hEinv_cd D σ) (hvω_cd D)).congr hev_inv_eq

/-! ### 3. Polar Radial Taylor Flatness, Log-Polar Carleman Propagation, and Claim 2 -/

section PolarRadialFlatness

open TruthMines.Results.StationaryPrehorizonClosure (Plane along ex ey)

def alongExIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → (Plane → E) → (Plane → E)
  | 0, F => F
  | m + 1, F => along ex (alongExIter m F)

lemma contDiff_alongExIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (alongExIter m F) := by
  induction m with
  | zero => exact hF
  | succ k ih =>
    exact TruthMines.Results.StationaryPrehorizonClosure.Disk.smooth_along ih ex

lemma alongExIter_eq_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) (r θ : ℝ) :
    alongExIter m F (r, θ) = iteratedDeriv m (fun s => F (s, θ)) r := by
  induction m generalizing r with
  | zero => simp [alongExIter]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv k (fun s => F (s, θ)) = fun s => alongExIter k F (s, θ) := by
      funext s; exact (ih s).symm
    rw [hfn]
    exact (TruthMines.Results.StationaryPrehorizonClosure.Disk.has_x
      (contDiff_alongExIter hF k) r θ).deriv.symm

lemma alongExIter_along_ey_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) :
    alongExIter m (along ey F) = along ey (alongExIter m F) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    funext w
    change along ex (alongExIter k (along ey F)) w = along ey (along ex (alongExIter k F)) w
    rw [ih]
    exact TruthMines.Results.StationaryPrehorizonClosure.along_comm
      (contDiff_alongExIter hF k).contDiffAt ex ey

lemma isFlat1D_along_ey_of_radial_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hflat : ∀ θ : ℝ, IsFlat1D (fun r => F (r, θ))) (θ : ℝ) :
    IsFlat1D (fun r => along ey F (r, θ)) := by
  intro m
  have hsm_ey := TruthMines.Results.StationaryPrehorizonClosure.Disk.smooth_along hF ey
  rw [← alongExIter_eq_iteratedDeriv hsm_ey m 0 θ, alongExIter_along_ey_comm hF m]
  have hy := TruthMines.Results.StationaryPrehorizonClosure.Disk.has_y
    (contDiff_alongExIter hF m) 0 θ
  have hzero : (fun y : ℝ => alongExIter m F (0, y)) = fun _ : ℝ => (0 : E) := by
    funext y
    rw [alongExIter_eq_iteratedDeriv hF m 0 y]
    exact hflat y m
  rw [hzero] at hy
  exact hy.unique (hasDerivAt_const θ (0 : E))

lemma uniform_exp_bound_of_radial_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → E} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hflat : ∀ θ : ℝ, IsFlat1D (fun r => F (r, θ)))
    (T : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ≤ T, ∀ θ ∈ Icc 0 (2 * Real.pi),
        ‖F (Real.exp t, θ)‖ ≤ C * (Real.exp t) ^ (N + 1) := by
  let R : ℝ := Real.exp T
  have hR_pos : 0 < R := Real.exp_pos T
  let K_set : Set Plane := Icc 0 R ×ˢ Icc 0 (2 * Real.pi)
  have hK_comp : IsCompact K_set := isCompact_Icc.prod isCompact_Icc
  have hFN_cont : Continuous (alongExIter (N + 1) F) :=
    (contDiff_alongExIter hF (N + 1)).continuous
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hFN_cont.continuousOn
  let C : ℝ := max 0 M
  have hC_nn : 0 ≤ C := le_max_left 0 M
  refine ⟨C, hC_nn, fun t ht θ hθ => ?_⟩
  let r : ℝ := Real.exp t
  have hr_mem : r ∈ Icc 0 R := ⟨(Real.exp_pos t).le, Real.exp_le_exp.mpr ht⟩
  let g : ℝ → E := fun s => F (s, θ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  have hu_Icc : UniqueDiffOn ℝ (Icc 0 R) := uniqueDiffOn_Icc hR_pos
  have htaylor_zero : taylorWithinEval g N (Icc 0 R) 0 r = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hu_Icc
      (hg_cd.contDiffAt.of_le (by simp)) (left_mem_Icc.mpr hR_pos.le)]
    change ((k ! : ℝ)⁻¹ * (r - 0) ^ k) • iteratedDeriv k (fun s => F (s, θ)) 0 = 0
    rw [hflat θ k, smul_zero]
  have hbound_Icc : ∀ y ∈ Icc 0 R, ‖iteratedDerivWithin (N + 1) g (Icc 0 R) y‖ ≤ C := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv hu_Icc
      (hg_cd.contDiffAt.of_le (by simp)) hy]
    change ‖iteratedDeriv (N + 1) (fun s => F (s, θ)) y‖ ≤ C
    rw [← alongExIter_eq_iteratedDeriv hF (N + 1) y θ]
    exact (hM (y, θ) ⟨hy, hθ⟩).trans (le_max_right 0 M)
  have hrem := taylor_mean_remainder_bound hR_pos.le
    (hg_cd.contDiffOn.of_le (by simp)) hr_mem hbound_Icc
  rw [htaylor_zero, sub_zero, sub_zero] at hrem
  have hfac_ge1 : (1 : ℝ) ≤ (N ! : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  have hnum_nn : 0 ≤ C * r ^ (N + 1) := mul_nonneg hC_nn (pow_nonneg (Real.exp_pos t).le _)
  exact hrem.trans (div_le_self hnum_nn hfac_ge1)

end PolarRadialFlatness

/-- Direct wrapper translating a `StationaryPrehorizonClosure.HorizontalDisk.Cylinder` into
`StationaryKillingPrehorizonExclusion.HorizontalDisk.Cylinder`. -/
def toSkpeCylinder {E F : Type*}
    (c : TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder E F) :
    HorizontalDisk.Cylinder E F where
  u := c.u
  ut := c.ut
  uθ := c.uθ
  utθ := c.utθ
  z := c.z
  zt := c.zt
  a := c.a
  ar := c.ar
  b := c.b
  bθ := c.bθ

lemma toSkpeCylinder_regular {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {c : TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder E F}
    {P : ℝ}
    (hr : c.Regular P) :
    (toSkpeCylinder c).Regular P where
  cu := hr.cu
  cut := hr.cut
  cuθ := hr.cuθ
  cutθ := hr.cutθ
  cz := hr.cz
  czt := hr.czt
  ca := hr.ca
  car := hr.car
  cb := hr.cb
  cbθ := hr.cbθ
  u_t := hr.u_t
  u_a := hr.u_a
  ut_a := hr.ut_a
  ua_t := hr.ua_t
  z_t := hr.z_t
  a_t := hr.a_t
  b_a := hr.b_a
  pu := hr.pu
  put := hr.put
  pb := hr.pb

lemma toSkpeCylinder_controls {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {c : TruthMines.Results.StationaryPrehorizonClosure.HorizontalDisk.Cylinder E F}
    {J : E →L[ℝ] E} {P T C B : ℝ}
    (hc : c.Controls J P T C B) :
    (toSkpeCylinder c).Controls J P T C B where
  coeff := hc.coeff
  drift := hc.drift
  eqns := hc.eqns
  const := hc.const
  convexity := hc.convexity
  small := hc.small
  radius := hc.radius

lemma rot_isSkew_skpe :
    HorizontalDisk.IsSkew TruthMines.Results.StationaryPrehorizonClosure.rot :=
  fun x y => TruthMines.Results.StationaryPrehorizonClosure.rot_skew x y

/-- **Proof of Headline Claim 2 (`Claim.stationary_killing_norm_finite_order_vanishing`)**:
At every point `p ∈ S.exteriorDomain` where `g_p(T, T) = 0`, the stationary Killing norm
`X = g(T, T)` vanishes to finite order (`∃ m ≥ 1, iteratedFDeriv ℝ m X p ≠ 0`). -/
public theorem stationary_killing_norm_finite_order_vanishing_thm :
    Claim.stationary_killing_norm_finite_order_vanishing := by
  intro S p hp hXp
  by_contra hnot
  push Not at hnot
  let X_doc : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  have hX_flat_p : IsFlatAt X_doc p := by
    intro m
    cases m with
    | zero =>
      apply norm_eq_zero.mp
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_eq_zero]
      exact hXp
    | succ k =>
      exact hnot (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  -- Shift along the stationary Killing flow from `p` to `p₀ = (0, q₀)`
  let q₀ : Vec3 := spatialProj4 p
  have hq₀ : q₀ ∈ S.Q := hp
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hp₀ : p₀ ∈ S.exteriorDomain := by
    simpa [p₀, SmoothStationaryVacuumDOC4.exteriorDomain, stationaryCylinder4] using hq₀
  have hflow_p₀ : stationaryFlow4 (p 0) p₀ = p := by
    dsimp [p₀, q₀]
    rw [stationaryFlow4_spacetimePoint4_e4, zero_add, spacetimePoint4_spatialProj4_e4]
  have hX_doc_cd : ∀ z ∈ S.exteriorDomain, ContDiffAt ℝ (⊤ : ℕ∞) X_doc z := by
    intro z hz
    have hfn : X_doc = fun w => S.g w 0 0 := by
      funext w; exact S.killingNorm_stationary_eq_g00 w
    rw [hfn]
    exact (S.vacuum.smooth 0 0).contDiffAt (S.isOpen_exteriorDomain.mem_nhds hz)
  have hX_flat_p₀ : IsFlatAt X_doc p₀ := by
    have hfl_cd : ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow4 (p 0)) :=
      contDiff_id.add contDiff_const
    have hcomp_fl : IsFlatAt (fun z => X_doc (stationaryFlow4 (p 0) z)) p₀ :=
      IsFlatAt.comp (f := stationaryFlow4 (p 0)) (g := X_doc)
        (by rw [hflow_p₀]; exact hX_doc_cd p hp)
        hfl_cd.contDiffAt
        (by rw [hflow_p₀]; exact hX_flat_p)
    have hev : (fun z => X_doc (stationaryFlow4 (p 0) z)) =ᶠ[𝓝 p₀] X_doc := by
      filter_upwards [S.isOpen_exteriorDomain.mem_nhds hp₀] with z hz
      dsimp [X_doc]
      rw [S.killingNorm_stationary_eq_g00, S.killingNorm_stationary_eq_g00,
          S.g_exterior_stationaryFlow_eq hz]
    exact hcomp_fl.congr hev
  have hg00_p₀ : S.g p₀ 0 0 = 0 := by
    rw [← S.killingNorm_stationary_eq_g00]; exact hX_flat_p₀.eval_zero
  -- Select a transverse spatial chart `(k, b)` with `0 < gChart S k b pL₀ 0 3`
  obtain ⟨k, b, htrans03⟩ := exists_transverse_chart_of_g00_zero S hq₀ hg00_p₀
  let gL : LegSym2Field4 := gChart S k b
  let UL : Set LegVec4 := UChart S k b
  let pL₀ : LegVec4 := chartFwd4 k b p₀
  let g' : Sym2Field4 := gVecChart S k b
  let U' : Set Vec4 := chartInvVec4 k b ⁻¹' S.exteriorDomain
  let p' : Vec4 := toLeg4.symm pL₀
  have hvac' : SatisfiesEinsteinVacuum4 g' U' := satisfiesEinsteinVacuum4_gVecChart S k b
  have hkill' : IsKillingField4 stationaryVec4 g' U' := isKillingField4_gVecChart S k b
  have hstat : TruthMines.Results.StationaryPrehorizonClosure.Stationary gL UL :=
    ⟨sekuVacuum_gChart S k b, sekuKilling_gChart S k b⟩
  have hpL₀_mem : pL₀ ∈ UL := by
    rw [mem_UChart_iff]; dsimp [pL₀]; rw [chartInv4_chartFwd4]; exact hp₀
  have hp'_mem : p' ∈ U' := by
    change chartInv4 k b (toLeg4 (toLeg4.symm pL₀)) ∈ S.exteriorDomain
    rw [toLeg4.apply_symm_apply]; dsimp [pL₀]; rw [chartInv4_chartFwd4]; exact hp₀
  have hXL_zero : TruthMines.Results.StationaryPrehorizonClosure.X gL pL₀ = 0 := by
    change gL pL₀ 0 0 = 0
    dsimp [gL, pL₀]; rw [gChart_zero_zero, chartInv4_chartFwd4]; exact hg00_p₀
  have hcL_pos : 0 < TruthMines.Results.StationaryPrehorizonClosure.c gL pL₀ := by
    change 0 < gL pL₀ 3 0
    rw [hstat.sym hpL₀_mem 3 0]
    exact htrans03
  have hr : TruthMines.Results.StationaryPrehorizonClosure.Regular gL UL pL₀ :=
    hstat.regular_of_null hpL₀_mem hXL_zero hcL_pos
  -- Verify `IsFlatAt` for `killingNorm4 stationaryVec4 g'` at `p'`, `X gL` at `pL₀`, and `Xd gL` at `pL₀`
  have hX'_eq : killingNorm4 stationaryVec4 g' = fun x => X_doc (chartInvVec4 k b x) := by
    funext x
    unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
    simp only [basisVec4_coord_ite, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero]
    have hx_eq : g' x 0 0 = gChart S k b (toLeg4 x) 0 0 := by
      dsimp [gChart, toLegMetric4, g']; rw [toLeg4.symm_apply_apply]
    rw [hx_eq, gChart_zero_zero]
    dsimp [X_doc]; rw [S.killingNorm_stationary_eq_g00]; rfl
  have hinv_p' : chartInvVec4 k b p' = p₀ := by
    change chartInv4 k b (toLeg4 (toLeg4.symm pL₀)) = p₀
    rw [toLeg4.apply_symm_apply]; dsimp [pL₀]; exact chartInv4_chartFwd4 k b p₀
  have hX'_flat : IsFlatAt (killingNorm4 stationaryVec4 g') p' := by
    rw [hX'_eq]
    exact IsFlatAt.comp (f := chartInvVec4 k b) (g := X_doc)
      (by rw [hinv_p']; exact hX_doc_cd p₀ hp₀)
      (chartInvVec4 k b).contDiff.contDiffAt
      (by rw [hinv_p']; exact hX_flat_p₀)
  have hX'_cd : ContDiffAt ℝ (⊤ : ℕ∞) (killingNorm4 stationaryVec4 g') p' := by
    rw [hX'_eq]
    exact (hinv_p'.symm ▸ hX_doc_cd p₀ hp₀).comp p' (chartInvVec4 k b).contDiff.contDiffAt
  have hXL_flat : IsFlatAt (TruthMines.Results.StationaryPrehorizonClosure.X gL) pL₀ := by
    have hfn : TruthMines.Results.StationaryPrehorizonClosure.X gL =
        fun y => killingNorm4 stationaryVec4 g' (toLeg4.symm y) := by
      funext y
      unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
      simp [basisVec4_coord_ite, gL, gChart, g']; rfl
    rw [hfn]
    exact IsFlatAt.comp (f := toLeg4.symm) (g := killingNorm4 stationaryVec4 g')
      hX'_cd toLeg4.symm.contDiff.contDiffAt hX'_flat
  have hXdL_flat : ∀ μ : Fin 4,
      IsFlatAt (TruthMines.Results.StationaryPrehorizonClosure.Xd gL μ) pL₀ := by
    intro μ
    have hfn : TruthMines.Results.StationaryPrehorizonClosure.Xd gL μ =
        fun y => pderiv4 μ (killingNorm4 stationaryVec4 g') (toLeg4.symm y) := by
      funext y
      have h1 := leg_pderiv4_comp μ (killingNorm4 stationaryVec4 g') (toLeg4.symm y)
      rw [toLeg4.apply_symm_apply] at h1
      have h2 : (fun z : LegVec4 => killingNorm4 stationaryVec4 g' (toLeg4.symm z)) =
          TruthMines.Results.StationaryPrehorizonClosure.X gL := by
        funext z
        unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
        simp [basisVec4_coord_ite, gL, gChart, g']; rfl
      rw [h2] at h1
      exact h1
    rw [hfn]
    have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 μ (killingNorm4 stationaryVec4 g')) p' := by
      have hg00_fn : killingNorm4 stationaryVec4 g' = fun x => g' x 0 0 := by
        funext x; unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
        simp [basisVec4_coord_ite]
      rw [hg00_fn]
      exact (contDiffOn_pderiv4_of_isOpen hvac'.isOpen_domain (hvac'.smooth 0 0) μ).contDiffAt
        (hvac'.isOpen_domain.mem_nhds hp'_mem)
    exact IsFlatAt.comp (f := toLeg4.symm) (g := pderiv4 μ (killingNorm4 stationaryVec4 g'))
      hp_cd toLeg4.symm.contDiff.contDiffAt (hX'_flat.pderiv4_e4 hX'_cd μ)
  -- Check `g' p' = gL pL₀` positivity conditions for `algNullFrame4`
  have hg'_p'_eq : g' p' = gL pL₀ := rfl
  have hc'_pos : 0 < g' p' 3 0 := hcL_pos
  have hG22'_pos : 0 < nfG22 (g' p') := hr.pos
  have hD'_pos : 0 < nfDiscr (g' p') := hr.det
  -- Construct the horizontal lift `Z` and globalized smooth disk `G` around `x₀ = (0, pL₀)`
  obtain ⟨Z, hz⟩ := hstat.regular_lift hr
  let x₀ : TruthMines.Results.StationaryPrehorizonClosure.Base := ((0 : ℝ), pL₀)
  obtain ⟨K_test, _, ht_disk⟩ := hstat.disk_tests hz hr 0
  obtain ⟨f_clip, hf_clip_cd, hf_clip_sm, hf_clip_id⟩ :=
    TruthMines.Results.StationaryPrehorizonClosure.clip (hstat.smooth_disks hz hr 0)
  let D₀ : TruthMines.Results.StationaryPrehorizonClosure.Disk :=
    TruthMines.Results.StationaryPrehorizonClosure.onDisk gL Z
  let G : TruthMines.Results.StationaryPrehorizonClosure.Disk := D₀.extend f_clip
  have hG_smooth : G.Smooth :=
    TruthMines.Results.StationaryPrehorizonClosure.Disk.smooth_iff.mpr fun x =>
      ⟨(hf_clip_sm x).u.comp x hf_clip_cd.contDiffAt,
       (hf_clip_sm x).z.comp x hf_clip_cd.contDiffAt,
       (hf_clip_sm x).s.comp x hf_clip_cd.contDiffAt,
       (hf_clip_sm x).d.comp x hf_clip_cd.contDiffAt,
       (hf_clip_sm x).pos⟩
  have hG_tests : ∀ᶠ y in 𝓝 (x₀, (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane)),
      G.Tests K_test y := by
    filter_upwards [hf_clip_id.eventuallyEq_nhds, ht_disk] with y hy ht
    exact (D₀.same hy K_test).2.mpr ht
  have hclip_slice : ∀ᶠ w in 𝓝 (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane),
      f_clip (x₀, w) = (x₀, w) :=
    TruthMines.Results.StationaryPrehorizonClosure.near_slice hf_clip_id
  -- Define polar maps `U_pol`, `V_pol`, `Z_pol` on `ℝ × ℝ`
  let U_pol : TruthMines.Results.StationaryPrehorizonClosure.Plane →
      TruthMines.Results.StationaryPrehorizonClosure.DataSpace :=
    fun w => G.u (G.polar x₀ w.1 w.2)
  let V_pol : TruthMines.Results.StationaryPrehorizonClosure.Plane →
      TruthMines.Results.StationaryPrehorizonClosure.DataSpace :=
    TruthMines.Results.StationaryPrehorizonClosure.along
      TruthMines.Results.StationaryPrehorizonClosure.ey U_pol
  let Z_pol : TruthMines.Results.StationaryPrehorizonClosure.Plane → ℂ :=
    fun w => G.z (G.polar x₀ w.1 w.2)
  have hUpol_cd : ContDiff ℝ (⊤ : ℕ∞) U_pol :=
    TruthMines.Results.StationaryPrehorizonClosure.Disk.smooth_slice
      (hG_smooth.u.comp hG_smooth.smooth_polar) x₀
  have hZpol_cd : ContDiff ℝ (⊤ : ℕ∞) Z_pol :=
    TruthMines.Results.StationaryPrehorizonClosure.Disk.smooth_slice
      (hG_smooth.z.comp hG_smooth.smooth_polar) x₀
  -- Prove 1D radial flatness of `U_pol` and `Z_pol` for every `θ : ℝ`
  have hUZ_radial_flat :
      (∀ θ : ℝ, IsFlat1D (fun r => U_pol (r, θ))) ∧
      (∀ θ : ℝ, IsFlat1D (fun r => Z_pol (r, θ))) := by
    have htw_eq : ∀ (y : LegVec4) (σ : Fin 4),
        TruthMines.Results.StationaryPrehorizonClosure.tw gL σ y =
          twistOneForm4 g' stationaryVec4 (toLeg4.symm y) σ := by
      intro y σ
      unfold TruthMines.Results.StationaryPrehorizonClosure.tw twistOneForm4
      have htf : toLegVecField4 stationaryVec4 =
          TruthMines.Results.StationaryPrehorizonClosure.timeField := by
        funext z; ext μ
        change (stationaryVec4 (toLeg4.symm z)) μ = if μ = 0 then 1 else 0
        unfold stationaryVec4; rw [basisVec4_coord_ite]
      rw [htf, toLeg4.apply_symm_apply]
      rfl
    have hray_all : ∀ θ : ℝ,
        IsFlat1D (fun r => U_pol (r, θ)) ∧ IsFlat1D (fun r => Z_pol (r, θ)) := by
      intro θ
      let dir : TruthMines.Results.StationaryPrehorizonClosure.Plane := G.direction x₀ θ
      let ray : ℝ → TruthMines.Results.StationaryPrehorizonClosure.Plane := fun r => r • dir
      have hray_cd : ContDiff ℝ (⊤ : ℕ∞) ray := contDiff_id.smul contDiff_const
      have hray0 : ray 0 = 0 := zero_smul ℝ dir
      let γL : ℝ → LegVec4 := fun r =>
        TruthMines.Results.StationaryPrehorizonClosure.diskPoint Z (pL₀, ray r)
      have hγL0 : γL 0 = pL₀ := by
        dsimp [γL]; rw [hray0]
        simp [TruthMines.Results.StationaryPrehorizonClosure.diskPoint,
          hz.initial.self_of_nhds, TruthMines.Results.StationaryPrehorizonClosure.pt_zero]
      have hγL_cd : ContDiffAt ℝ (⊤ : ℕ∞) γL 0 := by
        have hdp := TruthMines.Results.StationaryPrehorizonClosure.disk_point_smooth
          hz.smooth.self_of_nhds
        have hp_cd : ContDiff ℝ (⊤ : ℕ∞)
            (fun r : ℝ => (pL₀, ray r)) := contDiff_const.prodMk hray_cd
        exact (show ContDiffAt ℝ (⊤ : ℕ∞)
            (TruthMines.Results.StationaryPrehorizonClosure.diskPoint Z) (pL₀, ray 0) by
          rwa [hray0]).comp 0 hp_cd.contDiffAt
      let γ' : ℝ → Vec4 := fun r => toLeg4.symm (γL r)
      have hγ'0 : γ' 0 = p' := by dsimp [γ', p']; rw [hγL0]
      have hγ'_cd : ContDiffAt ℝ (⊤ : ℕ∞) γ' 0 :=
        toLeg4.symm.contDiff.contDiffAt.comp 0 hγL_cd
      have htw_γ_fl : ∀ σ : Fin 4,
          IsFlat1D (fun r => TruthMines.Results.StationaryPrehorizonClosure.tw gL σ (γL r)) := by
        intro σ
        have h1 := isFlat1D_twistOneForm4_along_curve
          hvac' hkill' hp'_mem hc'_pos hG22'_pos hD'_pos hX'_flat hγ'_cd hγ'0 σ
        have hfn : (fun r => TruthMines.Results.StationaryPrehorizonClosure.tw gL σ (γL r)) =
            fun r => twistOneForm4 g' stationaryVec4 (γ' r) σ := by
          funext r; exact htw_eq (γL r) σ
        rwa [hfn]
      have hW_γ_fl : ∀ j : Fin 3,
          IsFlatAt (fun r => TruthMines.Results.StationaryPrehorizonClosure.W gL j (γL r)) 0 :=
        fun j => (isFlat1D_iff_isFlatAt _).mp (htw_γ_fl j.succ)
      have hW_γ_cd : ∀ j : Fin 3,
          ContDiffAt ℝ (⊤ : ℕ∞)
            (fun r => TruthMines.Results.StationaryPrehorizonClosure.W gL j (γL r)) 0 :=
        fun j => (hγL0.symm ▸ hstat.smoothW hpL₀_mem j).comp 0 hγL_cd
      have hX_γ_fl :
          IsFlatAt (fun r => TruthMines.Results.StationaryPrehorizonClosure.X gL (γL r)) 0 :=
        IsFlatAt.comp (f := γL) (g := TruthMines.Results.StationaryPrehorizonClosure.X gL)
          (hγL0.symm ▸ hstat.smoothα hpL₀_mem 0) hγL_cd (hγL0.symm ▸ hXL_flat)
      have hX_γ_cd :
          ContDiffAt ℝ (⊤ : ℕ∞)
            (fun r => TruthMines.Results.StationaryPrehorizonClosure.X gL (γL r)) 0 :=
        (hγL0.symm ▸ hstat.smoothα hpL₀_mem 0).comp 0 hγL_cd
      have hXd_γ_fl : ∀ j : Fin 3,
          IsFlatAt (fun r => TruthMines.Results.StationaryPrehorizonClosure.Xd gL j.succ (γL r)) 0 :=
        fun j => IsFlatAt.comp (f := γL)
          (g := TruthMines.Results.StationaryPrehorizonClosure.Xd gL j.succ)
          (hγL0.symm ▸ hstat.smoothPart hpL₀_mem j.succ 0) hγL_cd
          (hγL0.symm ▸ hXdL_flat j.succ)
      have hXd_γ_cd : ∀ j : Fin 3,
          ContDiffAt ℝ (⊤ : ℕ∞)
            (fun r => TruthMines.Results.StationaryPrehorizonClosure.Xd gL j.succ (γL r)) 0 :=
        fun j => (hγL0.symm ▸ hstat.smoothPart hpL₀_mem j.succ 0).comp 0 hγL_cd
      have hP0_eq : ∀ (j : Fin 3) (y : LegVec4),
          TruthMines.Results.StationaryPrehorizonClosure.P gL 0 j y =
            TruthMines.Results.StationaryPrehorizonClosure.Xd gL j.succ y := by
        intro j y; simp [TruthMines.Results.StationaryPrehorizonClosure.P]
      -- Assemble `IsFlat1D (fun r => U_pol (r, θ))` via real/imag coordinate embeddings into DataSpace
      have hU_fl : IsFlat1D (fun r => U_pol (r, θ)) := by
        rw [isFlat1D_iff_isFlatAt]
        let reEmb : Fin 4 → (ℝ →L[ℝ] TruthMines.Results.StationaryPrehorizonClosure.DataSpace) :=
          fun i => (ContinuousLinearMap.id ℝ ℝ).smulRight
            (EuclideanSpace.single i (1 : ℂ))
        let imEmb : Fin 4 → (ℝ →L[ℝ] TruthMines.Results.StationaryPrehorizonClosure.DataSpace) :=
          fun i => (ContinuousLinearMap.id ℝ ℝ).smulRight
            (EuclideanSpace.single i Complex.I)
        have hstate_decomp : ∀ y : LegVec4,
            TruthMines.Results.StationaryPrehorizonClosure.state gL 0 y =
              reEmb 0 (TruthMines.Results.StationaryPrehorizonClosure.X gL y) +
              ∑ j : Fin 3,
                (reEmb j.succ (TruthMines.Results.StationaryPrehorizonClosure.Xd gL j.succ y) +
                 imEmb j.succ (TruthMines.Results.StationaryPrehorizonClosure.W gL j y)) := by
          intro y
          ext i
          cases i using Fin.cases with
          | zero =>
            simp [TruthMines.Results.StationaryPrehorizonClosure.state,
              TruthMines.Results.StationaryPrehorizonClosure.pack,
              reEmb, imEmb, Fin.sum_univ_three]
          | succ j =>
            simp only [TruthMines.Results.StationaryPrehorizonClosure.state,
              TruthMines.Results.StationaryPrehorizonClosure.pack, Fin.cases_succ, hP0_eq]
            fin_cases j <;>
              (apply Complex.ext <;> simp [reEmb, imEmb, Fin.sum_univ_three])
        have hstate_fl : IsFlatAt
            (fun r => TruthMines.Results.StationaryPrehorizonClosure.state gL 0 (γL r)) 0 := by
          have hfn : (fun r => TruthMines.Results.StationaryPrehorizonClosure.state gL 0 (γL r)) =
              fun r =>
                reEmb 0 (TruthMines.Results.StationaryPrehorizonClosure.X gL (γL r)) +
                ∑ j : Fin 3,
                  (reEmb j.succ (TruthMines.Results.StationaryPrehorizonClosure.Xd gL j.succ (γL r)) +
                   imEmb j.succ (TruthMines.Results.StationaryPrehorizonClosure.W gL j (γL r))) := by
            funext r; exact hstate_decomp (γL r)
          rw [hfn]
          have h0_cd := (reEmb 0).contDiff.contDiffAt.comp 0 hX_γ_cd
          have h0_fl := hX_γ_fl.clm_comp (reEmb 0) hX_γ_cd
          have hj_cd : ∀ j : Fin 3, ContDiffAt ℝ (⊤ : ℕ∞)
              (fun r =>
                reEmb j.succ (TruthMines.Results.StationaryPrehorizonClosure.Xd gL j.succ (γL r)) +
                imEmb j.succ (TruthMines.Results.StationaryPrehorizonClosure.W gL j (γL r))) 0 :=
            fun j => ((reEmb j.succ).contDiff.contDiffAt.comp 0 (hXd_γ_cd j)).add
              ((imEmb j.succ).contDiff.contDiffAt.comp 0 (hW_γ_cd j))
          have hj_fl : ∀ j : Fin 3, IsFlatAt
              (fun r =>
                reEmb j.succ (TruthMines.Results.StationaryPrehorizonClosure.Xd gL j.succ (γL r)) +
                imEmb j.succ (TruthMines.Results.StationaryPrehorizonClosure.W gL j (γL r))) 0 :=
            fun j => ((hXd_γ_fl j).clm_comp (reEmb j.succ) (hXd_γ_cd j)).add
              ((reEmb j.succ).contDiff.contDiffAt.comp 0 (hXd_γ_cd j))
              ((imEmb j.succ).contDiff.contDiffAt.comp 0 (hW_γ_cd j))
              ((hW_γ_fl j).clm_comp (imEmb j.succ) (hW_γ_cd j))
          exact h0_fl.add h0_cd (ContDiffAt.sum fun j _ => hj_cd j)
            (IsFlatAt.finset_sum Finset.univ (fun j _ => hj_cd j) (fun j _ => hj_fl j))
        have hev_U :
            (fun r => TruthMines.Results.StationaryPrehorizonClosure.state gL 0 (γL r)) =ᶠ[𝓝 0]
              fun r => U_pol (r, θ) := by
          have hlim_ray : Tendsto ray (𝓝 0) (𝓝 (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane)) := by
            rw [← hray0]; exact hray_cd.continuous.tendsto 0
          filter_upwards [hlim_ray.eventually hclip_slice] with r hr_eq
          dsimp [U_pol, G, TruthMines.Results.StationaryPrehorizonClosure.Disk.extend,
            TruthMines.Results.StationaryPrehorizonClosure.Disk.polar]
          change TruthMines.Results.StationaryPrehorizonClosure.state gL 0 (γL r) =
            D₀.u (f_clip (x₀, ray r))
          rw [hr_eq]
          rfl
        exact hstate_fl.congr hev_U
      -- Prove `IsFlat1D (fun r => Z_pol (r, θ))` via `radial_defect` and `isFlat1D_coupled_radial`
      have hZ_fl : IsFlat1D (fun r => Z_pol (r, θ)) := by
        let f_Z : TruthMines.Results.StationaryPrehorizonClosure.Plane → ℝ :=
          TruthMines.Results.StationaryPrehorizonClosure.heightAt Z pL₀
        let a_Z : TruthMines.Results.StationaryPrehorizonClosure.Plane → ℝ :=
          TruthMines.Results.StationaryPrehorizonClosure.defectX gL pL₀ f_Z
        let b_Z : TruthMines.Results.StationaryPrehorizonClosure.Plane → ℝ :=
          TruthMines.Results.StationaryPrehorizonClosure.defectY gL pL₀ f_Z
        let α : ℝ → ℝ := fun r => a_Z (ray r)
        let β : ℝ → ℝ := fun r => b_Z (ray r)
        let K_curv : ℝ → ℝ := fun r =>
          TruthMines.Results.StationaryPrehorizonClosure.curvature gL (γL r)
        let P₁ : ℝ → ℝ := fun r =>
          TruthMines.Results.StationaryPrehorizonClosure.part 2
            (TruthMines.Results.StationaryPrehorizonClosure.A gL 1) (γL r)
        let P₂ : ℝ → ℝ := fun r =>
          TruthMines.Results.StationaryPrehorizonClosure.part 2
            (TruthMines.Results.StationaryPrehorizonClosure.A gL 2) (γL r)
        have hlift0 : TruthMines.Results.StationaryPrehorizonClosure.liftPt pL₀ f_Z 0 = pL₀ := by
          simp [TruthMines.Results.StationaryPrehorizonClosure.liftPt, f_Z,
            TruthMines.Results.StationaryPrehorizonClosure.heightAt,
            hz.initial.self_of_nhds,
            TruthMines.Results.StationaryPrehorizonClosure.pt_zero]
        have hfZ_cd0 : ContDiffAt ℝ (⊤ : ℕ∞) f_Z 0 :=
          TruthMines.Results.StationaryPrehorizonClosure.slice_smooth hz.smooth.self_of_nhds
        have hdef_cd0 := hstat.smoothDefects (by rwa [hlift0]) hfZ_cd0
        have hα_cd : ContDiffAt ℝ (⊤ : ℕ∞) α 0 :=
          (hray0.symm ▸ hdef_cd0.1).comp 0 hray_cd.contDiffAt
        have hβ_cd : ContDiffAt ℝ (⊤ : ℕ∞) β 0 :=
          (hray0.symm ▸ hdef_cd0.2).comp 0 hray_cd.contDiffAt
        have hpartA_cd : ∀ i : Fin 4,
            ContDiffAt ℝ (⊤ : ℕ∞)
              (TruthMines.Results.StationaryPrehorizonClosure.part 2
                (TruthMines.Results.StationaryPrehorizonClosure.A gL i)) pL₀ := by
          intro i
          unfold TruthMines.Results.StationaryPrehorizonClosure.part
            TruthMines.Results.SmoothExtremalKerrUniqueness.pderiv4
          exact ((hstat.smoothA hr i).fderiv_right
            (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiffAt_const
        have hP₁_cd : ContDiffAt ℝ (⊤ : ℕ∞) P₁ 0 := (hγL0.symm ▸ hpartA_cd 1).comp 0 hγL_cd
        have hP₂_cd : ContDiffAt ℝ (⊤ : ℕ∞) P₂ 0 := (hγL0.symm ▸ hpartA_cd 2).comp 0 hγL_cd
        have hcurv_cd_p : ContDiffAt ℝ (⊤ : ℕ∞)
            (TruthMines.Results.StationaryPrehorizonClosure.curvature gL) pL₀ := by
          have hev_c : (fun y =>
              -(TruthMines.Results.StationaryPrehorizonClosure.twistScreen gL y /
                TruthMines.Results.StationaryPrehorizonClosure.c gL y)) =ᶠ[𝓝 pL₀]
              TruthMines.Results.StationaryPrehorizonClosure.curvature gL :=
            (hstat.regular_nhds hr).mono fun _ hy => (hstat.curvature_eq hy).symm
          exact (((hstat.smoothScreen hr).div (hstat.smoothα hr.mem 3)
            hr.trans.ne').neg).congr_of_eventuallyEq hev_c.symm
        have hK_cd : ContDiffAt ℝ (⊤ : ℕ∞) K_curv 0 :=
          (hγL0.symm ▸ hcurv_cd_p).comp 0 hγL_cd
        -- Prove `IsFlat1D K_curv` from `twistScreen_eq` and `curvature_eq`
        have hK_flat : IsFlat1D K_curv := by
          rw [isFlat1D_iff_isFlatAt]
          have hu_γ_fl : ∀ (i : Fin 3),
              IsFlatAt (fun r =>
                TruthMines.Results.StationaryPrehorizonClosure.u gL i.succ (γL r)) 0 := by
            intro i
            have hAi_cd : ContDiffAt ℝ (⊤ : ℕ∞)
                (fun r => TruthMines.Results.StationaryPrehorizonClosure.A gL i.succ (γL r)) 0 :=
              (hγL0.symm ▸ hstat.smoothA hr i.succ).comp 0 hγL_cd
            exact (hXd_γ_fl i).add (hXd_γ_cd i) (hAi_cd.mul (hXd_γ_cd 2))
              ((hXd_γ_fl 2).mul_right hAi_cd (hXd_γ_cd 2))
          have hu_γ_cd : ∀ (i : Fin 3),
              ContDiffAt ℝ (⊤ : ℕ∞)
                (fun r => TruthMines.Results.StationaryPrehorizonClosure.u gL i.succ (γL r)) 0 :=
            fun i => (hγL0.symm ▸ hstat.smoothU hr i.succ).comp 0 hγL_cd
          let c1 : LegVec4 → ℝ := fun y =>
            (TruthMines.Results.StationaryPrehorizonClosure.mixed gL 1 y *
              TruthMines.Results.StationaryPrehorizonClosure.Q gL 2 y -
            TruthMines.Results.StationaryPrehorizonClosure.mixed gL 2 y *
              TruthMines.Results.StationaryPrehorizonClosure.Q gL 1 y)
          let c2 : LegVec4 → ℝ := fun y =>
            TruthMines.Results.StationaryPrehorizonClosure.mixed gL 1 y *
              TruthMines.Results.StationaryPrehorizonClosure.c gL y
          let c3 : LegVec4 → ℝ := fun y =>
            TruthMines.Results.StationaryPrehorizonClosure.mixed gL 2 y *
              TruthMines.Results.StationaryPrehorizonClosure.c gL y
          let den : LegVec4 → ℝ := fun y =>
            -(TruthMines.Results.StationaryPrehorizonClosure.c gL y *
              (TruthMines.Results.StationaryPrehorizonClosure.c gL y ^ 2 -
                TruthMines.Results.StationaryPrehorizonClosure.X gL y * gL y 3 3))
          have hc1_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => c1 (γL r)) 0 :=
            (hγL0.symm ▸ (((hstat.smoothMixed hr 1).mul (hstat.smoothCurl hr.mem 2 3)).sub
              ((hstat.smoothMixed hr 2).mul (hstat.smoothCurl hr.mem 1 3)))).comp 0 hγL_cd
          have hc2_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => c2 (γL r)) 0 :=
            (hγL0.symm ▸ ((hstat.smoothMixed hr 1).mul (hstat.smoothα hr.mem 3))).comp 0 hγL_cd
          have hc3_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => c3 (γL r)) 0 :=
            (hγL0.symm ▸ ((hstat.smoothMixed hr 2).mul (hstat.smoothα hr.mem 3))).comp 0 hγL_cd
          have hdens_cd : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun r => TruthMines.Results.StationaryPrehorizonClosure.density gL (γL r)) 0 :=
            (hγL0.symm ▸ hstat.smoothDensity hr.mem).comp 0 hγL_cd
          have hden_inv_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (den (γL r))⁻¹) 0 := by
            have hd_p : ContDiffAt ℝ (⊤ : ℕ∞) den pL₀ :=
              ((hstat.smoothα hr.mem 3).mul (((hstat.smoothα hr.mem 3).pow 2).sub
                ((hstat.smoothα hr.mem 0).mul (hstat.metric hr.mem 3 3)))).neg
            have hne_p : den pL₀ ≠ 0 :=
              neg_ne_zero.mpr (mul_ne_zero hr.trans.ne' hr.coeff.ne')
            exact ((hγL0.symm ▸ hd_p).comp 0 hγL_cd).inv
              (show den (γL 0) ≠ 0 by rw [hγL0]; exact hne_p)
          let num_γ : ℝ → ℝ := fun r =>
            ((c1 (γL r) * TruthMines.Results.StationaryPrehorizonClosure.X gL (γL r) -
              c2 (γL r) * TruthMines.Results.StationaryPrehorizonClosure.u gL 2 (γL r)) +
              c3 (γL r) * TruthMines.Results.StationaryPrehorizonClosure.u gL 1 (γL r)) -
            TruthMines.Results.StationaryPrehorizonClosure.density gL (γL r) *
              TruthMines.Results.StationaryPrehorizonClosure.W gL 2 (γL r)
          have hnum_cd : ContDiffAt ℝ (⊤ : ℕ∞) num_γ 0 :=
            (((hc1_cd.mul hX_γ_cd).sub (hc2_cd.mul (hu_γ_cd 1))).add
              (hc3_cd.mul (hu_γ_cd 0))).sub (hdens_cd.mul (hW_γ_cd 2))
          have hnum_fl : IsFlatAt num_γ 0 := by
            have h1 := hX_γ_fl.mul_right hc1_cd hX_γ_cd
            have h2 := (hu_γ_fl 1).mul_right hc2_cd (hu_γ_cd 1)
            have h3 := (hu_γ_fl 0).mul_right hc3_cd (hu_γ_cd 0)
            have h4 := (hW_γ_fl 2).mul_right hdens_cd (hW_γ_cd 2)
            exact ((h1.sub (hc1_cd.mul hX_γ_cd) (hc2_cd.mul (hu_γ_cd 1)) h2).add
              ((hc1_cd.mul hX_γ_cd).sub (hc2_cd.mul (hu_γ_cd 1)))
              (hc3_cd.mul (hu_γ_cd 0)) h3).sub
              (((hc1_cd.mul hX_γ_cd).sub (hc2_cd.mul (hu_γ_cd 1))).add
                (hc3_cd.mul (hu_γ_cd 0)))
              (hdens_cd.mul (hW_γ_cd 2)) h4
          have hev_K : (fun r => num_γ r * (den (γL r))⁻¹) =ᶠ[𝓝 0] K_curv := by
            have hlim_γ : Tendsto γL (𝓝 0) (𝓝 pL₀) := by
              rw [← hγL0]; exact hγL_cd.continuousAt.tendsto
            filter_upwards [hlim_γ.eventually (hstat.regular_nhds hr)] with r hr_r
            dsimp [K_curv, num_γ, c1, c2, c3, den]
            rw [hstat.curvature_eq hr_r, hstat.twistScreen_eq hr_r]
            have hc_ne : TruthMines.Results.StationaryPrehorizonClosure.c gL (γL r) ≠ 0 :=
              hr_r.trans.ne'
            have hcf_ne : TruthMines.Results.StationaryPrehorizonClosure.c gL (γL r) ^ 2 -
                TruthMines.Results.StationaryPrehorizonClosure.X gL (γL r) * gL (γL r) 3 3 ≠ 0 :=
              hr_r.coeff.ne'
            field_simp [hc_ne, hcf_ne]
          exact (hnum_fl.mul_left hnum_cd hden_inv_cd).congr hev_K
        -- Establish the 1D radial ODEs for `(r * α r)` and `(r * β r)` near `r = 0`
        have hev_rad_w : ∀ᶠ w in 𝓝 (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane),
            ContDiffAt ℝ (⊤ : ℕ∞) a_Z w ∧
            ContDiffAt ℝ (⊤ : ℕ∞) b_Z w ∧
            TruthMines.Results.StationaryPrehorizonClosure.along w a_Z w + a_Z w =
              w.2 * TruthMines.Results.StationaryPrehorizonClosure.diskCurl gL pL₀ f_Z w ∧
            TruthMines.Results.StationaryPrehorizonClosure.along w b_Z w + b_Z w =
              -w.1 * TruthMines.Results.StationaryPrehorizonClosure.diskCurl gL pL₀ f_Z w := by
          have hlift_cont : ContinuousAt
              (TruthMines.Results.StationaryPrehorizonClosure.liftPt pL₀ f_Z) 0 :=
            (TruthMines.Results.StationaryPrehorizonClosure.smooth_liftPt pL₀ hfZ_cd0).continuousAt
          have hev_reg : ∀ᶠ w in 𝓝 (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane),
              TruthMines.Results.StationaryPrehorizonClosure.Regular gL UL
                (TruthMines.Results.StationaryPrehorizonClosure.liftPt pL₀ f_Z w) :=
            hlift_cont.eventually (by rw [hlift0]; exact hstat.regular_nhds hr)
          have hev_fZ : ∀ᶠ w in 𝓝 (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane),
              ContDiffAt ℝ (⊤ : ℕ∞) f_Z w :=
            (TruthMines.Results.StationaryPrehorizonClosure.near_slice hz.smooth).mono fun _ hs =>
              TruthMines.Results.StationaryPrehorizonClosure.slice_smooth hs
          have hev_he : ∀ᶠ w in 𝓝 (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane),
              ∀ᶠ y in 𝓝 w,
                TruthMines.Results.StationaryPrehorizonClosure.along y f_Z y =
                  y.1 * TruthMines.Results.StationaryPrehorizonClosure.A gL 1
                    (TruthMines.Results.StationaryPrehorizonClosure.liftPt pL₀ f_Z y) +
                  y.2 * TruthMines.Results.StationaryPrehorizonClosure.A gL 2
                    (TruthMines.Results.StationaryPrehorizonClosure.liftPt pL₀ f_Z y) :=
            (TruthMines.Results.StationaryPrehorizonClosure.near_slice hz.radial).eventually_nhds
          filter_upwards [hev_reg, hev_fZ, hev_he] with w hr_w hf_w hrad_w
          exact ⟨(hstat.smoothDefects hr_w hf_w).1, (hstat.smoothDefects hr_w hf_w).2,
            (hstat.radial_defect hr_w hf_w hrad_w).1,
            (hstat.radial_defect hr_w hf_w hrad_w).2⟩
        have hlim_ray : Tendsto ray (𝓝 0)
            (𝓝 (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane)) := by
          rw [← hray0]; exact hray_cd.continuous.tendsto 0
        have hode₁ : deriv (fun s => s * α s) =ᶠ[𝓝 0]
            fun s => s * (dir.2 * (K_curv s + α s * P₂ s - β s * P₁ s)) := by
          filter_upwards [hlim_ray.eventually hev_rad_w] with s ⟨ha_s, _, hrad1, _⟩
          have hray_hd : HasDerivAt ray dir s := by
            simpa [ray] using (hasDerivAt_id s).smul_const dir
          have hα_hd : HasDerivAt α (fderiv ℝ a_Z (ray s) dir) s :=
            (ha_s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hray_hd
          have hm_hd : HasDerivAt (fun u => u * α u)
              (1 * α s + s * fderiv ℝ a_Z (ray s) dir) s :=
            (hasDerivAt_id s).mul hα_hd
          rw [hm_hd.deriv]
          have halong : s * fderiv ℝ a_Z (ray s) dir =
              TruthMines.Results.StationaryPrehorizonClosure.along (ray s) a_Z (ray s) := by
            unfold TruthMines.Results.StationaryPrehorizonClosure.along
            dsimp [ray]
            rw [map_smul, smul_eq_mul]
          have hcurl : TruthMines.Results.StationaryPrehorizonClosure.diskCurl gL pL₀ f_Z (ray s) =
              K_curv s + α s * P₂ s - β s * P₁ s := rfl
          have hw2 : (ray s).2 = s * dir.2 := rfl
          rw [one_mul, add_comm, halong, hrad1, hw2, hcurl]; ring
        have hode₂ : deriv (fun s => s * β s) =ᶠ[𝓝 0]
            fun s => s * ((-dir.1) * (K_curv s + α s * P₂ s - β s * P₁ s)) := by
          filter_upwards [hlim_ray.eventually hev_rad_w] with s ⟨_, hb_s, _, hrad2⟩
          have hray_hd : HasDerivAt ray dir s := by
            simpa [ray] using (hasDerivAt_id s).smul_const dir
          have hβ_hd : HasDerivAt β (fderiv ℝ b_Z (ray s) dir) s :=
            (hb_s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hray_hd
          have hm_hd : HasDerivAt (fun u => u * β u)
              (1 * β s + s * fderiv ℝ b_Z (ray s) dir) s :=
            (hasDerivAt_id s).mul hβ_hd
          rw [hm_hd.deriv]
          have halong : s * fderiv ℝ b_Z (ray s) dir =
              TruthMines.Results.StationaryPrehorizonClosure.along (ray s) b_Z (ray s) := by
            unfold TruthMines.Results.StationaryPrehorizonClosure.along
            dsimp [ray]
            rw [map_smul, smul_eq_mul]
          have hcurl : TruthMines.Results.StationaryPrehorizonClosure.diskCurl gL pL₀ f_Z (ray s) =
              K_curv s + α s * P₂ s - β s * P₁ s := rfl
          have hw1 : -(ray s).1 = s * (-dir.1) := by dsimp [ray]; ring
          rw [one_mul, add_comm, halong, hrad2, hw1, hcurl]; ring
        obtain ⟨hα_fl, hβ_fl⟩ :=
          isFlat1D_coupled_radial dir.2 (-dir.1) hα_cd hβ_cd hK_cd hP₁_cd hP₂_cd
            hK_flat hode₁ hode₂
        rw [isFlat1D_iff_isFlatAt]
        let imCLM : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
        have hα_c : IsFlatAt (fun s => Complex.ofRealCLM (α s)) 0 :=
          ((isFlat1D_iff_isFlatAt α).mp hα_fl).clm_comp Complex.ofRealCLM hα_cd
        have hβ_c : IsFlatAt (fun s => imCLM (β s)) 0 :=
          ((isFlat1D_iff_isFlatAt β).mp hβ_fl).clm_comp imCLM hβ_cd
        have hsum_fl : IsFlatAt (fun s => Complex.ofRealCLM (α s) + imCLM (β s)) 0 :=
          hα_c.add (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hα_cd)
            (imCLM.contDiff.contDiffAt.comp 0 hβ_cd) hβ_c
        have hev_Z : (fun s => Complex.ofRealCLM (α s) + imCLM (β s)) =ᶠ[𝓝 0]
            fun r => Z_pol (r, θ) := by
          filter_upwards [hlim_ray.eventually hclip_slice] with r hr_eq
          dsimp [Z_pol, G, TruthMines.Results.StationaryPrehorizonClosure.Disk.extend,
            TruthMines.Results.StationaryPrehorizonClosure.Disk.polar]
          change Complex.ofRealCLM (α r) + imCLM (β r) = D₀.z (f_clip (x₀, ray r))
          rw [hr_eq]
          dsimp [D₀, TruthMines.Results.StationaryPrehorizonClosure.onDisk,
            TruthMines.Results.StationaryPrehorizonClosure.complexify, α, β, a_Z, b_Z, f_Z, x₀]
          apply Complex.ext <;> simp [imCLM]
        exact hsum_fl.congr hev_Z
      exact ⟨hU_fl, hZ_fl⟩
    exact ⟨fun θ => (hray_all θ).1, fun θ => (hray_all θ).2⟩
  have hVpol_cd : ContDiff ℝ (⊤ : ℕ∞) V_pol :=
    TruthMines.Results.StationaryPrehorizonClosure.Disk.smooth_along hUpol_cd
      TruthMines.Results.StationaryPrehorizonClosure.ey
  have hV_radial_flat : ∀ θ : ℝ, IsFlat1D (fun r => V_pol (r, θ)) :=
    isFlat1D_along_ey_of_radial_flat hUpol_cd hUZ_radial_flat.1
  -- Set up the log-polar cylinder controls at `x₀` and establish `Cylinder.Flat`
  obtain ⟨M_good, hM_pos, δ_good, hδ_pos, hgood_ev⟩ := hG_smooth.uniform_good hG_tests
  have hb_good := hgood_ev.self_of_nhds
  let C_bud : ℝ := TruthMines.Results.StationaryPrehorizonClosure.Disk.budget K_test M_good
  let B_bud : ℝ := 2 * (C_bud + 1)
  obtain ⟨T, hT_δ, hB_T, hR_T⟩ :=
    TruthMines.Results.StationaryPrehorizonClosure.Disk.terminal hδ_pos B_bud
  have hC_ge := (TruthMines.Results.StationaryPrehorizonClosure.Disk.budget_ge
    hM_pos.le K_test).1
  let cyl := toSkpeCylinder (G.cylinder x₀)
  have hreg : cyl.Regular (2 * Real.pi) :=
    toSkpeCylinder_regular (hG_smooth.regular x₀)
  have hctl : cyl.Controls TruthMines.Results.StationaryPrehorizonClosure.rot
      (2 * Real.pi) T C_bud B_bud := by
    have hsmall : ∀ t ≤ T, Real.exp t ≤ δ_good :=
      fun t ht => (Real.exp_le_exp.mpr ht).trans hT_δ
    have hgood : ∀ t ≤ T, ∀ θ ∈ Icc 0 (2 * Real.pi),
        G.Good K_test M_good x₀ (Real.exp t) θ :=
      fun t ht θ hθ => hb_good (Real.exp t) ⟨(Real.exp_pos t).le, hsmall t ht⟩ θ hθ
    exact toSkpeCylinder_controls
      { coeff := fun t ht θ hθ => ⟨(hgood t ht θ hθ).lower, (hgood t ht θ hθ).upper.trans hC_ge⟩
        drift := fun t ht θ hθ => hG_smooth.drift hM_pos
          (fun s hs => hb_good s ⟨hs.1, hs.2.trans (hsmall t ht)⟩ θ hθ)
        eqns := fun t ht θ hθ => hG_smooth.residual hM_pos (hgood t ht θ hθ)
        const := (by norm_num : (0 : ℝ) ≤ 2).trans hC_ge
        convexity := le_rfl
        small := hB_T
        radius := hR_T }
  have hflat_cyl : cyl.Flat TruthMines.Results.StationaryPrehorizonClosure.rot
      (2 * Real.pi) T := by
    intro s hs_nn
    let N : ℕ := Nat.ceil s
    have hs_le : s ≤ (2 * (N + 1) : ℝ) := by
      have hceil : s ≤ (N : ℝ) := Nat.le_ceil s
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    obtain ⟨C_u, hCu_nn, hCu⟩ :=
      uniform_exp_bound_of_radial_flat hUpol_cd hUZ_radial_flat.1 T N
    obtain ⟨C_v, hCv_nn, hCv⟩ :=
      uniform_exp_bound_of_radial_flat hVpol_cd hV_radial_flat T N
    obtain ⟨C_z, hCz_nn, hCz⟩ :=
      uniform_exp_bound_of_radial_flat hZpol_cd hUZ_radial_flat.2 T N
    let M_tot : ℝ := C_u ^ 2 + C_v ^ 2 + C_z ^ 2
    refine ⟨M_tot, by positivity, fun t ht θ hθ => ?_⟩
    have hu_eq : cyl.u t θ = U_pol (Real.exp t, θ) := rfl
    have hv_eq : cyl.uθ t θ = V_pol (Real.exp t, θ) := by
      change TruthMines.Results.StationaryPrehorizonClosure.along
        TruthMines.Results.StationaryPrehorizonClosure.ey
        (TruthMines.Results.StationaryPrehorizonClosure.Disk.logRad U_pol) (t, θ) = _
      exact TruthMines.Results.StationaryPrehorizonClosure.Disk.logRad_dy hUpol_cd t θ
    have hz_eq : cyl.z t θ = Z_pol (Real.exp t, θ) := rfl
    rw [hu_eq, hv_eq, hz_eq, TruthMines.Results.StationaryPrehorizonClosure.rot_norm]
    have h1 : ‖U_pol (Real.exp t, θ)‖ ^ 2 ≤ C_u ^ 2 * ((Real.exp t) ^ (N + 1)) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hCu t ht θ hθ) 2
      simpa [mul_pow] using this
    have h2 : ‖V_pol (Real.exp t, θ)‖ ^ 2 ≤ C_v ^ 2 * ((Real.exp t) ^ (N + 1)) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hCv t ht θ hθ) 2
      simpa [mul_pow] using this
    have h3 : ‖Z_pol (Real.exp t, θ)‖ ^ 2 ≤ C_z ^ 2 * ((Real.exp t) ^ (N + 1)) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hCz t ht θ hθ) 2
      simpa [mul_pow] using this
    have hexp_le : ((Real.exp t) ^ (N + 1)) ^ 2 ≤ Real.exp (s * t) := by
      have hpow : ((Real.exp t) ^ (N + 1)) ^ 2 = Real.exp ((2 * (N + 1) : ℝ) * t) := by
        rw [← pow_mul, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hpow]
      apply Real.exp_le_exp.mpr
      have ht_nonpos : t ≤ 0 := by
        have := Real.exp_le_one_iff.mp ((Real.exp_le_exp.mpr ht).trans hR_T)
        exact this
      nlinarith [hs_le, ht_nonpos]
    calc ‖U_pol (Real.exp t, θ)‖ ^ 2 + ‖V_pol (Real.exp t, θ)‖ ^ 2 +
          ‖Z_pol (Real.exp t, θ)‖ ^ 2
        ≤ M_tot * ((Real.exp t) ^ (N + 1)) ^ 2 := by dsimp [M_tot]; linarith
      _ ≤ M_tot * Real.exp (s * t) :=
          mul_le_mul_of_nonneg_left hexp_le (by dsimp [M_tot]; positivity)
  have hzero_cyl := HorizontalDisk.Cylinder.flat_solution_zero
    hreg rot_isSkew_skpe hctl (by positivity) hflat_cyl
  -- Deduce `G.Germ x₀`, hence `D₀.Germ x₀`, hence `PrehorizonAt gL UL pL₀`
  have hG_germ : G.Germ x₀ := by
    have hv : ‖G.inverse (x₀, 0)‖ < Real.exp T := by
      rw [TruthMines.Results.StationaryPrehorizonClosure.Disk.inverse_zero, norm_zero]
      exact Real.exp_pos T
    have hinv_near : ∀ᶠ w in 𝓝 (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane),
        ‖G.inverse (x₀, w)‖ < Real.exp T :=
      TruthMines.Results.StationaryPrehorizonClosure.near_slice
        (hG_smooth.continuous_inverse.norm.continuousAt.eventually (gt_mem_nhds hv))
    filter_upwards [hinv_near] with w hw
    by_cases hw0 : w = 0
    · subst hw0
      have hz_t := hzero_cyl T le_rfl 0 ⟨le_rfl, (by positivity : (0 : ℝ) ≤ 2 * Real.pi)⟩
      -- By continuity of `G.u` and `G.z` as `t → -∞` (`exp t → 0`), evaluate at `w = 0`
      have hlim_pol : Tendsto (fun t : ℝ => G.polar x₀ (Real.exp t) 0)
          atBot (𝓝 (x₀, (0 : TruthMines.Results.StationaryPrehorizonClosure.Plane))) := by
        have hc : Continuous (fun r : ℝ => G.polar x₀ r 0) :=
          hG_smooth.smooth_polar.continuous.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        have h0 : G.polar x₀ 0 0 = (x₀, 0) :=
          TruthMines.Results.StationaryPrehorizonClosure.Disk.polar_zero G x₀ 0
        rw [← h0]
        exact (hc.tendsto 0).comp Real.tendsto_exp_atBot
      have hu0 : G.u (x₀, 0) = 0 := by
        apply tendsto_nhds_unique ((hG_smooth.u.continuous.tendsto _).comp hlim_pol)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_le_atBot T] with t ht
        exact (hzero_cyl t ht 0 ⟨le_rfl, by positivity⟩).1.symm
      have hz0 : G.z (x₀, 0) = 0 := by
        apply tendsto_nhds_unique ((hG_smooth.z.continuous.tendsto _).comp hlim_pol)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_le_atBot T] with t ht
        exact (hzero_cyl t ht 0 ⟨le_rfl, by positivity⟩).2.symm
      exact ⟨hu0, hz0⟩
    · obtain ⟨θ, hθ, heq⟩ := hG_smooth.polar_surj (y := (x₀, w)) hw0
      have hr_pos : 0 < ‖G.inverse (x₀, w)‖ :=
        norm_pos_iff.mpr fun h' => hw0 (hG_smooth.inverse_eq_zero h')
      have hl : Real.log ‖G.inverse (x₀, w)‖ ≤ T :=
        ((Real.log_lt_iff_lt_exp hr_pos).mpr hw).le
      have hz_pt := hzero_cyl (Real.log ‖G.inverse (x₀, w)‖) hl θ hθ
      change G.u (x₀, w) = 0 ∧ G.z (x₀, w) = 0
      have hpol_eq : G.polar x₀ (Real.exp (Real.log ‖G.inverse (x₀, w)‖)) θ = (x₀, w) := by
        rwa [Real.exp_log hr_pos]
      dsimp [cyl, toSkpeCylinder,
        TruthMines.Results.StationaryPrehorizonClosure.Disk.cylinder,
        TruthMines.Results.StationaryPrehorizonClosure.Disk.mkCyl,
        TruthMines.Results.StationaryPrehorizonClosure.Disk.logPolar] at hz_pt
      rwa [hpol_eq] at hz_pt
  have hD₀_germ : D₀.Germ x₀ := by
    filter_upwards [hclip_slice, hG_germ] with w hw hgw
    have hu : G.u (x₀, w) = D₀.u (x₀, w) := by
      change D₀.u (f_clip (x₀, w)) = D₀.u (x₀, w); rw [hw]
    have hz_eq : G.z (x₀, w) = D₀.z (x₀, w) := by
      change D₀.z (f_clip (x₀, w)) = D₀.z (x₀, w); rw [hw]
    exact ⟨hu ▸ hgw.1, hz_eq ▸ hgw.2⟩
  have hpre : TruthMines.Results.StationaryPrehorizonClosure.PrehorizonAt gL UL pL₀ :=
    hstat.prehorizon_of_germ hr hz 0 hD₀_germ
  have hq₀_in_K₀ : q₀ ∈ prehorizonSpatialSet3 S :=
    ⟨hq₀, k, b, hq₀, htrans03, hpre⟩
  have hQH : IsClosedInvariantQuasiHorizon3 S (prehorizonSpatialSet3 S) :=
    { K₀_closed_in_Q := prehorizonSpatialSet3_closed_in_Q S
      K₀_nonempty := ⟨q₀, hq₀_in_K₀⟩
      K₀_sub_Q := fun _ hq => hq.1
      local_leaf_and_generator := fun _ hq => by
        rcases hq.2 with ⟨k', b', hkb'⟩
        exact local_leaf_and_generator_of_hasChartPrehorizon3 S hkb' }
  exact S.no_closed_invariant_quasi_horizon hQH

end TruthMines.Results.StationaryKillingPrehorizonExclusion
