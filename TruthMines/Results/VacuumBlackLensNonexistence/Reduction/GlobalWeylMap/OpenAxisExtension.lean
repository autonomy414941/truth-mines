module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.LocalExtensions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open Axis Rod Boundary Extension (`OpenAxisBochnerChart`)

Proves the local Weyl boundary extension at every open axis point `p₀ ∈ S.slice ∩ S.exterior`
admitting an `OpenAxisBochnerChart S p₀ v`:

1. Elementary Lorentzian linear-algebra helpers (`g_nondegenerate`, `spacelike_of_orth_timelike`,
   `neg_of_orth_spacelike_frame`) and the shared infinitesimal axial-flow pushforward
   `mfderiv_axialFlow_lin`.
2. Smooth factorization of the Killing Gram matrix and mixed metric on `(-δ/4, δ/4)²`
   (`openAxis_factor_setup`) and nondegeneracy at the axis (`openAxis_detB_neg`) via the
   circularity shift 1-form closedness (`schur_shift_closed`) and linear transport ODE
   integration (`TruthMines.Core.Analysis.ODE.exists_localFlow`).
3. Smooth Schur metric and `y_ext` construction (`openAxis_schur_metric`) and the full local
   Weyl extension `openAxis_weyl_extension`: `C^∞` even/odd `(y_ext, x_ext)` extension,
   5D continuity of `orbitMapRaw` on an open neighborhood of `p₀`, local `regularExterior`
   density, open half-box coverage from arbitrarily small neighborhoods of `p₀`, `gramRaw`
   matching, and `WeylMap.RodFactorization (gramRaw raw) ![0, v.1, v.2]` on an open axis
   interval around `x₀`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Finset Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## 1. Lorentzian Linear-Algebra Helpers and Infinitesimal Flow Pushforward -/

/-- Nondegeneracy of `S.g.form p` directly from `S.g.index_one p`. -/
theorem g_nondegenerate (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    {v : TangentSpace 𝓘(ℝ, Coord5) p}
    (hv : ∀ w : TangentSpace 𝓘(ℝ, Coord5) p, S.g.form p v w = 0) : v = 0 := by
  obtain ⟨e, he, hpos⟩ := S.g.index_one p
  have hve : S.g.form p e v = 0 := by rw [S.g.symmetric p e v]; exact hv e
  by_contra hne
  linarith [hpos v hve hne, hv v]

/-- In a Lorentzian inner product space, any nonzero vector orthogonal to a strictly timelike
vector is strictly spacelike. -/
theorem spacelike_of_orth_timelike (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    {u w : TangentSpace 𝓘(ℝ, Coord5) p}
    (hu : S.g.form p u u < 0) (horth : S.g.form p u w = 0) (hw_ne : w ≠ 0) :
    0 < S.g.form p w w := by
  obtain ⟨e, he, hpos⟩ := S.g.index_one p
  let a : ℝ := -S.g.form p e u
  let b : ℝ := -S.g.form p e w
  let u' := u - a • e
  let w' := w - b • e
  have hu'_orth : S.g.form p e u' = 0 := by simp [u', a, he]
  have hw'_orth : S.g.form p e w' = 0 := by simp [w', b, he]
  have hu_exp : S.g.form p u u = -a ^ 2 + S.g.form p u' u' := by
    have h1 : u = a • e + u' := by simp [u']
    conv_lhs => rw [h1]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      he, hu'_orth, S.g.symmetric p u' e]
    ring
  have hw_exp : S.g.form p w w = -b ^ 2 + S.g.form p w' w' := by
    have h1 : w = b • e + w' := by simp [w']
    conv_lhs => rw [h1]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      he, hw'_orth, S.g.symmetric p w' e]
    ring
  have huw_exp : S.g.form p u w = -a * b + S.g.form p u' w' := by
    have h1 : u = a • e + u' := by simp [u']
    have h2 : w = b • e + w' := by simp [w']
    conv_lhs => rw [h1, h2]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      he, hu'_orth, hw'_orth, S.g.symmetric p u' e]
    ring
  have hu'_nn : 0 ≤ S.g.form p u' u' := by
    by_cases h : u' = 0
    · simp [h]
    · exact (hpos u' hu'_orth h).le
  have hw'_nn : 0 ≤ S.g.form p w' w' := by
    by_cases h : w' = 0
    · simp [h]
    · exact (hpos w' hw'_orth h).le
  have hcs : (S.g.form p u' w') ^ 2 ≤ S.g.form p u' u' * S.g.form p w' w' := by
    have hpoly : ∀ t : ℝ, 0 ≤ S.g.form p w' w' * t ^ 2 +
        2 * S.g.form p u' w' * t + S.g.form p u' u' := by
      intro t
      have ho : S.g.form p e (u' + t • w') = 0 := by simp [hu'_orth, hw'_orth]
      have hq : 0 ≤ S.g.form p (u' + t • w') (u' + t • w') := by
        by_cases h : u' + t • w' = 0
        · simp [h]
        · exact (hpos _ ho h).le
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        S.g.symmetric p w' u'] at hq
      linarith
    by_cases hw0 : S.g.form p w' w' = 0
    · by_contra hgt
      push Not at hgt
      have hne : S.g.form p u' w' ≠ 0 := by
        intro hz; rw [hz, hw0] at hgt; norm_num at hgt
      have := hpoly (-(S.g.form p u' u' + 1) / (2 * S.g.form p u' w'))
      rw [hw0] at this
      have hsimp : 2 * S.g.form p u' w' * (-(S.g.form p u' u' + 1) / (2 * S.g.form p u' w')) =
          -(S.g.form p u' u' + 1) := by field_simp [hne]
      linarith
    · have hwpos : 0 < S.g.form p w' w' := lt_of_le_of_ne hw'_nn (Ne.symm hw0)
      have := hpoly (-S.g.form p u' w' / S.g.form p w' w')
      have hmul := mul_nonneg hwpos.le this
      have hident : S.g.form p w' w' * (S.g.form p w' w' * (-S.g.form p u' w' / S.g.form p w' w') ^ 2 +
          2 * S.g.form p u' w' * (-S.g.form p u' w' / S.g.form p w' w') + S.g.form p u' u') =
          S.g.form p u' u' * S.g.form p w' w' - (S.g.form p u' w') ^ 2 := by
        field_simp [hwpos.ne']; ring
      rw [hident] at hmul
      linarith
  by_contra hle
  push Not at hle
  have ha2 : S.g.form p u' u' < a ^ 2 := by linarith
  have hb2 : S.g.form p w' w' ≤ b ^ 2 := by linarith
  have hab : S.g.form p u' w' = a * b := by linarith
  by_cases hb0 : b = 0
  · have hw'0 : S.g.form p w' w' ≤ 0 := by rw [hb0] at hb2; simpa using hb2
    have hw'_eq0 : w' = 0 := by
      by_contra hne; linarith [hpos w' hw'_orth hne]
    apply hw_ne
    have : w = b • e + w' := by simp [w']
    rw [this, hb0, zero_smul, hw'_eq0, add_zero]
  · have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
    have hprod : S.g.form p u' u' * S.g.form p w' w' < a ^ 2 * b ^ 2 :=
      calc S.g.form p u' u' * S.g.form p w' w'
          ≤ S.g.form p u' u' * b ^ 2 := mul_le_mul_of_nonneg_left hb2 hu'_nn
        _ < a ^ 2 * b ^ 2 := mul_lt_mul_of_pos_right ha2 hb2_pos
    rw [hab] at hcs
    have : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
    linarith

/-- If a basis `{v₀, v₁, v₂, v₃, v₄}` of `T_p M` is orthogonal with `g(v_j, v_j) > 0` for
`j = 1, 2, 3, 4`, then `g(v₀, v₀) < 0`. -/
theorem neg_of_orth_spacelike_frame (S : SmoothVacuumBlackHoleExterior) (p : S.M)
    {L : Coord5 →L[ℝ] TangentSpace 𝓘(ℝ, Coord5) p} (hL : Function.Bijective L)
    (horth : ∀ i j : Fin 5, i ≠ j → S.g.form p (L (Pi.single i 1)) (L (Pi.single j 1)) = 0)
    (hpos : ∀ j : Fin 5, j ≠ 0 → 0 < S.g.form p (L (Pi.single j 1)) (L (Pi.single j 1))) :
    S.g.form p (L (Pi.single 0 1)) (L (Pi.single 0 1)) < 0 := by
  obtain ⟨e, he, _⟩ := S.g.index_one p
  obtain ⟨x, hx⟩ := hL.2 e
  have hx_sum : x = ∑ i : Fin 5, x i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hLx : e = ∑ i : Fin 5, x i • L (Pi.single i 1) := by
    rw [← hx]; conv_lhs => rw [hx_sum]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => map_smul L (x i) _
  have hexp : S.g.form p e e =
      ∑ i : Fin 5, (x i) ^ 2 * S.g.form p (L (Pi.single i 1)) (L (Pi.single i 1)) := by
    conv_lhs => rw [hLx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, map_sum, FunLike.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [map_smul, _root_.smul_apply, smul_eq_mul]; ring
    · intro i _ hij; rw [map_smul, _root_.smul_apply, smul_eq_mul, horth i j hij, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  by_contra hge
  push Not at hge
  have hnn : 0 ≤ ∑ i : Fin 5, (x i) ^ 2 * S.g.form p (L (Pi.single i 1)) (L (Pi.single i 1)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_
    by_cases hi : i = 0
    · rw [hi]; exact hge
    · exact (hpos i hi).le
  linarith [he, hexp, hnn]

/-- Infinitesimal generator of any 1-parameter subgroup `θ ↦ S.axialFlow (a₁ * θ) (a₂ * θ) p`. -/
theorem mfderiv_axialFlow_lin (S : SmoothVacuumBlackHoleExterior) (a₁ a₂ : ℝ) (p : S.M) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow (a₁ * θ) (a₂ * θ) p) 0 (1 : ℝ) =
      a₁ • S.Φ₁ p + a₂ • S.Φ₂ p := by
  have hmul_sm : ∀ a : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun θ : ℝ => a * θ) := fun a =>
    (contDiff_const.mul contDiff_id).contMDiff
  have harg_sm : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) ∞
      (fun θ : ℝ => ((a₁ * θ, a₂ * θ), p)) :=
    ((hmul_sm a₁).prodMk (hmul_sm a₂)).prodMk contMDiff_const
  have h0eq : ((a₁ * (0 : ℝ), a₂ * (0 : ℝ)), p) = ((0, 0), p) := by simp
  have hax_d : MDifferentiableAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
      (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((a₁ * (0 : ℝ), a₂ * (0 : ℝ)), p) := by
    rw [h0eq]; exact (S.axial_smooth ((0, 0), p)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (0 : ℝ) hax_d ((harg_sm (0 : ℝ)).mdifferentiableAt (by simp))
  have hlin : mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
      (fun θ : ℝ => ((a₁ * θ, a₂ * θ), p)) 0 (1 : ℝ) = ((a₁, a₂), 0) := by
    have hp1 := DFunLike.congr_fun
      (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, Coord5))
        (f := fun θ : ℝ => (a₁ * θ, a₂ * θ)) (g := fun _ : ℝ => p) (x := (0 : ℝ))
        (((hmul_sm a₁).prodMk (hmul_sm a₂) (0 : ℝ)).mdifferentiableAt (by simp))
        mdifferentiableAt_const) (1 : ℝ)
    have hp2 := DFunLike.congr_fun
      (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
        (f := fun θ : ℝ => a₁ * θ) (g := fun θ : ℝ => a₂ * θ) (x := (0 : ℝ))
        ((hmul_sm a₁ (0 : ℝ)).mdifferentiableAt (by simp))
        ((hmul_sm a₂ (0 : ℝ)).mdifferentiableAt (by simp))) (1 : ℝ)
    have hmul : ∀ a : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun θ : ℝ => a * θ) 0 (1 : ℝ) = a := fun a => by
      rw [mfderiv_eq_fderiv]
      have h := ((hasDerivAt_id' (0 : ℝ)).const_mul a).hasFDerivAt.fderiv
      change fderiv ℝ (fun θ : ℝ => a * θ) 0 (1 : ℝ) = a
      rw [h]; simp
    have hconst : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun _ : ℝ => p) 0 (1 : ℝ) = 0 := by
      rw [mfderiv_const]; rfl
    exact hp1.trans (Prod.ext (hp2.trans (Prod.ext (hmul a₁) (hmul a₂))) hconst)
  have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow (a₁ * θ) (a₂ * θ) p) 0 (1 : ℝ) =
      mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p) ((a₁, a₂), 0) := by
    have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ : ℝ => S.axialFlow (a₁ * θ) (a₂ * θ) p) 0 (1 : ℝ) =
      mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((a₁ * 0, a₂ * 0), p)
        (mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
          (fun θ : ℝ => ((a₁ * θ, a₂ * θ), p)) 0 (1 : ℝ)) at h1
    rw [hlin] at h1
    have htr : ∀ (z : (ℝ × ℝ) × S.M) (_ : ((0, 0), p) = z) (w : (ℝ × ℝ) × Coord5),
        mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
          (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) z w =
        mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
          (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p) w := by
      rintro _ rfl _; rfl
    exact h1.trans (htr _ h0eq.symm ((a₁, a₂), 0))
  have hsplit : ((a₁, a₂), (0 : TangentSpace 𝓘(ℝ, Coord5) p)) =
      a₁ • (((1 : ℝ), (0 : ℝ)), (0 : TangentSpace 𝓘(ℝ, Coord5) p)) +
      a₂ • (((0 : ℝ), (1 : ℝ)), (0 : TangentSpace 𝓘(ℝ, Coord5) p)) := by
    ext <;> simp
  have hgen1 : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
      (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p) ((1, 0), 0) = S.Φ₁ p := by
    rw [S.Φ₁_gen p]
    have hc := mfderiv_comp (0 : ℝ) ((S.axial_smooth ((0, 0), p)).mdifferentiableAt (by simp))
      ((mdifferentiableAt_id.prodMk mdifferentiableAt_const).prodMk mdifferentiableAt_const)
    have hv := DFunLike.congr_fun hc (1 : ℝ)
    have hld : mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
        (fun θ : ℝ => ((θ, (0 : ℝ)), p)) 0 (1 : ℝ) = ((1, 0), 0) := by
      have h1 := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (I'' := 𝓘(ℝ, Coord5)) (f := fun θ : ℝ => (θ, (0 : ℝ))) (g := fun _ : ℝ => p) (x := (0 : ℝ))
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const) mdifferentiableAt_const) (1 : ℝ)
      have h2 := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
        (f := (id : ℝ → ℝ)) (g := fun _ : ℝ => (0 : ℝ)) (x := (0 : ℝ))
        mdifferentiableAt_id mdifferentiableAt_const) (1 : ℝ)
      exact h1.trans (Prod.ext (h2.trans (Prod.ext (by rw [mfderiv_id]; rfl) (by rw [mfderiv_const]; rfl)))
        (by rw [mfderiv_const]; rfl))
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow θ 0 p) 0 (1 : ℝ) =
      mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p)
        (mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
          (fun θ : ℝ => ((θ, (0 : ℝ)), p)) 0 (1 : ℝ)) at hv
    rw [hld] at hv; exact hv.symm
  have hgen2 : mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
      (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p) ((0, 1), 0) = S.Φ₂ p := by
    rw [S.Φ₂_gen p]
    have hc := mfderiv_comp (0 : ℝ) ((S.axial_smooth ((0, 0), p)).mdifferentiableAt (by simp))
      ((mdifferentiableAt_const.prodMk mdifferentiableAt_id).prodMk mdifferentiableAt_const)
    have hv := DFunLike.congr_fun hc (1 : ℝ)
    have hld : mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
        (fun θ : ℝ => (((0 : ℝ), θ), p)) 0 (1 : ℝ) = ((0, 1), 0) := by
      have h1 := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (I'' := 𝓘(ℝ, Coord5)) (f := fun θ : ℝ => ((0 : ℝ), θ)) (g := fun _ : ℝ => p) (x := (0 : ℝ))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id) mdifferentiableAt_const) (1 : ℝ)
      have h2 := DFunLike.congr_fun (mfderiv_prodMk (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
        (f := fun _ : ℝ => (0 : ℝ)) (g := (id : ℝ → ℝ)) (x := (0 : ℝ))
        mdifferentiableAt_const mdifferentiableAt_id) (1 : ℝ)
      exact h1.trans (Prod.ext (h2.trans (Prod.ext (by rw [mfderiv_const]; rfl) (by rw [mfderiv_id]; rfl)))
        (by rw [mfderiv_const]; rfl))
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => S.axialFlow 0 θ p) 0 (1 : ℝ) =
      mfderiv ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5)
        (fun q : (ℝ × ℝ) × S.M => S.axialFlow q.1.1 q.1.2 q.2) ((0, 0), p)
        (mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5))
          (fun θ : ℝ => (((0 : ℝ), θ), p)) 0 (1 : ℝ)) at hv
    rw [hld] at hv; exact hv.symm
  rw [hval, hsplit, map_add, map_smul, map_smul, hgen1, hgen2]

/-- Componentwise `HasDerivAt` for curves in `Coord5 = Fin 5 → ℝ`. -/
theorem hasDerivAt_coord5 {f : ℝ → Coord5} {v : Coord5} {t : ℝ}
    (h : ∀ i : Fin 5, HasDerivAt (fun s => f s i) (v i) t) : HasDerivAt f v t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hfd : HasFDerivAt f
      (ContinuousLinearMap.pi fun i => (1 : ℝ →L[ℝ] ℝ).smulRight (v i)) t := by
    rw [hasFDerivAt_pi]; intro i; exact (h i).hasFDerivAt
  convert hfd using 1
  apply ContinuousLinearMap.ext; intro s; ext i; simp

/-! ## 2. Open Axis Chart Geometry, Parity, and Coordinate Derivatives -/

/-- The 5D equivariant coordinate map of an `OpenAxisBochnerChart`. -/
def openAxisF5 {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) (x : Coord5) : S.M :=
  S.stationFlow (x 0)
    (S.axialFlow ((oc.u.1 : ℝ) * x 1) ((oc.u.2 : ℝ) * x 1) (oc.map (x 2, x 3, x 4)))

/-- Open coordinate domain `{x ∈ ℝ⁵ | x₂² + x₃² < δ² ∧ |x₄| < δ}` of `openAxisF5`. -/
def openAxisDom {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) : Set Coord5 :=
  {x : Coord5 | x 2 ^ 2 + x 3 ^ 2 < oc.δ ^ 2 ∧ |x 4| < oc.δ}

private def openAxisMuv {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) : Mat :=
  !![1, 0, 0; 0, (oc.u.1 : ℝ), (v.1 : ℝ); 0, (oc.u.2 : ℝ), (v.2 : ℝ)]

private def openAxisSigma {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) (w : Plane) : S.M :=
  oc.map (w.1, 0, w.2)

private def openAxisG5 {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) (u : Plane) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    S.g.form (openAxisF5 oc ![0, 0, u.1, 0, u.2])
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) ![0, 0, u.1, 0, u.2] (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) ![0, 0, u.1, 0, u.2] (Pi.single j 1))

private def openAxisQ4 {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) : Set Plane :=
  Ioo (-(oc.δ / 4)) (oc.δ / 4) ×ˢ Ioo (-(oc.δ / 4)) (oc.δ / 4)

private def openAxisSgn (k : Fin 5) : ℝ :=
  if k = 2 ∨ k = 3 then -1 else 1

private lemma isOpen_openAxisDom {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) : IsOpen (openAxisDom oc) :=
  (isOpen_lt ((continuous_apply 2).pow 2 |>.add ((continuous_apply 3).pow 2)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply 4)) continuous_const)

private lemma openAxisMuv_det_sq {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) : (openAxisMuv oc).det ^ 2 = 1 := by
  have hdet : (openAxisMuv oc).det = (oc.u.1 : ℝ) * (v.2 : ℝ) - (v.1 : ℝ) * (oc.u.2 : ℝ) := by
    simp [openAxisMuv, Matrix.det_fin_three]
  have h1 : (v.1 * oc.u.2 - v.2 * oc.u.1 : ℤ) ^ 2 = 1 := by
    rcases Int.natAbs_eq_iff.mp oc.unimodular with h | h <;> rw [h] <;> norm_num
  have hint : ((v.1 * oc.u.2 - v.2 * oc.u.1 : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h1
  rw [hdet]; push_cast at hint; nlinarith [hint]

private lemma openAxisMuv_det_ne {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) : (openAxisMuv oc).det ≠ 0 := fun h0 => by
  have := openAxisMuv_det_sq oc; rw [h0] at this; norm_num at this

private lemma openAxisF5_smooth {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ (openAxisF5 oc) (openAxisDom oc) := by
  have hproj3 : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun x : Coord5 => (x 2, x 3, x 4)) :=
    ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (2 : Fin 5)).prodMk
      ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (3 : Fin 5)).prodMk
        (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (4 : Fin 5)))).contMDiff
  have hmap : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
      (fun x : Coord5 => oc.map (x 2, x 3, x 4)) (openAxisDom oc) :=
    oc.map_smooth.comp hproj3.contMDiffOn (fun _ hx => hx)
  have hu1 : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => (oc.u.1 : ℝ) * x 1) :=
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5))).contMDiff
  have hu2 : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => (oc.u.2 : ℝ) * x 1) :=
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (1 : Fin 5))).contMDiff
  have hax : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
      (fun x : Coord5 => S.axialFlow ((oc.u.1 : ℝ) * x 1) ((oc.u.2 : ℝ) * x 1) (oc.map (x 2, x 3, x 4)))
      (openAxisDom oc) :=
    S.axial_smooth.comp_contMDiffOn ((hu1.contMDiffOn.prodMk hu2.contMDiffOn).prodMk hmap)
  have ht : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) ∞ (fun x : Coord5 => x 0) :=
    (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) (0 : Fin 5)).contMDiff
  exact S.station_smooth.comp_contMDiffOn (ht.contMDiffOn.prodMk hax)

private lemma openAxisF5_shift {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) (a b : ℝ) (y : Coord5) :
    openAxisF5 oc (y + ![a, b, 0, 0, 0]) =
      S.stationFlow a (S.axialFlow ((oc.u.1 : ℝ) * b) ((oc.u.2 : ℝ) * b) (openAxisF5 oc y)) := by
  unfold openAxisF5
  have h0 : (y + ![a, b, 0, 0, 0]) 0 = a + y 0 := by simp [add_comm]
  have h1 : (y + ![a, b, 0, 0, 0]) 1 = b + y 1 := by simp [add_comm]
  have h2 : (y + ![a, b, 0, 0, 0]) 2 = y 2 := by simp
  have h3 : (y + ![a, b, 0, 0, 0]) 3 = y 3 := by simp
  have h4 : (y + ![a, b, 0, 0, 0]) 4 = y 4 := by simp
  rw [h0, h1, h2, h3, h4, mul_add, mul_add, S.station_add, S.axial_add, S.flow_comm]

private lemma openAxisF5_diffeo {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) {x : Coord5} (hx : x ∈ openAxisDom oc) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x) := by
  let x₀ : Coord5 := ![0, 0, x 2, x 3, x 4]
  let c : Coord5 := ![x 0, x 1, 0, 0, 0]
  have hx0_eq : x₀ + c = x := by ext i; fin_cases i <;> simp [x₀, c]
  have hx0_dom : x₀ ∈ openAxisDom oc := by simpa [openAxisDom, x₀] using hx
  let Φ_iso : S.M → S.M := fun q =>
    S.stationFlow (x 0) (S.axialFlow ((oc.u.1 : ℝ) * x 1) ((oc.u.2 : ℝ) * x 1) q)
  let Φ_inv : S.M → S.M := fun q =>
    S.axialFlow (-((oc.u.1 : ℝ) * x 1)) (-((oc.u.2 : ℝ) * x 1)) (S.stationFlow (-(x 0)) q)
  have hΦ_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ Φ_iso :=
    S.station_smooth.comp ((contMDiff_const (c := x 0)).prodMk
      (S.axial_smooth.comp ((contMDiff_const (c := ((oc.u.1 : ℝ) * x 1, (oc.u.2 : ℝ) * x 1))).prodMk
        (contMDiff_id (I := 𝓘(ℝ, Coord5))))))
  have hΦinv_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ Φ_inv :=
    S.axial_smooth.comp ((contMDiff_const (c := (-((oc.u.1 : ℝ) * x 1), -((oc.u.2 : ℝ) * x 1)))).prodMk
      (S.station_smooth.comp ((contMDiff_const (c := -(x 0))).prodMk
        (contMDiff_id (I := 𝓘(ℝ, Coord5))))))
  have hΦ_left : ∀ q, Φ_inv (Φ_iso q) = q := fun q => by
    simp [Φ_iso, Φ_inv, ← S.station_add, ← S.axial_add, S.station_zero, S.axial_zero]
  have hΦ_right : ∀ q, Φ_iso (Φ_inv q) = q := fun q => by
    simp [Φ_iso, Φ_inv, S.flow_comm, ← S.station_add, ← S.axial_add, S.station_zero, S.axial_zero]
  have hΦ_bij : Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φ_iso (openAxisF5 oc x₀)) := by
    have hc1 := mfderiv_comp (openAxisF5 oc x₀)
      ((hΦinv_sm (Φ_iso (openAxisF5 oc x₀))).mdifferentiableAt (by simp))
      ((hΦ_sm (openAxisF5 oc x₀)).mdifferentiableAt (by simp))
    have hc2 := mfderiv_comp (Φ_iso (openAxisF5 oc x₀))
      ((hΦ_sm (Φ_inv (Φ_iso (openAxisF5 oc x₀)))).mdifferentiableAt (by simp))
      ((hΦinv_sm (Φ_iso (openAxisF5 oc x₀))).mdifferentiableAt (by simp))
    have hlr : Φ_inv ∘ Φ_iso = id := funext hΦ_left
    have hrl : Φ_iso ∘ Φ_inv = id := funext hΦ_right
    rw [hlr, mfderiv_id] at hc1
    rw [hrl, mfderiv_id, hΦ_left] at hc2
    refine ⟨Function.LeftInverse.injective
      (g := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φ_inv (Φ_iso (openAxisF5 oc x₀))) (fun w => ?_),
      Function.RightInverse.surjective
      (g := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φ_inv (Φ_iso (openAxisF5 oc x₀))) (fun w => ?_)⟩
    · have h := DFunLike.congr_fun hc1.symm w
      exact h
    · have h := DFunLike.congr_fun hc2.symm w
      exact h
  have heq : (fun y : Coord5 => openAxisF5 oc (y + c)) = Φ_iso ∘ openAxisF5 oc :=
    funext fun y => openAxisF5_shift oc (x 0) (x 1) y
  have htr_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y : Coord5 => y + c) x₀ :=
    (((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun y : Coord5 => y + c)).contMDiff) x₀).mdifferentiableAt (by simp)
  have hF_d_x : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (x₀ + c) := by
    rw [hx0_eq]
    exact ((openAxisF5_smooth oc).contMDiffAt ((isOpen_openAxisDom oc).mem_nhds hx)).mdifferentiableAt (by simp)
  have hF_d_x0 : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x₀ :=
    ((openAxisF5_smooth oc).contMDiffAt ((isOpen_openAxisDom oc).mem_nhds hx0_dom)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x₀ hF_d_x htr_d
  have h2 := mfderiv_comp x₀ ((hΦ_sm (openAxisF5 oc x₀)).mdifferentiableAt (by simp)) hF_d_x0
  have htr_id : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y : Coord5 => y + c) x₀ w = w := fun w => by
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun ((hasFDerivAt_id x₀).add_const c).fderiv w
  have hcomp_eq : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x =
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) Φ_iso (openAxisF5 oc x₀)).comp
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x₀) := by
    refine ContinuousLinearMap.ext fun w => ?_
    have hfun : (openAxisF5 oc ∘ fun y => y + c) = Φ_iso ∘ openAxisF5 oc := heq
    have h1w := DFunLike.congr_fun h1 w
    have h2w := DFunLike.congr_fun h2 w
    rw [hfun] at h1w
    change mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (Φ_iso ∘ openAxisF5 oc) x₀ w =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (x₀ + c)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (fun y => y + c) x₀ w) at h1w
    rw [htr_id w] at h1w
    have htr_x : ∀ (y : Coord5) (_ : y = x),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) y w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x w := by rintro _ rfl; rfl
    exact (htr_x (x₀ + c) hx0_eq).symm.trans (h1w.symm.trans h2w)
  rw [hcomp_eq]
  exact hΦ_bij.comp (oc.map_diffeo (x 2, x 3, x 4) hx.1 hx.2)

/-- Linear rotation of coordinates `(2, 3)` in `Coord5` by angle `θ`. -/
private def rot23CLM (θ : ℝ) : Coord5 →L[ℝ] Coord5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x =>
        ![x 0, x 1, Real.cos θ * x 2 - Real.sin θ * x 3,
          Real.sin θ * x 2 + Real.cos θ * x 3, x 4]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }

private lemma openAxisF5_rot {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) (θ : ℝ) {x : Coord5} (hx : x ∈ openAxisDom oc) :
    S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (openAxisF5 oc x) =
      openAxisF5 oc (rot23CLM θ x) := by
  unfold openAxisF5 rot23CLM
  rw [← S.flow_comm, ← S.axial_add, add_comm ((v.1 : ℝ) * θ), add_comm ((v.2 : ℝ) * θ),
    S.axial_add, oc.map_equivariant θ (x 2, x 3, x 4) hx.1 hx.2]
  simp

private lemma openAxisF5_rot_metric {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) (θ : ℝ) {x : Coord5} (hx : x ∈ openAxisDom oc)
    (w₁ w₂ : Coord5) :
    S.g.form (openAxisF5 oc (rot23CLM θ x))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (rot23CLM θ x) (rot23CLM θ w₁))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (rot23CLM θ x) (rot23CLM θ w₂)) =
    S.g.form (openAxisF5 oc x)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x w₁)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x w₂) := by
  have hrot_mem : rot23CLM θ x ∈ openAxisDom oc := by
    refine ⟨?_, hx.2⟩
    have hsq : (Real.cos θ * x 2 - Real.sin θ * x 3) ^ 2 +
        (Real.sin θ * x 2 + Real.cos θ * x 3) ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), h1]
    change (Real.cos θ * x 2 - Real.sin θ * x 3) ^ 2 +
      (Real.sin θ * x 2 + Real.cos θ * x 3) ^ 2 < oc.δ ^ 2
    rw [hsq]; exact hx.1
  have hev : (fun y => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (openAxisF5 oc y)) =ᶠ[𝓝 x]
      (fun y => openAxisF5 oc (rot23CLM θ y)) :=
    Filter.eventually_of_mem ((isOpen_openAxisDom oc).mem_nhds hx)
      (fun y hy => openAxisF5_rot oc θ hy)
  have hF_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x :=
    ((openAxisF5_smooth oc).contMDiffAt ((isOpen_openAxisDom oc).mem_nhds hx)).mdifferentiableAt (by simp)
  have hF_dr : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (rot23CLM θ x) :=
    ((openAxisF5_smooth oc).contMDiffAt ((isOpen_openAxisDom oc).mem_nhds hrot_mem)).mdifferentiableAt (by simp)
  have hax_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
      (S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)) :=
    S.axial_smooth.comp ((contMDiff_const (c := ((v.1 : ℝ) * θ, (v.2 : ℝ) * θ))).prodMk
      (contMDiff_id (I := 𝓘(ℝ, Coord5))))
  have hax_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5)
      (S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)) (openAxisF5 oc x) :=
    (hax_sm (openAxisF5 oc x)).mdifferentiableAt (by simp)
  have hrot_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (rot23CLM θ) x :=
    (((rot23CLM θ).contDiff (n := ∞)).contMDiff x).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x hax_d hF_d
  have h2 := mfderiv_comp x hF_dr hrot_d
  have hrot_mf : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (rot23CLM θ) x = rot23CLM θ := by
    rw [mfderiv_eq_fderiv]; exact (rot23CLM θ).hasFDerivAt.fderiv
  have hpush : ∀ w : Coord5,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ)) (openAxisF5 oc x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x w) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (rot23CLM θ x) (rot23CLM θ w) := fun w => by
    have hL := DFunLike.congr_fun h1 w
    have hR := DFunLike.congr_fun h2 w
    rw [hrot_mf] at hR
    have heq := DFunLike.congr_fun
      (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Coord5)) (I' := 𝓘(ℝ, Coord5)) hev) w
    exact hL.symm.trans (heq.trans hR)
  have hiso := S.axial_isom ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (openAxisF5 oc x)
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x w₁)
    (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x w₂)
  rw [hpush w₁, hpush w₂, openAxisF5_rot oc θ hx] at hiso
  exact hiso

/-- Coordinate basis pushforwards along the `(r, z)` slice `![0, 0, r, 0, z]` of `openAxisF5`. -/
private lemma openAxisF5_slice_derivs {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) {r z : ℝ} (hr : |r| < oc.δ) (hz : |z| < oc.δ) :
    let x : Coord5 := ![0, 0, r, 0, z]
    let σ := openAxisSigma oc
    openAxisF5 oc x = σ (r, z) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 0 1) = S.T (σ (r, z)) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 1 1) =
      (oc.u.1 : ℝ) • S.Φ₁ (σ (r, z)) + (oc.u.2 : ℝ) • S.Φ₂ (σ (r, z)) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 2 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, z) (planeBasis 0) ∧
    mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 4 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, z) (planeBasis 1) ∧
    (v.1 : ℝ) • S.Φ₁ (σ (r, z)) + (v.2 : ℝ) • S.Φ₂ (σ (r, z)) =
      r • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 3 1) := by
  intro x σ
  have hx_dom : x ∈ openAxisDom oc := by
    refine ⟨?_, by simpa [x] using hz⟩
    change r ^ 2 + 0 ^ 2 < oc.δ ^ 2
    rw [zero_pow two_ne_zero, add_zero, ← sq_abs]
    exact sq_lt_sq' (by linarith [abs_nonneg r, oc.δ_pos]) hr
  have hFx : openAxisF5 oc x = σ (r, z) := by
    simp [openAxisF5, x, σ, openAxisSigma, S.station_zero, S.axial_zero]
  have hF_d : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x :=
    ((openAxisF5_smooth oc).contMDiffAt ((isOpen_openAxisDom oc).mem_nhds hx_dom)).mdifferentiableAt (by simp)
  have hσ_dom : ∀ u : Plane, |u.1| < oc.δ → |u.2| < oc.δ →
      (u.1, (0 : ℝ), u.2) ∈ {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 < oc.δ ^ 2 ∧ |w.2.2| < oc.δ} := by
    intro u hu1 hu2
    refine ⟨?_, hu2⟩
    change u.1 ^ 2 + 0 ^ 2 < oc.δ ^ 2
    rw [zero_pow two_ne_zero, add_zero, ← sq_abs]
    exact sq_lt_sq' (by linarith [abs_nonneg u.1, oc.δ_pos]) hu1
  have hσ_sm : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ σ (Ioo (-oc.δ) oc.δ ×ˢ Ioo (-oc.δ) oc.δ) :=
    oc.map_smooth.comp ((contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contMDiff.contMDiffOn)
      (fun u hu => hσ_dom u (abs_lt.mpr hu.1) (abs_lt.mpr hu.2))
  have hrz_mem : (r, z) ∈ Ioo (-oc.δ) oc.δ ×ˢ Ioo (-oc.δ) oc.δ := ⟨abs_lt.mp hr, abs_lt.mp hz⟩
  have hσ_d : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, z) :=
    (hσ_sm.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hrz_mem)).mdifferentiableAt (by simp)
  have hcurve : ∀ (γ : ℝ → Coord5) (w : Coord5),
      γ 0 = x → HasDerivAt γ w 0 →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (openAxisF5 oc ∘ γ) 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x w := by
    intro γ w hγ0 hγd
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 :=
      hγd.differentiableAt.mdifferentiableAt
    have hF_d' : MDifferentiableAt 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (γ 0) := by
      rwa [hγ0]
    have hc := mfderiv_comp (0 : ℝ) hF_d' hγ_md
    have h1 := DFunLike.congr_fun hc (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (openAxisF5 oc ∘ γ) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (γ 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ)) at h1
    have hγ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) γ 0 (1 : ℝ) = w := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ γ 0 (1 : ℝ) = w
      simpa using DFunLike.congr_fun hγd.hasFDerivAt.fderiv (1 : ℝ)
    rw [hγ_mf] at h1
    have htr : ∀ (y : Coord5) (_ : y = x),
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) y w =
        mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x w := by rintro _ rfl; rfl
    exact h1.trans (htr (γ 0) hγ0)
  have htr_f : ∀ (f g : ℝ → S.M) (_ : f = g),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) f 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) g 0 (1 : ℝ) := by rintro _ _ rfl; rfl
  have he0 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 0 1) = S.T (σ (r, z)) := by
    rw [S.T_gen (σ (r, z))]
    let γ : ℝ → Coord5 := fun t => ![t, 0, r, 0, z]
    have hγd : HasDerivAt γ (Pi.single 0 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_id' (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) r
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) z
    have hcomp_eq : openAxisF5 oc ∘ γ = fun t => S.stationFlow t (σ (r, z)) := by
      funext t; simp [openAxisF5, γ, σ, openAxisSigma, S.axial_zero]
    exact (hcurve γ (Pi.single 0 1) rfl hγd).symm.trans (htr_f _ _ hcomp_eq)
  have he1 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 1 1) =
      (oc.u.1 : ℝ) • S.Φ₁ (σ (r, z)) + (oc.u.2 : ℝ) • S.Φ₂ (σ (r, z)) := by
    rw [← mfderiv_axialFlow_lin S (oc.u.1 : ℝ) (oc.u.2 : ℝ) (σ (r, z))]
    let γ : ℝ → Coord5 := fun θ => ![0, θ, r, 0, z]
    have hγd : HasDerivAt γ (Pi.single 1 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_id' (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) r
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) z
    have hcomp_eq : openAxisF5 oc ∘ γ =
        fun θ => S.axialFlow ((oc.u.1 : ℝ) * θ) ((oc.u.2 : ℝ) * θ) (σ (r, z)) := by
      funext θ; simp [openAxisF5, γ, σ, openAxisSigma, S.station_zero]
    exact (hcurve γ (Pi.single 1 1) rfl hγd).symm.trans (htr_f _ _ hcomp_eq)
  have he2 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 2 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, z) (planeBasis 0) := by
    let γ : ℝ → Coord5 := fun t => ![0, 0, r + t, 0, z]
    let β : ℝ → Plane := fun t => (r + t, z)
    have hγ0 : γ 0 = x := by simp [γ, x]
    have hγd : HasDerivAt γ (Pi.single 2 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using (hasDerivAt_id (0 : ℝ)).const_add r
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) z
    have hβd : HasDerivAt β (planeBasis 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add r).prodMk (hasDerivAt_const (0 : ℝ) z)
    have hcomp_eq : openAxisF5 oc ∘ γ = σ ∘ β := by
      funext t; simp [openAxisF5, γ, β, σ, openAxisSigma, S.station_zero, S.axial_zero]
    have hβ0 : β 0 = (r, z) := by simp [β]
    have hσ_d' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (β 0) := by rwa [hβ0]
    have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hσ_d' hβd.differentiableAt.mdifferentiableAt) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (σ ∘ β) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (β 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β 0 (1 : ℝ)) at hc
    have hβ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β 0 (1 : ℝ) = planeBasis 0 := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ β 0 (1 : ℝ) = planeBasis 0
      simpa using DFunLike.congr_fun hβd.hasFDerivAt.fderiv (1 : ℝ)
    rw [hβ_mf] at hc
    have htr : ∀ (u : Plane) (_ : u = (r, z)),
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis 0) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, z) (planeBasis 0) := by rintro _ rfl; rfl
    exact (hcurve γ (Pi.single 2 1) hγ0 hγd).symm.trans ((htr_f _ _ hcomp_eq).trans (hc.trans (htr (β 0) hβ0)))
  have he4 : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 4 1) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, z) (planeBasis 1) := by
    let γ : ℝ → Coord5 := fun t => ![0, 0, r, 0, z + t]
    let β : ℝ → Plane := fun t => (r, z + t)
    have hγ0 : γ 0 = x := by simp [γ, x]
    have hγd : HasDerivAt γ (Pi.single 4 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) r
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using (hasDerivAt_id (0 : ℝ)).const_add z
    have hβd : HasDerivAt β (planeBasis 1) 0 :=
      (hasDerivAt_const (0 : ℝ) r).prodMk ((hasDerivAt_id (0 : ℝ)).const_add z)
    have hcomp_eq : openAxisF5 oc ∘ γ = σ ∘ β := by
      funext t; simp [openAxisF5, γ, β, σ, openAxisSigma, S.station_zero, S.axial_zero]
    have hβ0 : β 0 = (r, z) := by simp [β]
    have hσ_d' : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (β 0) := by rwa [hβ0]
    have hc := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hσ_d' hβd.differentiableAt.mdifferentiableAt) (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (σ ∘ β) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (β 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β 0 (1 : ℝ)) at hc
    have hβ_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) β 0 (1 : ℝ) = planeBasis 1 := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ β 0 (1 : ℝ) = planeBasis 1
      simpa using DFunLike.congr_fun hβd.hasFDerivAt.fderiv (1 : ℝ)
    rw [hβ_mf] at hc
    have htr : ∀ (u : Plane) (_ : u = (r, z)),
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ u (planeBasis 1) =
        mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) σ (r, z) (planeBasis 1) := by rintro _ rfl; rfl
    exact (hcurve γ (Pi.single 4 1) hγ0 hγd).symm.trans ((htr_f _ _ hcomp_eq).trans (hc.trans (htr (β 0) hβ0)))
  have he3 : (v.1 : ℝ) • S.Φ₁ (σ (r, z)) + (v.2 : ℝ) • S.Φ₂ (σ (r, z)) =
      r • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x (Pi.single 3 1) := by
    rw [← mfderiv_axialFlow_lin S (v.1 : ℝ) (v.2 : ℝ) (σ (r, z))]
    let γ : ℝ → Coord5 := fun θ => ![0, 0, Real.cos θ * r, Real.sin θ * r, z]
    have hγ0 : γ 0 = x := by simp [γ, x]
    have hγd : HasDerivAt γ (r • Pi.single 3 1) 0 := hasDerivAt_coord5 fun i => by
      fin_cases i
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ] using (Real.hasDerivAt_cos (0 : ℝ)).mul_const r
      · simpa [γ] using (Real.hasDerivAt_sin (0 : ℝ)).mul_const r
      · simpa [γ] using hasDerivAt_const (0 : ℝ) z
    have hcomp_eq : (fun θ => S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (σ (r, z))) =
        openAxisF5 oc ∘ γ := by
      funext θ
      have h1 := openAxisF5_rot oc θ hx_dom
      rw [hFx] at h1
      simpa [Function.comp_def, γ, rot23CLM, x] using h1
    exact (htr_f _ _ hcomp_eq).trans ((hcurve γ (r • Pi.single 3 1) hγ0 hγd).trans (map_smul _ r _))
  exact ⟨hFx, he0, he1, he2, he4, he3⟩

/-! ## 3. Factored Killing Gram and Linear-Transport Nondegeneracy (`det B_uv < 0`) -/

/-- Smooth factorization data for `S.killingGram` and the mixed metric along `openAxisSigma oc`
on `openAxisQ4 oc = (-δ/4, δ/4)²`. -/
private structure OpenAxisFactorData {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) where
  h03 : Plane → ℝ
  h13 : Plane → ℝ
  p0r : Plane → ℝ
  p1r : Plane → ℝ
  p3z : Plane → ℝ
  p3r : Plane → ℝ
  hg5_sm : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun u => openAxisG5 oc u i j) (openAxisQ4 oc)
  hh03_sm : ContDiffOn ℝ ∞ h03 (openAxisQ4 oc)
  hh13_sm : ContDiffOn ℝ ∞ h13 (openAxisQ4 oc)
  hp0r_sm : ContDiffOn ℝ ∞ p0r (openAxisQ4 oc)
  hp1r_sm : ContDiffOn ℝ ∞ p1r (openAxisQ4 oc)
  hp3z_sm : ContDiffOn ℝ ∞ p3z (openAxisQ4 oc)
  hp3r_sm : ContDiffOn ℝ ∞ p3r (openAxisQ4 oc)
  hg5_symm : ∀ (u : Plane) (i j : Fin 5), openAxisG5 oc u i j = openAxisG5 oc u j i
  hg5_par : ∀ u ∈ openAxisQ4 oc, ∀ i j : Fin 5,
    openAxisG5 oc (-u.1, u.2) i j = openAxisSgn i * openAxisSgn j * openAxisG5 oc u i j
  hg5_odd0 : ∀ i j : Fin 5, openAxisSgn i * openAxisSgn j = -1 → openAxisG5 oc (0, 0) i j = 0
  hg5_nondeg0 : ∀ w : Coord5, openAxisG5 oc (0, 0) *ᵥ w = 0 → w = 0
  hg5_33_pos : 0 < openAxisG5 oc (0, 0) 3 3
  hg5_22_eq : openAxisG5 oc (0, 0) 2 2 = openAxisG5 oc (0, 0) 3 3
  hg5_11_pos : 0 < openAxisG5 oc (0, 0) 1 1
  hh03_eq : ∀ u ∈ openAxisQ4 oc, openAxisG5 oc u 0 3 = u.1 * h03 u
  hh13_eq : ∀ u ∈ openAxisQ4 oc, openAxisG5 oc u 1 3 = u.1 * h13 u
  hp0r_eq : ∀ u ∈ openAxisQ4 oc, openAxisG5 oc u 0 2 = u.1 * p0r u
  hp1r_eq : ∀ u ∈ openAxisQ4 oc, openAxisG5 oc u 1 2 = u.1 * p1r u
  hp3z_eq : ∀ u ∈ openAxisQ4 oc, openAxisG5 oc u 3 4 = u.1 * p3z u
  hp3r_eq : ∀ u ∈ openAxisQ4 oc, openAxisG5 oc u 3 2 = u.1 ^ 2 * p3r u
  hfac : ∀ u ∈ openAxisQ4 oc,
    let B_uv : Mat :=
      !![openAxisG5 oc u 0 0, openAxisG5 oc u 0 1, h03 u;
         openAxisG5 oc u 1 0, openAxisG5 oc u 1 1, h13 u;
         u.1 * openAxisG5 oc u 3 0, u.1 * openAxisG5 oc u 3 1, openAxisG5 oc u 3 3]
    let P_tilde : Matrix (Fin 3) (Fin 2) ℝ :=
      !![u.1 * p0r u, openAxisG5 oc u 0 4;
         u.1 * p1r u, openAxisG5 oc u 1 4;
         u.1 * p3r u, p3z u]
    (openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc u) * openAxisMuv oc =
      B_uv * Matrix.diagonal ![1, 1, u.1 ^ 2] ∧
    (openAxisMuv oc)ᵀ * (Matrix.of fun k a =>
      S.g.form (openAxisSigma oc u) (killingVec S k (openAxisSigma oc u))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis a))) =
      Matrix.diagonal ![1, 1, u.1 ^ 2] * P_tilde

private def OpenAxisFactorData.B_uv {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    {oc : OpenAxisBochnerChart S p₀ v} (d : OpenAxisFactorData oc) (u : Plane) : Mat :=
  !![openAxisG5 oc u 0 0, openAxisG5 oc u 0 1, d.h03 u;
     openAxisG5 oc u 1 0, openAxisG5 oc u 1 1, d.h13 u;
     u.1 * openAxisG5 oc u 3 0, u.1 * openAxisG5 oc u 3 1, openAxisG5 oc u 3 3]

private def OpenAxisFactorData.P_tilde {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    {oc : OpenAxisBochnerChart S p₀ v} (d : OpenAxisFactorData oc) (u : Plane) :
    Matrix (Fin 3) (Fin 2) ℝ :=
  !![u.1 * d.p0r u, openAxisG5 oc u 0 4;
     u.1 * d.p1r u, openAxisG5 oc u 1 4;
     u.1 * d.p3r u, d.p3z u]

private lemma OpenAxisFactorData.hB_sm {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    {oc : OpenAxisBochnerChart S p₀ v} (d : OpenAxisFactorData oc) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun u => d.B_uv u i j) (openAxisQ4 oc) := by
  fin_cases i <;> fin_cases j <;> simp only [OpenAxisFactorData.B_uv, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact d.hg5_sm 0 0
  · exact d.hg5_sm 0 1
  · exact d.hh03_sm
  · exact d.hg5_sm 1 0
  · exact d.hg5_sm 1 1
  · exact d.hh13_sm
  · exact contDiffOn_fst.mul (d.hg5_sm 3 0)
  · exact contDiffOn_fst.mul (d.hg5_sm 3 1)
  · exact d.hg5_sm 3 3

private lemma OpenAxisFactorData.hP_sm {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    {oc : OpenAxisBochnerChart S p₀ v} (d : OpenAxisFactorData oc) (i : Fin 3) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun u => d.P_tilde u i a) (openAxisQ4 oc) := by
  fin_cases i <;> fin_cases a <;> simp only [OpenAxisFactorData.P_tilde, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact contDiffOn_fst.mul d.hp0r_sm
  · exact d.hg5_sm 0 4
  · exact contDiffOn_fst.mul d.hp1r_sm
  · exact d.hg5_sm 1 4
  · exact contDiffOn_fst.mul d.hp3r_sm
  · exact d.hp3z_sm

private lemma OpenAxisFactorData.hBdet_sm {S : SmoothVacuumBlackHoleExterior} {p₀ : S.M} {v : ℤ × ℤ}
    {oc : OpenAxisBochnerChart S p₀ v} (d : OpenAxisFactorData oc) :
    ContDiffOn ℝ ∞ (fun u => (d.B_uv u).det) (openAxisQ4 oc) := by
  have hfn : (fun u => (d.B_uv u).det) = fun u =>
      d.B_uv u 0 0 * (d.B_uv u 1 1 * d.B_uv u 2 2 - d.B_uv u 1 2 * d.B_uv u 2 1) -
      d.B_uv u 0 1 * (d.B_uv u 1 0 * d.B_uv u 2 2 - d.B_uv u 1 2 * d.B_uv u 2 0) +
      d.B_uv u 0 2 * (d.B_uv u 1 0 * d.B_uv u 2 1 - d.B_uv u 1 1 * d.B_uv u 2 0) := by
    funext u; simp [Matrix.det_fin_three]; ring
  rw [hfn]
  exact (((d.hB_sm 0 0).mul (((d.hB_sm 1 1).mul (d.hB_sm 2 2)).sub ((d.hB_sm 1 2).mul (d.hB_sm 2 1)))).sub
    ((d.hB_sm 0 1).mul (((d.hB_sm 1 0).mul (d.hB_sm 2 2)).sub ((d.hB_sm 1 2).mul (d.hB_sm 2 0))))).add
    ((d.hB_sm 0 2).mul (((d.hB_sm 1 0).mul (d.hB_sm 2 1)).sub ((d.hB_sm 1 1).mul (d.hB_sm 2 0))))

/-- Build `OpenAxisFactorData oc` on `openAxisQ4 oc = (-δ/4, δ/4)²`. -/
private theorem openAxis_factor_setup {S : SmoothVacuumBlackHoleExterior}
    {p₀ : S.M} {v : ℤ × ℤ} (oc : OpenAxisBochnerChart S p₀ v)
    (hp₀_sl : p₀ ∈ S.slice) (hp₀_ext : p₀ ∈ S.exterior) :
    Nonempty (OpenAxisFactorData oc) := by
  have hδ : 0 < oc.δ := oc.δ_pos
  let Q₀ : Set Plane := Ioo (-oc.δ) oc.δ ×ˢ Ioo (-oc.δ) oc.δ
  let Q₂ : Set Plane := Ioo (-(oc.δ / 2)) (oc.δ / 2) ×ˢ Ioo (-(oc.δ / 2)) (oc.δ / 2)
  let Q₄ : Set Plane := openAxisQ4 oc
  have hQ₀_open : IsOpen Q₀ := isOpen_Ioo.prod isOpen_Ioo
  have hQ₄_sub_Q₂ : Q₄ ⊆ Q₂ := fun u hu => by
    dsimp only [Q₄, openAxisQ4, Q₂] at hu ⊢
    exact ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
  have hQ₂_sub_Q₀ : Q₂ ⊆ Q₀ := fun u hu =>
    ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
  have hQ₄_sub_Q₀ : Q₄ ⊆ Q₀ := hQ₄_sub_Q₂.trans hQ₂_sub_Q₀
  have h0Q₀ : (0, 0) ∈ Q₀ := ⟨⟨by linarith, hδ⟩, ⟨by linarith, hδ⟩⟩
  let emb : Plane → Coord5 := fun u => ![0, 0, u.1, 0, u.2]
  have hemb_sm : ContDiff ℝ ∞ emb := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_fst
    · exact contDiff_const
    · exact contDiff_snd
  have hemb_maps : MapsTo emb Q₀ (openAxisDom oc) := fun u hu => by
    refine ⟨?_, abs_lt.mpr hu.2⟩
    change u.1 ^ 2 + 0 ^ 2 < oc.δ ^ 2
    rw [zero_pow two_ne_zero, add_zero, ← sq_abs]
    exact sq_lt_sq' (by linarith [abs_nonneg u.1, hδ]) (abs_lt.mpr hu.1)
  have hg5_sm₀ : ∀ i j : Fin 5, ContDiffOn ℝ ∞ (fun u => openAxisG5 oc u i j) Q₀ := fun i j =>
    (metric_pullback_smooth_of_local_diffeo S (isOpen_openAxisDom oc) (openAxisF5_smooth oc)
      (fun x hx => openAxisF5_diffeo oc hx) i j).comp hemb_sm.contDiffOn hemb_maps
  have hg5_symm : ∀ (u : Plane) (i j : Fin 5), openAxisG5 oc u i j = openAxisG5 oc u j i :=
    fun u i j => S.g.symmetric _ _ _
  have hrot_pi_vec : ∀ w : Coord5, rot23CLM Real.pi w = ![w 0, w 1, -w 2, -w 3, w 4] := fun w => by
    ext i; fin_cases i <;> simp [rot23CLM, Real.cos_pi, Real.sin_pi]
  have hrot_pi_single : ∀ i : Fin 5,
      rot23CLM Real.pi (Pi.single i 1) = openAxisSgn i • Pi.single i 1 := by
    intro i; ext k; fin_cases i <;> fin_cases k <;>
      simp [rot23CLM, openAxisSgn, Real.cos_pi, Real.sin_pi]
  have hg5_par : ∀ u ∈ Q₀, ∀ i j : Fin 5,
      openAxisG5 oc (-u.1, u.2) i j = openAxisSgn i * openAxisSgn j * openAxisG5 oc u i j := by
    intro u hu i j
    have h1 := openAxisF5_rot_metric oc Real.pi (hemb_maps hu) (Pi.single i 1) (Pi.single j 1)
    have hx : rot23CLM Real.pi (emb u) = emb (-u.1, u.2) := by
      rw [hrot_pi_vec]; ext k; fin_cases k <;> simp [emb]
    rw [hx, hrot_pi_single i, hrot_pi_single j] at h1
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h1
    have hsq : openAxisSgn i * openAxisSgn i = 1 := by fin_cases i <;> norm_num [openAxisSgn]
    have hsqj : openAxisSgn j * openAxisSgn j = 1 := by fin_cases j <;> norm_num [openAxisSgn]
    have h1' : openAxisSgn j * (openAxisSgn i * openAxisG5 oc (-u.1, u.2) i j) = openAxisG5 oc u i j := h1
    calc openAxisG5 oc (-u.1, u.2) i j
        = (openAxisSgn i * openAxisSgn i) * (openAxisSgn j * openAxisSgn j) *
            openAxisG5 oc (-u.1, u.2) i j := by rw [hsq, hsqj]; ring
      _ = openAxisSgn i * openAxisSgn j *
            (openAxisSgn j * (openAxisSgn i * openAxisG5 oc (-u.1, u.2) i j)) := by ring
      _ = openAxisSgn i * openAxisSgn j * openAxisG5 oc u i j := by rw [h1']
  have hrot_pi2_0 : ∀ z : ℝ, rot23CLM (Real.pi / 2) (emb (0, z)) = emb (0, z) := fun z => by
    ext k; fin_cases k <;> simp [rot23CLM, emb, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hrot_pi2_e2 : rot23CLM (Real.pi / 2) (Pi.single 2 1) = Pi.single 3 1 := by
    ext k; fin_cases k <;> simp [rot23CLM, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hrot_pi2_e3 : rot23CLM (Real.pi / 2) (Pi.single 3 1) = -(Pi.single 2 1) := by
    ext k; fin_cases k <;> simp [rot23CLM, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hg5_22_eq_33 : ∀ z ∈ Ioo (-oc.δ) oc.δ, openAxisG5 oc (0, z) 2 2 = openAxisG5 oc (0, z) 3 3 := by
    intro z hz
    have h1 := openAxisF5_rot_metric oc (Real.pi / 2)
      (hemb_maps (show ((0 : ℝ), z) ∈ Q₀ from ⟨⟨by linarith, hδ⟩, hz⟩))
      (Pi.single 2 1) (Pi.single 2 1)
    rw [hrot_pi2_0 z, hrot_pi2_e2] at h1
    exact h1.symm
  have hg5_32_zero : ∀ z ∈ Ioo (-oc.δ) oc.δ, openAxisG5 oc (0, z) 3 2 = 0 := by
    intro z hz
    have h1 := openAxisF5_rot_metric oc (Real.pi / 2)
      (hemb_maps (show ((0 : ℝ), z) ∈ Q₀ from ⟨⟨by linarith, hδ⟩, hz⟩))
      (Pi.single 2 1) (Pi.single 3 1)
    rw [hrot_pi2_0 z, hrot_pi2_e2, hrot_pi2_e3, map_neg, map_neg] at h1
    have hsym := hg5_symm (0, z) 3 2
    change -(openAxisG5 oc (0, z) 3 2) = openAxisG5 oc (0, z) 2 3 at h1
    linarith
  have hg5_odd_zero : ∀ i j : Fin 5, openAxisSgn i * openAxisSgn j = -1 →
      ∀ z ∈ Ioo (-oc.δ) oc.δ, openAxisG5 oc (0, z) i j = 0 := fun i j hij z hz => by
    have h := hg5_par (0, z) ⟨⟨by linarith, hδ⟩, hz⟩ i j
    rw [neg_zero, hij] at h; linarith
  have hg5_nondeg0 : ∀ w : Coord5, openAxisG5 oc (0, 0) *ᵥ w = 0 → w = 0 := by
    intro w hw
    have hbij := openAxisF5_diffeo oc (hemb_maps h0Q₀)
    apply hbij.1
    rw [map_zero]
    apply g_nondegenerate S (openAxisF5 oc (emb (0, 0)))
    intro u
    obtain ⟨y, rfl⟩ := hbij.2 u
    let y' : Coord5 := y
    have hw_sum : w = ∑ j : Fin 5, w j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hy_sum : y' = ∑ i : Fin 5, y' i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hLw : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) w =
        ∑ j : Fin 5, w j • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) (Pi.single j 1) := by
      conv_lhs => rw [hw_sum]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    have hLy : mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) y' =
        ∑ i : Fin 5, y' i • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) (Pi.single i 1) := by
      conv_lhs => rw [hy_sum]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    change S.g.form (openAxisF5 oc (emb (0, 0)))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) w)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) y') = 0
    rw [hLw, hLy, map_sum]
    have h0 : ∀ i : Fin 5, (openAxisG5 oc (0, 0) *ᵥ w) i = 0 := fun i => congrFun hw i
    calc ∑ i : Fin 5, (S.g.form (openAxisF5 oc (emb (0, 0)))
            (∑ j : Fin 5, w j • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) (Pi.single j 1)))
            (y' i • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) (Pi.single i 1))
        = ∑ i : Fin 5, y' i * (∑ j : Fin 5, openAxisG5 oc (0, 0) i j * w j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul, map_sum, FunLike.coe_sum, Finset.sum_apply]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, _root_.smul_apply, smul_eq_mul]
          have hsym := hg5_symm (0, 0) i j
          change w j * openAxisG5 oc (0, 0) j i = openAxisG5 oc (0, 0) i j * w j
          rw [← hsym]; ring
      _ = 0 := Finset.sum_eq_zero fun i _ => by
          rw [show ∑ j : Fin 5, openAxisG5 oc (0, 0) i j * w j = (openAxisG5 oc (0, 0) *ᵥ w) i from rfl,
            h0 i, mul_zero]
  have hMuv_K : ∀ (u : Plane) (k : Fin 3), |u.1| < oc.δ → |u.2| < oc.δ →
      ∑ i : Fin 3, openAxisMuv oc i k • killingVec S i (openAxisSigma oc u) =
        match k with
        | 0 => mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb u) (Pi.single 0 1)
        | 1 => mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb u) (Pi.single 1 1)
        | 2 => u.1 • mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb u) (Pi.single 3 1) := by
    rintro ⟨r, z⟩ k hr hz
    obtain ⟨_, he0, he1, _, _, he3⟩ := openAxisF5_slice_derivs oc hr hz
    fin_cases k
    · rw [Fin.sum_univ_three]
      simpa [openAxisMuv, killingVec] using he0.symm
    · rw [Fin.sum_univ_three]
      simpa [openAxisMuv, killingVec] using he1.symm
    · rw [Fin.sum_univ_three]
      simpa [openAxisMuv, killingVec] using he3
  have hg5_33_pos : 0 < openAxisG5 oc (0, 0) 3 3 := by
    have hne : openAxisG5 oc (0, 0) 3 3 ≠ 0 := by
      intro h0
      have hmul : openAxisG5 oc (0, 0) *ᵥ Pi.single 3 (1 : ℝ) = 0 := by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
        fin_cases i
        · exact hg5_odd_zero 0 3 (by norm_num [openAxisSgn]) 0 ⟨by linarith, hδ⟩
        · exact hg5_odd_zero 1 3 (by norm_num [openAxisSgn]) 0 ⟨by linarith, hδ⟩
        · change openAxisG5 oc (0, 0) 2 3 = 0
          rw [hg5_symm (0, 0) 2 3]; exact hg5_32_zero 0 ⟨by linarith, hδ⟩
        · exact h0
        · exact hg5_odd_zero 4 3 (by norm_num [openAxisSgn]) 0 ⟨by linarith, hδ⟩
      have hzero := hg5_nondeg0 (Pi.single 3 1) hmul
      have := congrFun hzero 3; norm_num at this
    have hnn : 0 ≤ openAxisG5 oc (0, 0) 3 3 := by
      have hpos_r : ∀ r ∈ Ioo 0 oc.δ, 0 < openAxisG5 oc (r, 0) 3 3 := by
        intro r hr
        have hr_abs : |r| < oc.δ := abs_lt.mpr ⟨by linarith [hr.1, hδ], hr.2⟩
        have h0_abs : |(0 : ℝ)| < oc.δ := by rw [abs_zero]; exact hδ
        have hreg : openAxisSigma oc (r, 0) ∈ regularExterior S :=
          (oc.map_regular_iff (r, 0, 0)
            (by rw [zero_pow two_ne_zero, add_zero, ← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg r, hδ]) hr_abs)
            h0_abs).mpr (Or.inl hr.1.ne')
        obtain ⟨hFr, _, _, _, _, he3⟩ := openAxisF5_slice_derivs oc hr_abs h0_abs
        have hv_ne : (![(v.1 : ℝ), (v.2 : ℝ)] : Fin 2 → ℝ) ≠ 0 := by
          intro h0
          have hv1 : v.1 = 0 := by simpa using congrFun h0 0
          have hv2 : v.2 = 0 := by simpa using congrFun h0 1
          have := oc.unimodular; rw [hv1, hv2] at this; norm_num at this
        have hpos_Kv := (S.regular_orbit_gram (openAxisSigma oc (r, 0)) hreg.1 hreg.2).1 ![(v.1 : ℝ), (v.2 : ℝ)] hv_ne
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hpos_Kv
        rw [he3] at hpos_Kv
        simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hpos_Kv
        have htr : ∀ (q : S.M) (_ : q = openAxisSigma oc (r, 0)) (w : Coord5),
            S.g.form (openAxisSigma oc (r, 0)) w w = S.g.form q w w := by rintro _ rfl _; rfl
        rw [htr (openAxisF5 oc ![0, 0, r, 0, 0]) hFr] at hpos_Kv
        change 0 < r * (r * openAxisG5 oc (r, 0) 3 3) at hpos_Kv
        nlinarith [sq_pos_of_pos hr.1]
      have hcont : ContinuousAt (fun r : ℝ => openAxisG5 oc (r, 0) 3 3) 0 :=
        ContinuousAt.comp (f := fun r : ℝ => (r, (0 : ℝ)))
          ((hg5_sm₀ 3 3).contDiffAt (hQ₀_open.mem_nhds h0Q₀)).continuousAt
          (continuous_id.prodMk continuous_const).continuousAt
      exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun r hr => (hpos_r r hr).le)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hg5_11_pos : 0 < openAxisG5 oc (0, 0) 1 1 := by
    have h0_abs : |(0 : ℝ)| < oc.δ := by rw [abs_zero]; exact hδ
    obtain ⟨hF0, _, he1, _, _, _⟩ := openAxisF5_slice_derivs oc h0_abs h0_abs
    have hσ0 : openAxisSigma oc (0, 0) = p₀ := oc.map_zero
    have hKu_ne : (oc.u.1 : ℝ) • S.Φ₁ (openAxisSigma oc (0, 0)) +
        (oc.u.2 : ℝ) • S.Φ₂ (openAxisSigma oc (0, 0)) ≠ 0 := by
      rw [← he1]
      intro h0
      have hinj := (openAxisF5_diffeo oc (hemb_maps h0Q₀)).1
      have h1 : (Pi.single 1 (1 : ℝ) : Coord5) = 0 := hinj (by rwa [map_zero])
      have := congrFun h1 1; norm_num at this
    have hsp := axial_tangent_spacelike_on_slice S (hσ0.symm ▸ hp₀_sl) (hσ0.symm ▸ hp₀_ext)
      (oc.u.1 : ℝ) (oc.u.2 : ℝ) hKu_ne
    have htr : ∀ (q : S.M) (_ : q = openAxisSigma oc (0, 0)) (w : Coord5),
        S.g.form (openAxisSigma oc (0, 0)) w w = S.g.form q w w := by rintro _ rfl _; rfl
    change 0 < S.g.form (openAxisF5 oc (emb (0, 0)))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) (Pi.single 1 1))
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (0, 0)) (Pi.single 1 1))
    rw [he1, ← htr (openAxisF5 oc (emb (0, 0))) hF0]
    exact hsp
  -- Hadamard divisions of the odd entries and of `openAxisG5 · 3 2`
  have hQ₀_eq : Ioo (-oc.δ) oc.δ ×ˢ Ioo (0 - oc.δ) (0 + oc.δ) = Q₀ := by ext ⟨r, z⟩; simp [Q₀]
  have hQ₂_eq : Ioo (-(oc.δ / 2)) (oc.δ / 2) ×ˢ Ioo (0 - oc.δ / 2) (0 + oc.δ / 2) = Q₂ := by
    ext ⟨r, z⟩; simp [Q₂]
  have hQ₄_eq : Ioo (-(oc.δ / 4)) (oc.δ / 4) ×ˢ Ioo (0 - oc.δ / 4) (0 + oc.δ / 4) = Q₄ := by
    ext ⟨r, z⟩; simp [Q₄, openAxisQ4]
  have hdiv1 : ∀ i j : Fin 5, openAxisSgn i * openAxisSgn j = -1 →
      ∃ h : Plane → ℝ, ContDiffOn ℝ ∞ h Q₂ ∧ ∀ u ∈ Q₂, openAxisG5 oc u i j = u.1 * h u := fun i j hij => by
    have hsm : ContDiffOn ℝ ∞ (fun u => openAxisG5 oc u i j) (Ioo (-oc.δ) oc.δ ×ˢ Ioo (0 - oc.δ) (0 + oc.δ)) := by
      rw [hQ₀_eq]; exact hg5_sm₀ i j
    have h0 : ∀ z ∈ Ioo (0 - oc.δ) (0 + oc.δ), openAxisG5 oc (0, z) i j = 0 := fun z hz =>
      hg5_odd_zero i j hij z (by simpa using hz)
    obtain ⟨hh_sm, hh_eq, _⟩ := hadamard_div_fst_smooth hδ hsm h0
    rw [hQ₂_eq] at hh_sm hh_eq
    exact ⟨_, hh_sm, hh_eq⟩
  obtain ⟨h03, hh03_sm, hh03_eq⟩ := hdiv1 0 3 (by norm_num [openAxisSgn])
  obtain ⟨h13, hh13_sm, hh13_eq⟩ := hdiv1 1 3 (by norm_num [openAxisSgn])
  obtain ⟨p0r, hp0r_sm, hp0r_eq⟩ := hdiv1 0 2 (by norm_num [openAxisSgn])
  obtain ⟨p1r, hp1r_sm, hp1r_eq⟩ := hdiv1 1 2 (by norm_num [openAxisSgn])
  obtain ⟨p3z, hp3z_sm, hp3z_eq⟩ := hdiv1 3 4 (by norm_num [openAxisSgn])
  obtain ⟨p3r, hp3r_sm, hp3r_eq⟩ :
      ∃ h : Plane → ℝ, ContDiffOn ℝ ∞ h Q₄ ∧ ∀ u ∈ Q₄, openAxisG5 oc u 3 2 = u.1 ^ 2 * h u := by
    have hsm : ContDiffOn ℝ ∞ (fun u => openAxisG5 oc u 3 2) (Ioo (-oc.δ) oc.δ ×ˢ Ioo (0 - oc.δ) (0 + oc.δ)) := by
      rw [hQ₀_eq]; exact hg5_sm₀ 3 2
    have h0 : ∀ z ∈ Ioo (0 - oc.δ) (0 + oc.δ), openAxisG5 oc (0, z) 3 2 = 0 := fun z hz =>
      hg5_32_zero z (by simpa using hz)
    have hd0 : ∀ z ∈ Ioo (0 - oc.δ) (0 + oc.δ),
        WeylMap.partialP 0 (fun u => openAxisG5 oc u 3 2) (0, z) = 0 := by
      intro z hz
      have h0z : (0, z) ∈ Q₀ := ⟨⟨by linarith, hδ⟩, by simpa using hz⟩
      have hd := ((hg5_sm₀ 3 2).contDiffAt (hQ₀_open.mem_nhds h0z)).differentiableAt (by simp)
      have hd_neg : DifferentiableAt ℝ (fun u => openAxisG5 oc u 3 2) (-0, z) := by rwa [neg_zero]
      have hpar := (partialP_refl_fst (c := 1) hQ₀_open h0z hd_neg hd
        (fun u hu => by simpa [openAxisSgn] using hg5_par u hu 3 2)).1
      rw [neg_zero] at hpar; linarith
    obtain ⟨h, hh_sm, hh_eq⟩ := hadamard_div_fst_sq_smooth hδ hsm h0 hd0
    rw [hQ₄_eq] at hh_sm hh_eq
    exact ⟨h, hh_sm, hh_eq⟩
  -- Verify the exact factorization identities on `Q₄`
  have hfac : ∀ u ∈ Q₄,
      let B_uv : Mat :=
        !![openAxisG5 oc u 0 0, openAxisG5 oc u 0 1, h03 u;
           openAxisG5 oc u 1 0, openAxisG5 oc u 1 1, h13 u;
           u.1 * openAxisG5 oc u 3 0, u.1 * openAxisG5 oc u 3 1, openAxisG5 oc u 3 3]
      let P_tilde : Matrix (Fin 3) (Fin 2) ℝ :=
        !![u.1 * p0r u, openAxisG5 oc u 0 4;
           u.1 * p1r u, openAxisG5 oc u 1 4;
           u.1 * p3r u, p3z u]
      (openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc u) * openAxisMuv oc =
        B_uv * Matrix.diagonal ![1, 1, u.1 ^ 2] ∧
      (openAxisMuv oc)ᵀ * (Matrix.of fun k a =>
        S.g.form (openAxisSigma oc u) (killingVec S k (openAxisSigma oc u))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis a))) =
        Matrix.diagonal ![1, 1, u.1 ^ 2] * P_tilde := by
    rintro ⟨r, z⟩ hu
    have hu₂ := hQ₄_sub_Q₂ hu
    have hu₀ := hQ₄_sub_Q₀ hu
    have hr : |r| < oc.δ := abs_lt.mpr hu₀.1
    have hz : |z| < oc.δ := abs_lt.mpr hu₀.2
    obtain ⟨hFx, _, _, he2, he4, _⟩ := openAxisF5_slice_derivs oc hr hz
    have hG_entry : ∀ a b : Fin 3,
        ((openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc (r, z)) * openAxisMuv oc) a b =
        S.g.form (openAxisSigma oc (r, z))
          (∑ i : Fin 3, openAxisMuv oc i a • killingVec S i (openAxisSigma oc (r, z)))
          (∑ j : Fin 3, openAxisMuv oc j b • killingVec S j (openAxisSigma oc (r, z))) := fun a b => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, killingGram_apply, map_sum,
        FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hP_entry : ∀ k : Fin 3, ∀ a : Fin 2,
        ((openAxisMuv oc)ᵀ * (Matrix.of fun i b =>
          S.g.form (openAxisSigma oc (r, z)) (killingVec S i (openAxisSigma oc (r, z)))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) (r, z) (planeBasis b)))) k a =
        S.g.form (openAxisSigma oc (r, z))
          (∑ i : Fin 3, openAxisMuv oc i k • killingVec S i (openAxisSigma oc (r, z)))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) (r, z) (planeBasis a)) := fun k a => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, map_sum,
        FunLike.coe_sum, Finset.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
    have htr_g : ∀ (q : S.M) (_ : q = openAxisSigma oc (r, z)) (v₁ v₂ : Coord5),
        S.g.form (openAxisSigma oc (r, z)) v₁ v₂ = S.g.form q v₁ v₂ := by rintro _ rfl _ _; rfl
    have hg5_at : ∀ i j : Fin 5,
        S.g.form (openAxisF5 oc (emb (r, z)))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (r, z)) (Pi.single i 1))
          (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) (emb (r, z)) (Pi.single j 1)) =
        openAxisG5 oc (r, z) i j := fun _ _ => rfl
    constructor
    · ext a b
      rw [hG_entry a b, hMuv_K (r, z) a hr hz, hMuv_K (r, z) b hr hz, htr_g (openAxisF5 oc (emb (r, z))) hFx]
      fin_cases a <;> fin_cases b <;>
        simp [map_smul, _root_.smul_apply, smul_eq_mul, hg5_at, Matrix.mul_diagonal,
          hh03_eq (r, z) hu₂, hh13_eq (r, z) hu₂] <;> ring
    · ext k a
      rw [hP_entry k a, hMuv_K (r, z) k hr hz, htr_g (openAxisF5 oc (emb (r, z))) hFx]
      fin_cases k <;> fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [← he2, hg5_at]; simp [Matrix.diagonal_mul, hp0r_eq (r, z) hu₂]
      · rw [← he4, hg5_at]; simp [Matrix.diagonal_mul]
      · rw [← he2, hg5_at]; simp [Matrix.diagonal_mul, hp1r_eq (r, z) hu₂]
      · rw [← he4, hg5_at]; simp [Matrix.diagonal_mul]
      · rw [← he2, map_smul, _root_.smul_apply, smul_eq_mul, hg5_at]
        simp [Matrix.diagonal_mul, hp3r_eq (r, z) hu]; ring
      · rw [← he4, map_smul, _root_.smul_apply, smul_eq_mul, hg5_at]
        simp [Matrix.diagonal_mul, hp3z_eq (r, z) hu₂]; ring
  exact ⟨{
    h03 := h03, h13 := h13, p0r := p0r, p1r := p1r, p3z := p3z, p3r := p3r
    hg5_sm := fun i j => (hg5_sm₀ i j).mono hQ₄_sub_Q₀
    hh03_sm := hh03_sm.mono hQ₄_sub_Q₂
    hh13_sm := hh13_sm.mono hQ₄_sub_Q₂
    hp0r_sm := hp0r_sm.mono hQ₄_sub_Q₂
    hp1r_sm := hp1r_sm.mono hQ₄_sub_Q₂
    hp3z_sm := hp3z_sm.mono hQ₄_sub_Q₂
    hp3r_sm := hp3r_sm
    hg5_symm := hg5_symm
    hg5_par := fun u hu => hg5_par u (hQ₄_sub_Q₀ hu)
    hg5_odd0 := fun i j hij => hg5_odd_zero i j hij 0 ⟨by linarith, hδ⟩
    hg5_nondeg0 := hg5_nondeg0
    hg5_33_pos := hg5_33_pos
    hg5_22_eq := hg5_22_eq_33 0 ⟨by linarith, hδ⟩
    hg5_11_pos := hg5_11_pos
    hh03_eq := fun u hu => hh03_eq u (hQ₄_sub_Q₂ hu)
    hh13_eq := fun u hu => hh13_eq u (hQ₄_sub_Q₂ hu)
    hp0r_eq := fun u hu => hp0r_eq u (hQ₄_sub_Q₂ hu)
    hp1r_eq := fun u hu => hp1r_eq u (hQ₄_sub_Q₂ hu)
    hp3z_eq := fun u hu => hp3z_eq u (hQ₄_sub_Q₂ hu)
    hp3r_eq := hp3r_eq
    hfac := hfac
  }⟩

/-- **Nondegeneracy of the factored Killing Gram matrix at an open axis point (`det B_uv(0, 0) < 0`)**
via `schur_shift_closed` and linear transport ODE integration (`exists_localFlow`). -/
private theorem openAxis_detB_neg {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {p₀ : S.M} {v : ℤ × ℤ} {oc : OpenAxisBochnerChart S p₀ v}
    (d : OpenAxisFactorData oc) :
    (d.B_uv (0, 0)).det < 0 := by
  have hδ : 0 < oc.δ := oc.δ_pos
  have hδ₄ : 0 < oc.δ / 4 := by positivity
  let Q₄ : Set Plane := openAxisQ4 oc
  have hQ₄_open : IsOpen Q₄ := isOpen_Ioo.prod isOpen_Ioo
  have h0Q₄ : (0, 0) ∈ Q₄ := ⟨⟨by linarith, hδ₄⟩, ⟨by linarith, hδ₄⟩⟩
  let Δ : Plane → ℝ := fun u => (d.B_uv u).det
  have hΔ_sm : ContDiffOn ℝ ∞ Δ Q₄ := d.hBdet_sm
  have hMuv_sq := openAxisMuv_det_sq oc
  have hMuv_ne := openAxisMuv_det_ne oc
  have hΔ_neg_off : ∀ u ∈ Q₄, u.1 ≠ 0 → Δ u < 0 := by
    intro u hu hu1
    have hr : |u.1| < oc.δ := by have := abs_lt.mpr hu.1; linarith [abs_nonneg u.1]
    have hz : |u.2| < oc.δ := by have := abs_lt.mpr hu.2; linarith [abs_nonneg u.2]
    have hreg : openAxisSigma oc u ∈ regularExterior S :=
      (oc.map_regular_iff (u.1, 0, u.2)
        (by rw [zero_pow two_ne_zero, add_zero, ← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg u.1, hδ]) hr)
        hz).mpr (Or.inl hu1)
    have hdet_eq := congrArg Matrix.det (d.hfac u hu).1
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_mul] at hdet_eq
    have h1 : (openAxisMuv oc).det * (S.killingGram (openAxisSigma oc u)).det * (openAxisMuv oc).det =
        (S.killingGram (openAxisSigma oc u)).det := by
      calc (openAxisMuv oc).det * (S.killingGram (openAxisSigma oc u)).det * (openAxisMuv oc).det
          = ((openAxisMuv oc).det ^ 2) * (S.killingGram (openAxisSigma oc u)).det := by ring
        _ = (S.killingGram (openAxisSigma oc u)).det := by rw [hMuv_sq, one_mul]
    rw [h1] at hdet_eq
    change (S.killingGram (openAxisSigma oc u)).det = Δ u * u.1 ^ 2 at hdet_eq
    have hG_neg : (S.killingGram (openAxisSigma oc u)).det < 0 := killingGram_det_neg_of_regular S hreg
    nlinarith [hdet_eq, hG_neg, sq_pos_of_ne_zero hu1]
  have hΔ_le0 : Δ (0, 0) ≤ 0 := by
    have hcont : ContinuousAt (fun r : ℝ => Δ (r, 0)) 0 :=
      ContinuousAt.comp (f := fun r : ℝ => (r, (0 : ℝ)))
        (hΔ_sm.contDiffAt (hQ₄_open.mem_nhds h0Q₄)).continuousAt
        (continuous_id.prodMk continuous_const).continuousAt
    exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ₄) fun r hr =>
        (hΔ_neg_off (r, 0) ⟨⟨by linarith [hr.1, hδ₄], hr.2⟩, ⟨by linarith, hδ₄⟩⟩ hr.1.ne').le)
  refine lt_of_le_of_ne hΔ_le0 ?_
  intro hΔ0
  change Δ (0, 0) = 0 at hΔ0
  have hH2_det0 : openAxisG5 oc (0, 0) 0 0 * openAxisG5 oc (0, 0) 1 1 -
      openAxisG5 oc (0, 0) 0 1 * openAxisG5 oc (0, 0) 1 0 = 0 := by
    have hdet0 : Δ (0, 0) =
        (openAxisG5 oc (0, 0) 0 0 * openAxisG5 oc (0, 0) 1 1 -
         openAxisG5 oc (0, 0) 0 1 * openAxisG5 oc (0, 0) 1 0) * openAxisG5 oc (0, 0) 3 3 := by
      simp [Δ, OpenAxisFactorData.B_uv, Matrix.det_fin_three]; ring
    rw [hdet0] at hΔ0
    exact (mul_eq_zero.mp hΔ0).resolve_right d.hg5_33_pos.ne'
  -- Explicit row 0 of `adjugate (B_uvᵀ)`
  let c00 : Plane → ℝ := fun u => d.B_uv u 1 1 * d.B_uv u 2 2 - d.B_uv u 2 1 * d.B_uv u 1 2
  let c01 : Plane → ℝ := fun u => -(d.B_uv u 1 0 * d.B_uv u 2 2 - d.B_uv u 2 0 * d.B_uv u 1 2)
  let c02 : Plane → ℝ := fun u => d.B_uv u 1 0 * d.B_uv u 2 1 - d.B_uv u 2 0 * d.B_uv u 1 1
  let c0 : Plane → Fin 3 → ℝ := fun u => ![c00 u, c01 u, c02 u]
  have hc00_sm : ContDiffOn ℝ ∞ c00 Q₄ :=
    ((d.hB_sm 1 1).mul (d.hB_sm 2 2)).sub ((d.hB_sm 2 1).mul (d.hB_sm 1 2))
  have hc01_sm : ContDiffOn ℝ ∞ c01 Q₄ :=
    (((d.hB_sm 1 0).mul (d.hB_sm 2 2)).sub ((d.hB_sm 2 0).mul (d.hB_sm 1 2))).neg
  have hc02_sm : ContDiffOn ℝ ∞ c02 Q₄ :=
    ((d.hB_sm 1 0).mul (d.hB_sm 2 1)).sub ((d.hB_sm 2 0).mul (d.hB_sm 1 1))
  have hc0_mul : ∀ (u : Plane) (j : Fin 3),
      ∑ k : Fin 3, c0 u k * d.B_uv u j k = if j = 0 then Δ u else 0 := fun u j => by
    fin_cases j <;> simp [c0, c00, c01, c02, Δ, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring
  let N_z : Plane → ℝ := fun u =>
    c00 u * openAxisG5 oc u 0 4 + c01 u * openAxisG5 oc u 1 4 + c02 u * d.p3z u
  let N_r : Plane → ℝ := fun u =>
    c00 u * d.p0r u + c01 u * d.p1r u + c02 u * d.p3r u
  have hNz_sm : ContDiffOn ℝ ∞ N_z Q₄ :=
    ((hc00_sm.mul (d.hg5_sm 0 4)).add (hc01_sm.mul (d.hg5_sm 1 4))).add (hc02_sm.mul d.hp3z_sm)
  have hNr_sm : ContDiffOn ℝ ∞ N_r Q₄ :=
    ((hc00_sm.mul d.hp0r_sm).add (hc01_sm.mul d.hp1r_sm)).add (hc02_sm.mul d.hp3r_sm)
  have hNz0_ne : N_z (0, 0) ≠ 0 := by
    have hval : N_z (0, 0) = openAxisG5 oc (0, 0) 3 3 *
        (openAxisG5 oc (0, 0) 1 1 * openAxisG5 oc (0, 0) 0 4 -
         openAxisG5 oc (0, 0) 1 0 * openAxisG5 oc (0, 0) 1 4) := by
      simp [N_z, c00, c01, c02, OpenAxisFactorData.B_uv]; ring
    rw [hval]
    refine mul_ne_zero d.hg5_33_pos.ne' ?_
    intro h0
    let w : Coord5 := ![openAxisG5 oc (0, 0) 1 1, -openAxisG5 oc (0, 0) 0 1, 0, 0, 0]
    have hmul : openAxisG5 oc (0, 0) *ᵥ w = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, Pi.zero_apply]
      fin_cases i
      · change openAxisG5 oc (0, 0) 0 0 * openAxisG5 oc (0, 0) 1 1 +
          openAxisG5 oc (0, 0) 0 1 * -openAxisG5 oc (0, 0) 0 1 = 0
        have hsym := d.hg5_symm (0, 0) 1 0
        rw [hsym] at hH2_det0; linarith [hH2_det0]
      · change openAxisG5 oc (0, 0) 1 0 * openAxisG5 oc (0, 0) 1 1 +
          openAxisG5 oc (0, 0) 1 1 * -openAxisG5 oc (0, 0) 0 1 = 0
        rw [← d.hg5_symm (0, 0) 0 1]; ring
      · change openAxisG5 oc (0, 0) 2 0 * openAxisG5 oc (0, 0) 1 1 +
          openAxisG5 oc (0, 0) 2 1 * -openAxisG5 oc (0, 0) 0 1 = 0
        rw [d.hg5_odd0 2 0 (by norm_num [openAxisSgn]), d.hg5_odd0 2 1 (by norm_num [openAxisSgn])]; ring
      · change openAxisG5 oc (0, 0) 3 0 * openAxisG5 oc (0, 0) 1 1 +
          openAxisG5 oc (0, 0) 3 1 * -openAxisG5 oc (0, 0) 0 1 = 0
        rw [d.hg5_odd0 3 0 (by norm_num [openAxisSgn]), d.hg5_odd0 3 1 (by norm_num [openAxisSgn])]; ring
      · change openAxisG5 oc (0, 0) 4 0 * openAxisG5 oc (0, 0) 1 1 +
          openAxisG5 oc (0, 0) 4 1 * -openAxisG5 oc (0, 0) 0 1 = 0
        rw [d.hg5_symm (0, 0) 4 0, d.hg5_symm (0, 0) 4 1, d.hg5_symm (0, 0) 0 1]; linarith [h0]
    have hw0 := d.hg5_nondeg0 w hmul
    have := congrFun hw0 0
    simp only [w, Matrix.cons_val_zero, Pi.zero_apply] at this
    linarith [d.hg5_11_pos]
  -- On `Vpos = (0, δ/4) × (-δ/4, δ/4)`, prove the transport PDE from `schur_shift_closed`
  let Vpos : Set Plane := Ioo 0 (oc.δ / 4) ×ˢ Ioo (-(oc.δ / 4)) (oc.δ / 4)
  have hVpos_open : IsOpen Vpos := isOpen_Ioo.prod isOpen_Ioo
  have hVpos_sub : Vpos ⊆ Q₄ := fun u hu => ⟨⟨by linarith [hu.1.1, hδ₄], hu.1.2⟩, hu.2⟩
  let g_mix : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun u => Matrix.of fun k a =>
    S.g.form (openAxisSigma oc u) (killingVec S k (openAxisSigma oc u))
      (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis a))
  have hσ_sm_V : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (openAxisSigma oc) Vpos :=
    oc.map_smooth.comp ((contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contMDiff.contMDiffOn)
      (fun u hu => by
        have hu₄ := hVpos_sub hu
        refine ⟨?_, by have := abs_lt.mpr hu₄.2; linarith [abs_nonneg u.2]⟩
        change u.1 ^ 2 + 0 ^ 2 < oc.δ ^ 2
        rw [zero_pow two_ne_zero, add_zero, ← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg u.1, hδ]) (by have := abs_lt.mpr hu₄.1; linarith [abs_nonneg u.1]))
  have hσ_reg_V : ∀ u ∈ Vpos, openAxisSigma oc u ∈ regularExterior S := fun u hu => by
    have hu₄ := hVpos_sub hu
    have hr : |u.1| < oc.δ := by have := abs_lt.mpr hu₄.1; linarith [abs_nonneg u.1]
    have hz : |u.2| < oc.δ := by have := abs_lt.mpr hu₄.2; linarith [abs_nonneg u.2]
    exact (oc.map_regular_iff (u.1, 0, u.2)
      (by rw [zero_pow two_ne_zero, add_zero, ← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg u.1, hδ]) hr)
      hz).mpr (Or.inl hu.1.1.ne')
  have hshift_eq : ∀ u ∈ Vpos,
      ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix u)) 0 1 = N_z u / Δ u ∧
      ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix u)) 0 0 = u.1 * N_r u / Δ u := by
    intro u hu
    have hu₄ := hVpos_sub hu
    have hΔu : Δ u ≠ 0 := (hΔ_neg_off u hu₄ hu.1.1.ne').ne
    have hGu : (S.killingGram (openAxisSigma oc u)).det ≠ 0 :=
      (killingGram_det_neg_of_regular S (hσ_reg_V u hu)).ne
    let X : Matrix (Fin 3) (Fin 2) ℝ := (openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix u)
    have hGX : (openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc u) * openAxisMuv oc * X =
        (openAxisMuv oc)ᵀ * g_mix u := by
      simp only [X, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (openAxisMuv oc) (openAxisMuv oc)⁻¹,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMuv_ne), Matrix.one_mul,
        ← Matrix.mul_assoc (S.killingGram (openAxisSigma oc u)),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGu), Matrix.one_mul]
    have hG_symm : ((openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc u) * openAxisMuv oc)ᵀ =
        (openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc u) * openAxisMuv oc := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, killingGram_symm, Matrix.mul_assoc]
    have hG_left : (openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc u) * openAxisMuv oc =
        Matrix.diagonal ![1, 1, u.1 ^ 2] * (d.B_uv u)ᵀ := by
      rw [← hG_symm, (d.hfac u hu₄).1, Matrix.transpose_mul, Matrix.diagonal_transpose]; rfl
    rw [hG_left, (d.hfac u hu₄).2, Matrix.mul_assoc] at hGX
    have hBX : (d.B_uv u)ᵀ * X = d.P_tilde u := by
      ext k a
      have hka := congrFun (congrFun hGX k) a
      simp only [Matrix.diagonal_mul] at hka
      fin_cases k
      · simpa [OpenAxisFactorData.P_tilde] using hka
      · simpa [OpenAxisFactorData.P_tilde] using hka
      · exact mul_left_cancel₀ (pow_ne_zero 2 hu.1.1.ne') (by simpa [OpenAxisFactorData.P_tilde] using hka)
    have hrow : ∀ a : Fin 2, Δ u * X 0 a = ∑ k : Fin 3, c0 u k * d.P_tilde u k a := fun a => by
      have h1 : ∑ k : Fin 3, c0 u k * d.P_tilde u k a =
          ∑ k : Fin 3, c0 u k * ∑ j : Fin 3, d.B_uv u j k * X j a :=
        Finset.sum_congr rfl fun k _ => by rw [← hBX]; simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [h1]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have h2 : ∑ j : Fin 3, ∑ k : Fin 3, c0 u k * (d.B_uv u j k * X j a) =
          ∑ j : Fin 3, (∑ k : Fin 3, c0 u k * d.B_uv u j k) * X j a :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [h2]; simp_rw [hc0_mul u]; simp
    constructor
    · have h1 := hrow 1
      have hrhs : ∑ k : Fin 3, c0 u k * d.P_tilde u k 1 = N_z u := by
        simp [c0, OpenAxisFactorData.P_tilde, N_z, Fin.sum_univ_three]
      rw [hrhs] at h1; exact eq_div_of_mul_eq hΔu (by linarith)
    · have h0 := hrow 0
      have hrhs : ∑ k : Fin 3, c0 u k * d.P_tilde u k 0 = u.1 * N_r u := by
        simp [c0, OpenAxisFactorData.P_tilde, N_r, Fin.sum_univ_three]; ring
      rw [hrhs] at h0; exact eq_div_of_mul_eq hΔu (by linarith)
  have hpde_V : ∀ u ∈ Vpos,
      N_z u * WeylMap.partialP 0 Δ u - u.1 * N_r u * WeylMap.partialP 1 Δ u =
        (WeylMap.partialP 0 N_z u - u.1 * WeylMap.partialP 1 N_r u) * Δ u := by
    intro u hu
    have hu₄ := hVpos_sub hu
    have hΔu : Δ u ≠ 0 := (hΔ_neg_off u hu₄ hu.1.1.ne').ne
    have hshift_sm : ∀ k : Fin 3, ∀ a : Fin 2,
        DifferentiableAt ℝ (fun w => ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w) k a) u := by
      intro k a
      have hgmix_sm : ∀ i b, ContDiffOn ℝ ∞ (fun w => g_mix w i b) Vpos := fun i b => by
        have hfn : EqOn (fun w => g_mix w i b)
            (fun w => ∑ j : Fin 3, (openAxisMuv oc)⁻¹ᵀ i j *
              ((Matrix.diagonal ![1, 1, w.1 ^ 2] * d.P_tilde w) j b)) Vpos := fun w hw => by
          have h1 := congrArg ((openAxisMuv oc)⁻¹ᵀ * ·) (d.hfac w (hVpos_sub hw)).2
          have hinv : (openAxisMuv oc)⁻¹ᵀ * (openAxisMuv oc)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMuv_ne),
              Matrix.transpose_one]
          rw [← Matrix.mul_assoc, hinv, Matrix.one_mul] at h1
          exact congrFun (congrFun h1 i) b
        refine ContDiffOn.congr (ContDiffOn.sum fun j _ => contDiffOn_const.mul ?_) hfn
        fin_cases j
        · simpa [Matrix.diagonal_mul] using (d.hP_sm 0 b).mono hVpos_sub
        · simpa [Matrix.diagonal_mul] using (d.hP_sm 1 b).mono hVpos_sub
        · simpa [Matrix.diagonal_mul] using (contDiffOn_fst.pow 2).mul ((d.hP_sm 2 b).mono hVpos_sub)
      have hGinv_sm : ∀ i j, ContDiffAt ℝ ∞ (fun w => (S.killingGram (openAxisSigma oc w))⁻¹ i j) u :=
        fun i j => TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
          (fun r s => (killingGram_comp_smooth S hσ_sm_V r s).contDiffAt (hVpos_open.mem_nhds hu))
          (killingGram_det_neg_of_regular S (hσ_reg_V u hu)).ne i j
      have hmul_fn : (fun w => ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w) k a) =
          fun w => ∑ j : Fin 3, (S.killingGram (openAxisSigma oc w))⁻¹ k j * g_mix w j a := by
        funext w; simp [Matrix.mul_apply]
      rw [hmul_fn]
      exact (ContDiffAt.sum fun j _ =>
        (hGinv_sm k j).mul ((hgmix_sm j a).contDiffAt (hVpos_open.mem_nhds hu))).differentiableAt (by simp)
    have hcl_lin :
        WeylMap.partialP 0 (fun w => ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w)) 0 1) u =
        WeylMap.partialP 1 (fun w => ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w)) 0 0) u := by
      have hsum_d : ∀ (dd : Fin 2) (a : Fin 2),
          WeylMap.partialP dd (fun w => ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w)) 0 a) u =
          ∑ k : Fin 3, (openAxisMuv oc)⁻¹ 0 k *
            WeylMap.partialP dd (fun w => ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w) k a) u := by
        intro dd a
        have hfn : (fun w => ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w)) 0 a) =
            fun w => ∑ k : Fin 3, (openAxisMuv oc)⁻¹ 0 k *
              ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w) k a := by
          funext w; simp [Matrix.mul_apply]
        rw [hfn]
        have hd : HasFDerivAt
            (fun w => ∑ k : Fin 3, (openAxisMuv oc)⁻¹ 0 k *
              ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w) k a)
            (∑ k : Fin 3, (openAxisMuv oc)⁻¹ 0 k •
              fderiv ℝ (fun w => ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w) k a) u) u :=
          HasFDerivAt.fun_sum fun k _ => (hshift_sm k a).hasFDerivAt.const_mul ((openAxisMuv oc)⁻¹ 0 k)
        unfold WeylMap.partialP
        rw [hd.fderiv]
        simp [smul_eq_mul]
      rw [hsum_d 0 1, hsum_d 1 0]
      exact Finset.sum_congr rfl fun k _ => by
        rw [schur_shift_closed S c1 hVpos_open hσ_sm_V hσ_reg_V hu k]
    have hev1 : (fun w => ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w)) 0 1) =ᶠ[𝓝 u]
        fun w => N_z w / Δ w :=
      Filter.eventually_of_mem (hVpos_open.mem_nhds hu) fun w hw => (hshift_eq w hw).1
    have hev0 : (fun w => ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc w))⁻¹ * g_mix w)) 0 0) =ᶠ[𝓝 u]
        fun w => w.1 * N_r w / Δ w :=
      Filter.eventually_of_mem (hVpos_open.mem_nhds hu) fun w hw => (hshift_eq w hw).2
    have hcl_div : WeylMap.partialP 0 (fun w => N_z w / Δ w) u =
        WeylMap.partialP 1 (fun w => w.1 * N_r w / Δ w) u := by
      unfold WeylMap.partialP at hcl_lin ⊢
      rw [← hev1.fderiv_eq, ← hev0.fderiv_eq]; exact hcl_lin
    have hNz_d := (hNz_sm.contDiffAt (hQ₄_open.mem_nhds hu₄)).differentiableAt (by simp)
    have hNr_d := (hNr_sm.contDiffAt (hQ₄_open.mem_nhds hu₄)).differentiableAt (by simp)
    have hΔ_d := (hΔ_sm.contDiffAt (hQ₄_open.mem_nhds hu₄)).differentiableAt (by simp)
    have hlhs : WeylMap.partialP 0 (fun w => N_z w / Δ w) u =
        (WeylMap.partialP 0 N_z u * Δ u - N_z u * WeylMap.partialP 0 Δ u) / (Δ u) ^ 2 := by
      have hline : HasDerivAt (fun t : ℝ => (u.1 + t, u.2)) (dir 0) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_add u.1).prodMk (hasDerivAt_const (0 : ℝ) u.2)
      have h0 : (u.1 + (0 : ℝ), u.2) = u := by simp
      have hNz_1d := (h0.symm ▸ hNz_d.hasFDerivAt : HasFDerivAt N_z (fderiv ℝ N_z u) (u.1 + 0, u.2)).comp_hasDerivAt (0 : ℝ) hline
      have hΔ_1d := (h0.symm ▸ hΔ_d.hasFDerivAt : HasFDerivAt Δ (fderiv ℝ Δ u) (u.1 + 0, u.2)).comp_hasDerivAt (0 : ℝ) hline
      have hq_1d := hNz_1d.div hΔ_1d (by simpa [h0] using hΔu)
      have hq_d : DifferentiableAt ℝ (fun w => N_z w / Δ w) u :=
        ((hNz_sm.contDiffAt (hQ₄_open.mem_nhds hu₄)).div
          (hΔ_sm.contDiffAt (hQ₄_open.mem_nhds hu₄)) hΔu).differentiableAt (by simp)
      have hq_f := (h0.symm ▸ hq_d.hasFDerivAt :
        HasFDerivAt (fun w => N_z w / Δ w) (fderiv ℝ (fun w => N_z w / Δ w) u) (u.1 + 0, u.2)).comp_hasDerivAt (0 : ℝ) hline
      simpa [WeylMap.partialP, h0] using hq_f.unique hq_1d
    have hrhs : WeylMap.partialP 1 (fun w => w.1 * N_r w / Δ w) u =
        (u.1 * WeylMap.partialP 1 N_r u * Δ u - u.1 * N_r u * WeylMap.partialP 1 Δ u) / (Δ u) ^ 2 := by
      have hline : HasDerivAt (fun t : ℝ => (u.1, u.2 + t)) (dir 1) 0 :=
        (hasDerivAt_const (0 : ℝ) u.1).prodMk ((hasDerivAt_id' (0 : ℝ)).const_add u.2)
      have h0 : (u.1, u.2 + (0 : ℝ)) = u := by simp
      have hNr_1d := (h0.symm ▸ hNr_d.hasFDerivAt : HasFDerivAt N_r (fderiv ℝ N_r u) (u.1, u.2 + 0)).comp_hasDerivAt (0 : ℝ) hline
      have hΔ_1d := (h0.symm ▸ hΔ_d.hasFDerivAt : HasFDerivAt Δ (fderiv ℝ Δ u) (u.1, u.2 + 0)).comp_hasDerivAt (0 : ℝ) hline
      have hq_1d := (hNr_1d.const_mul u.1).div hΔ_1d (by simpa [h0] using hΔu)
      have hq_d : DifferentiableAt ℝ (fun w => w.1 * N_r w / Δ w) u :=
        ((contDiffAt_fst.mul (hNr_sm.contDiffAt (hQ₄_open.mem_nhds hu₄))).div
          (hΔ_sm.contDiffAt (hQ₄_open.mem_nhds hu₄)) hΔu).differentiableAt (by simp)
      have hq_f := (h0.symm ▸ hq_d.hasFDerivAt :
        HasFDerivAt (fun w => w.1 * N_r w / Δ w) (fderiv ℝ (fun w => w.1 * N_r w / Δ w) u) (u.1, u.2 + 0)).comp_hasDerivAt (0 : ℝ) hline
      have heq := hq_f.unique hq_1d
      change WeylMap.partialP 1 (fun w => w.1 * N_r w / Δ w) u =
        (u.1 * WeylMap.partialP 1 N_r u * Δ u - u.1 * N_r u * WeylMap.partialP 1 Δ u) / (Δ u) ^ 2
      simp only [Function.comp_apply, add_zero] at heq
      simpa [WeylMap.partialP] using heq
    rw [hlhs, hrhs] at hcl_div
    have hsq : (Δ u) ^ 2 ≠ 0 := pow_ne_zero 2 hΔu
    have hmul := congrArg (· * (Δ u) ^ 2) hcl_div
    rw [div_mul_cancel₀ _ hsq, div_mul_cancel₀ _ hsq] at hmul
    linarith [hmul]
  -- Solve `z'(r) = -(r * N_r) / N_z`, `z(0) = 0` and integrate the linear transport ODE
  have hNz_cont : ContinuousAt N_z (0, 0) := (hNz_sm.contDiffAt (hQ₄_open.mem_nhds h0Q₄)).continuousAt
  obtain ⟨δ_ode, hδode_pos, hδode⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hQ₄_open.mem_nhds h0Q₄) (hNz_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hNz0_ne)))
  let U_ode : Set Plane := ball (0, 0) δ_ode
  have hUode_open : IsOpen U_ode := isOpen_ball
  have hUode_sub : U_ode ⊆ Q₄ := fun u hu => (hδode hu).1
  have hNz_ne_ode : ∀ u ∈ U_ode, N_z u ≠ 0 := fun u hu => (hδode hu).2
  let a_ode : Plane → ℝ := fun u => -(u.1 * N_r u) / N_z u
  let b_ode : Plane → ℝ := fun u => (WeylMap.partialP 0 N_z u - u.1 * WeylMap.partialP 1 N_r u) / N_z u
  have ha_sm : ContDiffOn ℝ ∞ a_ode U_ode :=
    ((contDiffOn_fst.mul (hNr_sm.mono hUode_sub)).neg).div (hNz_sm.mono hUode_sub) hNz_ne_ode
  have hP0Nz_sm : ContDiffOn ℝ ∞ (WeylMap.partialP 0 N_z) Q₄ := fun u hu =>
    (((hNz_sm.contDiffAt (hQ₄_open.mem_nhds hu)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hP1Nr_sm : ContDiffOn ℝ ∞ (WeylMap.partialP 1 N_r) Q₄ := fun u hu =>
    (((hNr_sm.contDiffAt (hQ₄_open.mem_nhds hu)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hb_sm : ContDiffOn ℝ ∞ b_ode U_ode :=
    ((hP0Nz_sm.mono hUode_sub).sub (contDiffOn_fst.mul (hP1Nr_sm.mono hUode_sub))).div
      (hNz_sm.mono hUode_sub) hNz_ne_ode
  let v_ode : ℝ × ℝ × ℝ → ℝ := fun q => a_ode (q.1, q.2.1)
  let U_vf : Set (ℝ × ℝ × ℝ) := {q | (q.1, q.2.1) ∈ U_ode}
  have hUvf_open : IsOpen U_vf :=
    hUode_open.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hvf_sm : ContDiffOn ℝ 1 v_ode U_vf :=
    (ha_sm.of_le (by simp)).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn (fun _ h => h)
  have h0_vf : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ U_vf := Metric.mem_ball_self hδode_pos
  obtain ⟨Φ, _, _, _⟩ := TruthMines.Core.Analysis.ODE.exists_localFlow hUvf_open hvf_sm h0_vf
  let zc : ℝ → ℝ := fun r => Φ.flow r 0 0 0
  have hr_rad : 0 < Φ.timeRadius := Φ.timeRadius_pos
  have hzc_0 : zc 0 = 0 :=
    Φ.flow_init ⟨by linarith, by linarith⟩ (Metric.mem_ball_self Φ.xRadius_pos) (Metric.mem_ball_self Φ.pRadius_pos)
  have hzc_mem : ∀ r ∈ Ioo (-Φ.timeRadius) Φ.timeRadius, (r, zc r) ∈ U_ode := fun r hr =>
    Φ.mem_domain (by simpa using hr) ⟨by linarith, by linarith⟩
      (Metric.mem_ball_self Φ.xRadius_pos) (Metric.mem_ball_self Φ.pRadius_pos)
  have hzc_deriv : ∀ r ∈ Ioo (-Φ.timeRadius) Φ.timeRadius, HasDerivAt zc (a_ode (r, zc r)) r :=
    fun r hr => Φ.hasDerivAt_flow (by simpa using hr) ⟨by linarith, by linarith⟩
      (Metric.mem_ball_self Φ.xRadius_pos) (Metric.mem_ball_self Φ.pRadius_pos)
  have hzc_cont : ContinuousOn zc (Ioo (-Φ.timeRadius) Φ.timeRadius) :=
    fun r hr => (hzc_deriv r hr).continuousAt.continuousWithinAt
  let r_end : ℝ := Φ.timeRadius / 2
  have hrend_pos : 0 < r_end := half_pos hr_rad
  let g_b : ℝ → ℝ := fun t => b_ode (t, zc t)
  have hgb_cont : ContinuousOn g_b (Ioo (-Φ.timeRadius) Φ.timeRadius) :=
    hb_sm.continuousOn.comp (continuousOn_id.prodMk hzc_cont) hzc_mem
  let ψ : ℝ → ℝ := fun r => Real.exp (-(∫ t in (0 : ℝ)..r, g_b t)) * Δ (r, zc r)
  have hψ_cont : ContinuousOn ψ (Icc 0 r_end) := by
    have hsub : Icc 0 r_end ⊆ Ioo (-Φ.timeRadius) Φ.timeRadius := fun r hr => by
      dsimp only [r_end] at hr
      exact ⟨by linarith [hr.1, hr_rad], by linarith [hr.2, hr_rad]⟩
    have hint_cont : ContinuousOn (fun r => ∫ t in (0 : ℝ)..r, g_b t) (Icc 0 r_end) := by
      intro r hr
      have hI_mem := hsub hr
      have hgb_at : ContinuousAt g_b r := hgb_cont.continuousAt (isOpen_Ioo.mem_nhds hI_mem)
      have h_int : IntervalIntegrable g_b volume 0 r :=
        (hgb_cont.mono fun t ht => by
          rw [Set.uIcc_of_le hr.1] at ht; dsimp only [r_end] at hr
          exact ⟨by linarith [ht.1, hr_rad], by linarith [ht.2, hr.2, hr_rad]⟩).intervalIntegrable
      exact (intervalIntegral.integral_hasDerivAt_right h_int
        ⟨Ioo (-Φ.timeRadius) Φ.timeRadius, isOpen_Ioo.mem_nhds hI_mem,
          hgb_cont.aestronglyMeasurable measurableSet_Ioo⟩ hgb_at).continuousAt.continuousWithinAt
    have hΔ_cont : ContinuousOn (fun r => Δ (r, zc r)) (Icc 0 r_end) :=
      (hΔ_sm.continuousOn.comp (continuousOn_id.prodMk hzc_cont) (fun r hr => hUode_sub (hzc_mem r hr))).mono hsub
    exact (Real.continuous_exp.comp_continuousOn hint_cont.neg).mul hΔ_cont
  have hψ_deriv0 : ∀ r ∈ Ioo 0 r_end, HasDerivAt ψ 0 r := by
    intro r hr
    have hrI : r ∈ Ioo (-Φ.timeRadius) Φ.timeRadius := by
      dsimp only [r_end] at hr
      exact ⟨by linarith [hr.1, hr_rad], by linarith [hr.2, hr_rad]⟩
    have hmem_ode := hzc_mem r hrI
    have hmem_Q₄ := hUode_sub hmem_ode
    have hmem_Vpos : (r, zc r) ∈ Vpos := ⟨⟨hr.1, hmem_Q₄.1.2⟩, hmem_Q₄.2⟩
    have hgb_at : ContinuousAt g_b r := hgb_cont.continuousAt (isOpen_Ioo.mem_nhds hrI)
    have hint_d : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, g_b t) (g_b r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hgb_cont.mono fun t ht => by
          rw [Set.uIcc_of_le hr.1.le] at ht; dsimp only [r_end] at hr
          exact ⟨by linarith [ht.1, hr_rad], by linarith [ht.2, hr.2, hr_rad]⟩).intervalIntegrable)
        ⟨Ioo (-Φ.timeRadius) Φ.timeRadius, isOpen_Ioo.mem_nhds hrI,
          hgb_cont.aestronglyMeasurable measurableSet_Ioo⟩ hgb_at
    have hexp_d : HasDerivAt (fun s => Real.exp (-(∫ t in (0 : ℝ)..s, g_b t)))
        (Real.exp (-(∫ t in (0 : ℝ)..r, g_b t)) * (-g_b r)) r := (hint_d.neg).exp
    have hΔ_fd : HasFDerivAt Δ (fderiv ℝ Δ (r, zc r)) ((fun s => (s, zc s)) r) :=
      ((hΔ_sm.contDiffAt (hQ₄_open.mem_nhds hmem_Q₄)).differentiableAt (by simp)).hasFDerivAt
    have hpair_d : HasDerivAt (fun s : ℝ => (s, zc s)) (1, a_ode (r, zc r)) r :=
      (hasDerivAt_id' r).prodMk (hzc_deriv r hrI)
    have hΔc_d := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, zc s)) r hΔ_fd hpair_d
    change HasDerivAt (fun s => Δ (s, zc s)) (fderiv ℝ Δ (r, zc r) (1, a_ode (r, zc r))) r at hΔc_d
    have hΔc_val : fderiv ℝ Δ (r, zc r) (1, a_ode (r, zc r)) = g_b r * Δ (r, zc r) := by
      rw [Bridges.fderiv_apply_plane, one_mul]
      have hp := hpde_V (r, zc r) hmem_Vpos
      have hNz_ne := hNz_ne_ode (r, zc r) hmem_ode
      dsimp only [a_ode, b_ode, g_b]
      field_simp [hNz_ne]
      linarith [hp]
    rw [hΔc_val] at hΔc_d
    convert hexp_d.mul hΔc_d using 1; ring
  have hψ_eq : ψ r_end = ψ 0 := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope ψ (fun _ => 0) hrend_pos hψ_cont
      (fun r hr => hψ_deriv0 r hr)
    have h1 := (div_eq_zero_iff.mp hc.symm).resolve_right (by linarith [hrend_pos])
    linarith [h1]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hzc_0, hΔ0]
  rw [hψ0] at hψ_eq
  have hΔ_end0 : Δ (r_end, zc r_end) = 0 :=
    (mul_eq_zero.mp hψ_eq).resolve_left (Real.exp_ne_zero _)
  have hmem_end : (r_end, zc r_end) ∈ Q₄ :=
    hUode_sub (hzc_mem r_end ⟨by dsimp only [r_end]; linarith, by dsimp only [r_end]; linarith⟩)
  linarith [hΔ_neg_off (r_end, zc r_end) hmem_end hrend_pos.ne', hΔ_end0]

/-! ## 4. Smooth Schur Metric and `y_ext` on a Symmetric Square Around `(0, 0)` -/

/-- Construct the smooth positive-definite Schur metric `q` and odd area function `y_ext`
on a symmetric square `(-a₁, a₁)² ⊆ openAxisQ4 oc`. -/
private theorem openAxis_schur_metric {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {p₀ : S.M} {v : ℤ × ℤ} {oc : OpenAxisBochnerChart S p₀ v}
    (d : OpenAxisFactorData oc) (hdetB0_neg : (d.B_uv (0, 0)).det < 0) :
    ∃ (a₁ : ℝ) (q : Plane → WeylMap.BaseMat) (y_ext : Plane → ℝ),
      0 < a₁ ∧
      Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁ ⊆ openAxisQ4 oc ∧
      (∀ u ∈ Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁, (d.B_uv u).det < 0) ∧
      (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => q u i j) (Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁)) ∧
      (∀ u ∈ Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁, WeylMap.IsPosDef2 (q u)) ∧
      (∀ u ∈ Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁,
        q (-u.1, u.2) 0 0 = q u 0 0 ∧ q (-u.1, u.2) 1 1 = q u 1 1 ∧ q (-u.1, u.2) 0 1 = -q u 0 1) ∧
      (∀ u ∈ Ioo 0 a₁ ×ˢ Ioo (-a₁) a₁,
        q u =
          (Matrix.of fun r s =>
            S.g.form (openAxisSigma oc u)
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis s))) -
          (Matrix.of fun i r =>
            S.g.form (openAxisSigma oc u) (killingVec S i (openAxisSigma oc u))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r)))ᵀ *
            (S.killingGram (openAxisSigma oc u))⁻¹ *
            (Matrix.of fun i r =>
              S.g.form (openAxisSigma oc u) (killingVec S i (openAxisSigma oc u))
                (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r)))) ∧
      ContDiffOn ℝ ∞ y_ext (Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁) ∧
      (∀ u ∈ Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁, y_ext (-u.1, u.2) = -y_ext u) ∧
      (∀ u ∈ Ioo 0 a₁ ×ˢ Ioo (-a₁) a₁, y_ext u = yB S c1 (c1.proj (openAxisSigma oc u))) ∧
      0 < WeylMap.partialP 0 y_ext (0, 0) ∧
      y_ext (0, 0) = 0 := by
  have hδ : 0 < oc.δ := oc.δ_pos
  have hδ₄ : 0 < oc.δ / 4 := by positivity
  let Q₄ : Set Plane := openAxisQ4 oc
  have hQ₄_open : IsOpen Q₄ := isOpen_Ioo.prod isOpen_Ioo
  have h0Q₄ : (0, 0) ∈ Q₄ := ⟨⟨by linarith, hδ₄⟩, ⟨by linarith, hδ₄⟩⟩
  have hMuv_sq := openAxisMuv_det_sq oc
  have hMuv_ne := openAxisMuv_det_ne oc
  -- Shrink to `Q_B = (-a₀, a₀)² ⊆ Q₄` where `det B_uv < 0`
  have hdetB_cont : ContinuousAt (fun u => (d.B_uv u).det) (0, 0) :=
    (d.hBdet_sm.contDiffAt (hQ₄_open.mem_nhds h0Q₄)).continuousAt
  obtain ⟨a₀, ha₀_pos, ha₀_ball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hQ₄_open.mem_nhds h0Q₄) (hdetB_cont.preimage_mem_nhds (Iio_mem_nhds hdetB0_neg)))
  let Q_B : Set Plane := Ioo (-a₀) a₀ ×ˢ Ioo (-a₀) a₀
  have hQB_open : IsOpen Q_B := isOpen_Ioo.prod isOpen_Ioo
  have hQB_sub_ball : Q_B ⊆ ball (0, 0) a₀ := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using abs_lt.mpr hu.1, by simpa [Real.dist_eq] using abs_lt.mpr hu.2⟩
  have hQB_sub_Q₄ : Q_B ⊆ Q₄ := fun u hu => (ha₀_ball (hQB_sub_ball hu)).1
  have hdetB_neg : ∀ u ∈ Q_B, (d.B_uv u).det < 0 := fun u hu => (ha₀_ball (hQB_sub_ball hu)).2
  have h0QB : (0, 0) ∈ Q_B := ⟨⟨by linarith, ha₀_pos⟩, ⟨by linarith, ha₀_pos⟩⟩
  let g_base : Plane → WeylMap.BaseMat := fun u =>
    !![openAxisG5 oc u 2 2, openAxisG5 oc u 2 4; openAxisG5 oc u 4 2, openAxisG5 oc u 4 4]
  let P_uv : Plane → Matrix (Fin 3) (Fin 2) ℝ := fun u =>
    Matrix.diagonal ![1, 1, u.1 ^ 2] * d.P_tilde u
  let q : Plane → WeylMap.BaseMat := fun u =>
    g_base u - (P_uv u)ᵀ * ((d.B_uv u)ᵀ)⁻¹ * d.P_tilde u
  have hq_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => q u i j) Q_B := by
    have hgb_sm : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun u => g_base u i j) Q_B := fun i j => by
      fin_cases i <;> fin_cases j <;> simp only [g_base, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      · exact (d.hg5_sm 2 2).mono hQB_sub_Q₄
      · exact (d.hg5_sm 2 4).mono hQB_sub_Q₄
      · exact (d.hg5_sm 4 2).mono hQB_sub_Q₄
      · exact (d.hg5_sm 4 4).mono hQB_sub_Q₄
    have hPuv_sm : ∀ k : Fin 3, ∀ a : Fin 2, ContDiffOn ℝ ∞ (fun u => P_uv u k a) Q_B := fun k a => by
      fin_cases k
      · simpa [P_uv, Matrix.diagonal_mul] using (d.hP_sm 0 a).mono hQB_sub_Q₄
      · simpa [P_uv, Matrix.diagonal_mul] using (d.hP_sm 1 a).mono hQB_sub_Q₄
      · simpa [P_uv, Matrix.diagonal_mul] using (contDiffOn_fst.pow 2).mul ((d.hP_sm 2 a).mono hQB_sub_Q₄)
    have hBTinv_sm : ∀ k l : Fin 3, ContDiffOn ℝ ∞ (fun u => ((d.B_uv u)ᵀ)⁻¹ k l) Q_B := fun k l u hu =>
      (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
        (fun r s => ((d.hB_sm s r).mono hQB_sub_Q₄).contDiffAt (hQB_open.mem_nhds hu))
        (by change ((d.B_uv u)ᵀ).det ≠ 0; rw [Matrix.det_transpose]; exact (hdetB_neg u hu).ne) k l).contDiffWithinAt
    intro i j
    have hfn : (fun u => q u i j) = fun u => g_base u i j -
        ∑ l : Fin 3, (∑ k : Fin 3, P_uv u k i * ((d.B_uv u)ᵀ)⁻¹ k l) * d.P_tilde u l j := by
      funext u; simp [q, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfn]
    exact (hgb_sm i j).sub (ContDiffOn.sum fun l _ =>
      (ContDiffOn.sum fun k _ => (hPuv_sm k i).mul (hBTinv_sm k l)).mul ((d.hP_sm l j).mono hQB_sub_Q₄))
  -- Exact match of `q` with the Schur complement on `Q_B ∩ {u.1 ≠ 0}`
  have hq_schur_off : ∀ u ∈ Q_B, u.1 ≠ 0 →
      q u =
        (Matrix.of fun r s =>
          S.g.form (openAxisSigma oc u)
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis s))) -
        (Matrix.of fun i r =>
          S.g.form (openAxisSigma oc u) (killingVec S i (openAxisSigma oc u))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r)))ᵀ *
          (S.killingGram (openAxisSigma oc u))⁻¹ *
          (Matrix.of fun i r =>
            S.g.form (openAxisSigma oc u) (killingVec S i (openAxisSigma oc u))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r))) := by
    intro u hu hu1
    have hu₄ := hQB_sub_Q₄ hu
    have hr : |u.1| < oc.δ := by have := abs_lt.mpr hu₄.1; linarith [abs_nonneg u.1]
    have hz : |u.2| < oc.δ := by have := abs_lt.mpr hu₄.2; linarith [abs_nonneg u.2]
    obtain ⟨hFx, _, _, he2, he4, _⟩ := openAxisF5_slice_derivs oc hr hz
    have htr_g : ∀ (pt : S.M) (_ : pt = openAxisSigma oc u) (v₁ v₂ : Coord5),
        S.g.form pt v₁ v₂ = S.g.form (openAxisSigma oc u) v₁ v₂ := by rintro _ rfl _ _; rfl
    have hgb_eq : g_base u = Matrix.of fun r s =>
        S.g.form (openAxisSigma oc u)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis s)) := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [g_base, openAxisG5, ← he2, ← he4, htr_g _ hFx]
    let g_mix_u : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i r =>
      S.g.form (openAxisSigma oc u) (killingVec S i (openAxisSigma oc u))
        (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r))
    have hG_symm : ((openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc u) * openAxisMuv oc)ᵀ =
        (openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc u) * openAxisMuv oc := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, killingGram_symm, Matrix.mul_assoc]
    have hG_left : (openAxisMuv oc)ᵀ * S.killingGram (openAxisSigma oc u) * openAxisMuv oc =
        Matrix.diagonal ![1, 1, u.1 ^ 2] * (d.B_uv u)ᵀ := by
      rw [← hG_symm, (d.hfac u hu₄).1, Matrix.transpose_mul, Matrix.diagonal_transpose]; rfl
    have hPuv_eq : P_uv u = (openAxisMuv oc)ᵀ * g_mix_u := (d.hfac u hu₄).2.symm
    have hGu_det : (S.killingGram (openAxisSigma oc u)).det ≠ 0 := by
      have hd := congrArg Matrix.det (d.hfac u hu₄).1
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_mul] at hd
      intro h0; rw [h0, mul_zero, zero_mul] at hd
      exact mul_ne_zero (hdetB_neg u hu).ne (pow_ne_zero 2 hu1) hd.symm
    have hD_det : (Matrix.diagonal (![(1 : ℝ), 1, u.1 ^ 2])).det ≠ 0 := by
      simp [Matrix.det_diagonal, Fin.prod_univ_three, pow_ne_zero 2 hu1]
    have hBT_det : ((d.B_uv u)ᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact (hdetB_neg u hu).ne
    have hinv_eq : ((d.B_uv u)ᵀ)⁻¹ * d.P_tilde u =
        (openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix_u) := by
      have hmul_D : Matrix.diagonal ![1, 1, u.1 ^ 2] *
          ((d.B_uv u)ᵀ * ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix_u))) =
          Matrix.diagonal ![1, 1, u.1 ^ 2] * d.P_tilde u := by
        rw [← Matrix.mul_assoc, ← hG_left]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (openAxisMuv oc) (openAxisMuv oc)⁻¹,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMuv_ne), Matrix.one_mul,
          ← Matrix.mul_assoc (S.killingGram (openAxisSigma oc u)),
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hGu_det), Matrix.one_mul]
        exact (d.hfac u hu₄).2
      have h1 : (d.B_uv u)ᵀ * ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix_u)) =
          d.P_tilde u := by
        calc (d.B_uv u)ᵀ * ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix_u))
            = (Matrix.diagonal (![(1 : ℝ), 1, u.1 ^ 2]))⁻¹ *
                (Matrix.diagonal (![(1 : ℝ), 1, u.1 ^ 2]) *
                  ((d.B_uv u)ᵀ * ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix_u)))) := by
              rw [← Matrix.mul_assoc (Matrix.diagonal (![(1 : ℝ), 1, u.1 ^ 2]))⁻¹,
                Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD_det), Matrix.one_mul]
          _ = (Matrix.diagonal (![(1 : ℝ), 1, u.1 ^ 2]))⁻¹ *
                (Matrix.diagonal (![(1 : ℝ), 1, u.1 ^ 2]) * d.P_tilde u) := by rw [hmul_D]
          _ = d.P_tilde u := by
              rw [← Matrix.mul_assoc (Matrix.diagonal (![(1 : ℝ), 1, u.1 ^ 2]))⁻¹,
                Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD_det), Matrix.one_mul]
      calc ((d.B_uv u)ᵀ)⁻¹ * d.P_tilde u
          = ((d.B_uv u)ᵀ)⁻¹ * ((d.B_uv u)ᵀ *
              ((openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix_u))) := by rw [h1]
        _ = (openAxisMuv oc)⁻¹ * ((S.killingGram (openAxisSigma oc u))⁻¹ * g_mix_u) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBT_det),
              Matrix.one_mul]
    dsimp only [q]
    rw [Matrix.mul_assoc (P_uv u)ᵀ, hgb_eq, hPuv_eq, hinv_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (openAxisMuv oc) (openAxisMuv oc)⁻¹,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMuv_ne), Matrix.one_mul]
  -- Parity and symmetry of `q` on `Q_B`
  have hq_symm_par : ∀ u ∈ Q_B,
      q u 1 0 = q u 0 1 ∧
      q (-u.1, u.2) 0 0 = q u 0 0 ∧ q (-u.1, u.2) 1 1 = q u 1 1 ∧ q (-u.1, u.2) 0 1 = -q u 0 1 := by
    have hoff : ∀ u ∈ Q_B, u.1 ≠ 0 →
        q u 1 0 = q u 0 1 ∧
        q (-u.1, u.2) 0 0 = q u 0 0 ∧ q (-u.1, u.2) 1 1 = q u 1 1 ∧ q (-u.1, u.2) 0 1 = -q u 0 1 := by
      intro u hu hu1
      have hum : (-u.1, u.2) ∈ Q_B := ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩, hu.2⟩
      have hsch_p := hq_schur_off u hu hu1
      have hsch_m := hq_schur_off (-u.1, u.2) hum (neg_ne_zero.mpr hu1)
      have hsym_u : (q u)ᵀ = q u := by
        rw [hsch_p, Matrix.transpose_sub]
        congr 1
        · ext a b; simp [S.g.symmetric]
        · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
            killingGram_symm, Matrix.mul_assoc]
      have hθpi_all : ∀ w ∈ Q_B, S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (openAxisSigma oc w) =
          openAxisSigma oc (-w.1, w.2) := fun w hw => by
        have hw₄ := hQB_sub_Q₄ hw
        have hr : |w.1| < oc.δ := by have := abs_lt.mpr hw₄.1; linarith [abs_nonneg w.1]
        have hz : |w.2| < oc.δ := by have := abs_lt.mpr hw₄.2; linarith [abs_nonneg w.2]
        simpa [openAxisSigma, Real.cos_pi, Real.sin_pi] using oc.map_equivariant Real.pi (w.1, 0, w.2)
          (by rw [zero_pow two_ne_zero, add_zero, ← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg w.1, hδ]) hr) hz
      have hθpi := hθpi_all u hu
      have hG_eq : S.killingGram (openAxisSigma oc (-u.1, u.2)) = S.killingGram (openAxisSigma oc u) := by
        rw [← hθpi, killingGram_axial]
      have hev_σ : (fun w : Plane => S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (openAxisSigma oc w)) =ᶠ[𝓝 u]
          (fun w : Plane => openAxisSigma oc (-w.1, w.2)) :=
        Filter.eventually_of_mem (hQB_open.mem_nhds hu) hθpi_all
      have hσ_sm_QB : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (openAxisSigma oc) Q_B :=
        oc.map_smooth.comp ((contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contMDiff.contMDiffOn)
          (fun w hw => by
            have hw₄ := hQB_sub_Q₄ hw
            refine ⟨?_, by have := abs_lt.mpr hw₄.2; linarith [abs_nonneg w.2]⟩
            change w.1 ^ 2 + 0 ^ 2 < oc.δ ^ 2
            rw [zero_pow two_ne_zero, add_zero, ← sq_abs]
            exact sq_lt_sq' (by linarith [abs_nonneg w.1, hδ]) (by have := abs_lt.mpr hw₄.1; linarith [abs_nonneg w.1]))
      have hax_sm : ContMDiff 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞
          (S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi)) :=
        S.axial_smooth.comp ((contMDiff_const (c := ((v.1 : ℝ) * Real.pi, (v.2 : ℝ) * Real.pi))).prodMk
          (contMDiff_id (I := 𝓘(ℝ, Coord5))))
      have hpush_σ : ∀ a : Fin 2,
          mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi))
            (openAxisSigma oc u) (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis a)) =
          (if a = 0 then (-1 : ℝ) else 1) •
            mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) (-u.1, u.2) (planeBasis a) := fun a => by
        let refl : Plane →L[ℝ] Plane :=
          (-(ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
        have h1 := DFunLike.congr_fun (mfderiv_comp u
          ((hax_sm (openAxisSigma oc u)).mdifferentiableAt (by simp))
          ((hσ_sm_QB.contMDiffAt (hQB_open.mem_nhds hu)).mdifferentiableAt (by simp))) (planeBasis a)
        have h2 := DFunLike.congr_fun (mfderiv_comp u
          (show MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) (refl u) from
            (hσ_sm_QB.contMDiffAt (hQB_open.mem_nhds hum)).mdifferentiableAt (by simp))
          (((refl.contDiff (n := ∞)).contMDiff u).mdifferentiableAt (by simp))) (planeBasis a)
        have hrefl_mf : mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) refl u = refl := by
          rw [mfderiv_eq_fderiv]; exact refl.hasFDerivAt.fderiv
        rw [hrefl_mf] at h2
        have hdir : refl (planeBasis a) = (if a = 0 then (-1 : ℝ) else 1) • planeBasis a := by
          fin_cases a <;> ext <;> simp [refl, planeBasis]
        change mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc ∘ refl) u (planeBasis a) =
          mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) (refl u) (refl (planeBasis a)) at h2
        rw [hdir, map_smul] at h2
        exact h1.symm.trans ((DFunLike.congr_fun hev_σ.mfderiv_eq (planeBasis a)).trans h2)
      let D2 : WeylMap.BaseMat := Matrix.diagonal ![-1, 1]
      have hgm_rel : (Matrix.of fun i r =>
          S.g.form (openAxisSigma oc (-u.1, u.2)) (killingVec S i (openAxisSigma oc (-u.1, u.2)))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) (-u.1, u.2) (planeBasis r))) =
          (Matrix.of fun i r =>
            S.g.form (openAxisSigma oc u) (killingVec S i (openAxisSigma oc u))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r))) * D2 := by
        ext i r
        have hiso := S.axial_isom ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (openAxisSigma oc u)
          (killingVec S i (openAxisSigma oc u))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r))
        rw [mfderiv_axialFlow_killingVec S _ _ (openAxisSigma oc u) i, hpush_σ r, hθpi,
          map_smul, smul_eq_mul] at hiso
        fin_cases r <;> simp [Matrix.mul_diagonal, D2] at hiso ⊢ <;> linarith [hiso]
      have hgb_rel : (Matrix.of fun r s =>
          S.g.form (openAxisSigma oc (-u.1, u.2))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) (-u.1, u.2) (planeBasis r))
            (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) (-u.1, u.2) (planeBasis s))) =
          D2 * (Matrix.of fun r s =>
            S.g.form (openAxisSigma oc u)
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r))
              (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis s))) * D2 := by
        ext r s
        have hiso := S.axial_isom ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (openAxisSigma oc u)
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis r))
          (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) (openAxisSigma oc) u (planeBasis s))
        rw [hpush_σ r, hpush_σ s, hθpi] at hiso
        simp only [map_smul, _root_.smul_apply, smul_eq_mul] at hiso
        fin_cases r <;> fin_cases s <;>
          simp [Matrix.diagonal_mul, Matrix.mul_diagonal, D2] at hiso ⊢ <;> linarith [hiso]
      have hq_rel : q (-u.1, u.2) = D2 * q u * D2 := by
        rw [hsch_m, hsch_p, hgb_rel, hgm_rel, hG_eq, mul_sub, sub_mul, Matrix.transpose_mul,
          Matrix.diagonal_transpose]
        simp only [Matrix.mul_assoc]; rfl
      refine ⟨congrFun (congrFun hsym_u 0) 1, ?_, ?_, ?_⟩
      · simpa [D2, Matrix.diagonal_mul, Matrix.mul_diagonal] using congrFun (congrFun hq_rel 0) 0
      · simpa [D2, Matrix.diagonal_mul, Matrix.mul_diagonal] using congrFun (congrFun hq_rel 1) 1
      · simpa [D2, Matrix.diagonal_mul, Matrix.mul_diagonal] using congrFun (congrFun hq_rel 0) 1
    intro u hu
    by_cases hu1 : u.1 ≠ 0
    · exact hoff u hu hu1
    · push Not at hu1
      have h0u2 : ((0 : ℝ), u.2) ∈ Q_B := by rwa [← hu1]
      have hcont_at : ∀ i j : Fin 2, ContinuousAt (fun r : ℝ => q (r, u.2) i j) 0 := fun i j =>
        ContinuousAt.comp (f := fun r : ℝ => (r, u.2))
          ((hq_sm i j).contDiffAt (hQB_open.mem_nhds h0u2)).continuousAt
          (continuous_id.prodMk continuous_const).continuousAt
      have hcont_m : ∀ i j : Fin 2, ContinuousAt (fun r : ℝ => q (-r, u.2) i j) 0 := fun i j =>
        ContinuousAt.comp (f := fun r : ℝ => (-r, u.2))
          ((hq_sm i j).contDiffAt (hQB_open.mem_nhds (by simpa using h0u2))).continuousAt
          (continuous_neg.prodMk continuous_const).continuousAt
      have hpt : ∀ (f g : ℝ → ℝ), ContinuousAt f 0 → ContinuousAt g 0 →
          (∀ r ∈ Ioo 0 a₀, f r = g r) → f 0 = g 0 := fun f g hf hg hfg =>
        tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
          ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (Filter.mem_of_superset (Ioo_mem_nhdsGT ha₀_pos) fun r hr => (hfg r hr).symm))
      have hmem_r : ∀ r ∈ Ioo 0 a₀, (r, u.2) ∈ Q_B := fun r hr =>
        ⟨⟨by linarith [hr.1, ha₀_pos], hr.2⟩, hu.2⟩
      have hu_eq : u = (0, u.2) := Prod.ext hu1 rfl
      rw [hu_eq, neg_zero]
      refine ⟨hpt _ _ (hcont_at 1 0) (hcont_at 0 1) (fun r hr => (hoff (r, u.2) (hmem_r r hr) hr.1.ne').1),
        rfl, rfl, ?_⟩
      simpa using hpt (fun r => q (-r, u.2) 0 1) (fun r => -q (r, u.2) 0 1)
        (hcont_m 0 1) (hcont_at 0 1).neg (fun r hr => (hoff (r, u.2) (hmem_r r hr) hr.1.ne').2.2.2)
  -- `IsPosDef2 (q (0, 0))` directly using explicit `d.B_uv (0, 0)` and `d.P_tilde (0, 0)`!
  have hq0_pos : WeylMap.IsPosDef2 (q (0, 0)) := by
    have hq0_01 : q (0, 0) 0 1 = 0 := by
      have h := (hq_symm_par (0, 0) h0QB).2.2.2; rw [neg_zero] at h; linarith
    have hq0_10 : q (0, 0) 1 0 = 0 := by rw [(hq_symm_par (0, 0) h0QB).1, hq0_01]
    have hq0_00 : q (0, 0) 0 0 = openAxisG5 oc (0, 0) 3 3 := by
      have hterm0 : ((P_uv (0, 0))ᵀ * ((d.B_uv (0, 0))ᵀ)⁻¹ * d.P_tilde (0, 0)) 0 0 = 0 := by
        simp [P_uv, OpenAxisFactorData.P_tilde, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_three]
      change g_base (0, 0) 0 0 - ((P_uv (0, 0))ᵀ * ((d.B_uv (0, 0))ᵀ)⁻¹ * d.P_tilde (0, 0)) 0 0 =
        openAxisG5 oc (0, 0) 3 3
      rw [hterm0, sub_zero]; exact d.hg5_22_eq
    have hq0_11_pos : 0 < q (0, 0) 1 1 := by
      let α : Fin 3 → ℝ := fun k => (((d.B_uv (0, 0))ᵀ)⁻¹ * d.P_tilde (0, 0)) k 1
      have hB_col : (d.B_uv (0, 0))ᵀ *ᵥ α = fun k => d.P_tilde (0, 0) k 1 := by
        have hBT_det : ((d.B_uv (0, 0))ᵀ).det ≠ 0 := by
          rw [Matrix.det_transpose]; exact hdetB0_neg.ne
        ext k
        have h2 : ((d.B_uv (0, 0))ᵀ * (((d.B_uv (0, 0))ᵀ)⁻¹ * d.P_tilde (0, 0))) k 1 =
            d.P_tilde (0, 0) k 1 := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hBT_det), Matrix.one_mul]
        simpa [α, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h2
      have heq_α0 : openAxisG5 oc (0, 0) 0 0 * α 0 + openAxisG5 oc (0, 0) 1 0 * α 1 =
          openAxisG5 oc (0, 0) 0 4 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
          OpenAxisFactorData.B_uv, OpenAxisFactorData.P_tilde] using congrFun hB_col 0
      have heq_α1 : openAxisG5 oc (0, 0) 0 1 * α 0 + openAxisG5 oc (0, 0) 1 1 * α 1 =
          openAxisG5 oc (0, 0) 1 4 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
          OpenAxisFactorData.B_uv, OpenAxisFactorData.P_tilde] using congrFun hB_col 1
      have hq11_eq : q (0, 0) 1 1 =
          openAxisG5 oc (0, 0) 4 4 - openAxisG5 oc (0, 0) 0 4 * α 0 - openAxisG5 oc (0, 0) 1 4 * α 1 := by
        change g_base (0, 0) 1 1 - ((P_uv (0, 0))ᵀ * ((d.B_uv (0, 0))ᵀ)⁻¹ * d.P_tilde (0, 0)) 1 1 = _
        have hmul : ((P_uv (0, 0))ᵀ * ((d.B_uv (0, 0))ᵀ)⁻¹ * d.P_tilde (0, 0)) 1 1 =
            ∑ k : Fin 3, P_uv (0, 0) k 1 * α k := by
          rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, Matrix.transpose_apply, α]
        rw [hmul, Fin.sum_univ_three]
        simp [g_base, P_uv, OpenAxisFactorData.P_tilde, Matrix.diagonal_mul]; ring
      let x0 : Coord5 := ![0, 0, 0, 0, 0]
      let L := mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (openAxisF5 oc) x0
      have hx0_dom : x0 ∈ openAxisDom oc := ⟨by simp [x0, sq_pos_of_pos hδ], by simp [x0, hδ]⟩
      have hL_bij := openAxisF5_diffeo oc hx0_dom
      let v_w : Coord5 := Pi.single 4 1 - α 0 • Pi.single 0 1 - α 1 • Pi.single 1 1
      let v_u : Coord5 := Pi.single 0 1 - (openAxisG5 oc (0, 0) 0 1 / openAxisG5 oc (0, 0) 1 1) • Pi.single 1 1
      have hvw_ne : v_w ≠ 0 := fun h0 => by have := congrFun h0 4; simp [v_w] at this
      have hLw_ne : L v_w ≠ 0 := fun h0 => hvw_ne (hL_bij.1 (by rwa [map_zero]))
      have hsym01 := d.hg5_symm (0, 0) 1 0
      have hsym40 := d.hg5_symm (0, 0) 4 0
      have hsym41 := d.hg5_symm (0, 0) 4 1
      have hH2_neg : openAxisG5 oc (0, 0) 0 0 * openAxisG5 oc (0, 0) 1 1 -
          openAxisG5 oc (0, 0) 0 1 ^ 2 < 0 := by
        have hdet0 : (d.B_uv (0, 0)).det =
            (openAxisG5 oc (0, 0) 0 0 * openAxisG5 oc (0, 0) 1 1 -
             openAxisG5 oc (0, 0) 0 1 * openAxisG5 oc (0, 0) 1 0) * openAxisG5 oc (0, 0) 3 3 := by
          simp [OpenAxisFactorData.B_uv, Matrix.det_fin_three]; ring
        rw [hdet0, hsym01] at hdetB0_neg
        nlinarith [d.hg5_33_pos, hdetB0_neg]
      have hL_at : ∀ i j : Fin 5,
          S.g.form (openAxisF5 oc x0) (L (Pi.single i 1)) (L (Pi.single j 1)) =
            openAxisG5 oc (0, 0) i j := fun _ _ => rfl
      have hu_time : S.g.form (openAxisF5 oc x0) (L v_u) (L v_u) < 0 := by
        have hexp : S.g.form (openAxisF5 oc x0) (L v_u) (L v_u) =
            (openAxisG5 oc (0, 0) 0 0 * openAxisG5 oc (0, 0) 1 1 -
             openAxisG5 oc (0, 0) 0 1 ^ 2) / openAxisG5 oc (0, 0) 1 1 := by
          simp only [v_u, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hL_at]
          rw [hsym01]; field_simp [d.hg5_11_pos.ne']; ring
        rw [hexp]; exact div_neg_of_neg_of_pos hH2_neg d.hg5_11_pos
      have horth : S.g.form (openAxisF5 oc x0) (L v_u) (L v_w) = 0 := by
        have h0w : S.g.form (openAxisF5 oc x0) (L (Pi.single 0 1)) (L v_w) = 0 := by
          simp only [v_w, map_sub, map_smul, smul_eq_mul, hL_at]
          rw [← hsym01]; linarith [heq_α0]
        have h1w : S.g.form (openAxisF5 oc x0) (L (Pi.single 1 1)) (L v_w) = 0 := by
          simp only [v_w, map_sub, map_smul, smul_eq_mul, hL_at]
          rw [hsym01]; linarith [heq_α1]
        simp only [v_u, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
          h0w, h1w, mul_zero, sub_self]
      have hww_eq : S.g.form (openAxisF5 oc x0) (L v_w) (L v_w) = q (0, 0) 1 1 := by
        rw [hq11_eq]
        simp only [v_w, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hL_at]
        rw [hsym40, hsym41, hsym01]
        have h1 : openAxisG5 oc (0, 0) 0 4 - α 0 * openAxisG5 oc (0, 0) 0 0 -
            α 1 * openAxisG5 oc (0, 0) 0 1 = 0 := by rw [hsym01] at heq_α0; linarith [heq_α0]
        have h2 : openAxisG5 oc (0, 0) 1 4 - α 0 * openAxisG5 oc (0, 0) 0 1 -
            α 1 * openAxisG5 oc (0, 0) 1 1 = 0 := by linarith [heq_α1]
        rw [h1, h2]; ring
      rw [← hww_eq]
      exact spacelike_of_orth_timelike S (openAxisF5 oc x0) hu_time horth hLw_ne
    refine ⟨?_, by rw [hq0_00]; exact d.hg5_33_pos, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hq0_01, hq0_10]
    · simp [Matrix.det_fin_two, hq0_00, hq0_01, hq0_10]; exact mul_pos d.hg5_33_pos hq0_11_pos
  -- Shrink to `Q₁ = (-a₁, a₁)² ⊆ Q_B` where `q` is `IsPosDef2`, and construct `y_ext`
  have hq00_cont : ContinuousAt (fun u => q u 0 0) (0, 0) :=
    ((hq_sm 0 0).contDiffAt (hQB_open.mem_nhds h0QB)).continuousAt
  have hqdet_cont : ContinuousAt (fun u => (q u).det) (0, 0) := by
    have hfn : (fun u => (q u).det) = fun u => q u 0 0 * q u 1 1 - q u 0 1 * q u 1 0 := by
      funext u; simp [Matrix.det_fin_two]
    rw [hfn]
    exact (((hq_sm 0 0).contDiffAt (hQB_open.mem_nhds h0QB)).continuousAt.mul
      ((hq_sm 1 1).contDiffAt (hQB_open.mem_nhds h0QB)).continuousAt).sub
      (((hq_sm 0 1).contDiffAt (hQB_open.mem_nhds h0QB)).continuousAt.mul
      ((hq_sm 1 0).contDiffAt (hQB_open.mem_nhds h0QB)).continuousAt)
  obtain ⟨a₁, ha₁_pos, ha₁_ball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hQB_open.mem_nhds h0QB)
      (inter_mem (hq00_cont.preimage_mem_nhds (Ioi_mem_nhds hq0_pos.pos00))
        (hqdet_cont.preimage_mem_nhds (Ioi_mem_nhds hq0_pos.det_pos))))
  let Q₁ : Set Plane := Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁
  have hQ₁_open : IsOpen Q₁ := isOpen_Ioo.prod isOpen_Ioo
  have hQ₁_sub_ball : Q₁ ⊆ ball (0, 0) a₁ := fun u hu => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using abs_lt.mpr hu.1, by simpa [Real.dist_eq] using abs_lt.mpr hu.2⟩
  have hQ₁_sub_QB : Q₁ ⊆ Q_B := fun u hu => (ha₁_ball (hQ₁_sub_ball hu)).1
  have hQ₁_sub_Q₄ : Q₁ ⊆ Q₄ := hQ₁_sub_QB.trans hQB_sub_Q₄
  let y_ext : Plane → ℝ := fun u => 2 * u.1 * Real.sqrt (-(d.B_uv u).det)
  have hy_sm : ContDiffOn ℝ ∞ y_ext Q₁ := by
    refine (contDiffOn_const.mul contDiffOn_fst).mul ?_
    intro u hu
    have hneg := hdetB_neg u (hQ₁_sub_QB hu)
    exact ((Real.contDiffAt_sqrt (neg_pos.mpr hneg).ne').comp u
      ((d.hBdet_sm.mono hQ₁_sub_Q₄).neg.contDiffAt (hQ₁_open.mem_nhds hu))).contDiffWithinAt
  have hy_eq : ∀ u ∈ Ioo 0 a₁ ×ˢ Ioo (-a₁) a₁, y_ext u = yB S c1 (c1.proj (openAxisSigma oc u)) := by
    intro u hu
    have hu₁ : u ∈ Q₁ := ⟨⟨by linarith [hu.1.1, ha₁_pos], hu.1.2⟩, hu.2⟩
    have hu₄ := hQ₁_sub_Q₄ hu₁
    have hr : |u.1| < oc.δ := by have := abs_lt.mpr hu₄.1; linarith [abs_nonneg u.1]
    have hz : |u.2| < oc.δ := by have := abs_lt.mpr hu₄.2; linarith [abs_nonneg u.2]
    have hreg : openAxisSigma oc u ∈ regularExterior S :=
      (oc.map_regular_iff (u.1, 0, u.2)
        (by rw [zero_pow two_ne_zero, add_zero, ← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg u.1, hδ]) hr)
        hz).mpr (Or.inl hu.1.1.ne')
    rw [← yM_eq_yB S c1 hreg, yM]
    have hdet := congrArg Matrix.det (d.hfac u hu₄).1
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_mul] at hdet
    have h1 : -(S.killingGram (openAxisSigma oc u)).det = (-(d.B_uv u).det) * u.1 ^ 2 := by
      have h2 : (openAxisMuv oc).det * (S.killingGram (openAxisSigma oc u)).det * (openAxisMuv oc).det =
          (S.killingGram (openAxisSigma oc u)).det := by
        calc (openAxisMuv oc).det * (S.killingGram (openAxisSigma oc u)).det * (openAxisMuv oc).det
            = ((openAxisMuv oc).det ^ 2) * (S.killingGram (openAxisSigma oc u)).det := by ring
          _ = (S.killingGram (openAxisSigma oc u)).det := by rw [hMuv_sq, one_mul]
      rw [h2] at hdet
      change (S.killingGram (openAxisSigma oc u)).det = (d.B_uv u).det * u.1 ^ 2 at hdet
      linarith
    rw [h1, Real.sqrt_mul (neg_pos.mpr (hdetB_neg u (hQ₁_sub_QB hu₁))).le, Real.sqrt_sq hu.1.1.le]
    dsimp only [y_ext]; ring
  have hy_odd : ∀ u ∈ Q₁, y_ext (-u.1, u.2) = -y_ext u := by
    intro u hu
    have hdet_even : (d.B_uv (-u.1, u.2)).det = (d.B_uv u).det := by
      by_cases hu1 : u.1 ≠ 0
      · have hum : (-u.1, u.2) ∈ Q₁ := ⟨⟨by linarith [hu.1.2], by linarith [hu.1.1]⟩, hu.2⟩
        have hu₄ := hQ₁_sub_Q₄ hu
        have hr : |u.1| < oc.δ := by have := abs_lt.mpr hu₄.1; linarith [abs_nonneg u.1]
        have hz : |u.2| < oc.δ := by have := abs_lt.mpr hu₄.2; linarith [abs_nonneg u.2]
        have hθpi : S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (openAxisSigma oc u) =
            openAxisSigma oc (-u.1, u.2) := by
          simpa [openAxisSigma, Real.cos_pi, Real.sin_pi] using oc.map_equivariant Real.pi (u.1, 0, u.2)
            (by rw [zero_pow two_ne_zero, add_zero, ← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg u.1, hδ]) hr) hz
        have hGp := congrArg Matrix.det (d.hfac u hu₄).1
        have hGm := congrArg Matrix.det (d.hfac (-u.1, u.2) (hQ₁_sub_Q₄ hum)).1
        rw [← hθpi, killingGram_axial] at hGm
        simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, one_mul, neg_sq] at hGp hGm
        exact mul_right_cancel₀ (pow_ne_zero 2 hu1) (hGm.symm.trans hGp)
      · push Not at hu1
        have heq : (-u.1, u.2) = u := Prod.ext (by rw [hu1, neg_zero]) rfl
        rw [heq]
    simp only [y_ext, hdet_even]; ring
  have hdy0 : 0 < WeylMap.partialP 0 y_ext (0, 0) := by
    have hline : HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) (dir 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hfd : HasFDerivAt y_ext (fderiv ℝ y_ext (0, 0)) ((fun r : ℝ => (r, (0 : ℝ))) 0) :=
      ((hy_sm.contDiffAt (hQ₁_open.mem_nhds ⟨⟨by linarith, ha₁_pos⟩, ⟨by linarith, ha₁_pos⟩⟩)).differentiableAt (by simp)).hasFDerivAt
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) (0 : ℝ) hfd hline
    change HasDerivAt (fun r : ℝ => y_ext (r, 0)) (WeylMap.partialP 0 y_ext (0, 0)) 0 at h1
    have hsq_d : DifferentiableAt ℝ (fun r : ℝ => Real.sqrt (-(d.B_uv (r, 0)).det)) 0 := by
      have hd1 : ContDiffAt ℝ ∞ (fun r : ℝ => -(d.B_uv (r, 0)).det) 0 :=
        ContDiffAt.comp (f := fun r : ℝ => (r, (0 : ℝ))) (0 : ℝ)
          (d.hBdet_sm.neg.contDiffAt (hQ₄_open.mem_nhds h0Q₄)) (contDiffAt_id.prodMk contDiffAt_const)
      exact ((Real.contDiffAt_sqrt (neg_pos.mpr hdetB0_neg).ne').comp (0 : ℝ) hd1).differentiableAt (by simp)
    have h2 := (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2 : HasDerivAt (fun r : ℝ => 2 * r) 2 0).mul
      hsq_d.hasDerivAt
    simp only [mul_zero, zero_mul, add_zero] at h2
    rw [h1.unique h2]
    exact mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hdetB0_neg))
  exact ⟨a₁, q, y_ext, ha₁_pos, hQ₁_sub_Q₄, fun u hu => hdetB_neg u (hQ₁_sub_QB hu),
    fun i j => (hq_sm i j).mono hQ₁_sub_QB,
    fun u hu => ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [(hq_symm_par u (hQ₁_sub_QB hu)).1],
      (ha₁_ball (hQ₁_sub_ball hu)).2.1, (ha₁_ball (hQ₁_sub_ball hu)).2.2⟩,
    fun u hu => (hq_symm_par u (hQ₁_sub_QB hu)).2,
    fun u hu => hq_schur_off u (hQ₁_sub_QB ⟨⟨by linarith [hu.1.1, ha₁_pos], hu.1.2⟩, hu.2⟩) hu.1.1.ne',
    hy_sm, hy_odd, hy_eq, hdy0, by simp [y_ext]⟩

/-! ## 5. Full Open-Axis Weyl Boundary Extension (`openAxis_weyl_extension`) -/

/-- **Full local Weyl boundary extension at an open axis point `p₀ ∈ S.slice ∩ S.exterior`**:
establishes `C^∞` even/odd `(y_ext, x_ext)` extension across the axis, 5D continuity and
`regularExterior`-limit existence for `orbitMapRaw raw` on an open neighborhood `U_M` of `p₀`,
`gramRaw raw (0, x₀) = S.killingGram p₀`, `WeylMap.RodFactorization` along the entire open
axis interval `Ioo (x₀ - b') (x₀ + b')`, and open half-box coverage from every neighborhood
of `p₀`. -/
theorem openAxis_weyl_extension {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p₀ : S.M} {v : ℤ × ℤ}
    (oc : OpenAxisBochnerChart S p₀ v) (hp₀_sl : p₀ ∈ S.slice) (hp₀_ext : p₀ ∈ S.exterior) :
    ∃ (x₀ a' b' : ℝ) (U_M : Set S.M),
      0 < a' ∧ 0 < b' ∧ IsOpen U_M ∧ p₀ ∈ U_M ∧ U_M ⊆ S.exterior ∧
      (∀ p ∈ U_M, p ∈ closure (regularExterior S)) ∧
      (∀ p ∈ U_M, Tendsto (fun q => (weylMapB raw.nhc (c1.proj q)).1)
        (nhdsWithin p (regularExterior S)) (𝓝 (orbitMapRaw raw p))) ∧
      ContinuousOn (orbitMapRaw raw) U_M ∧
      orbitMapRaw raw p₀ = (0, x₀) ∧
      gramRaw raw (0, x₀) = S.killingGram p₀ ∧
      (∀ x ∈ Ioo (x₀ - b') (x₀ + b'),
        WeylMap.RodFactorization (gramRaw raw) ![0, (v.1 : ℝ), (v.2 : ℝ)] x ∧
        ∃ p ∈ U_M, orbitMapRaw raw p = (0, x) ∧ p ∉ regularExterior S ∧
          (v.1 : ℝ) • S.Φ₁ p + (v.2 : ℝ) • S.Φ₂ p = 0) ∧
      (∀ V_M : Set S.M, IsOpen V_M → p₀ ∈ V_M →
        ∃ a'' b'' : ℝ, 0 < a'' ∧ 0 < b'' ∧
          Ioo 0 a'' ×ˢ Ioo (x₀ - b'') (x₀ + b'') ⊆
            (fun q => (weylMapB raw.nhc (c1.proj q)).1) '' (V_M ∩ regularExterior S)) := by
  have hδ : 0 < oc.δ := oc.δ_pos
  have hMuv_ne := openAxisMuv_det_ne oc
  obtain ⟨d⟩ := openAxis_factor_setup oc hp₀_sl hp₀_ext
  have hdetB0_neg : (d.B_uv (0, 0)).det < 0 := openAxis_detB_neg (c1 := c1) d
  obtain ⟨a₁, q, y_ext, ha₁_pos, hQ₁_sub_Q₄, hdetB_neg, hq_sm, hq_pos, hq_par, hq_schur_off,
    hy_sm, hy_odd, hy_eq, hdy0, hy00⟩ := openAxis_schur_metric (c1 := c1) d hdetB0_neg
  let Q₁ : Set Plane := Ioo (-a₁) a₁ ×ˢ Ioo (-a₁) a₁
  have hQ₁_open : IsOpen Q₁ := isOpen_Ioo.prod isOpen_Ioo
  have hQ₄_open : IsOpen (openAxisQ4 oc) := isOpen_Ioo.prod isOpen_Ioo
  have h0_Q1 : (0, 0) ∈ Q₁ := ⟨⟨by linarith, ha₁_pos⟩, ⟨by linarith, ha₁_pos⟩⟩
  have hσ_sm_Q1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (openAxisSigma oc) Q₁ :=
    oc.map_smooth.comp ((contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contMDiff.contMDiffOn)
      (fun u hu => by
        have hu₄ := hQ₁_sub_Q₄ hu
        have hr : |u.1| < oc.δ := by have := abs_lt.mpr hu₄.1; linarith [abs_nonneg u.1]
        have hz : |u.2| < oc.δ := by have := abs_lt.mpr hu₄.2; linarith [abs_nonneg u.2]
        refine ⟨?_, hz⟩
        change u.1 ^ 2 + 0 ^ 2 < oc.δ ^ 2
        rw [zero_pow two_ne_zero, add_zero, ← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg u.1, hδ]) hr)
  have hσ_sm_pos : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ (openAxisSigma oc) (Ioo 0 a₁ ×ˢ Ioo (-a₁) a₁) :=
    hσ_sm_Q1.mono fun u hu => ⟨⟨by linarith [hu.1.1, ha₁_pos], hu.1.2⟩, hu.2⟩
  have hσ_reg_pos : ∀ u ∈ Ioo 0 a₁ ×ˢ Ioo (-a₁) a₁, openAxisSigma oc u ∈ regularExterior S := fun u hu => by
    have hu₄ := hQ₁_sub_Q₄ ⟨⟨by linarith [hu.1.1, ha₁_pos], hu.1.2⟩, hu.2⟩
    have hr : |u.1| < oc.δ := by have := abs_lt.mpr hu₄.1; linarith [abs_nonneg u.1]
    have hz : |u.2| < oc.δ := by have := abs_lt.mpr hu₄.2; linarith [abs_nonneg u.2]
    have hsq : u.1 ^ 2 + (0 : ℝ) ^ 2 < oc.δ ^ 2 := by
      rw [zero_pow two_ne_zero, add_zero, ← sq_abs]
      exact sq_lt_sq' (by linarith [abs_nonneg u.1, hδ]) hr
    exact (oc.map_regular_iff (u.1, 0, u.2) hsq hz).mpr (Or.inl hu.1.1.ne')
  -- Harmonic conjugate `x_ext` and diffeomorphism `Ψ`
  obtain ⟨τ, x_ext, hτ, hx_sm, hx_even, hx_eq, _, hx_axis⟩ :=
    even_odd_hodgeStar_extend raw ha₁_pos (by linarith) hσ_sm_pos hσ_reg_pos hq_sm hq_pos
      (fun u hu => (hq_par u hu).1) (fun u hu => (hq_par u hu).2.1) (fun u hu => (hq_par u hu).2.2)
      hq_schur_off hy_sm hy_odd hy_eq
  have hdx_00 := hx_axis 0 ⟨by linarith, ha₁_pos⟩
  have hdx1_ne : WeylMap.partialP 1 x_ext (0, 0) ≠ 0 := by
    rw [hdx_00.2]
    have hτ_ne : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
    have hsq_pos : 0 < Real.sqrt (q (0, 0) 1 1 / q (0, 0) 0 0) :=
      Real.sqrt_pos.mpr (div_pos (hq_pos (0, 0) h0_Q1).pos11 (hq_pos (0, 0) h0_Q1).pos00)
    exact mul_ne_zero (mul_ne_zero hτ_ne hsq_pos.ne') hdy0.ne'
  have hy_pos : ∀ u ∈ Ioo 0 a₁ ×ˢ Ioo (-a₁) a₁, 0 < y_ext u := fun u hu => by
    rw [hy_eq u hu]; exact yB_pos S c1 _
  obtain ⟨a_raw, b_raw, Ψ, α, haraw_pos, hbraw_pos, hΨ_sm, hα_sm, hα0_pos, hΨ0, hΨ_prop, hΨ_pos,
    _, _, _, _, _, _, _⟩ :=
    halfPlane_diffeo_of_even_odd ha₁_pos ⟨by linarith, ha₁_pos⟩ hy_sm hx_sm hy_odd hx_even
      hy_pos hdy0 hdx_00.1 hdx1_ne
  let x₀ : ℝ := x_ext (0, 0)
  -- Build a 5D local chart `c5` around `p₀` from `openAxisF5 oc`
  have h0_oc : (0 : Coord5) ∈ openAxisDom oc := ⟨by simp [sq_pos_of_pos hδ], by simp [hδ]⟩
  obtain ⟨c5, _, _, h0_c5t, hc5_t_sub, hc5_symm⟩ :=
    exists_chart_of_local_diffeo (isOpen_openAxisDom oc) (openAxisF5_smooth oc) h0_oc (openAxisF5_diffeo oc h0_oc)
  have hr_cont : Continuous (fun x : Coord5 => (Real.sqrt (x 2 ^ 2 + x 3 ^ 2), x 4)) :=
    (Real.continuous_sqrt.comp (((continuous_apply 2).pow 2).add ((continuous_apply 3).pow 2))).prodMk
      (continuous_apply 4)
  obtain ⟨ε₅, hε₅_pos, hε₅_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (c5.open_target.mem_nhds h0_c5t)
      (hr_cont.continuousAt.preimage_mem_nhds (by simpa using hQ₁_open.mem_nhds h0_Q1)))
  let B5 : Set Coord5 := ball (0 : Coord5) ε₅
  let U_M : Set S.M := c5.symm '' B5
  have hB5_sub_t : B5 ⊆ c5.target := fun x hx => (hε₅_sub hx).1
  have hUM_open : IsOpen U_M := by
    have heq : U_M = c5.source ∩ c5 ⁻¹' B5 := by
      ext p; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨c5.map_target (hB5_sub_t hx),
          by change c5 (c5.symm x) ∈ B5; rwa [c5.right_inv (hB5_sub_t hx)]⟩
      · rintro ⟨hp, hcp⟩
        exact ⟨c5 p, hcp, c5.left_inv hp⟩
    rw [heq]; exact c5.continuousOn_toFun.isOpen_inter_preimage c5.open_source isOpen_ball
  have hF5_0 : openAxisF5 oc 0 = p₀ := by
    simpa [openAxisF5, S.station_zero, S.axial_zero] using oc.map_zero
  have hp₀_UM : p₀ ∈ U_M := ⟨0, Metric.mem_ball_self hε₅_pos, by rw [hc5_symm 0 h0_c5t, hF5_0]⟩
  have hUM_ext : U_M ⊆ S.exterior := by
    rintro p ⟨x, hx, rfl⟩
    rw [hc5_symm x (hB5_sub_t hx)]
    have hx_dom := hc5_t_sub (hB5_sub_t hx)
    exact stationFlow_mem_exterior S (x 0)
      (axialFlow_mem_exterior S _ _ (oc.map_mem_exterior (x 2, x 3, x 4) hx_dom.1 hx_dom.2))
  let φ_loc : S.M → Plane := fun p =>
    let r := Real.sqrt ((c5 p 2) ^ 2 + (c5 p 3) ^ 2)
    let z := c5 p 4
    (y_ext (r, z), x_ext (r, z))
  have hφ_cont : ContinuousOn φ_loc U_M := by
    have hc5_cont : ContinuousOn c5 U_M :=
      c5.continuousOn_toFun.mono (fun p hp => by rcases hp with ⟨x, hx, rfl⟩; exact c5.map_target (hB5_sub_t hx))
    have hrz_maps : MapsTo (fun p => (Real.sqrt ((c5 p 2) ^ 2 + (c5 p 3) ^ 2), c5 p 4)) U_M Q₁ := by
      rintro p ⟨x, hx, rfl⟩
      change (Real.sqrt ((c5 (c5.symm x) 2) ^ 2 + (c5 (c5.symm x) 3) ^ 2), c5 (c5.symm x) 4) ∈ Q₁
      rw [c5.right_inv (hB5_sub_t hx)]
      exact (hε₅_sub hx).2
    exact (hy_sm.continuousOn.prodMk hx_sm.continuousOn).comp (hr_cont.comp_continuousOn hc5_cont) hrz_maps
  have hUM_dense : ∀ p ∈ U_M, p ∈ closure (regularExterior S) := by
    rintro p ⟨x, hx, rfl⟩
    rw [mem_closure_iff_nhds]
    intro W hW
    have hcont_c5s : ContinuousAt c5.symm x :=
      c5.continuousOn_invFun.continuousAt (c5.open_target.mem_nhds (hB5_sub_t hx))
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (isOpen_ball.mem_nhds hx) (hcont_c5s.preimage_mem_nhds hW))
    let t : ℝ := if x 2 = 0 then η / 2 else 0
    let y : Coord5 := x + t • Pi.single 2 1
    have hy_ball : y ∈ ball x η := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = t • Pi.single 2 1 by simp [y],
        norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one]
      dsimp only [t]; split_ifs
      · rw [abs_of_pos (half_pos hη_pos)]; linarith
      · simpa using hη_pos
    have hy2_ne : y 2 ≠ 0 := by
      dsimp only [y, t]; split_ifs with h0
      · simp [h0, (half_pos hη_pos).ne']
      · simpa using h0
    have hy_B5 : y ∈ B5 := (hη hy_ball).1
    have hy_reg : c5.symm y ∈ regularExterior S := by
      rw [hc5_symm y (hB5_sub_t hy_B5)]
      have hy_dom := hc5_t_sub (hB5_sub_t hy_B5)
      exact regularExterior_station S (y 0) (regularExterior_axial S _ _
        ((oc.map_regular_iff (y 2, y 3, y 4) hy_dom.1 hy_dom.2).mpr (Or.inl hy2_ne)))
    exact ⟨c5.symm y, (hη hy_ball).2, hy_reg⟩
  have hφ_eq_reg : ∀ p ∈ U_M, p ∈ regularExterior S → (weylMapB raw.nhc (c1.proj p)).1 = φ_loc p := by
    rintro p ⟨x, hx, rfl⟩ hreg
    have hx_t := hB5_sub_t hx
    have hx_dom := hc5_t_sub hx_t
    have hc5_eq : c5 (c5.symm x) = x := c5.right_inv hx_t
    have hp_eq : c5.symm x = openAxisF5 oc x := hc5_symm x hx_t
    have hm_reg : oc.map (x 2, x 3, x 4) ∈ regularExterior S := by
      have h1 := regularExterior_axial S (-((oc.u.1 : ℝ) * x 1)) (-((oc.u.2 : ℝ) * x 1))
        (regularExterior_station S (-(x 0)) (hp_eq ▸ hreg))
      simpa [openAxisF5, ← S.station_add, ← S.axial_add, S.station_zero, S.axial_zero] using h1
    set r := Real.sqrt (x 2 ^ 2 + x 3 ^ 2)
    have hr_pos : 0 < r := by
      apply Real.sqrt_pos.mpr
      by_contra hle
      have hsq : x 2 ^ 2 + x 3 ^ 2 ≤ 0 := not_lt.mp hle
      have h23 : x 2 = 0 ∧ x 3 = 0 :=
        ⟨by nlinarith [hsq, sq_nonneg (x 2), sq_nonneg (x 3)],
         by nlinarith [hsq, sq_nonneg (x 2), sq_nonneg (x 3)]⟩
      have hnot : oc.map (x 2, x 3, x 4) ∉ regularExterior S := by
        rw [oc.map_regular_iff _ hx_dom.1 hx_dom.2]; simp [h23.1, h23.2]
      exact hnot hm_reg
    obtain ⟨θ, hθ1, hθ2⟩ := exists_polar_rot (x 2) (x 3) hr_pos
    have hrot : S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (oc.map (x 2, x 3, x 4)) =
        openAxisSigma oc (r, x 4) := by
      simpa [openAxisSigma, hθ1, hθ2] using oc.map_equivariant θ (x 2, x 3, x 4) hx_dom.1 hx_dom.2
    have hproj_eq : c1.proj (c5.symm x) = c1.proj (openAxisSigma oc (r, x 4)) := by
      rw [hp_eq, openAxisF5, c1.proj_station _ _ (regularExterior_axial S _ _ hm_reg),
        c1.proj_axial _ _ _ hm_reg, ← hrot, c1.proj_axial _ _ _ hm_reg]
    have hrz_Q1 : (r, x 4) ∈ Q₁ := (hε₅_sub hx).2
    have hrz_pos : (r, x 4) ∈ Ioo 0 a₁ ×ˢ Ioo (-a₁) a₁ := ⟨⟨hr_pos, hrz_Q1.1.2⟩, hrz_Q1.2⟩
    rw [hproj_eq]
    simp only [weylMapB, φ_loc, hc5_eq]
    exact Prod.ext (hy_eq (r, x 4) hrz_pos).symm (hx_eq (r, x 4) hrz_pos).symm
  have hUM_tendsto : ∀ p ∈ U_M, Tendsto (fun q => (weylMapB raw.nhc (c1.proj q)).1)
      (nhdsWithin p (regularExterior S)) (𝓝 (φ_loc p)) := fun p hp => by
    refine ((hφ_cont.continuousAt (hUM_open.mem_nhds hp)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hUM_open.mem_nhds hp), self_mem_nhdsWithin] with q hqU hqreg
    exact (hφ_eq_reg q hqU hqreg).symm
  have horb_eq_φ : EqOn (orbitMapRaw raw) φ_loc U_M := fun p hp => by
    have : (nhdsWithin p (regularExterior S)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hUM_dense p hp)
    exact (hUM_tendsto p hp).limUnder_eq
  have horb_p0 : orbitMapRaw raw p₀ = (0, x₀) := by
    rw [horb_eq_φ hp₀_UM]
    have hc5_p0 : c5 p₀ = 0 := by have h1 := c5.right_inv h0_c5t; rwa [hc5_symm 0 h0_c5t, hF5_0] at h1
    simp [φ_loc, hc5_p0, hy00, x₀]
  -- Match `gramRaw raw` with `G_loc w := S.killingGram (openAxisSigma oc (Ψ w))` on `W_raw`
  let W_raw : Set Plane := Ioo (-a_raw) a_raw ×ˢ Ioo (x₀ - b_raw) (x₀ + b_raw)
  have hWraw_open : IsOpen W_raw := isOpen_Ioo.prod isOpen_Ioo
  let G_loc : Plane → Mat := fun w => S.killingGram (openAxisSigma oc (Ψ w))
  have hGloc_cont : ContinuousOn G_loc W_raw := by
    have hG_cont_M : Continuous S.killingGram := by
      rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
      exact (killingGram_smooth S i j).continuous
    exact hG_cont_M.comp_continuousOn (hσ_sm_Q1.continuousOn.comp hΨ_sm.continuousOn fun w hw => (hΨ_prop w hw).1)
  have hGloc_even : ∀ w ∈ W_raw, G_loc (-w.1, w.2) = G_loc w := fun w hw => by
    have hp := hΨ_prop w hw
    have hu₄ := hQ₁_sub_Q₄ hp.1
    have hr : |(Ψ w).1| < oc.δ := by have := abs_lt.mpr hu₄.1; linarith [abs_nonneg (Ψ w).1]
    have hz : |(Ψ w).2| < oc.δ := by have := abs_lt.mpr hu₄.2; linarith [abs_nonneg (Ψ w).2]
    have hθpi : S.axialFlow ((v.1 : ℝ) * Real.pi) ((v.2 : ℝ) * Real.pi) (openAxisSigma oc (Ψ w)) =
        openAxisSigma oc (-(Ψ w).1, (Ψ w).2) := by
      simpa [openAxisSigma, Real.cos_pi, Real.sin_pi] using oc.map_equivariant Real.pi ((Ψ w).1, 0, (Ψ w).2)
        (by rw [zero_pow two_ne_zero, add_zero, ← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg (Ψ w).1, hδ]) hr) hz
    simp only [G_loc, hp.2.2.2.1, ← hθpi, killingGram_axial]
  have hGloc_pos : ∀ w ∈ Ioo 0 a_raw ×ˢ Ioo (x₀ - b_raw) (x₀ + b_raw),
      G_loc w = c1.gramOnB (raw.weylInv w) := fun w hw => by
    have hw_raw : w ∈ W_raw := ⟨⟨by linarith [hw.1.1, haraw_pos], hw.1.2⟩, hw.2⟩
    have hΨw_pos := hΨ_pos w hw
    have hΨw_Q1 := (hΨ_prop w hw_raw).1
    have hΨw_reg := hσ_reg_pos (Ψ w) ⟨⟨hΨw_pos, hΨw_Q1.1.2⟩, hΨw_Q1.2⟩
    have hwb : (weylMapB raw.nhc (c1.proj (openAxisSigma oc (Ψ w)))).1 = w :=
      Prod.ext ((hy_eq (Ψ w) ⟨⟨hΨw_pos, hΨw_Q1.1.2⟩, hΨw_Q1.2⟩).symm.trans (hΨ_prop w hw_raw).2.1)
        ((hx_eq (Ψ w) ⟨⟨hΨw_pos, hΨw_Q1.1.2⟩, hΨw_Q1.2⟩).symm.trans (hΨ_prop w hw_raw).2.2.1)
    have hinv : raw.weylInv w = c1.proj (openAxisSigma oc (Ψ w)) := by
      conv_lhs => rw [← hwb]
      exact raw.weylInv_left _
    rw [hinv, c1.gramOnB_eq _ hΨw_reg]
  have hgram_eq : EqOn (gramRaw raw) G_loc W_raw :=
    gramRaw_eqOn_of_even raw haraw_pos hGloc_cont hGloc_even hGloc_pos
  have h0x0_Wraw : (0, x₀) ∈ W_raw := ⟨⟨by linarith, haraw_pos⟩, ⟨by linarith, by linarith⟩⟩
  have hΨ0' : Ψ (0, x₀) = (0, 0) := hΨ0
  have hgram_p0 : gramRaw raw (0, x₀) = S.killingGram p₀ := by
    rw [hgram_eq h0x0_Wraw]; simp [G_loc, hΨ0', openAxisSigma, oc.map_zero]
  -- Shrink `a', b' > 0` for `RodFactorization` and axis preimages in `U_M`
  have hα_cont0 : ContinuousAt α (0, x₀) := (hα_sm.contDiffAt (hWraw_open.mem_nhds h0x0_Wraw)).continuousAt
  have hΨ_cont0 : ContinuousAt Ψ (0, x₀) := (hΨ_sm.contDiffAt (hWraw_open.mem_nhds h0x0_Wraw)).continuousAt
  have hmem_B5_0 : (![0, 0, 0, 0, (Ψ (0, x₀)).2] : Coord5) ∈ B5 := by
    have : (![0, 0, 0, 0, (Ψ (0, x₀)).2] : Coord5) = 0 := by ext i; fin_cases i <;> simp [hΨ0']
    rw [this]; exact Metric.mem_ball_self hε₅_pos
  have hemb_z_cont : ContinuousAt (fun w : Plane => (![0, 0, 0, 0, (Ψ w).2] : Coord5)) (0, x₀) := by
    rw [continuousAt_pi]; intro i; fin_cases i <;> try exact continuousAt_const
    exact continuous_snd.continuousAt.comp hΨ_cont0
  obtain ⟨r_sh, hrsh_pos, hrsh⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hWraw_open.mem_nhds h0x0_Wraw)
      (inter_mem (hα_cont0.preimage_mem_nhds (Ioi_mem_nhds hα0_pos))
        (hemb_z_cont.preimage_mem_nhds (isOpen_ball.mem_nhds hmem_B5_0))))
  let a' : ℝ := r_sh / 2
  let b' : ℝ := r_sh / 2
  have ha'_pos : 0 < a' := half_pos hrsh_pos
  have hb'_pos : 0 < b' := half_pos hrsh_pos
  have hW'_sub : Ioo (-a') a' ×ˢ Ioo (x₀ - b') (x₀ + b') ⊆ ball (0, x₀) r_sh := fun w hw => by
    dsimp only [a', b'] at hw
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simp only [Real.dist_eq, sub_zero]; rw [abs_lt]; constructor <;> linarith [hw.1.1, hw.1.2],
      by simp only [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith [hw.2.1, hw.2.2]⟩
  let n_v : Vec := ![0, (v.1 : ℝ), (v.2 : ℝ)]
  have hnv_ne : n_v ≠ 0 := fun h0 => by
    have hv1 : v.1 = 0 := by simpa [n_v] using congrFun h0 1
    have hv2 : v.2 = 0 := by simpa [n_v] using congrFun h0 2
    have := oc.unimodular; rw [hv1, hv2] at this; norm_num at this
  let w_dual : Vec := (openAxisMuv oc)⁻¹ᵀ *ᵥ ![0, 0, 1]
  have hw_dot : w_dual ⬝ᵥ n_v = 1 := by
    have hM_e2 : openAxisMuv oc *ᵥ ![0, 0, 1] = n_v := by
      ext i; fin_cases i <;> simp [openAxisMuv, n_v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [← hM_e2]
    dsimp only [w_dual]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMuv_ne), Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_three]
  have hrod_all : ∀ x ∈ Ioo (x₀ - b') (x₀ + b'),
      WeylMap.RodFactorization (gramRaw raw) n_v x ∧
      ∃ p ∈ U_M, orbitMapRaw raw p = (0, x) ∧ p ∉ regularExterior S ∧
        (v.1 : ℝ) • S.Φ₁ p + (v.2 : ℝ) • S.Φ₂ p = 0 := by
    intro x hx
    have h0x_W' : (0, x) ∈ Ioo (-a') a' ×ˢ Ioo (x₀ - b') (x₀ + b') := ⟨⟨by linarith, ha'_pos⟩, hx⟩
    have h0x_sh := hrsh (hW'_sub h0x_W')
    have h0x_Wraw : (0, x) ∈ W_raw := h0x_sh.1
    let B_raw : Plane → Mat := fun w => (openAxisMuv oc)⁻¹ᵀ * d.B_uv (Ψ w) * (openAxisMuv oc)⁻¹
    have hBraw_cd : ∀ i j : Fin 3, ContDiffAt ℝ 2 (fun w => B_raw w i j) (0, x) := fun i j => by
      have hfn : (fun w => B_raw w i j) =
          fun w => ∑ b : Fin 3, (∑ a : Fin 3, (openAxisMuv oc)⁻¹ᵀ i a * d.B_uv (Ψ w) a b) *
            (openAxisMuv oc)⁻¹ b j := by funext w; simp [B_raw, Matrix.mul_apply]
      rw [hfn]
      refine ContDiffAt.sum fun b _ => (ContDiffAt.sum fun a _ => contDiffAt_const.mul ?_).mul contDiffAt_const
      exact (((d.hB_sm a b).contDiffAt (hQ₄_open.mem_nhds (hQ₁_sub_Q₄ (hΨ_prop (0, x) h0x_Wraw).1))).comp
        (0, x) (hΨ_sm.contDiffAt (hWraw_open.mem_nhds h0x_Wraw))).of_le (by simp)
    have hBraw_det : (B_raw (0, x)).det ≠ 0 := by
      simp only [B_raw, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hMuv_ne)
        (hdetB_neg (Ψ (0, x)) (hΨ_prop (0, x) h0x_Wraw).1).ne) (inv_ne_zero hMuv_ne)
    have hsym_ev : ∀ᶠ w in 𝓝 ((0 : ℝ), x), (gramRaw raw w)ᵀ = gramRaw raw w := by
      filter_upwards [hWraw_open.mem_nhds h0x_Wraw] with w hw
      rw [hgram_eq hw]; exact killingGram_symm S _
    have hfac_ev : ∀ᶠ w in 𝓝 ((0 : ℝ), x),
        gramRaw raw w = B_raw w * (1 + ((w.1 * α w) ^ 2 - 1) • Matrix.vecMulVec n_v w_dual) := by
      filter_upwards [hWraw_open.mem_nhds h0x_Wraw] with w hw
      rw [hgram_eq hw]
      have hG : S.killingGram (openAxisSigma oc (Ψ w)) =
          (openAxisMuv oc)⁻¹ᵀ * d.B_uv (Ψ w) * Matrix.diagonal ![1, 1, (Ψ w).1 ^ 2] * (openAxisMuv oc)⁻¹ := by
        have hL := congrArg (fun X => (openAxisMuv oc)⁻¹ᵀ * X * (openAxisMuv oc)⁻¹)
          (d.hfac (Ψ w) (hQ₁_sub_Q₄ (hΨ_prop w hw).1)).1
        have hinvT : (openAxisMuv oc)⁻¹ᵀ * (openAxisMuv oc)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMuv_ne),
            Matrix.transpose_one]
        have hinvR : openAxisMuv oc * (openAxisMuv oc)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMuv_ne)
        simp only [Matrix.mul_assoc] at hL ⊢
        rw [← Matrix.mul_assoc (openAxisMuv oc)⁻¹ᵀ (openAxisMuv oc)ᵀ, hinvT, Matrix.one_mul,
          hinvR, Matrix.mul_one] at hL
        exact hL
      have hdiag : Matrix.diagonal ![1, 1, (w.1 * α w) ^ 2] =
          (1 : Mat) + ((w.1 * α w) ^ 2 - 1) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hM_e2 : openAxisMuv oc *ᵥ ![0, 0, 1] = n_v := by
        ext i; fin_cases i <;> simp [openAxisMuv, n_v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hconj : openAxisMuv oc * Matrix.diagonal ![1, 1, (w.1 * α w) ^ 2] * (openAxisMuv oc)⁻¹ =
          1 + ((w.1 * α w) ^ 2 - 1) • Matrix.vecMulVec n_v w_dual := by
        rw [hdiag, mul_add, add_mul, Matrix.mul_one,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMuv_ne),
          Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul, hM_e2]
      rw [show G_loc w = S.killingGram (openAxisSigma oc (Ψ w)) from rfl, hG, (hΨ_prop w hw).2.2.2.2]
      simp only [B_raw, Matrix.mul_assoc]
      rw [← hconj]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (openAxisMuv oc)⁻¹ (openAxisMuv oc),
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMuv_ne), Matrix.one_mul]
    have hrod := rodFactorization_of_dual_scaled hnv_ne hw_dot hsym_ev hBraw_cd hBraw_det
      ((hα_sm.contDiffAt (hWraw_open.mem_nhds h0x_Wraw)).of_le (by simp)) h0x_sh.2.1.ne' hfac_ev
    let x_pt : Coord5 := ![0, 0, 0, 0, (Ψ (0, x)).2]
    have hxpt_B5 : x_pt ∈ B5 := h0x_sh.2.2
    let p_x : S.M := c5.symm x_pt
    have hpx_UM : p_x ∈ U_M := ⟨x_pt, hxpt_B5, rfl⟩
    have hpx_eq : p_x = openAxisSigma oc (0, (Ψ (0, x)).2) := by
      rw [show p_x = openAxisF5 oc x_pt from hc5_symm x_pt (hB5_sub_t hxpt_B5)]
      simp [openAxisF5, x_pt, openAxisSigma, S.station_zero, S.axial_zero]
    have hΨ0x_eq : (0, (Ψ (0, x)).2) = Ψ (0, x) :=
      Prod.ext (by rw [(hΨ_prop (0, x) h0x_Wraw).2.2.2.2, zero_mul]) rfl
    have horb_px : orbitMapRaw raw p_x = (0, x) := by
      rw [horb_eq_φ hpx_UM]
      have hc5_px : c5 p_x = x_pt := c5.right_inv (hB5_sub_t hxpt_B5)
      simp only [φ_loc, hc5_px, x_pt, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_four, Matrix.cons_val_three, zero_pow two_ne_zero, add_zero, Real.sqrt_zero,
        hΨ0x_eq]
      exact Prod.ext (hΨ_prop (0, x) h0x_Wraw).2.1 (hΨ_prop (0, x) h0x_Wraw).2.2.1
    have hxpt_dom := hc5_t_sub (hB5_sub_t hxpt_B5)
    have hpx_notreg : p_x ∉ regularExterior S := by
      rw [hpx_eq, openAxisSigma, oc.map_regular_iff (0, 0, (Ψ (0, x)).2) hxpt_dom.1 hxpt_dom.2]; simp
    have hpx_stab : (v.1 : ℝ) • S.Φ₁ p_x + (v.2 : ℝ) • S.Φ₂ p_x = 0 := by
      rw [hpx_eq]
      have h0_abs : |(0 : ℝ)| < oc.δ := by rw [abs_zero]; exact hδ
      have hz_abs : |(Ψ (0, x)).2| < oc.δ := by simpa [x_pt] using hxpt_dom.2
      simpa using (openAxisF5_slice_derivs oc h0_abs hz_abs).2.2.2.2.2
    exact ⟨hrod, p_x, hpx_UM, horb_px, hpx_notreg, hpx_stab⟩
  have hcov : ∀ V_M : Set S.M, IsOpen V_M → p₀ ∈ V_M →
      ∃ a'' b'' : ℝ, 0 < a'' ∧ 0 < b'' ∧
        Ioo 0 a'' ×ˢ Ioo (x₀ - b'') (x₀ + b'') ⊆
          (fun q => (weylMapB raw.nhc (c1.proj q)).1) '' (V_M ∩ regularExterior S) := by
    intro V_M hVM hp₀_VM
    have hσ_cont0 : ContinuousAt (openAxisSigma oc) (0, 0) :=
      (hσ_sm_Q1.contMDiffAt (hQ₁_open.mem_nhds h0_Q1)).continuousAt
    have hσ0_VM : openAxisSigma oc (0, 0) ∈ V_M := by simpa [openAxisSigma, oc.map_zero] using hp₀_VM
    have hcomp_cont : ContinuousAt (openAxisSigma oc ∘ Ψ) (0, x₀) :=
      (show ContinuousAt (openAxisSigma oc) (Ψ (0, x₀)) by rwa [hΨ0']).comp hΨ_cont0
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (hWraw_open.mem_nhds h0x0_Wraw)
        (hcomp_cont.preimage_mem_nhds
          (show V_M ∈ 𝓝 ((openAxisSigma oc ∘ Ψ) (0, x₀)) by
            simp only [Function.comp_def, hΨ0']; exact hVM.mem_nhds hσ0_VM)))
    refine ⟨η / 2, η / 2, half_pos hη_pos, half_pos hη_pos, ?_⟩
    intro w hw
    have hw_ball : w ∈ ball (0, x₀) η := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simp only [Real.dist_eq, sub_zero]; rw [abs_lt]; constructor <;> linarith [hw.1.1, hw.1.2],
        by simp only [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith [hw.2.1, hw.2.2]⟩
    have hw_raw : w ∈ W_raw := (hη hw_ball).1
    have hΨw_pos := hΨ_pos w ⟨⟨hw.1.1, hw_raw.1.2⟩, hw_raw.2⟩
    have hΨw_Q1 := (hΨ_prop w hw_raw).1
    have hΨw_reg := hσ_reg_pos (Ψ w) ⟨⟨hΨw_pos, hΨw_Q1.1.2⟩, hΨw_Q1.2⟩
    refine ⟨openAxisSigma oc (Ψ w), ⟨(hη hw_ball).2, hΨw_reg⟩, ?_⟩
    exact Prod.ext ((hy_eq (Ψ w) ⟨⟨hΨw_pos, hΨw_Q1.1.2⟩, hΨw_Q1.2⟩).symm.trans (hΨ_prop w hw_raw).2.1)
      ((hx_eq (Ψ w) ⟨⟨hΨw_pos, hΨw_Q1.1.2⟩, hΨw_Q1.2⟩).symm.trans (hΨ_prop w hw_raw).2.2.1)
  exact ⟨x₀, a', b', U_M, ha'_pos, hb'_pos, hUM_open, hp₀_UM, hUM_ext, hUM_dense,
    fun p hp => by rw [horb_eq_φ hp]; exact hUM_tendsto p hp,
    hφ_cont.congr horb_eq_φ, horb_p0, hgram_p0, hrod_all, hcov⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
