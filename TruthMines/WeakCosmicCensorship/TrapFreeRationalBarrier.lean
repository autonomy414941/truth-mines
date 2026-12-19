module

public import TruthMines.WeakCosmicCensorship.TrapFreeSeedODE
public import TruthMines.WeakCosmicCensorship.TrapFreeBarrierCert
public import TruthMines.WeakCosmicCensorship.TrappedSurfaceBarrier

/-!
# Soundness of the Global Rational Non-Trapping Barrier and Kasner Core Matching

This module proves the analytic soundness of the quadratic-Taylor / degree-6 Chebyshev rational
barrier certificates (`TrapFreeBarrierDefs.lean`..`TrapFreeBarrierCert.lean`), derives the exact
first- and second-order 3D covariant differential-geometric identities for the punctured-domain
rational barrier
$$\Phi(y) = \|y\|^2 \bigl(A(z) + \alpha_1(\|y\|^2) B(z) + \alpha_2(\|y\|^2) D(z)\bigr), \qquad
  z = \frac{y_2^2}{\|y\|^2}$$
on `trapFreeAfSeed`, proves that **no** compact embedded `C²` closed `2`-surface `S : ClosedSurface3`
of *any* topology, genus, or geometry is trapped in `(gNeck n trapFreeAfSeed.gSeed, kNeck n trapFreeAfSeed.kSeed)`
for any compression index `n : ℕ` (`no_trapped_surface_trapFreeNeck3`), and establishes exact
synchronous `3 + 1` Cauchy initial-data matching to `kasnerMetric4` on the compressed core ball
`B(0, (126 / 125) r₀)` (`inducesSynchronousData3_trapFreeNeck_core`).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Metric Set
open TruthMines.VacuumTrappedSurfaces
open scoped ContDiff Real Topology

namespace TruthMines.WeakCosmicCensorship

/-! ### 1. Table-free Chebyshev bounds, Horner shift, and 1D quadratic Taylor enclosure -/

private def rbChebTU : Nat → ℝ → ℝ × ℝ
  | 0, _ => (1, 0)
  | n + 1, u =>
    let p := rbChebTU n u
    (u * p.1 - (1 - u ^ 2) * p.2, p.1 + u * p.2)

private def rbChebT (n : Nat) (u : ℝ) : ℝ := (rbChebTU n u).1

private lemma pell_rbChebTU (n : Nat) (u : ℝ) :
    (rbChebTU n u).1 ^ 2 + (1 - u ^ 2) * (rbChebTU n u).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [rbChebTU]
  | succ n ih =>
    simp only [rbChebTU]
    calc (u * (rbChebTU n u).1 - (1 - u ^ 2) * (rbChebTU n u).2) ^ 2 +
          (1 - u ^ 2) * ((rbChebTU n u).1 + u * (rbChebTU n u).2) ^ 2
        = ((rbChebTU n u).1 ^ 2 + (1 - u ^ 2) * (rbChebTU n u).2 ^ 2) := by ring
      _ = 1 := ih

private lemma abs_rbChebT_le_one {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (n : Nat) :
    |rbChebT n u| ≤ 1 := by
  unfold rbChebT
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hrem : 0 ≤ (1 - u ^ 2) * (rbChebTU n u).2 ^ 2 := mul_nonneg h1u (sq_nonneg _)
  have hpell := pell_rbChebTU n u
  have hsq : (rbChebTU n u).1 ^ 2 ≤ 1 ^ 2 := by linarith
  simpa using sq_le_sq.mp hsq

private lemma two_mul_rbChebT_zero (u : ℝ) :
    2 * u * rbChebT 0 u = 2 * rbChebT 1 u := by
  simp [rbChebT, rbChebTU]

private lemma two_mul_rbChebT_succ (n : Nat) (u : ℝ) :
    2 * u * rbChebT (n + 1) u = rbChebT (n + 2) u + rbChebT n u := by
  simp only [rbChebT, rbChebTU]; ring

private def rbEvalChebFrom : Nat → List Int → ℝ → ℝ
  | _, [], _ => 0
  | k, c :: cs, u => (c : ℝ) * rbChebT k u + rbEvalChebFrom (k + 1) cs u

private lemma rbEvalChebFrom_chebAddAt (k idx : Nat) (v : Int) (cs : List Int) (u : ℝ) :
    rbEvalChebFrom k (chebAddAt idx v cs) u =
      rbEvalChebFrom k cs u + (v : ℝ) * rbChebT (k + idx) u := by
  induction idx generalizing k cs with
  | zero =>
    cases cs with
    | nil => simp [chebAddAt, rbEvalChebFrom]
    | cons c rest => simp only [chebAddAt, rbEvalChebFrom, Nat.add_zero]; push_cast; ring
  | succ idx ih =>
    cases cs with
    | nil =>
      simp only [chebAddAt, rbEvalChebFrom, ih (k + 1) []]
      have hk : k + 1 + idx = k + (idx + 1) := by omega
      rw [hk]; push_cast; ring
    | cons c rest =>
      simp only [chebAddAt, rbEvalChebFrom, ih (k + 1) rest]
      have hk : k + 1 + idx = k + (idx + 1) := by omega
      rw [hk]; ring

private lemma rbEvalChebFrom_chebMul2xAux (cs : List Int) (u : ℝ) :
    ∀ k : Nat, rbEvalChebFrom 0 (chebMul2xAux k cs) u = 2 * u * rbEvalChebFrom k cs u := by
  induction cs with
  | nil => intro k; simp [chebMul2xAux, rbEvalChebFrom]
  | cons c rest ih =>
    intro k
    cases k with
    | zero =>
      simp only [chebMul2xAux, rbEvalChebFrom_chebAddAt, Nat.zero_add, ih 1, rbEvalChebFrom]
      have h0 := two_mul_rbChebT_zero u
      push_cast; linear_combination -(c : ℝ) * h0
    | succ k =>
      simp only [chebMul2xAux, rbEvalChebFrom_chebAddAt, Nat.zero_add, ih (k + 2), rbEvalChebFrom]
      have hs := two_mul_rbChebT_succ k u
      change 2 * u * rbEvalChebFrom (k + 2) rest u + (c : ℝ) * rbChebT k u +
          (c : ℝ) * rbChebT (k + 2) u =
        2 * u * ((c : ℝ) * rbChebT (k + 1) u + rbEvalChebFrom (k + 2) rest u)
      linear_combination -(c : ℝ) * hs

private lemma polyToChebVec_spec_rb (p : List Int) (u : ℝ) :
    ((2 : ℝ) ^ polyChebShift p) * evalIntPoly p u =
      rbEvalChebFrom 0 (polyToChebVec p) u := by
  induction p with
  | nil => simp [polyChebShift, polyToChebVec, evalIntPoly, rbEvalChebFrom]
  | cons c cs ih =>
    cases cs with
    | nil => simp [polyChebShift, polyToChebVec, evalIntPoly, rbEvalChebFrom, rbChebT, rbChebTU]
    | cons d rest =>
      simp only [polyChebShift, polyToChebVec]
      rw [rbEvalChebFrom_chebAddAt, Nat.zero_add]
      unfold chebMul2x
      rw [rbEvalChebFrom_chebMul2xAux, ← ih]
      simp only [evalIntPoly, rbChebT, rbChebTU, pow_succ]
      push_cast; ring

private lemma abs_rbEvalChebFrom_le_chebL1 {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (cs : List Int) :
    ∀ k : Nat, |rbEvalChebFrom k cs u| ≤ (chebL1 cs : ℝ) := by
  induction cs with
  | nil => intro k; simp [rbEvalChebFrom, chebL1]
  | cons c rest ih =>
    intro k
    simp only [rbEvalChebFrom, chebL1]
    have hc : |(c : ℝ) * rbChebT k u| ≤ ((|c| : Int) : ℝ) := by
      rw [abs_mul, Int.cast_abs]
      calc |(c : ℝ)| * |rbChebT k u|
          ≤ |(c : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left (abs_rbChebT_le_one hu k) (abs_nonneg _)
        _ = |(c : ℝ)| := mul_one _
    calc |(c : ℝ) * rbChebT k u + rbEvalChebFrom (k + 1) rest u|
        ≤ |(c : ℝ) * rbChebT k u| + |rbEvalChebFrom (k + 1) rest u| := abs_add_le _ _
      _ ≤ ((|c| : Int) : ℝ) + (chebL1 rest : ℝ) := add_le_add hc (ih (k + 1))
      _ = (((|c| + chebL1 rest : Int)) : ℝ) := by push_cast; ring

private lemma chebMinLb_le_rbEvalChebFrom {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (cs : List Int) :
    (chebMinLb cs : ℝ) ≤ rbEvalChebFrom 0 cs u := by
  cases cs with
  | nil => simp [chebMinLb, rbEvalChebFrom]
  | cons c0 rest =>
    simp only [chebMinLb, rbEvalChebFrom, rbChebT, rbChebTU, mul_one]
    have h := (abs_le.mp (abs_rbEvalChebFrom_le_chebL1 hu rest 1)).1
    push_cast; linarith

private lemma fastPolyHiB_spec {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (degS : Nat) (extraDen : Int) (hextra : 0 < extraDen) (p : List Int) :
    |evalIntPoly p u| / (((seedS : ℝ) ^ degS) * (extraDen : ℝ)) ≤
      ((fastPolyHiB degS extraDen p : Int) : ℝ) / (seedB : ℝ) := by
  unfold fastPolyHiB
  dsimp only
  set sh := polyChebShift p
  set ch := polyToChebVec p
  have hS : (0 : Int) < seedS := by decide
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hden_pos : (0 : Int) < (seedS ^ degS) * extraDen * ((2 : Int) ^ sh) :=
    mul_pos (mul_pos (pow_pos hS degS) hextra) (pow_pos (by decide) sh)
  have hdenR : (0 : ℝ) < (((seedS ^ degS) * extraDen * ((2 : Int) ^ sh) : Int) : ℝ) := by
    exact_mod_cast hden_pos
  have hspec := polyToChebVec_spec_rb p u
  have habs_ch : (2 : ℝ) ^ sh * |evalIntPoly p u| ≤ (chebL1 ch : ℝ) := by
    have h1 := abs_rbEvalChebFrom_le_chebL1 hu ch 0
    rw [← hspec, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ sh)] at h1
    exact h1
  have h1 := div_le_div_of_nonneg_right
    (div_le_edivHi (chebL1 ch * seedB) ((seedS ^ degS) * extraDen * ((2 : Int) ^ sh)) hden_pos)
    (le_of_lt hBR)
  have h2 : |evalIntPoly p u| / (((seedS : ℝ) ^ degS) * (extraDen : ℝ)) ≤
      (((chebL1 ch * seedB : Int) : ℝ) /
        (((seedS ^ degS) * extraDen * ((2 : Int) ^ sh) : Int) : ℝ)) / (seedB : ℝ) := by
    have hrw : (((chebL1 ch * seedB : Int) : ℝ) /
        (((seedS ^ degS) * extraDen * ((2 : Int) ^ sh) : Int) : ℝ)) / (seedB : ℝ) =
        (chebL1 ch : ℝ) / (((seedS : ℝ) ^ degS) * (extraDen : ℝ) * ((2 : ℝ) ^ sh)) := by
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hdenR]
    rw [hrw]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    have hbase : (0 : ℝ) < ((seedS : ℝ) ^ degS) * (extraDen : ℝ) :=
      mul_pos (pow_pos seedS_pos degS) (by exact_mod_cast hextra)
    rw [div_le_div_iff₀ hbase (mul_pos hbase h2p)]
    nlinarith
  exact h2.trans h1

private lemma fastPolyLoB_spec {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (degS : Nat) (extraDen : Int) (hextra : 0 < extraDen) (p : List Int) :
    ((fastPolyLoB degS extraDen p : Int) : ℝ) / (seedB : ℝ) ≤
      evalIntPoly p u / (((seedS : ℝ) ^ degS) * (extraDen : ℝ)) := by
  unfold fastPolyLoB
  dsimp only
  set sh := polyChebShift p
  set ch := polyToChebVec p
  have hS : (0 : Int) < seedS := by decide
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hden_pos : (0 : Int) < (seedS ^ degS) * extraDen * ((2 : Int) ^ sh) :=
    mul_pos (mul_pos (pow_pos hS degS) hextra) (pow_pos (by decide) sh)
  have hdenR : (0 : ℝ) < (((seedS ^ degS) * extraDen * ((2 : Int) ^ sh) : Int) : ℝ) := by
    exact_mod_cast hden_pos
  have hspec := polyToChebVec_spec_rb p u
  have hmin_ch : (chebMinLb ch : ℝ) ≤ (2 : ℝ) ^ sh * evalIntPoly p u := by
    have h1 := chebMinLb_le_rbEvalChebFrom hu ch
    rwa [← hspec] at h1
  have h1 := div_le_div_of_nonneg_right
    (edivLo_le_div (chebMinLb ch * seedB) ((seedS ^ degS) * extraDen * ((2 : Int) ^ sh)) hden_pos)
    (le_of_lt hBR)
  have h2 : (((chebMinLb ch * seedB : Int) : ℝ) /
      (((seedS ^ degS) * extraDen * ((2 : Int) ^ sh) : Int) : ℝ)) / (seedB : ℝ) ≤
      evalIntPoly p u / (((seedS : ℝ) ^ degS) * (extraDen : ℝ)) := by
    have hrw : (((chebMinLb ch * seedB : Int) : ℝ) /
        (((seedS ^ degS) * extraDen * ((2 : Int) ^ sh) : Int) : ℝ)) / (seedB : ℝ) =
        (chebMinLb ch : ℝ) / (((seedS : ℝ) ^ degS) * (extraDen : ℝ) * ((2 : ℝ) ^ sh)) := by
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hdenR]
    rw [hrw]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
    have hbase : (0 : ℝ) < ((seedS : ℝ) ^ degS) * (extraDen : ℝ) :=
      mul_pos (pow_pos seedS_pos degS) (by exact_mod_cast hextra)
    rw [div_le_div_iff₀ (mul_pos hbase h2p) hbase]
    nlinarith
  exact h1.trans h2

private lemma polyShiftHorner_spec (p : List Int) (c0 zDen : Int) (hz : 0 < zDen) (u : ℝ) :
    0 < (polyShiftHorner p c0 zDen).2 ∧
    evalIntPoly p (((c0 : ℝ) + u) / (zDen : ℝ)) =
      evalIntPoly (polyShiftHorner p c0 zDen).1 u /
        (((polyShiftHorner p c0 zDen).2 : Int) : ℝ) := by
  induction p with
  | nil => simp [polyShiftHorner, evalIntPoly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [polyShiftHorner, evalIntPoly]
    | cons d rest =>
      simp only [polyShiftHorner]
      obtain ⟨hpow_pos, hval⟩ := ih
      set csPoly := (polyShiftHorner (d :: rest) c0 zDen).1
      set csPow := (polyShiftHorner (d :: rest) c0 zDen).2
      have hzR : (0 : ℝ) < (zDen : ℝ) := by exact_mod_cast hz
      have hpowR : (0 : ℝ) < (csPow : ℝ) := by exact_mod_cast hpow_pos
      refine ⟨mul_pos hz hpow_pos, ?_⟩
      change (c : ℝ) + (((c0 : ℝ) + u) / (zDen : ℝ)) * evalIntPoly (d :: rest) (((c0 : ℝ) + u) / (zDen : ℝ)) =
        evalIntPoly (polyAdd [c * (zDen * csPow)] (polyMul [c0, 1] csPoly)) u /
          (((zDen * csPow : Int)) : ℝ)
      rw [hval]
      simp only [evalIntPoly_polyAdd, evalIntPoly_polyMul, evalIntPoly]
      push_cast
      field_simp [ne_of_gt hzR, ne_of_gt hpowR]
      ring

private lemma supOn01B_spec {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (p : List Int) (baseDen : Int) (hbase : 0 < baseDen) :
    |evalIntPoly p z| / (baseDen : ℝ) ≤ ((supOn01B p baseDen : Int) : ℝ) / (seedB : ℝ) := by
  unfold supOn01B
  dsimp only
  set u : ℝ := 2 * z - 1
  have hu : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [u]; linarith [hz.1], by dsimp [u]; linarith [hz.2]⟩
  have hzu : ((1 : Int) : ℝ) + u = (2 : ℝ) * z := by dsimp [u]; push_cast; ring
  have hz_eq : z = (((1 : Int) : ℝ) + u) / ((2 : Int) : ℝ) := by push_cast at hzu ⊢; linarith
  obtain ⟨hppow, hshift⟩ := polyShiftHorner_spec p 1 2 (by decide) u
  set pu := (polyShiftHorner p 1 2).1
  set ppow := (polyShiftHorner p 1 2).2
  have hppowR : (0 : ℝ) < (ppow : ℝ) := by exact_mod_cast hppow
  have hbaseR : (0 : ℝ) < (baseDen : ℝ) := by exact_mod_cast hbase
  have hhi := fastPolyHiB_spec hu 0 (baseDen * ppow) (mul_pos hbase hppow) pu
  rw [hz_eq, hshift, abs_div, abs_of_pos hppowR]
  have hrw : |evalIntPoly pu u| / (ppow : ℝ) / (baseDen : ℝ) =
      |evalIntPoly pu u| / (((seedS : ℝ) ^ (0 : Nat)) * ((baseDen * ppow : Int) : ℝ)) := by
    push_cast; field_simp [ne_of_gt hppowR, ne_of_gt hbaseR]
  rwa [hrw]

private lemma evalPolyRat_spec (p : List Int) (c0 zDen : Int) (hz : 0 < zDen) :
    0 < (evalPolyRat p c0 zDen).2 ∧
    ((evalPolyRat p c0 zDen).1 : ℝ) / ((evalPolyRat p c0 zDen).2 : ℝ) =
      evalIntPoly p ((c0 : ℝ) / (zDen : ℝ)) := by
  induction p with
  | nil => simp [evalPolyRat, evalIntPoly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [evalPolyRat, evalIntPoly]
    | cons d rest =>
      simp only [evalPolyRat]
      obtain ⟨hpw_pos, hval⟩ := ih
      set v := (evalPolyRat (d :: rest) c0 zDen).1
      set pw := (evalPolyRat (d :: rest) c0 zDen).2
      have hzR : (0 : ℝ) < (zDen : ℝ) := by exact_mod_cast hz
      have hpwR : (0 : ℝ) < (pw : ℝ) := by exact_mod_cast hpw_pos
      refine ⟨mul_pos hz hpw_pos, ?_⟩
      change (((c * (zDen * pw) + c0 * v : Int)) : ℝ) / (((zDen * pw : Int)) : ℝ) =
        (c : ℝ) + ((c0 : ℝ) / (zDen : ℝ)) * evalIntPoly (d :: rest) ((c0 : ℝ) / (zDen : ℝ))
      rw [← hval]
      push_cast
      field_simp [ne_of_gt hzR, ne_of_gt hpwR]

private lemma quad_taylor_bound_on_01 (p : List Int) {M3 z0 z : ℝ}
    (_hM3 : 0 ≤ M3)
    (hb3 : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |evalIntPoly (polyDeriv (polyDeriv (polyDeriv p))) w| ≤ M3)
    (hz0 : z0 ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let p1 := polyDeriv p
    let p2 := polyDeriv p1
    |evalIntPoly p z -
      (evalIntPoly p z0 + evalIntPoly p1 z0 * (z - z0) +
        (1 / 2 : ℝ) * evalIntPoly p2 z0 * (z - z0) ^ 2)| ≤
      (M3 / 6) * |z - z0| ^ 3 := by
  dsimp only
  set p1 := polyDeriv p
  set p2 := polyDeriv p1
  set p3 := polyDeriv p2
  let R : ℝ → ℝ := fun w =>
    evalIntPoly p w -
      (evalIntPoly p z0 + evalIntPoly p1 z0 * (w - z0) +
        (1 / 2 : ℝ) * evalIntPoly p2 z0 * (w - z0) ^ 2)
  let R1 : ℝ → ℝ := fun w =>
    evalIntPoly p1 w - (evalIntPoly p1 z0 + evalIntPoly p2 z0 * (w - z0))
  let R2 : ℝ → ℝ := fun w => evalIntPoly p2 w - evalIntPoly p2 z0
  have hdR2 : ∀ w : ℝ, HasDerivAt R2 (evalIntPoly p3 w) w := fun w =>
    ((hasDerivAt_evalIntPoly p2 w).sub_const _).congr_deriv rfl
  have hdR1 : ∀ w : ℝ, HasDerivAt R1 (R2 w) w := fun w => by
    have hlin : HasDerivAt (fun s => evalIntPoly p1 z0 + evalIntPoly p2 z0 * (s - z0))
        (evalIntPoly p2 z0) w :=
      (((hasDerivAt_id w).sub_const z0).const_mul (evalIntPoly p2 z0)).const_add _
        |>.congr_deriv (by ring)
    exact (hasDerivAt_evalIntPoly p1 w).sub hlin
  have hdR : ∀ w : ℝ, HasDerivAt R (R1 w) w := fun w => by
    have hsub : HasDerivAt (fun s => s - z0) 1 w := (hasDerivAt_id w).sub_const z0
    have hq : HasDerivAt
        (fun s => evalIntPoly p z0 + evalIntPoly p1 z0 * (s - z0) +
          (1 / 2 : ℝ) * evalIntPoly p2 z0 * (s - z0) ^ 2)
        (evalIntPoly p1 z0 + evalIntPoly p2 z0 * (w - z0)) w :=
      (((hsub.const_mul (evalIntPoly p1 z0)).const_add (evalIntPoly p z0)).add
        ((hsub.pow 2).const_mul ((1 / 2 : ℝ) * evalIntPoly p2 z0))).congr_deriv (by ring)
    exact (hasDerivAt_evalIntPoly p w).sub hq
  have hR0 : R z0 = 0 := by dsimp [R]; ring
  have hR10 : R1 z0 = 0 := by dsimp [R1]; ring
  have hR20 : R2 z0 = 0 := by dsimp [R2]; ring
  have hmono_ge0 : ∀ {a b : ℝ} {g g' : ℝ → ℝ}, a ≤ b →
      (∀ w, HasDerivAt g (g' w) w) → (∀ w ∈ Set.Icc a b, 0 ≤ g' w) → 0 ≤ g a →
      ∀ w ∈ Set.Icc a b, 0 ≤ g w := by
    intro a b g g' hab hdg hnn hga w hw
    have hm : MonotoneOn g (Set.Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s _ => (hdg s).continuousAt.continuousWithinAt)
      (fun s _ => (hdg s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hdg s).deriv]; exact hnn s (interior_subset hs))
    exact le_trans hga (hm ⟨le_rfl, hab⟩ hw hw.1)
  have hanti_ge0 : ∀ {a b : ℝ} {g g' : ℝ → ℝ}, a ≤ b →
      (∀ w, HasDerivAt g (g' w) w) → (∀ w ∈ Set.Icc a b, g' w ≤ 0) → 0 ≤ g b →
      ∀ w ∈ Set.Icc a b, 0 ≤ g w := by
    intro a b g g' hab hdg hnp hgb w hw
    have ha : AntitoneOn g (Set.Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s _ => (hdg s).continuousAt.continuousWithinAt)
      (fun s _ => (hdg s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hdg s).deriv]; exact hnp s (interior_subset hs))
    exact le_trans hgb (ha hw ⟨hab, le_rfl⟩ hw.2)
  rcases le_total z0 z with hle | hge
  · have hsub01 : ∀ w ∈ Set.Icc z0 z, w ∈ Set.Icc (0 : ℝ) 1 :=
      fun w hw => ⟨le_trans hz0.1 hw.1, le_trans hw.2 hz.2⟩
    have h2_hi : ∀ w ∈ Set.Icc z0 z, R2 w ≤ M3 * (w - z0) := by
      intro w hw
      have h := hmono_ge0 hle
        (g := fun s => M3 * (s - z0) - R2 s) (g' := fun s => M3 - evalIntPoly p3 s)
        (fun s => ((((hasDerivAt_id s).sub_const z0).const_mul M3).sub (hdR2 s)).congr_deriv (by ring))
        (fun s hs => by linarith [(abs_le.mp (hb3 s (hsub01 s hs))).2])
        (by simp [hR20]) w hw
      linarith
    have h2_lo : ∀ w ∈ Set.Icc z0 z, -(M3 * (w - z0)) ≤ R2 w := by
      intro w hw
      have h := hmono_ge0 hle
        (g := fun s => M3 * (s - z0) + R2 s) (g' := fun s => M3 + evalIntPoly p3 s)
        (fun s => ((((hasDerivAt_id s).sub_const z0).const_mul M3).add (hdR2 s)).congr_deriv (by ring))
        (fun s hs => by linarith [(abs_le.mp (hb3 s (hsub01 s hs))).1])
        (by simp [hR20]) w hw
      linarith
    have h1_hi : ∀ w ∈ Set.Icc z0 z, R1 w ≤ (M3 / 2) * (w - z0) ^ 2 := by
      intro w hw
      have h := hmono_ge0 hle
        (g := fun s => (M3 / 2) * (s - z0) ^ 2 - R1 s) (g' := fun s => M3 * (s - z0) - R2 s)
        (fun s => (((((hasDerivAt_id s).sub_const z0).pow 2).const_mul (M3 / 2)).sub (hdR1 s)).congr_deriv
          (by dsimp only [id]; ring))
        (fun s hs => by linarith [h2_hi s hs])
        (by simp [hR10]) w hw
      linarith
    have h1_lo : ∀ w ∈ Set.Icc z0 z, -((M3 / 2) * (w - z0) ^ 2) ≤ R1 w := by
      intro w hw
      have h := hmono_ge0 hle
        (g := fun s => (M3 / 2) * (s - z0) ^ 2 + R1 s) (g' := fun s => M3 * (s - z0) + R2 s)
        (fun s => (((((hasDerivAt_id s).sub_const z0).pow 2).const_mul (M3 / 2)).add (hdR1 s)).congr_deriv
          (by dsimp only [id]; ring))
        (fun s hs => by linarith [h2_lo s hs])
        (by simp [hR10]) w hw
      linarith
    have h0_hi : R z ≤ (M3 / 6) * (z - z0) ^ 3 := by
      have h := hmono_ge0 hle
        (g := fun s => (M3 / 6) * (s - z0) ^ 3 - R s) (g' := fun s => (M3 / 2) * (s - z0) ^ 2 - R1 s)
        (fun s => (((((hasDerivAt_id s).sub_const z0).pow 3).const_mul (M3 / 6)).sub (hdR s)).congr_deriv
          (by dsimp only [id]; ring))
        (fun s hs => by linarith [h1_hi s hs])
        (by simp [hR0]) z ⟨hle, le_rfl⟩
      linarith
    have h0_lo : -((M3 / 6) * (z - z0) ^ 3) ≤ R z := by
      have h := hmono_ge0 hle
        (g := fun s => (M3 / 6) * (s - z0) ^ 3 + R s) (g' := fun s => (M3 / 2) * (s - z0) ^ 2 + R1 s)
        (fun s => (((((hasDerivAt_id s).sub_const z0).pow 3).const_mul (M3 / 6)).add (hdR s)).congr_deriv
          (by dsimp only [id]; ring))
        (fun s hs => by linarith [h1_lo s hs])
        (by simp [hR0]) z ⟨hle, le_rfl⟩
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact abs_le.mpr ⟨h0_lo, h0_hi⟩
  · have hsub01 : ∀ w ∈ Set.Icc z z0, w ∈ Set.Icc (0 : ℝ) 1 :=
      fun w hw => ⟨le_trans hz.1 hw.1, le_trans hw.2 hz0.2⟩
    have h2_hi : ∀ w ∈ Set.Icc z z0, R2 w ≤ M3 * (z0 - w) := by
      intro w hw
      have h := hanti_ge0 hge
        (g := fun s => M3 * (z0 - s) - R2 s) (g' := fun s => -(M3 + evalIntPoly p3 s))
        (fun s => ((((hasDerivAt_const s z0).sub (hasDerivAt_id s)).const_mul M3).sub (hdR2 s)).congr_deriv
          (by ring))
        (fun s hs => by linarith [(abs_le.mp (hb3 s (hsub01 s hs))).1])
        (by simp [hR20]) w hw
      linarith
    have h2_lo : ∀ w ∈ Set.Icc z z0, -(M3 * (z0 - w)) ≤ R2 w := by
      intro w hw
      have h := hanti_ge0 hge
        (g := fun s => M3 * (z0 - s) + R2 s) (g' := fun s => -(M3 - evalIntPoly p3 s))
        (fun s => ((((hasDerivAt_const s z0).sub (hasDerivAt_id s)).const_mul M3).add (hdR2 s)).congr_deriv
          (by ring))
        (fun s hs => by linarith [(abs_le.mp (hb3 s (hsub01 s hs))).2])
        (by simp [hR20]) w hw
      linarith
    have h1_hi : ∀ w ∈ Set.Icc z z0, R1 w ≤ (M3 / 2) * (z0 - w) ^ 2 := by
      intro w hw
      have h := hanti_ge0 hge
        (g := fun s => (M3 / 2) * (z0 - s) ^ 2 - R1 s) (g' := fun s => -(M3 * (z0 - s) + R2 s))
        (fun s => (((((hasDerivAt_const s z0).sub (hasDerivAt_id s)).pow 2).const_mul (M3 / 2)).sub (hdR1 s)).congr_deriv
          (by dsimp only [Pi.sub_apply, id]; ring))
        (fun s hs => by linarith [h2_lo s hs])
        (by simp [hR10]) w hw
      linarith
    have h1_lo : ∀ w ∈ Set.Icc z z0, -((M3 / 2) * (z0 - w) ^ 2) ≤ R1 w := by
      intro w hw
      have h := hanti_ge0 hge
        (g := fun s => (M3 / 2) * (z0 - s) ^ 2 + R1 s) (g' := fun s => -(M3 * (z0 - s) - R2 s))
        (fun s => (((((hasDerivAt_const s z0).sub (hasDerivAt_id s)).pow 2).const_mul (M3 / 2)).add (hdR1 s)).congr_deriv
          (by dsimp only [Pi.sub_apply, id]; ring))
        (fun s hs => by linarith [h2_hi s hs])
        (by simp [hR10]) w hw
      linarith
    have h0_hi : R z ≤ (M3 / 6) * (z0 - z) ^ 3 := by
      have h := hanti_ge0 hge
        (g := fun s => (M3 / 6) * (z0 - s) ^ 3 - R s) (g' := fun s => -((M3 / 2) * (z0 - s) ^ 2 + R1 s))
        (fun s => (((((hasDerivAt_const s z0).sub (hasDerivAt_id s)).pow 3).const_mul (M3 / 6)).sub (hdR s)).congr_deriv
          (by dsimp only [Pi.sub_apply, id]; ring))
        (fun s hs => by linarith [h1_lo s hs])
        (by simp [hR0]) z ⟨le_rfl, hge⟩
      linarith
    have h0_lo : -((M3 / 6) * (z0 - z) ^ 3) ≤ R z := by
      have h := hanti_ge0 hge
        (g := fun s => (M3 / 6) * (z0 - s) ^ 3 + R s) (g' := fun s => -((M3 / 2) * (z0 - s) ^ 2 - R1 s))
        (fun s => (((((hasDerivAt_const s z0).sub (hasDerivAt_id s)).pow 3).const_mul (M3 / 6)).add (hdR s)).congr_deriv
          (by dsimp only [Pi.sub_apply, id]; ring))
        (fun s hs => by linarith [h1_hi s hs])
        (by simp [hR0]) z ⟨le_rfl, hge⟩
      linarith
    have habs : |z - z0| = z0 - z := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
    rw [habs]
    exact abs_le.mpr ⟨h0_lo, h0_hi⟩

private lemma div_lt_edivLo_add_one_rb (a d : Int) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((edivLo a d : Int) : ℝ) + 1 := by
  unfold edivLo
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have hmod : a % d < d := Int.emod_lt_of_pos a hd
  have hdiv : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have hle : a ≤ ((a / d) + 1) * d := by linarith
  have hcast : (((a / d + 1) * d : Int) : ℝ) = (((a / d : Int) : ℝ) + 1) * (d : ℝ) := by
    push_cast; ring
  rw [← hcast]
  exact_mod_cast hle

private lemma evalQuadB_spec (p : List Int) (scale c0 zDen : Int)
    (hscale : 0 < scale) (hc0_lo : 1 ≤ c0) (hc0_hi : c0 < zDen)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    let (a0B, a1B, a2B, remB) := evalQuadB (prepQuad p scale) c0 zDen
    let z : ℝ := ((c0 : ℝ) + ξ) / (zDen : ℝ)
    let qv : ℝ := ((a0B : ℝ) + (a1B : ℝ) * ξ + (a2B : ℝ) * ξ ^ 2) / (seedB : ℝ)
    0 ≤ remB ∧
    |qv| ≤ (((|a0B| + |a1B| + |a2B| : Int)) : ℝ) / (seedB : ℝ) ∧
    |evalIntPoly p z / (scale : ℝ) - qv| ≤ (remB : ℝ) / (seedB : ℝ) ∧
    |evalIntPoly p z / (scale : ℝ)| ≤
      (((|a0B| + |a1B| + |a2B| + remB : Int)) : ℝ) / (seedB : ℝ) := by
  dsimp only
  unfold evalQuadB prepQuad
  dsimp only
  have hzDen : 0 < zDen := by omega
  have hzDenR : (0 : ℝ) < (zDen : ℝ) := by exact_mod_cast hzDen
  have hscaleR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set p1 := polyDeriv p
  set p2 := polyDeriv p1
  set p3 := polyDeriv p2
  set b3Max := supOn01B p3 (6 * scale)
  obtain ⟨hpw0, hv0_eq⟩ := evalPolyRat_spec p c0 zDen hzDen
  obtain ⟨hpw1, hv1_eq⟩ := evalPolyRat_spec p1 c0 zDen hzDen
  obtain ⟨hpw2, hv2_eq⟩ := evalPolyRat_spec p2 c0 zDen hzDen
  set v0 := (evalPolyRat p c0 zDen).1; set pw0 := (evalPolyRat p c0 zDen).2
  set v1 := (evalPolyRat p1 c0 zDen).1; set pw1 := (evalPolyRat p1 c0 zDen).2
  set v2 := (evalPolyRat p2 c0 zDen).1; set pw2 := (evalPolyRat p2 c0 zDen).2
  set a0B := edivLo (v0 * seedB) (scale * pw0)
  set a1B := edivLo (v1 * seedB) (scale * pw1 * zDen)
  set a2B := edivLo (v2 * seedB) (2 * scale * pw2 * zDen * zDen)
  set remB := edivHi b3Max (zDen * zDen * zDen) + 3
  set z0 : ℝ := (c0 : ℝ) / (zDen : ℝ)
  set z : ℝ := ((c0 : ℝ) + ξ) / (zDen : ℝ)
  have hz0_mem : z0 ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [z0]
    exact ⟨div_nonneg (by exact_mod_cast (by omega : (0 : Int) ≤ c0)) (le_of_lt hzDenR),
      (div_le_one hzDenR).mpr (by exact_mod_cast (le_of_lt hc0_hi))⟩
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [z]
    rw [Set.mem_Icc, le_div_iff₀ hzDenR, div_le_iff₀ hzDenR]
    have hc01 : (1 : ℝ) ≤ (c0 : ℝ) := by exact_mod_cast hc0_lo
    have hc0d : (c0 : ℝ) + 1 ≤ (zDen : ℝ) := by exact_mod_cast hc0_hi
    exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hb3_nn : 0 ≤ b3Max := by
    have h0 := supOn01B_spec (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) p3 (6 * scale)
      (mul_pos (by decide) hscale)
    have hnn : (0 : ℝ) ≤ (b3Max : ℝ) / (seedB : ℝ) :=
      le_trans (div_nonneg (abs_nonneg _) (by positivity)) h0
    have hm := mul_nonneg hnn (le_of_lt hBR)
    rw [div_mul_cancel₀ _ (ne_of_gt hBR)] at hm
    exact_mod_cast hm
  have hrem_nn : 0 ≤ remB := by
    dsimp [remB]
    have hcube : 0 < zDen * zDen * zDen := mul_pos (mul_pos hzDen hzDen) hzDen
    have hcubeR : (0 : ℝ) ≤ ((zDen * zDen * zDen : Int) : ℝ) := by exact_mod_cast le_of_lt hcube
    have h1 : (0 : ℝ) ≤ ((edivHi b3Max (zDen * zDen * zDen) : Int) : ℝ) :=
      le_trans (div_nonneg (by exact_mod_cast hb3_nn) hcubeR)
        (div_le_edivHi b3Max _ hcube)
    have h1i : 0 ≤ edivHi b3Max (zDen * zDen * zDen) := by exact_mod_cast h1
    omega
  have hξ_abs : |ξ| ≤ 1 := abs_le.mpr hξ
  have hξ2_abs : |ξ ^ 2| ≤ 1 := by
    rw [abs_pow]
    calc |ξ| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg ξ) hξ_abs 2
      _ = 1 := one_pow 2
  set qv : ℝ := ((a0B : ℝ) + (a1B : ℝ) * ξ + (a2B : ℝ) * ξ ^ 2) / (seedB : ℝ)
  have hqv_abs : |qv| ≤ (((|a0B| + |a1B| + |a2B| : Int)) : ℝ) / (seedB : ℝ) := by
    dsimp [qv]
    rw [abs_div, abs_of_pos hBR]
    apply div_le_div_of_nonneg_right _ (le_of_lt hBR)
    have ht1 := abs_add_le ((a0B : ℝ) + (a1B : ℝ) * ξ) ((a2B : ℝ) * ξ ^ 2)
    have ht2 := abs_add_le (a0B : ℝ) ((a1B : ℝ) * ξ)
    have hm1 : |(a1B : ℝ) * ξ| ≤ |(a1B : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hξ_abs
    have hm2 : |(a2B : ℝ) * ξ ^ 2| ≤ |(a2B : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hξ2_abs
    push_cast [Int.cast_abs]; linarith
  -- Quadratic Taylor remainder + 3 floor rounding errors:
  let M3 : ℝ := ((b3Max : ℝ) / (seedB : ℝ)) * (6 * (scale : ℝ))
  have hb3_nnR : (0 : ℝ) ≤ (b3Max : ℝ) := by exact_mod_cast hb3_nn
  have hM3_nn : 0 ≤ M3 := by dsimp [M3]; positivity
  have hb3_on01 : ∀ w ∈ Set.Icc (0 : ℝ) 1, |evalIntPoly p3 w| ≤ M3 := by
    intro w hw
    have hs := supOn01B_spec hw p3 (6 * scale) (mul_pos (by decide) hscale)
    have h6s : (0 : ℝ) < ((6 * scale : Int) : ℝ) := by
      exact_mod_cast mul_pos (by decide : (0 : Int) < 6) hscale
    have hm := (div_le_iff₀ h6s).mp hs
    dsimp [M3]; push_cast at hm; linarith
  have htay := quad_taylor_bound_on_01 p hM3_nn hb3_on01 hz0_mem hz_mem
  have hzz0 : z - z0 = ξ / (zDen : ℝ) := by dsimp [z, z0]; ring
  rw [hzz0] at htay
  -- Exact Taylor coefficients vs `a0B, a1B, a2B`:
  have ha0_err : |evalIntPoly p z0 / (scale : ℝ) - (a0B : ℝ) / (seedB : ℝ)| ≤ 1 / (seedB : ℝ) := by
    have hd : 0 < scale * pw0 := mul_pos hscale hpw0
    have hlo := edivLo_le_div (v0 * seedB) (scale * pw0) hd
    have hhi := div_lt_edivLo_add_one_rb (v0 * seedB) (scale * pw0) hd
    have hpw0R : (0 : ℝ) < (pw0 : ℝ) := by exact_mod_cast hpw0
    have hid : evalIntPoly p z0 / (scale : ℝ) =
        (((v0 * seedB : Int) : ℝ) / ((scale * pw0 : Int) : ℝ)) / (seedB : ℝ) := by
      rw [← hv0_eq]; push_cast; field_simp [ne_of_gt hscaleR, ne_of_gt hpw0R, ne_of_gt hBR]
    rw [hid, abs_le]
    have hlo' := div_le_div_of_nonneg_right hlo (le_of_lt hBR)
    have hhi' := div_le_div_of_nonneg_right hhi (le_of_lt hBR)
    rw [add_div] at hhi'
    exact ⟨by dsimp [a0B]; linarith, by dsimp [a0B]; linarith⟩
  have ha1_err : |(evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ -
      ((a1B : ℝ) / (seedB : ℝ)) * ξ| ≤ 1 / (seedB : ℝ) := by
    have hd : 0 < scale * pw1 * zDen := mul_pos (mul_pos hscale hpw1) hzDen
    have hlo := edivLo_le_div (v1 * seedB) (scale * pw1 * zDen) hd
    have hhi := div_lt_edivLo_add_one_rb (v1 * seedB) (scale * pw1 * zDen) hd
    have hpw1R : (0 : ℝ) < (pw1 : ℝ) := by exact_mod_cast hpw1
    have hid : evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ)) =
        (((v1 * seedB : Int) : ℝ) / ((scale * pw1 * zDen : Int) : ℝ)) / (seedB : ℝ) := by
      rw [← hv1_eq]; push_cast; field_simp [ne_of_gt hscaleR, ne_of_gt hpw1R, ne_of_gt hzDenR, ne_of_gt hBR]
    have hcoef : |evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ)) - (a1B : ℝ) / (seedB : ℝ)| ≤
        1 / (seedB : ℝ) := by
      rw [hid, abs_le]
      have hlo' := div_le_div_of_nonneg_right hlo (le_of_lt hBR)
      have hhi' := div_le_div_of_nonneg_right hhi (le_of_lt hBR)
      rw [add_div] at hhi'
      exact ⟨by dsimp [a1B]; linarith, by dsimp [a1B]; linarith⟩
    calc |(evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ - ((a1B : ℝ) / (seedB : ℝ)) * ξ|
        = |evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ)) - (a1B : ℝ) / (seedB : ℝ)| * |ξ| := by
          rw [← sub_mul, abs_mul]
      _ ≤ (1 / (seedB : ℝ)) * 1 := mul_le_mul hcoef hξ_abs (abs_nonneg _) (by positivity)
      _ = 1 / (seedB : ℝ) := mul_one _
  have ha2_err : |((1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2)) * ξ ^ 2 -
      ((a2B : ℝ) / (seedB : ℝ)) * ξ ^ 2| ≤ 1 / (seedB : ℝ) := by
    have hd : 0 < 2 * scale * pw2 * zDen * zDen :=
      mul_pos (mul_pos (mul_pos (mul_pos (by decide) hscale) hpw2) hzDen) hzDen
    have hlo := edivLo_le_div (v2 * seedB) (2 * scale * pw2 * zDen * zDen) hd
    have hhi := div_lt_edivLo_add_one_rb (v2 * seedB) (2 * scale * pw2 * zDen * zDen) hd
    have hpw2R : (0 : ℝ) < (pw2 : ℝ) := by exact_mod_cast hpw2
    have hid : (1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2) =
        (((v2 * seedB : Int) : ℝ) / ((2 * scale * pw2 * zDen * zDen : Int) : ℝ)) / (seedB : ℝ) := by
      rw [← hv2_eq]; push_cast
      field_simp [ne_of_gt hscaleR, ne_of_gt hpw2R, ne_of_gt hzDenR, ne_of_gt hBR]
    have hcoef : |(1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2) -
        (a2B : ℝ) / (seedB : ℝ)| ≤ 1 / (seedB : ℝ) := by
      rw [hid, abs_le]
      have hlo' := div_le_div_of_nonneg_right hlo (le_of_lt hBR)
      have hhi' := div_le_div_of_nonneg_right hhi (le_of_lt hBR)
      rw [add_div] at hhi'
      exact ⟨by dsimp [a2B]; linarith, by dsimp [a2B]; linarith⟩
    calc |((1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2)) * ξ ^ 2 -
            ((a2B : ℝ) / (seedB : ℝ)) * ξ ^ 2|
        = |(1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2) -
            (a2B : ℝ) / (seedB : ℝ)| * |ξ ^ 2| := by rw [← sub_mul, abs_mul]
      _ ≤ (1 / (seedB : ℝ)) * 1 := mul_le_mul hcoef hξ2_abs (abs_nonneg _) (by positivity)
      _ = 1 / (seedB : ℝ) := mul_one _
  have htay_div : |evalIntPoly p z / (scale : ℝ) -
      (evalIntPoly p z0 / (scale : ℝ) +
        (evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ +
        ((1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2)) * ξ ^ 2)| ≤
      ((edivHi b3Max (zDen * zDen * zDen) : Int) : ℝ) / (seedB : ℝ) := by
    have hlhs : evalIntPoly p z / (scale : ℝ) -
        (evalIntPoly p z0 / (scale : ℝ) +
          (evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ +
          ((1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2)) * ξ ^ 2) =
        (evalIntPoly p z -
          (evalIntPoly p z0 + evalIntPoly p1 z0 * (ξ / (zDen : ℝ)) +
            (1 / 2 : ℝ) * evalIntPoly p2 z0 * (ξ / (zDen : ℝ)) ^ 2)) / (scale : ℝ) := by
      field_simp [ne_of_gt hscaleR, ne_of_gt hzDenR]
    rw [hlhs, abs_div, abs_of_pos hscaleR]
    have h1 := div_le_div_of_nonneg_right htay (le_of_lt hscaleR)
    have hξ3 : |ξ / (zDen : ℝ)| ^ 3 ≤ 1 / (zDen : ℝ) ^ 3 := by
      rw [abs_div, abs_of_pos hzDenR, div_pow]
      exact div_le_div_of_nonneg_right
        (calc |ξ| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg ξ) hξ_abs 3
          _ = 1 := one_pow 3) (by positivity)
    have hcube : 0 < zDen * zDen * zDen := mul_pos (mul_pos hzDen hzDen) hzDen
    have hhi := div_le_div_of_nonneg_right (div_le_edivHi b3Max (zDen * zDen * zDen) hcube) (le_of_lt hBR)
    calc |evalIntPoly p z - (evalIntPoly p z0 + evalIntPoly p1 z0 * (ξ / (zDen : ℝ)) +
            (1 / 2 : ℝ) * evalIntPoly p2 z0 * (ξ / (zDen : ℝ)) ^ 2)| / (scale : ℝ)
        ≤ ((M3 / 6) * |ξ / (zDen : ℝ)| ^ 3) / (scale : ℝ) := h1
      _ ≤ ((M3 / 6) * (1 / (zDen : ℝ) ^ 3)) / (scale : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hξ3 (by positivity)) (le_of_lt hscaleR)
      _ = ((b3Max : ℝ) / ((zDen * zDen * zDen : Int) : ℝ)) / (seedB : ℝ) := by
          dsimp [M3]; push_cast; field_simp [ne_of_gt hscaleR, ne_of_gt hzDenR, ne_of_gt hBR]
      _ ≤ ((edivHi b3Max (zDen * zDen * zDen) : Int) : ℝ) / (seedB : ℝ) := hhi
  have herr_tot : |evalIntPoly p z / (scale : ℝ) - qv| ≤ (remB : ℝ) / (seedB : ℝ) := by
    have hsplit : evalIntPoly p z / (scale : ℝ) - qv =
        (evalIntPoly p z / (scale : ℝ) -
          (evalIntPoly p z0 / (scale : ℝ) +
            (evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ +
            ((1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2)) * ξ ^ 2)) +
        ((evalIntPoly p z0 / (scale : ℝ) - (a0B : ℝ) / (seedB : ℝ)) +
          ((evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ - ((a1B : ℝ) / (seedB : ℝ)) * ξ) +
          (((1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2)) * ξ ^ 2 -
            ((a2B : ℝ) / (seedB : ℝ)) * ξ ^ 2)) := by
      dsimp [qv]; field_simp [ne_of_gt hBR]; ring
    rw [hsplit]
    have ht1 := abs_add_le
      (evalIntPoly p z / (scale : ℝ) -
        (evalIntPoly p z0 / (scale : ℝ) +
          (evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ +
          ((1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2)) * ξ ^ 2))
      ((evalIntPoly p z0 / (scale : ℝ) - (a0B : ℝ) / (seedB : ℝ)) +
        ((evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ - ((a1B : ℝ) / (seedB : ℝ)) * ξ) +
        (((1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2)) * ξ ^ 2 -
          ((a2B : ℝ) / (seedB : ℝ)) * ξ ^ 2))
    have ht2 := abs_add_le
      ((evalIntPoly p z0 / (scale : ℝ) - (a0B : ℝ) / (seedB : ℝ)) +
        ((evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ - ((a1B : ℝ) / (seedB : ℝ)) * ξ))
      (((1 / 2 : ℝ) * evalIntPoly p2 z0 / ((scale : ℝ) * (zDen : ℝ) ^ 2)) * ξ ^ 2 -
        ((a2B : ℝ) / (seedB : ℝ)) * ξ ^ 2)
    have ht3 := abs_add_le
      (evalIntPoly p z0 / (scale : ℝ) - (a0B : ℝ) / (seedB : ℝ))
      ((evalIntPoly p1 z0 / ((scale : ℝ) * (zDen : ℝ))) * ξ - ((a1B : ℝ) / (seedB : ℝ)) * ξ)
    have hrw : (remB : ℝ) / (seedB : ℝ) =
        ((edivHi b3Max (zDen * zDen * zDen) : Int) : ℝ) / (seedB : ℝ) +
          (1 / (seedB : ℝ) + 1 / (seedB : ℝ) + 1 / (seedB : ℝ)) := by
      dsimp [remB]; push_cast; field_simp [ne_of_gt hBR]; ring
    rw [hrw]; linarith
  have hval_abs : |evalIntPoly p z / (scale : ℝ)| ≤
      (((|a0B| + |a1B| + |a2B| + remB : Int)) : ℝ) / (seedB : ℝ) := by
    have htr : |evalIntPoly p z / (scale : ℝ)| ≤
        |qv| + |evalIntPoly p z / (scale : ℝ) - qv| := by
      calc |evalIntPoly p z / (scale : ℝ)| = |qv + (evalIntPoly p z / (scale : ℝ) - qv)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hrw : (((|a0B| + |a1B| + |a2B| + remB : Int)) : ℝ) / (seedB : ℝ) =
        (((|a0B| + |a1B| + |a2B| : Int)) : ℝ) / (seedB : ℝ) + (remB : ℝ) / (seedB : ℝ) := by
      push_cast; rw [add_div]
    rw [hrw]; linarith
  exact ⟨hrem_nn, hqv_abs, herr_tot, hval_abs⟩

/-! ### 2. Soundness of `checkZTreeQuad` and `checkBarrierBox` -/

def tfAlpha1 (Q : ℝ) : ℝ := (2 * Q) / (2 * Q + 9)
def tfAlpha2 (Q : ℝ) : ℝ := Q / (Q + 900)
def tfA (z : ℝ) : ℝ := evalIntPoly tfPolyA z / 1000
def tfB (z : ℝ) : ℝ := evalIntPoly tfPolyB z / 1000
def tfD (z : ℝ) : ℝ := evalIntPoly tfPolyD z / 1000
def tfAp (z : ℝ) : ℝ := evalIntPoly tfPolyAp z / 1000
def tfBp (z : ℝ) : ℝ := evalIntPoly tfPolyBp z / 1000
def tfDp (z : ℝ) : ℝ := evalIntPoly tfPolyDp z / 1000
def tfApp (z : ℝ) : ℝ := evalIntPoly tfPolyApp z / 1000
def tfBpp (z : ℝ) : ℝ := evalIntPoly tfPolyBpp z / 1000
def tfDpp (z : ℝ) : ℝ := evalIntPoly tfPolyDpp z / 1000

def tfFQ (Q z : ℝ) : ℝ :=
  tfA z + (1 - (1 - tfAlpha1 Q) ^ 2) * tfB z + (1 - (1 - tfAlpha2 Q) ^ 2) * tfD z

def tfQFQQ (Q z : ℝ) : ℝ :=
  (2 * tfAlpha1 Q * (1 - tfAlpha1 Q) ^ 2) * tfB z +
  (2 * tfAlpha2 Q * (1 - tfAlpha2 Q) ^ 2) * tfD z

def tfPz (Q z : ℝ) : ℝ :=
  tfAp z + tfAlpha1 Q * tfBp z + tfAlpha2 Q * tfDp z

def tfQPQz (Q z : ℝ) : ℝ :=
  (tfAlpha1 Q * (1 - tfAlpha1 Q)) * tfBp z +
  (tfAlpha2 Q * (1 - tfAlpha2 Q)) * tfDp z

def tfPzz (Q z : ℝ) : ℝ :=
  tfApp z + tfAlpha1 Q * tfBpp z + tfAlpha2 Q * tfDpp z

def tfG2 (W Q z : ℝ) : ℝ :=
  W * (tfFQ Q z) ^ 2 + z * (1 - z) * (tfPz Q z) ^ 2

def tfNumH2 (W dW Q z : ℝ) : ℝ :=
  let FQ := tfFQ Q z; let QFQQ := tfQFQQ Q z
  let Pz := tfPz Q z; let QPQz := tfQPQz Q z; let Pzz := tfPzz Q z
  4 * W ^ 2 * FQ ^ 3 +
    2 * W * FQ ^ 2 * ((1 - 3 * z) * Pz + 2 * z * (1 - z) * Pzz) -
    8 * W * z * (1 - z) * FQ * Pz * QPQz +
    z * (1 - z) * Pz ^ 2 * (4 * W * QFQQ + dW * FQ - 2 * z * Pz)

def tfNumKt2 (W s Pi T rho sig Q z : ℝ) : ℝ :=
  let FQ := tfFQ Q z; let Pz := tfPz Q z
  2 * W * FQ ^ 2 * (Pi + z - 1) +
    4 * W * s * T * z * (1 - z) * FQ * Pz +
    z * (1 - z) * Pz ^ 2 *
      ((sig - 1 + 3 * s * T) * Pi - 2 * T ^ 2 +
        (1 - z) * (-2 + sig + 3 * s * T + 2 * rho))

/-- Analytic positivity conclusions certified at `(W, dW, s, Pi, T, rho, sig, qS1Sq, Q, z)`. -/
def BarrierPointValid (W dW s Pi T rho sig qS1Sq Q z : ℝ) : Prop :=
  0 < tfG2 W Q z ∧
  0 < tfNumH2 W dW Q z ∧
  0 < (tfNumH2 W dW Q z) ^ 2 - qS1Sq * tfG2 W Q z * (tfNumKt2 W s Pi T rho sig Q z) ^ 2

/-- Interval membership of `(W, dW, s, Pi, T, rho, sig, qS1Sq, Q)` in `bx : BarrierBox`. -/
def BarrierBoxContains (bx : BarrierBox) (W dW s Pi T rho sig qS1Sq Q : ℝ) : Prop :=
  (bx.al1Lo : ℝ) / (seedB : ℝ) ≤ tfAlpha1 Q ∧ tfAlpha1 Q ≤ (bx.al1Hi : ℝ) / (seedB : ℝ) ∧
  (bx.al2Lo : ℝ) / (seedB : ℝ) ≤ tfAlpha2 Q ∧ tfAlpha2 Q ≤ (bx.al2Hi : ℝ) / (seedB : ℝ) ∧
  (bx.wLo : ℝ) / (seedB : ℝ) ≤ W ∧ W ≤ (bx.wHi : ℝ) / (seedB : ℝ) ∧
  (bx.dWLo : ℝ) / (seedB : ℝ) ≤ dW ∧ dW ≤ (bx.dWHi : ℝ) / (seedB : ℝ) ∧
  (bx.sLo : ℝ) / (seedB : ℝ) ≤ s ∧ s ≤ (bx.sHi : ℝ) / (seedB : ℝ) ∧
  (bx.piLo : ℝ) / (seedB : ℝ) ≤ Pi ∧ Pi ≤ (bx.piHi : ℝ) / (seedB : ℝ) ∧
  (bx.tLo : ℝ) / (seedB : ℝ) ≤ T ∧ T ≤ (bx.tHi : ℝ) / (seedB : ℝ) ∧
  (bx.rhoLo : ℝ) / (seedB : ℝ) ≤ rho ∧ rho ≤ (bx.rhoHi : ℝ) / (seedB : ℝ) ∧
  (bx.sigLo : ℝ) / (seedB : ℝ) ≤ sig ∧ sig ≤ (bx.sigHi : ℝ) / (seedB : ℝ) ∧
  (bx.qS1Lo : ℝ) / (seedB : ℝ) ≤ qS1Sq ∧ qS1Sq ≤ (bx.qS1Hi : ℝ) / (seedB : ℝ)

private lemma ivMidRadK_spec {loB hiB : Int} {x : ℝ}
    (hlo : (loB : ℝ) / (seedB : ℝ) ≤ x) (hhi : x ≤ (hiB : ℝ) / (seedB : ℝ)) :
    |(((ivMidRadK loB hiB).1 : Int) : ℝ) / (tfK : ℝ)| =
      (((|(ivMidRadK loB hiB).1| * tfShBK : Int)) : ℝ) / (seedB : ℝ) ∧
    |x - (((ivMidRadK loB hiB).1 : Int) : ℝ) / (tfK : ℝ)| ≤
      (((ivMidRadK loB hiB).2 : Int) : ℝ) / (seedB : ℝ) := by
  unfold ivMidRadK
  dsimp only
  set midK := edivLo (edivLo (loB + hiB) 2) tfShBK
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hK_eq : (midK : ℝ) / (tfK : ℝ) = (((midK * tfShBK : Int)) : ℝ) / (seedB : ℝ) := by
    push_cast; norm_num [tfK, tfShBK, seedB]; ring
  constructor
  · rw [hK_eq, abs_div, abs_of_pos hBR]
    congr 1
    have hsh : (0 : ℝ) < (tfShBK : ℝ) := by norm_num [tfShBK]
    push_cast [Int.cast_abs]
    rw [abs_mul, abs_of_pos hsh]
  · rw [hK_eq]
    have h1 : (((loB - midK * tfShBK : Int)) : ℝ) / (seedB : ℝ) ≤
        x - (((midK * tfShBK : Int)) : ℝ) / (seedB : ℝ) := by
      push_cast; rw [sub_div]; linarith
    have h2 : x - (((midK * tfShBK : Int)) : ℝ) / (seedB : ℝ) ≤
        (((hiB - midK * tfShBK : Int)) : ℝ) / (seedB : ℝ) := by
      push_cast; rw [sub_div]; linarith
    have hm1 : ((|loB - midK * tfShBK| : Int) : ℝ) ≤
        ((max |loB - midK * tfShBK| |hiB - midK * tfShBK| : Int) : ℝ) := by
      exact_mod_cast le_max_left _ _
    have hm2' : ((|hiB - midK * tfShBK| : Int) : ℝ) ≤
        ((max |loB - midK * tfShBK| |hiB - midK * tfShBK| : Int) : ℝ) := by
      exact_mod_cast le_max_right _ _
    rw [Int.cast_abs] at hm1 hm2'
    have ha1 := neg_abs_le ((loB - midK * tfShBK : Int) : ℝ)
    have ha2 := le_abs_self ((hiB - midK * tfShBK : Int) : ℝ)
    have hd1 : -(((max |loB - midK * tfShBK| |hiB - midK * tfShBK| : Int) : ℝ) / (seedB : ℝ)) ≤
        (((loB - midK * tfShBK : Int)) : ℝ) / (seedB : ℝ) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hBR)
    have hd2 : (((hiB - midK * tfShBK : Int)) : ℝ) / (seedB : ℝ) ≤
        ((max |loB - midK * tfShBK| |hiB - midK * tfShBK| : Int) : ℝ) / (seedB : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hBR)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma ivMidRadK_fst_nonneg {loB hiB : Int} (h0 : 0 ≤ loB) (hle : loB ≤ hiB) :
    0 ≤ (ivMidRadK loB hiB).1 := by
  unfold ivMidRadK
  exact Int.ediv_nonneg (Int.ediv_nonneg (by omega) (by decide)) (by decide)

private lemma ivMulB_spec {a0 a1 b0 b1 : Int} {x y : ℝ}
    (hx0 : (a0 : ℝ) / (seedB : ℝ) ≤ x) (hx1 : x ≤ (a1 : ℝ) / (seedB : ℝ))
    (hy0 : (b0 : ℝ) / (seedB : ℝ) ≤ y) (hy1 : y ≤ (b1 : ℝ) / (seedB : ℝ)) :
    (((ivMulB a0 a1 b0 b1).1 : Int) : ℝ) / (seedB : ℝ) ≤ x * y ∧
    x * y ≤ (((ivMulB a0 a1 b0 b1).2 : Int) : ℝ) / (seedB : ℝ) := by
  unfold ivMulB
  dsimp only
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set X : ℝ := x * (seedB : ℝ)
  set Y : ℝ := y * (seedB : ℝ)
  have hX0 : (a0 : ℝ) ≤ X := by dsimp [X]; exact (div_le_iff₀ hBR).mp hx0
  have hX1 : X ≤ (a1 : ℝ) := by dsimp [X]; exact (le_div_iff₀ hBR).mp hx1
  have hY0 : (b0 : ℝ) ≤ Y := by dsimp [Y]; exact (div_le_iff₀ hBR).mp hy0
  have hY1 : Y ≤ (b1 : ℝ) := by dsimp [Y]; exact (le_div_iff₀ hBR).mp hy1
  set lo : Int := min (min (a0 * b0) (a0 * b1)) (min (a1 * b0) (a1 * b1))
  set hi : Int := max (max (a0 * b0) (a0 * b1)) (max (a1 * b0) (a1 * b1))
  have hlo1 : (lo : ℝ) ≤ (a0 : ℝ) * (b0 : ℝ) := by
    have : lo ≤ a0 * b0 := le_trans (min_le_left _ _) (min_le_left _ _); exact_mod_cast this
  have hlo2 : (lo : ℝ) ≤ (a0 : ℝ) * (b1 : ℝ) := by
    have : lo ≤ a0 * b1 := le_trans (min_le_left _ _) (min_le_right _ _); exact_mod_cast this
  have hlo3 : (lo : ℝ) ≤ (a1 : ℝ) * (b0 : ℝ) := by
    have : lo ≤ a1 * b0 := le_trans (min_le_right _ _) (min_le_left _ _); exact_mod_cast this
  have hlo4 : (lo : ℝ) ≤ (a1 : ℝ) * (b1 : ℝ) := by
    have : lo ≤ a1 * b1 := le_trans (min_le_right _ _) (min_le_right _ _); exact_mod_cast this
  have hhi1 : (a0 : ℝ) * (b0 : ℝ) ≤ (hi : ℝ) := by
    have : a0 * b0 ≤ hi := le_trans (le_max_left _ _) (le_max_left _ _); exact_mod_cast this
  have hhi2 : (a0 : ℝ) * (b1 : ℝ) ≤ (hi : ℝ) := by
    have : a0 * b1 ≤ hi := le_trans (le_max_right _ _) (le_max_left _ _); exact_mod_cast this
  have hhi3 : (a1 : ℝ) * (b0 : ℝ) ≤ (hi : ℝ) := by
    have : a1 * b0 ≤ hi := le_trans (le_max_left _ _) (le_max_right _ _); exact_mod_cast this
  have hhi4 : (a1 : ℝ) * (b1 : ℝ) ≤ (hi : ℝ) := by
    have : a1 * b1 ≤ hi := le_trans (le_max_right _ _) (le_max_right _ _); exact_mod_cast this
  have hXY_lo : (lo : ℝ) ≤ X * Y := by
    rcases le_or_gt 0 Y with hYnn | hYneg
    · have h1 : (a0 : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonneg_right hX0 hYnn
      rcases le_or_gt 0 (a0 : ℝ) with ha0 | ha0
      · linarith [mul_le_mul_of_nonneg_left hY0 ha0]
      · nlinarith
    · have h1 : (a1 : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonpos_right hX1 (le_of_lt hYneg)
      rcases le_or_gt 0 (a1 : ℝ) with ha1 | ha1
      · linarith [mul_le_mul_of_nonneg_left hY0 ha1]
      · nlinarith
  have hXY_hi : X * Y ≤ (hi : ℝ) := by
    rcases le_or_gt 0 Y with hYnn | hYneg
    · have h1 : X * Y ≤ (a1 : ℝ) * Y := mul_le_mul_of_nonneg_right hX1 hYnn
      rcases le_or_gt 0 (a1 : ℝ) with ha1 | ha1
      · linarith [mul_le_mul_of_nonneg_left hY1 ha1]
      · nlinarith
    · have h1 : X * Y ≤ (a0 : ℝ) * Y := mul_le_mul_of_nonpos_right hX0 (le_of_lt hYneg)
      rcases le_or_gt 0 (a0 : ℝ) with ha0 | ha0
      · linarith [mul_le_mul_of_nonneg_left hY1 ha0]
      · nlinarith
  have hxy_id : x * y = ((X * Y) / (seedB : ℝ)) / (seedB : ℝ) := by
    dsimp [X, Y]; field_simp [ne_of_gt hBR]
  rw [hxy_id]
  exact ⟨div_le_div_of_nonneg_right
      ((edivLo_le_div lo seedB (by decide)).trans (div_le_div_of_nonneg_right hXY_lo (le_of_lt hBR)))
      (le_of_lt hBR),
    div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right hXY_hi (le_of_lt hBR)).trans (div_le_edivHi hi seedB (by decide)))
      (le_of_lt hBR)⟩

private lemma dWBoundsFromBox_spec
    {wLo wHi sLo sHi piLo piHi tLo tHi sigLo sigHi qLo qHi : Int}
    {W s Pi T sig qS1Sq : ℝ}
    (hw0 : (wLo : ℝ) / (seedB : ℝ) ≤ W) (hw1 : W ≤ (wHi : ℝ) / (seedB : ℝ))
    (hs0 : (sLo : ℝ) / (seedB : ℝ) ≤ s) (hs1 : s ≤ (sHi : ℝ) / (seedB : ℝ))
    (hpi0 : (piLo : ℝ) / (seedB : ℝ) ≤ Pi) (hpi1 : Pi ≤ (piHi : ℝ) / (seedB : ℝ))
    (ht0 : (tLo : ℝ) / (seedB : ℝ) ≤ T) (ht1 : T ≤ (tHi : ℝ) / (seedB : ℝ))
    (hsig0 : (sigLo : ℝ) / (seedB : ℝ) ≤ sig) (hsig1 : sig ≤ (sigHi : ℝ) / (seedB : ℝ))
    (hq0 : (qLo : ℝ) / (seedB : ℝ) ≤ qS1Sq) (hq1 : qS1Sq ≤ (qHi : ℝ) / (seedB : ℝ)) :
    let dW := (1 - W) + (1 / 4 : ℝ) * qS1Sq * Pi * ((2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)
    let (dWLo, dWHi) := dWBoundsFromBox wLo wHi sLo sHi piLo piHi tLo tHi sigLo sigHi qLo qHi
    (dWLo : ℝ) / (seedB : ℝ) ≤ dW ∧ dW ≤ (dWHi : ℝ) / (seedB : ℝ) := by
  dsimp only
  unfold dWBoundsFromBox
  dsimp only
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hsT := ivMulB_spec hs0 hs1 ht0 ht1
  set sT0 := (ivMulB sLo sHi tLo tHi).1; set sT1 := (ivMulB sLo sHi tLo tHi).2
  set in0 := 2 * sigLo - 3 * seedB + 6 * sT0
  set in1 := 2 * sigHi - 3 * seedB + 6 * sT1
  have hin0 : (in0 : ℝ) / (seedB : ℝ) ≤ 2 * sig - 3 + 6 * (s * T) := by
    have : (in0 : ℝ) / (seedB : ℝ) =
        2 * ((sigLo : ℝ) / (seedB : ℝ)) - 3 + 6 * ((sT0 : ℝ) / (seedB : ℝ)) := by
      dsimp [in0]; push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith [hsT.1]
  have hin1 : 2 * sig - 3 + 6 * (s * T) ≤ (in1 : ℝ) / (seedB : ℝ) := by
    have : (in1 : ℝ) / (seedB : ℝ) =
        2 * ((sigHi : ℝ) / (seedB : ℝ)) - 3 + 6 * ((sT1 : ℝ) / (seedB : ℝ)) := by
      dsimp [in1]; push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith [hsT.2]
  have hinPi := ivMulB_spec hin0 hin1 hpi0 hpi1
  have ht2 := ivMulB_spec ht0 ht1 ht0 ht1
  set t20 := max 0 (ivMulB tLo tHi tLo tHi).1
  set t21 := (ivMulB tLo tHi tLo tHi).2
  have ht2_lo : (t20 : ℝ) / (seedB : ℝ) ≤ T ^ 2 := by
    dsimp [t20]
    rw [Int.cast_max, Int.cast_zero]
    rcases max_cases (0 : ℝ) (((ivMulB tLo tHi tLo tHi).1 : Int) : ℝ) with h | h
    · rw [h.1, zero_div]; exact sq_nonneg T
    · rw [h.1]; simpa [sq] using ht2.1
  have ht2_hi : T ^ 2 ≤ (t21 : ℝ) / (seedB : ℝ) := by simpa [sq] using ht2.2
  set brk0 := (ivMulB in0 in1 piLo piHi).1 - 4 * t21
  set brk1 := (ivMulB in0 in1 piLo piHi).2 - 4 * t20
  have hbrk0 : (brk0 : ℝ) / (seedB : ℝ) ≤ (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2 := by
    have : (brk0 : ℝ) / (seedB : ℝ) =
        (((ivMulB in0 in1 piLo piHi).1 : Int) : ℝ) / (seedB : ℝ) - 4 * ((t21 : ℝ) / (seedB : ℝ)) := by
      dsimp [brk0]; push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith [hinPi.1]
  have hbrk1 : (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2 ≤ (brk1 : ℝ) / (seedB : ℝ) := by
    have : (brk1 : ℝ) / (seedB : ℝ) =
        (((ivMulB in0 in1 piLo piHi).2 : Int) : ℝ) / (seedB : ℝ) - 4 * ((t20 : ℝ) / (seedB : ℝ)) := by
      dsimp [brk1]; push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith [hinPi.2]
  have hpiBrk := ivMulB_spec hpi0 hpi1 hbrk0 hbrk1
  have hqPiBrk := ivMulB_spec hq0 hq1 hpiBrk.1 hpiBrk.2
  set qpb0 := (ivMulB qLo qHi (ivMulB piLo piHi brk0 brk1).1 (ivMulB piLo piHi brk0 brk1).2).1
  set qpb1 := (ivMulB qLo qHi (ivMulB piLo piHi brk0 brk1).1 (ivMulB piLo piHi brk0 brk1).2).2
  have hdiv0 := div_le_div_of_nonneg_right (edivLo_le_div qpb0 4 (by decide)) (le_of_lt hBR)
  have hdiv1 := div_le_div_of_nonneg_right (div_le_edivHi qpb1 4 (by decide)) (le_of_lt hBR)
  have hq4_lo : ((edivLo qpb0 4 : Int) : ℝ) / (seedB : ℝ) ≤
      (1 / 4 : ℝ) * (qS1Sq * (Pi * ((2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2))) := by
    have : ((qpb0 : ℝ) / ((4 : Int) : ℝ)) / (seedB : ℝ) =
        (1 / 4 : ℝ) * ((qpb0 : ℝ) / (seedB : ℝ)) := by push_cast; ring
    linarith [hqPiBrk.1]
  have hq4_hi : (1 / 4 : ℝ) * (qS1Sq * (Pi * ((2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2))) ≤
      ((edivHi qpb1 4 : Int) : ℝ) / (seedB : ℝ) := by
    have : ((qpb1 : ℝ) / ((4 : Int) : ℝ)) / (seedB : ℝ) =
        (1 / 4 : ℝ) * ((qpb1 : ℝ) / (seedB : ℝ)) := by push_cast; ring
    linarith [hqPiBrk.2]
  constructor
  · have : (((seedB - wHi + edivLo qpb0 4 : Int)) : ℝ) / (seedB : ℝ) =
        1 - (wHi : ℝ) / (seedB : ℝ) + ((edivLo qpb0 4 : Int) : ℝ) / (seedB : ℝ) := by
      push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith
  · have : (((seedB - wLo + edivHi qpb1 4 : Int)) : ℝ) / (seedB : ℝ) =
        1 - (wLo : ℝ) / (seedB : ℝ) + ((edivHi qpb1 4 : Int) : ℝ) / (seedB : ℝ) := by
      push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith

private lemma z1mzUpperB_spec {c0 zDen : Int} (hc0_lo : 1 ≤ c0) (hc0_hi : c0 < zDen)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1) :
    let z : ℝ := ((c0 : ℝ) + ξ) / (zDen : ℝ)
    0 ≤ z ∧ z ≤ 1 ∧
    z * (1 - z) ≤ ((z1mzUpperB c0 zDen : Int) : ℝ) / (seedB : ℝ) := by
  dsimp only
  have hzDen : 0 < zDen := by omega
  have hzDenR : (0 : ℝ) < (zDen : ℝ) := by exact_mod_cast hzDen
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set z : ℝ := ((c0 : ℝ) + ξ) / (zDen : ℝ)
  set zlo : Int := c0 - 1
  set zhi : Int := c0 + 1
  have hz_lo : (zlo : ℝ) / (zDen : ℝ) ≤ z := by
    dsimp [z, zlo]; apply div_le_div_of_nonneg_right _ (le_of_lt hzDenR); push_cast; linarith [hξ.1]
  have hz_hi : z ≤ (zhi : ℝ) / (zDen : ℝ) := by
    dsimp [z, zhi]; apply div_le_div_of_nonneg_right _ (le_of_lt hzDenR); push_cast; linarith [hξ.2]
  have h0_zlo : (0 : ℝ) ≤ (zlo : ℝ) / (zDen : ℝ) :=
    div_nonneg (by exact_mod_cast (by dsimp [zlo]; omega : 0 ≤ zlo)) (le_of_lt hzDenR)
  have hzhi_1 : (zhi : ℝ) / (zDen : ℝ) ≤ 1 := by
    rw [div_le_one hzDenR]; exact_mod_cast (by dsimp [zhi]; omega : zhi ≤ zDen)
  refine ⟨le_trans h0_zlo hz_lo, le_trans hz_hi hzhi_1, ?_⟩
  unfold z1mzUpperB
  dsimp only
  by_cases hmid : 2 * (c0 - 1) ≤ zDen ∧ zDen ≤ 2 * (c0 + 1)
  · simp only [decide_eq_true hmid, ↓reduceIte]
    have hq : z * (1 - z) ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hhi := div_le_div_of_nonneg_right (div_le_edivHi seedB 4 (by decide)) (le_of_lt hBR)
    have h14 : (((seedB : ℝ) / ((4 : Int) : ℝ))) / (seedB : ℝ) = (1 / 4 : ℝ) := by
      push_cast; field_simp [ne_of_gt hBR]
    rw [h14] at hhi; exact hq.trans hhi
  · simp only [decide_eq_false hmid, Bool.false_eq_true, ↓reduceIte]
    have hdd : 0 < zDen * zDen := mul_pos hzDen hzDen
    have hhi := div_le_div_of_nonneg_right
      (div_le_edivHi (max (zlo * (zDen - zlo)) (zhi * (zDen - zhi)) * seedB) (zDen * zDen) hdd)
      (le_of_lt hBR)
    have hrw : (((max (zlo * (zDen - zlo)) (zhi * (zDen - zhi)) * seedB : Int) : ℝ) /
        ((zDen * zDen : Int) : ℝ)) / (seedB : ℝ) =
        ((max (zlo * (zDen - zlo)) (zhi * (zDen - zhi)) : Int) : ℝ) / (zDen : ℝ) ^ 2 := by
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hzDenR]
    rw [hrw] at hhi
    apply le_trans _ hhi
    by_cases hleft : 2 * zlo ≤ zDen
    · have hright : 2 * zhi < zDen := by omega
      have hhalf : (zhi : ℝ) / (zDen : ℝ) < (1 / 2 : ℝ) := by
        rw [div_lt_div_iff₀ hzDenR (by norm_num)]
        have : ((2 * zhi : Int) : ℝ) < (zDen : ℝ) := by exact_mod_cast hright
        push_cast at this; linarith
      have hsq : (1 / 2 - (zhi : ℝ) / (zDen : ℝ)) ^ 2 ≤ (1 / 2 - z) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hid1 : z * (1 - z) = (1 / 4 : ℝ) - (1 / 2 - z) ^ 2 := by ring
      have hid2 : (1 / 4 : ℝ) - (1 / 2 - (zhi : ℝ) / (zDen : ℝ)) ^ 2 =
          (((zhi * (zDen - zhi) : Int)) : ℝ) / (zDen : ℝ) ^ 2 := by
        push_cast; field_simp [ne_of_gt hzDenR]; ring
      have hmax : (((zhi * (zDen - zhi) : Int)) : ℝ) ≤
          ((max (zlo * (zDen - zlo)) (zhi * (zDen - zhi)) : Int) : ℝ) := by
        exact_mod_cast le_max_right _ _
      calc z * (1 - z) ≤ (((zhi * (zDen - zhi) : Int)) : ℝ) / (zDen : ℝ) ^ 2 := by linarith
        _ ≤ _ := div_le_div_of_nonneg_right hmax (sq_nonneg _)
    · have hleft' : zDen < 2 * zlo := by omega
      have hhalf : (1 / 2 : ℝ) < (zlo : ℝ) / (zDen : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num) hzDenR]
        have : (zDen : ℝ) < ((2 * zlo : Int) : ℝ) := by exact_mod_cast hleft'
        push_cast at this; linarith
      have hsq : ((zlo : ℝ) / (zDen : ℝ) - 1 / 2) ^ 2 ≤ (z - 1 / 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hid1 : z * (1 - z) = (1 / 4 : ℝ) - (z - 1 / 2) ^ 2 := by ring
      have hid2 : (1 / 4 : ℝ) - ((zlo : ℝ) / (zDen : ℝ) - 1 / 2) ^ 2 =
          (((zlo * (zDen - zlo) : Int)) : ℝ) / (zDen : ℝ) ^ 2 := by
        push_cast; field_simp [ne_of_gt hzDenR]; ring
      have hmax : (((zlo * (zDen - zlo) : Int)) : ℝ) ≤
          ((max (zlo * (zDen - zlo)) (zhi * (zDen - zhi)) : Int) : ℝ) := by
        exact_mod_cast le_max_left _ _
      calc z * (1 - z) ≤ (((zlo * (zDen - zlo) : Int)) : ℝ) / (zDen : ℝ) ^ 2 := by linarith
        _ ≤ _ := div_le_div_of_nonneg_right hmax (sq_nonneg _)

private lemma quad_min_pos_of_check {a0 a1 a2 errB : Int} {ξ val : ℝ}
    (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (herr : |val - ((a0 : ℝ) + (a1 : ℝ) * ξ + (a2 : ℝ) * ξ ^ 2) / (seedB : ℝ)| ≤
      (errB : ℝ) / (seedB : ℝ))
    (hchk : 2 * errB < (2 * a0 + a2) - 2 * |a1| - |a2|) :
    0 < val := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hξ_abs : |ξ| ≤ 1 := abs_le.mpr hξ
  have h2ξ_abs : |2 * ξ ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg ξ], by nlinarith [hξ.1, hξ.2]⟩
  have hm1 : -(2 * |(a1 : ℝ)|) ≤ 2 * ((a1 : ℝ) * ξ) := by
    have h1 : |(a1 : ℝ) * ξ| ≤ |(a1 : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hξ_abs
    linarith [neg_abs_le ((a1 : ℝ) * ξ)]
  have hm2 : -|(a2 : ℝ)| ≤ (a2 : ℝ) * (2 * ξ ^ 2 - 1) := by
    have h1 : |(a2 : ℝ) * (2 * ξ ^ 2 - 1)| ≤ |(a2 : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2ξ_abs
    linarith [neg_abs_le ((a2 : ℝ) * (2 * ξ ^ 2 - 1))]
  have hid : 2 * ((a0 : ℝ) + (a1 : ℝ) * ξ + (a2 : ℝ) * ξ ^ 2) =
      (2 * (a0 : ℝ) + (a2 : ℝ)) + 2 * ((a1 : ℝ) * ξ) + (a2 : ℝ) * (2 * ξ ^ 2 - 1) := by ring
  have hchkR : 2 * (errB : ℝ) < (2 * (a0 : ℝ) + (a2 : ℝ)) - 2 * |(a1 : ℝ)| - |(a2 : ℝ)| := by
    have h : ((2 * errB : Int) : ℝ) < (((2 * a0 + a2) - 2 * |a1| - |a2| : Int) : ℝ) :=
      Int.cast_lt.mpr hchk
    push_cast [Int.cast_abs] at h; exact h
  have hqv_gt : (errB : ℝ) / (seedB : ℝ) < ((a0 : ℝ) + (a1 : ℝ) * ξ + (a2 : ℝ) * ξ ^ 2) / (seedB : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hBR
  linarith [(abs_le.mp herr).1]

private lemma cheb6_margin_pos_of_check {h0 h1 h2 g0 g1 g2 k0 k1 k2 qM eTot : Int}
    {ξ margin : ℝ} (hξ : ξ ∈ Set.Icc (-1 : ℝ) 1)
    (herr : |margin -
      ((((h0 : ℝ) + (h1 : ℝ) * ξ + (h2 : ℝ) * ξ ^ 2) / (seedB : ℝ)) ^ 2 -
        ((qM : ℝ) / (seedB : ℝ)) *
          (((g0 : ℝ) + (g1 : ℝ) * ξ + (g2 : ℝ) * ξ ^ 2) / (seedB : ℝ)) *
          (((k0 : ℝ) + (k1 : ℝ) * ξ + (k2 : ℝ) * ξ ^ 2) / (seedB : ℝ)) ^ 2)| ≤
      (eTot : ℝ) / (seedB : ℝ))
    (hchk :
      let hh0 := h0 * h0; let hh1 := 2 * h0 * h1; let hh2 := h1 * h1 + 2 * h0 * h2
      let hh3 := 2 * h1 * h2; let hh4 := h2 * h2
      let kk0 := k0 * k0; let kk1 := 2 * k0 * k1; let kk2 := k1 * k1 + 2 * k0 * k2
      let kk3 := 2 * k1 * k2; let kk4 := k2 * k2
      let gk0 := g0 * kk0
      let gk1 := g0 * kk1 + g1 * kk0
      let gk2 := g0 * kk2 + g1 * kk1 + g2 * kk0
      let gk3 := g0 * kk3 + g1 * kk2 + g2 * kk1
      let gk4 := g0 * kk4 + g1 * kk3 + g2 * kk2
      let gk5 := g1 * kk4 + g2 * kk3
      let gk6 := g2 * kk4
      let b2 := seedB * seedB
      let mc0 := b2 * hh0 - qM * gk0
      let mc1 := b2 * hh1 - qM * gk1
      let mc2 := b2 * hh2 - qM * gk2
      let mc3 := b2 * hh3 - qM * gk3
      let mc4 := b2 * hh4 - qM * gk4
      let mc5 := -(qM * gk5)
      let mc6 := -(qM * gk6)
      let t0c := 32 * mc0 + 16 * mc2 + 12 * mc4 + 10 * mc6
      let t1c := 32 * mc1 + 24 * mc3 + 20 * mc5
      let t2c := 16 * mc2 + 16 * mc4 + 15 * mc6
      let t3c := 8 * mc3 + 10 * mc5
      let t4c := 4 * mc4 + 6 * mc6
      let t5c := 2 * mc5
      let t6c := mc6
      let cheb32Lb := t0c - |t1c| - |t2c| - |t3c| - |t4c| - |t5c| - |t6c|
      eTot < edivLo cheb32Lb (32 * (seedB ^ 3))) :
    0 < margin := by
  dsimp only at hchk
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set hh0 := h0 * h0; set hh1 := 2 * h0 * h1; set hh2 := h1 * h1 + 2 * h0 * h2
  set hh3 := 2 * h1 * h2; set hh4 := h2 * h2
  set kk0 := k0 * k0; set kk1 := 2 * k0 * k1; set kk2 := k1 * k1 + 2 * k0 * k2
  set kk3 := 2 * k1 * k2; set kk4 := k2 * k2
  set gk0 := g0 * kk0
  set gk1 := g0 * kk1 + g1 * kk0
  set gk2 := g0 * kk2 + g1 * kk1 + g2 * kk0
  set gk3 := g0 * kk3 + g1 * kk2 + g2 * kk1
  set gk4 := g0 * kk4 + g1 * kk3 + g2 * kk2
  set gk5 := g1 * kk4 + g2 * kk3
  set gk6 := g2 * kk4
  set b2 := seedB * seedB
  set mc0 := b2 * hh0 - qM * gk0
  set mc1 := b2 * hh1 - qM * gk1
  set mc2 := b2 * hh2 - qM * gk2
  set mc3 := b2 * hh3 - qM * gk3
  set mc4 := b2 * hh4 - qM * gk4
  set mc5 := -(qM * gk5)
  set mc6 := -(qM * gk6)
  set t0c := 32 * mc0 + 16 * mc2 + 12 * mc4 + 10 * mc6
  set t1c := 32 * mc1 + 24 * mc3 + 20 * mc5
  set t2c := 16 * mc2 + 16 * mc4 + 15 * mc6
  set t3c := 8 * mc3 + 10 * mc5
  set t4c := 4 * mc4 + 6 * mc6
  set t5c := 2 * mc5
  set t6c := mc6
  set cheb32Lb := t0c - |t1c| - |t2c| - |t3c| - |t4c| - |t5c| - |t6c|
  set mqv : ℝ :=
    (((h0 : ℝ) + (h1 : ℝ) * ξ + (h2 : ℝ) * ξ ^ 2) / (seedB : ℝ)) ^ 2 -
      ((qM : ℝ) / (seedB : ℝ)) *
        (((g0 : ℝ) + (g1 : ℝ) * ξ + (g2 : ℝ) * ξ ^ 2) / (seedB : ℝ)) *
        (((k0 : ℝ) + (k1 : ℝ) * ξ + (k2 : ℝ) * ξ ^ 2) / (seedB : ℝ)) ^ 2
  have hid : (32 * (seedB : ℝ) ^ 4) * mqv =
      (t0c : ℝ) * rbChebT 0 ξ + (t1c : ℝ) * rbChebT 1 ξ + (t2c : ℝ) * rbChebT 2 ξ +
        (t3c : ℝ) * rbChebT 3 ξ + (t4c : ℝ) * rbChebT 4 ξ + (t5c : ℝ) * rbChebT 5 ξ +
        (t6c : ℝ) * rbChebT 6 ξ := by
    dsimp [mqv, t0c, t1c, t2c, t3c, t4c, t5c, t6c, mc0, mc1, mc2, mc3, mc4, mc5, mc6,
      b2, gk0, gk1, gk2, gk3, gk4, gk5, gk6, hh0, hh1, hh2, hh3, hh4, kk0, kk1, kk2, kk3, kk4,
      rbChebT, rbChebTU]
    push_cast
    field_simp [ne_of_gt hBR]
    ring
  have hterm : ∀ (c : Int) (n : Nat), -(|(c : ℝ)|) ≤ (c : ℝ) * rbChebT n ξ := by
    intro c n
    have h1 : |(c : ℝ) * rbChebT n ξ| ≤ |(c : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_rbChebT_le_one hξ n)
    linarith [neg_abs_le ((c : ℝ) * rbChebT n ξ)]
  have hT0 : rbChebT 0 ξ = 1 := rfl
  have hlb32 : (cheb32Lb : ℝ) ≤ (32 * (seedB : ℝ) ^ 4) * mqv := by
    rw [hid, hT0, mul_one]
    have h1 := hterm t1c 1; have h2 := hterm t2c 2; have h3 := hterm t3c 3
    have h4 := hterm t4c 4; have h5 := hterm t5c 5; have h6 := hterm t6c 6
    have hc : (cheb32Lb : ℝ) =
        (t0c : ℝ) - |(t1c : ℝ)| - |(t2c : ℝ)| - |(t3c : ℝ)| -
          |(t4c : ℝ)| - |(t5c : ℝ)| - |(t6c : ℝ)| := by
      dsimp [cheb32Lb]; push_cast [Int.cast_abs]; ring
    rw [hc]; linarith
  have hden_pos : (0 : Int) < 32 * (seedB ^ 3) := by decide
  have hlo := div_le_div_of_nonneg_right
    (edivLo_le_div cheb32Lb (32 * (seedB ^ 3)) hden_pos) (le_of_lt hBR)
  have hdiv_eq : (((cheb32Lb : ℝ) / (((32 * (seedB ^ 3) : Int)) : ℝ))) / (seedB : ℝ) =
      (cheb32Lb : ℝ) / (32 * (seedB : ℝ) ^ 4) := by
    push_cast; field_simp [ne_of_gt hBR]
  have hmqv_ge : ((edivLo cheb32Lb (32 * (seedB ^ 3)) : Int) : ℝ) / (seedB : ℝ) ≤ mqv := by
    rw [hdiv_eq] at hlo
    exact hlo.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have heTot_lt : (eTot : ℝ) / (seedB : ℝ) <
      ((edivLo cheb32Lb (32 * (seedB ^ 3)) : Int) : ℝ) / (seedB : ℝ) :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr hchk) hBR
  linarith [(abs_le.mp herr).1]

set_option maxHeartbeats 800000 in
private lemma checkZTreeQuad_sound
    {fqP pzP g2P numH2P numKt2P : List Int}
    {dFQ dPz dPzz dQPQz qpqzM pzzM : Int}
    {wM wRb dWM dWRb piM piRb qM qRb : Int}
    {mW2 dW2 m4WQFQQ d4WQFQQ mWsT dWsT mBrkK dBrkK : Int}
    {W dW s Pi T rho sig qS1Sq Q : ℝ}
    {w0 dW0 s0 pi0 t0 rho0 sig0 q0 : ℝ}
    {QFQQ0 : ℝ → ℝ} {QPQz0 Pzz0 : ℝ → ℝ}
    (hwM : |w0| ≤ (wM : ℝ) / (seedB : ℝ)) (hwR : |W - w0| ≤ (wRb : ℝ) / (seedB : ℝ))
    (hdWM : |dW0| ≤ (dWM : ℝ) / (seedB : ℝ)) (hdWR : |dW - dW0| ≤ (dWRb : ℝ) / (seedB : ℝ))
    (hpiM : |pi0| ≤ (piM : ℝ) / (seedB : ℝ)) (hpiR : |Pi - pi0| ≤ (piRb : ℝ) / (seedB : ℝ))
    (hqM : q0 = (qM : ℝ) / (seedB : ℝ)) (hqR : |qS1Sq - q0| ≤ (qRb : ℝ) / (seedB : ℝ))
    (hW2 : |w0 ^ 2| ≤ (mW2 : ℝ) / (seedB : ℝ) ∧ |W ^ 2 - w0 ^ 2| ≤ (dW2 : ℝ) / (seedB : ℝ))
    (hWsT : |w0 * (s0 * t0)| ≤ (mWsT : ℝ) / (seedB : ℝ) ∧
      |W * (s * T) - w0 * (s0 * t0)| ≤ (dWsT : ℝ) / (seedB : ℝ))
    (h4WQFQQ : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |4 * w0 * QFQQ0 z| ≤ (m4WQFQQ : ℝ) / (seedB : ℝ) ∧
      |4 * W * tfQFQQ Q z - 4 * w0 * QFQQ0 z| ≤ (d4WQFQQ : ℝ) / (seedB : ℝ))
    (hBrkK : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |((sig0 - 1 + 3 * (s0 * t0)) * pi0 - 2 * t0 ^ 2) +
          (1 - z) * (-2 + sig0 + 3 * (s0 * t0) + 2 * rho0)| ≤ (mBrkK : ℝ) / (seedB : ℝ) ∧
      |(((sig - 1 + 3 * (s * T)) * Pi - 2 * T ^ 2) +
          (1 - z) * (-2 + sig + 3 * (s * T) + 2 * rho)) -
        (((sig0 - 1 + 3 * (s0 * t0)) * pi0 - 2 * t0 ^ 2) +
          (1 - z) * (-2 + sig0 + 3 * (s0 * t0) + 2 * rho0))| ≤ (dBrkK : ℝ) / (seedB : ℝ))
    (hFQ_err : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |tfFQ Q z - evalIntPoly fqP z / ((1000 * tfK : Int) : ℝ)| ≤ (dFQ : ℝ) / (seedB : ℝ))
    (hPz_err : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |tfPz Q z - evalIntPoly pzP z / ((1000 * tfK : Int) : ℝ)| ≤ (dPz : ℝ) / (seedB : ℝ))
    (hQPQz_b : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |QPQz0 z| ≤ (qpqzM : ℝ) / (seedB : ℝ) ∧
      |tfQPQz Q z - QPQz0 z| ≤ (dQPQz : ℝ) / (seedB : ℝ))
    (hPzz_b : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |Pzz0 z| ≤ (pzzM : ℝ) / (seedB : ℝ) ∧
      |tfPzz Q z - Pzz0 z| ≤ (dPzz : ℝ) / (seedB : ℝ))
    (hg2_id : ∀ z : ℝ,
      evalIntPoly g2P z / (((1000 ^ 2) * (tfK ^ 3) : Int) : ℝ) =
        w0 * (evalIntPoly fqP z / ((1000 * tfK : Int) : ℝ)) ^ 2 +
          z * (1 - z) * (evalIntPoly pzP z / ((1000 * tfK : Int) : ℝ)) ^ 2)
    (hnh2_id : ∀ z : ℝ,
      let FQ0 := evalIntPoly fqP z / ((1000 * tfK : Int) : ℝ)
      let Pz0 := evalIntPoly pzP z / ((1000 * tfK : Int) : ℝ)
      evalIntPoly numH2P z / (((1000 ^ 3) * (tfK ^ 5) : Int) : ℝ) =
        4 * w0 ^ 2 * FQ0 ^ 3 +
          2 * w0 * FQ0 ^ 2 * ((1 - 3 * z) * Pz0 + 2 * z * (1 - z) * Pzz0 z) -
          8 * w0 * z * (1 - z) * FQ0 * Pz0 * QPQz0 z +
          z * (1 - z) * Pz0 ^ 2 * (4 * w0 * QFQQ0 z + dW0 * FQ0 - 2 * z * Pz0))
    (hnk2_id : ∀ z : ℝ,
      let FQ0 := evalIntPoly fqP z / ((1000 * tfK : Int) : ℝ)
      let Pz0 := evalIntPoly pzP z / ((1000 * tfK : Int) : ℝ)
      evalIntPoly numKt2P z / (((1000 ^ 2) * (tfK ^ 5) : Int) : ℝ) =
        2 * w0 * FQ0 ^ 2 * (pi0 + z - 1) +
          4 * w0 * (s0 * t0) * z * (1 - z) * FQ0 * Pz0 +
          z * (1 - z) * Pz0 ^ 2 *
            (((sig0 - 1 + 3 * (s0 * t0)) * pi0 - 2 * t0 ^ 2) +
              (1 - z) * (-2 + sig0 + 3 * (s0 * t0) + 2 * rho0))) :
    ∀ (zt : ZTree) (c0 zDen : Int),
      1 ≤ c0 → c0 < zDen →
      checkZTreeQuad (prepQuad fqP (1000 * tfK)) (prepQuad pzP (1000 * tfK))
        (prepQuad g2P ((1000 ^ 2) * (tfK ^ 3))) (prepQuad numH2P ((1000 ^ 3) * (tfK ^ 5)))
        (prepQuad numKt2P ((1000 ^ 2) * (tfK ^ 5)))
        dFQ dPz dPzz dQPQz qpqzM pzzM wM wRb dWM dWRb piM piRb qM qRb
        mW2 dW2 m4WQFQQ d4WQFQQ mWsT dWsT mBrkK dBrkK c0 zDen zt = true →
      ∀ z : ℝ, ((c0 - 1 : Int) : ℝ) / (zDen : ℝ) ≤ z → z ≤ ((c0 + 1 : Int) : ℝ) / (zDen : ℝ) →
        BarrierPointValid W dW s Pi T rho sig qS1Sq Q z := by
  intro zt
  induction zt with
  | split l r ihl ihr =>
    intro c0 zDen hc0_lo hc0_hi hchk z hz_lo hz_hi
    simp only [checkZTreeQuad, Bool.and_eq_true] at hchk
    have hzDenR : (0 : ℝ) < (zDen : ℝ) := by exact_mod_cast (by omega : 0 < zDen)
    rcases le_total z ((c0 : ℝ) / (zDen : ℝ)) with hleft | hright
    · apply ihl (2 * c0 - 1) (2 * zDen) (by omega) (by omega) hchk.1 z
      · have : (((2 * c0 - 1 - 1 : Int)) : ℝ) / (((2 * zDen : Int)) : ℝ) =
            ((c0 - 1 : Int) : ℝ) / (zDen : ℝ) := by
          push_cast; field_simp [ne_of_gt hzDenR]; ring
        rw [this]; exact hz_lo
      · have : (((2 * c0 - 1 + 1 : Int)) : ℝ) / (((2 * zDen : Int)) : ℝ) =
            (c0 : ℝ) / (zDen : ℝ) := by
          push_cast; field_simp [ne_of_gt hzDenR]; ring
        rw [this]; exact hleft
    · apply ihr (2 * c0 + 1) (2 * zDen) (by omega) (by omega) hchk.2 z
      · have : (((2 * c0 + 1 - 1 : Int)) : ℝ) / (((2 * zDen : Int)) : ℝ) =
            (c0 : ℝ) / (zDen : ℝ) := by
          push_cast; field_simp [ne_of_gt hzDenR]; ring
        rw [this]; exact hright
      · have : (((2 * c0 + 1 + 1 : Int)) : ℝ) / (((2 * zDen : Int)) : ℝ) =
            ((c0 + 1 : Int) : ℝ) / (zDen : ℝ) := by
          push_cast; field_simp [ne_of_gt hzDenR]; ring
        rw [this]; exact hz_hi
  | leaf =>
    intro c0 zDen hc0_lo hc0_hi hchk z hz_lo hz_hi
    have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
    have hzDenR : (0 : ℝ) < (zDen : ℝ) := by exact_mod_cast (by omega : 0 < zDen)
    set ξ : ℝ := z * (zDen : ℝ) - (c0 : ℝ)
    have hξ : ξ ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp [ξ]
      have h1 := (div_le_iff₀ hzDenR).mp hz_lo
      have h2 := (le_div_iff₀ hzDenR).mp hz_hi
      push_cast at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hz_eq : z = ((c0 : ℝ) + ξ) / (zDen : ℝ) := by
      dsimp [ξ]; field_simp [ne_of_gt hzDenR]; ring
    obtain ⟨hz0, hz1, hz1mz_hi⟩ := z1mzUpperB_spec hc0_lo hc0_hi hξ
    rw [← hz_eq] at hz0 hz1 hz1mz_hi
    have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0, hz1⟩
    have hz1mz_nn : 0 ≤ z * (1 - z) := mul_nonneg hz0 (by linarith)
    unfold checkZTreeQuad at hchk
    dsimp only at hchk
    set z1mzB := z1mzUpperB c0 zDen
    have hqFQ := evalQuadB_spec fqP (1000 * tfK) c0 zDen (by decide) hc0_lo hc0_hi hξ
    have hqPz := evalQuadB_spec pzP (1000 * tfK) c0 zDen (by decide) hc0_lo hc0_hi hξ
    have hqG2 := evalQuadB_spec g2P ((1000 ^ 2) * (tfK ^ 3)) c0 zDen (by decide) hc0_lo hc0_hi hξ
    have hqNH := evalQuadB_spec numH2P ((1000 ^ 3) * (tfK ^ 5)) c0 zDen (by decide) hc0_lo hc0_hi hξ
    have hqNK := evalQuadB_spec numKt2P ((1000 ^ 2) * (tfK ^ 5)) c0 zDen (by decide) hc0_lo hc0_hi hξ
    rw [← hz_eq] at hqFQ hqPz hqG2 hqNH hqNK
    rcases eq_fq : evalQuadB (prepQuad fqP (1000 * tfK)) c0 zDen with ⟨fq0, fq1, fq2, fqRem⟩
    rcases eq_pz : evalQuadB (prepQuad pzP (1000 * tfK)) c0 zDen with ⟨pz0, pz1, pz2, pzRem⟩
    rcases eq_g2 : evalQuadB (prepQuad g2P ((1000 ^ 2) * (tfK ^ 3))) c0 zDen with ⟨g0, g1, g2, gRem⟩
    rcases eq_nh : evalQuadB (prepQuad numH2P ((1000 ^ 3) * (tfK ^ 5))) c0 zDen with ⟨h0, h1, h2, hRem⟩
    rcases eq_nk : evalQuadB (prepQuad numKt2P ((1000 ^ 2) * (tfK ^ 5))) c0 zDen with ⟨k0, k1, k2, kRem⟩
    rw [eq_fq] at hqFQ hchk; rw [eq_pz] at hqPz hchk
    rw [eq_g2] at hqG2 hchk; rw [eq_nh] at hqNH hchk; rw [eq_nk] at hqNK hchk
    dsimp only at hqFQ hqPz hqG2 hqNH hqNK hchk
    set FQ0 : ℝ := evalIntPoly fqP z / ((1000 * tfK : Int) : ℝ)
    set Pz0 : ℝ := evalIntPoly pzP z / ((1000 * tfK : Int) : ℝ)
    set fqLoc : Int := |fq0| + |fq1| + |fq2| + fqRem
    set pzLoc : Int := |pz0| + |pz1| + |pz2| + pzRem
    have hpFQ2 := pmulInt_spec hqFQ.2.2.2 (hFQ_err z hz_mem) hqFQ.2.2.2 (hFQ_err z hz_mem)
    have hpPz2 := pmulInt_spec hqPz.2.2.2 (hPz_err z hz_mem) hqPz.2.2.2 (hPz_err z hz_mem)
    set mFQ2 := (pmulInt fqLoc dFQ fqLoc dFQ).1; set dFQ2 := (pmulInt fqLoc dFQ fqLoc dFQ).2
    set mPz2 := (pmulInt pzLoc dPz pzLoc dPz).1; set dPz2 := (pmulInt pzLoc dPz pzLoc dPz).2
    have hpFQ2_sq : |FQ0 ^ 2| ≤ (mFQ2 : ℝ) / (seedB : ℝ) ∧
        |(tfFQ Q z) ^ 2 - FQ0 ^ 2| ≤ (dFQ2 : ℝ) / (seedB : ℝ) := by
      simpa only [sq] using hpFQ2
    have hpPz2_sq : |Pz0 ^ 2| ≤ (mPz2 : ℝ) / (seedB : ℝ) ∧
        |(tfPz Q z) ^ 2 - Pz0 ^ 2| ≤ (dPz2 : ℝ) / (seedB : ℝ) := by
      simpa only [sq] using hpPz2
    have hpWFQ2 := pmulInt_spec hwM hwR hpFQ2_sq.1 hpFQ2_sq.2
    set mWFQ2 := (pmulInt wM wRb mFQ2 dFQ2).1; set dWFQ2 := (pmulInt wM wRb mFQ2 dFQ2).2
    set eG : Int := dWFQ2 + mulHi z1mzB dPz2 + gRem
    have hcG_bool : decide (2 * eG < (2 * g0 + g2) - 2 * |g1| - |g2|) = true := by
      cases h : decide (2 * eG < (2 * g0 + g2) - 2 * |g1| - |g2|)
      · simp [h] at hchk
      · rfl
    simp only [hcG_bool, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hcG := of_decide_eq_true hcG_bool
    have hzPz2_err : |z * (1 - z) * (tfPz Q z) ^ 2 - z * (1 - z) * Pz0 ^ 2| ≤
        ((mulHi z1mzB dPz2 : Int) : ℝ) / (seedB : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hz1mz_nn]
      exact (mul_le_mul hz1mz_hi hpPz2_sq.2 (abs_nonneg _)
        (le_trans hz1mz_nn hz1mz_hi)).trans (mulHi_ge z1mzB dPz2)
    set gqv : ℝ := ((g0 : ℝ) + (g1 : ℝ) * ξ + (g2 : ℝ) * ξ ^ 2) / (seedB : ℝ)
    have hG2_err : |tfG2 W Q z - gqv| ≤ (eG : ℝ) / (seedB : ℝ) := by
      have h1 : tfG2 W Q z - gqv =
          (W * (tfFQ Q z) ^ 2 - w0 * FQ0 ^ 2) +
          (z * (1 - z) * (tfPz Q z) ^ 2 - z * (1 - z) * Pz0 ^ 2) +
          (evalIntPoly g2P z / (((1000 ^ 2) * (tfK ^ 3) : Int) : ℝ) - gqv) := by
        unfold tfG2; rw [hg2_id z]; ring
      rw [h1]
      have ht1 := abs_add_le
        ((W * (tfFQ Q z) ^ 2 - w0 * FQ0 ^ 2) + (z * (1 - z) * (tfPz Q z) ^ 2 - z * (1 - z) * Pz0 ^ 2))
        (evalIntPoly g2P z / (((1000 ^ 2) * (tfK ^ 3) : Int) : ℝ) - gqv)
      have ht2 := abs_add_le (W * (tfFQ Q z) ^ 2 - w0 * FQ0 ^ 2)
        (z * (1 - z) * (tfPz Q z) ^ 2 - z * (1 - z) * Pz0 ^ 2)
      have hrw : (eG : ℝ) / (seedB : ℝ) =
          (dWFQ2 : ℝ) / (seedB : ℝ) + ((mulHi z1mzB dPz2 : Int) : ℝ) / (seedB : ℝ) +
            (gRem : ℝ) / (seedB : ℝ) := by
        dsimp [eG]; push_cast; rw [add_div, add_div]
      rw [hrw]; linarith [hpWFQ2.2, hqG2.2.2.1]
    have hG2_pos : 0 < tfG2 W Q z := quad_min_pos_of_check hξ hG2_err hcG
    -- `NumH2` perturbation bound & positivity:
    have hpFQ3 := pmulInt_spec hpFQ2_sq.1 hpFQ2_sq.2 hqFQ.2.2.2 (hFQ_err z hz_mem)
    set mFQ3 := (pmulInt mFQ2 dFQ2 fqLoc dFQ).1; set dFQ3 := (pmulInt mFQ2 dFQ2 fqLoc dFQ).2
    have hpFQ3_cb : |FQ0 ^ 3| ≤ (mFQ3 : ℝ) / (seedB : ℝ) ∧
        |(tfFQ Q z) ^ 3 - FQ0 ^ 3| ≤ (dFQ3 : ℝ) / (seedB : ℝ) := by
      simpa only [pow_succ] using hpFQ3
    have h4W2_m : |4 * w0 ^ 2| ≤ ((4 * mW2 : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |w0 ^ 2| ≤ 4 * ((mW2 : ℝ) / (seedB : ℝ)) := mul_le_mul_of_nonneg_left hW2.1 (by norm_num)
        _ = _ := by push_cast; ring
    have h4W2_d : |4 * W ^ 2 - 4 * w0 ^ 2| ≤ ((4 * dW2 : Int) : ℝ) / (seedB : ℝ) := by
      have : 4 * W ^ 2 - 4 * w0 ^ 2 = 4 * (W ^ 2 - w0 ^ 2) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc 4 * |W ^ 2 - w0 ^ 2| ≤ 4 * ((dW2 : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left hW2.2 (by norm_num)
        _ = _ := by push_cast; ring
    have hptH1 := pmulInt_spec h4W2_m h4W2_d hpFQ3_cb.1 hpFQ3_cb.2
    set dtH1 := (pmulInt (4 * mW2) (4 * dW2) mFQ3 dFQ3).2
    have h1m3z : |1 - 3 * z| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2z1mz_hi : 2 * (z * (1 - z)) ≤ ((2 * z1mzB : Int) : ℝ) / (seedB : ℝ) := by
      calc 2 * (z * (1 - z)) ≤ 2 * ((z1mzB : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left hz1mz_hi (by norm_num)
        _ = _ := by push_cast; ring
    set mLinH : Int := 2 * pzLoc + mulHi (2 * z1mzB) pzzM
    set dLinH : Int := 2 * dPz + mulHi (2 * z1mzB) dPzz
    have hLinH_m : |(1 - 3 * z) * Pz0 + 2 * z * (1 - z) * Pzz0 z| ≤ (mLinH : ℝ) / (seedB : ℝ) := by
      have hp1 : |(1 - 3 * z) * Pz0| ≤ 2 * ((pzLoc : ℝ) / (seedB : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul h1m3z hqPz.2.2.2 (abs_nonneg _) (by norm_num)
      have hp2 : |2 * z * (1 - z) * Pzz0 z| ≤ ((mulHi (2 * z1mzB) pzzM : Int) : ℝ) / (seedB : ℝ) := by
        have : 2 * z * (1 - z) * Pzz0 z = (2 * (z * (1 - z))) * Pzz0 z := by ring
        rw [this, abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul h2z1mz_hi (hPzz_b z hz_mem).1 (abs_nonneg _)
          (le_trans (by positivity) h2z1mz_hi)).trans (mulHi_ge (2 * z1mzB) pzzM)
      have ht := abs_add_le ((1 - 3 * z) * Pz0) (2 * z * (1 - z) * Pzz0 z)
      have hrw : (mLinH : ℝ) / (seedB : ℝ) =
          2 * ((pzLoc : ℝ) / (seedB : ℝ)) + ((mulHi (2 * z1mzB) pzzM : Int) : ℝ) / (seedB : ℝ) := by
        dsimp [mLinH]; push_cast; rw [add_div]; ring
      rw [hrw]; linarith
    have hLinH_d : |((1 - 3 * z) * tfPz Q z + 2 * z * (1 - z) * tfPzz Q z) -
        ((1 - 3 * z) * Pz0 + 2 * z * (1 - z) * Pzz0 z)| ≤ (dLinH : ℝ) / (seedB : ℝ) := by
      have hid : ((1 - 3 * z) * tfPz Q z + 2 * z * (1 - z) * tfPzz Q z) -
          ((1 - 3 * z) * Pz0 + 2 * z * (1 - z) * Pzz0 z) =
          (1 - 3 * z) * (tfPz Q z - Pz0) + (2 * (z * (1 - z))) * (tfPzz Q z - Pzz0 z) := by ring
      rw [hid]
      have hp1 : |(1 - 3 * z) * (tfPz Q z - Pz0)| ≤ 2 * ((dPz : ℝ) / (seedB : ℝ)) := by
        rw [abs_mul]; exact mul_le_mul h1m3z (hPz_err z hz_mem) (abs_nonneg _) (by norm_num)
      have hp2 : |(2 * (z * (1 - z))) * (tfPzz Q z - Pzz0 z)| ≤
          ((mulHi (2 * z1mzB) dPzz : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul h2z1mz_hi (hPzz_b z hz_mem).2 (abs_nonneg _)
          (le_trans (by positivity) h2z1mz_hi)).trans (mulHi_ge (2 * z1mzB) dPzz)
      have ht := abs_add_le ((1 - 3 * z) * (tfPz Q z - Pz0))
        ((2 * (z * (1 - z))) * (tfPzz Q z - Pzz0 z))
      have hrw : (dLinH : ℝ) / (seedB : ℝ) =
          2 * ((dPz : ℝ) / (seedB : ℝ)) + ((mulHi (2 * z1mzB) dPzz : Int) : ℝ) / (seedB : ℝ) := by
        dsimp [dLinH]; push_cast; rw [add_div]; ring
      rw [hrw]; linarith
    have h2WFQ2_m : |2 * (w0 * FQ0 ^ 2)| ≤ ((2 * mWFQ2 : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |w0 * FQ0 ^ 2| ≤ 2 * ((mWFQ2 : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left hpWFQ2.1 (by norm_num)
        _ = _ := by push_cast; ring
    have h2WFQ2_d : |2 * (W * (tfFQ Q z) ^ 2) - 2 * (w0 * FQ0 ^ 2)| ≤
        ((2 * dWFQ2 : Int) : ℝ) / (seedB : ℝ) := by
      have : 2 * (W * (tfFQ Q z) ^ 2) - 2 * (w0 * FQ0 ^ 2) = 2 * (W * (tfFQ Q z) ^ 2 - w0 * FQ0 ^ 2) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |W * (tfFQ Q z) ^ 2 - w0 * FQ0 ^ 2| ≤ 2 * ((dWFQ2 : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left hpWFQ2.2 (by norm_num)
        _ = _ := by push_cast; ring
    have hptH2 := pmulInt_spec h2WFQ2_m h2WFQ2_d hLinH_m hLinH_d
    set dtH2 := (pmulInt (2 * mWFQ2) (2 * dWFQ2) mLinH dLinH).2
    have hpWFQ := pmulInt_spec hwM hwR hqFQ.2.2.2 (hFQ_err z hz_mem)
    have hpPzQPQz := pmulInt_spec hqPz.2.2.2 (hPz_err z hz_mem)
      (hQPQz_b z hz_mem).1 (hQPQz_b z hz_mem).2
    have hptH3Raw := pmulInt_spec hpWFQ.1 hpWFQ.2 hpPzQPQz.1 hpPzQPQz.2
    set dtH3Raw := (pmulInt (pmulInt wM wRb fqLoc dFQ).1 (pmulInt wM wRb fqLoc dFQ).2
      (pmulInt pzLoc dPz qpqzM dQPQz).1 (pmulInt pzLoc dPz qpqzM dQPQz).2).2
    set dtH3 := mulHi (8 * z1mzB) dtH3Raw
    have hdtH3 : |8 * W * z * (1 - z) * tfFQ Q z * tfPz Q z * tfQPQz Q z -
        8 * w0 * z * (1 - z) * FQ0 * Pz0 * QPQz0 z| ≤ (dtH3 : ℝ) / (seedB : ℝ) := by
      have hid : 8 * W * z * (1 - z) * tfFQ Q z * tfPz Q z * tfQPQz Q z -
          8 * w0 * z * (1 - z) * FQ0 * Pz0 * QPQz0 z =
          (8 * (z * (1 - z))) * ((W * tfFQ Q z) * (tfPz Q z * tfQPQz Q z) -
            (w0 * FQ0) * (Pz0 * QPQz0 z)) := by ring
      have h8z : 8 * (z * (1 - z)) ≤ ((8 * z1mzB : Int) : ℝ) / (seedB : ℝ) := by
        calc 8 * (z * (1 - z)) ≤ 8 * ((z1mzB : ℝ) / (seedB : ℝ)) :=
              mul_le_mul_of_nonneg_left hz1mz_hi (by norm_num)
          _ = _ := by push_cast; ring
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul h8z hptH3Raw.2 (abs_nonneg _)
        (le_trans (by positivity) h8z)).trans (mulHi_ge (8 * z1mzB) dtH3Raw)
    have hpdWFQ := pmulInt_spec hdWM hdWR hqFQ.2.2.2 (hFQ_err z hz_mem)
    set mdWFQ := (pmulInt dWM dWRb fqLoc dFQ).1; set ddWFQ := (pmulInt dWM dWRb fqLoc dFQ).2
    set mBrkH4 := m4WQFQQ + mdWFQ + 2 * pzLoc
    set dBrkH4 := d4WQFQQ + ddWFQ + 2 * dPz
    have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨by linarith, hz1⟩
    have hBrkH4_m : |4 * w0 * QFQQ0 z + dW0 * FQ0 - 2 * z * Pz0| ≤ (mBrkH4 : ℝ) / (seedB : ℝ) := by
      have hpz_t : |2 * z * Pz0| ≤ 2 * ((pzLoc : ℝ) / (seedB : ℝ)) := by
        have : 2 * z * Pz0 = 2 * (z * Pz0) := by ring
        rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : |z| * |Pz0| ≤ 1 * ((pzLoc : ℝ) / (seedB : ℝ)) :=
          mul_le_mul hz_abs hqPz.2.2.2 (abs_nonneg _) zero_le_one
        linarith
      have ht1 := abs_sub (4 * w0 * QFQQ0 z + dW0 * FQ0) (2 * z * Pz0)
      have ht2 := abs_add_le (4 * w0 * QFQQ0 z) (dW0 * FQ0)
      have hrw : (mBrkH4 : ℝ) / (seedB : ℝ) =
          (m4WQFQQ : ℝ) / (seedB : ℝ) + (mdWFQ : ℝ) / (seedB : ℝ) + 2 * ((pzLoc : ℝ) / (seedB : ℝ)) := by
        dsimp [mBrkH4]; push_cast; rw [add_div, add_div]; ring
      rw [hrw]; linarith [(h4WQFQQ z hz_mem).1, hpdWFQ.1]
    have hBrkH4_d : |(4 * W * tfQFQQ Q z + dW * tfFQ Q z - 2 * z * tfPz Q z) -
        (4 * w0 * QFQQ0 z + dW0 * FQ0 - 2 * z * Pz0)| ≤ (dBrkH4 : ℝ) / (seedB : ℝ) := by
      have hid : (4 * W * tfQFQQ Q z + dW * tfFQ Q z - 2 * z * tfPz Q z) -
          (4 * w0 * QFQQ0 z + dW0 * FQ0 - 2 * z * Pz0) =
          ((4 * W * tfQFQQ Q z - 4 * w0 * QFQQ0 z) + (dW * tfFQ Q z - dW0 * FQ0)) -
            2 * (z * (tfPz Q z - Pz0)) := by ring
      rw [hid]
      have hpz_t : |2 * (z * (tfPz Q z - Pz0))| ≤ 2 * ((dPz : ℝ) / (seedB : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : |z| * |tfPz Q z - Pz0| ≤ 1 * ((dPz : ℝ) / (seedB : ℝ)) :=
          mul_le_mul hz_abs (hPz_err z hz_mem) (abs_nonneg _) zero_le_one
        linarith
      have ht1 := abs_sub ((4 * W * tfQFQQ Q z - 4 * w0 * QFQQ0 z) + (dW * tfFQ Q z - dW0 * FQ0))
        (2 * (z * (tfPz Q z - Pz0)))
      have ht2 := abs_add_le (4 * W * tfQFQQ Q z - 4 * w0 * QFQQ0 z) (dW * tfFQ Q z - dW0 * FQ0)
      have hrw : (dBrkH4 : ℝ) / (seedB : ℝ) =
          (d4WQFQQ : ℝ) / (seedB : ℝ) + (ddWFQ : ℝ) / (seedB : ℝ) + 2 * ((dPz : ℝ) / (seedB : ℝ)) := by
        dsimp [dBrkH4]; push_cast; rw [add_div, add_div]; ring
      rw [hrw]; linarith [(h4WQFQQ z hz_mem).2, hpdWFQ.2]
    have hzPz2_m : |z * (1 - z) * Pz0 ^ 2| ≤ ((mulHi z1mzB mPz2 : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul, abs_of_nonneg hz1mz_nn]
      exact (mul_le_mul hz1mz_hi (by rw [sq]; exact hpPz2.1) (abs_nonneg _)
        (le_trans hz1mz_nn hz1mz_hi)).trans (mulHi_ge z1mzB mPz2)
    have hptH4 := pmulInt_spec hzPz2_m hzPz2_err hBrkH4_m hBrkH4_d
    set dtH4 := (pmulInt (mulHi z1mzB mPz2) (mulHi z1mzB dPz2) mBrkH4 dBrkH4).2
    set eH : Int := dtH1 + dtH2 + dtH3 + dtH4 + hRem
    have hcH_bool : decide (2 * eH < (2 * h0 + h2) - 2 * |h1| - |h2|) = true := by
      cases h : decide (2 * eH < (2 * h0 + h2) - 2 * |h1| - |h2|)
      · simp [h] at hchk
      · rfl
    simp only [hcH_bool, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hcH := of_decide_eq_true hcH_bool
    set hqv : ℝ := ((h0 : ℝ) + (h1 : ℝ) * ξ + (h2 : ℝ) * ξ ^ 2) / (seedB : ℝ)
    have hNH_err : |tfNumH2 W dW Q z - hqv| ≤ (eH : ℝ) / (seedB : ℝ) := by
      have hid : tfNumH2 W dW Q z - hqv =
          (((4 * W ^ 2 * (tfFQ Q z) ^ 3 - 4 * w0 ^ 2 * FQ0 ^ 3) +
            (2 * (W * (tfFQ Q z) ^ 2) * ((1 - 3 * z) * tfPz Q z + 2 * z * (1 - z) * tfPzz Q z) -
             2 * (w0 * FQ0 ^ 2) * ((1 - 3 * z) * Pz0 + 2 * z * (1 - z) * Pzz0 z))) -
           (8 * W * z * (1 - z) * tfFQ Q z * tfPz Q z * tfQPQz Q z -
            8 * w0 * z * (1 - z) * FQ0 * Pz0 * QPQz0 z)) +
          ((z * (1 - z) * (tfPz Q z) ^ 2 * (4 * W * tfQFQQ Q z + dW * tfFQ Q z - 2 * z * tfPz Q z) -
            z * (1 - z) * Pz0 ^ 2 * (4 * w0 * QFQQ0 z + dW0 * FQ0 - 2 * z * Pz0)) +
           (evalIntPoly numH2P z / (((1000 ^ 3) * (tfK ^ 5) : Int) : ℝ) - hqv)) := by
        unfold tfNumH2; rw [hnh2_id z]; ring
      rw [hid]
      have ht1 := abs_add_le
        (((4 * W ^ 2 * (tfFQ Q z) ^ 3 - 4 * w0 ^ 2 * FQ0 ^ 3) +
          (2 * (W * (tfFQ Q z) ^ 2) * ((1 - 3 * z) * tfPz Q z + 2 * z * (1 - z) * tfPzz Q z) -
           2 * (w0 * FQ0 ^ 2) * ((1 - 3 * z) * Pz0 + 2 * z * (1 - z) * Pzz0 z))) -
         (8 * W * z * (1 - z) * tfFQ Q z * tfPz Q z * tfQPQz Q z -
          8 * w0 * z * (1 - z) * FQ0 * Pz0 * QPQz0 z))
        ((z * (1 - z) * (tfPz Q z) ^ 2 * (4 * W * tfQFQQ Q z + dW * tfFQ Q z - 2 * z * tfPz Q z) -
          z * (1 - z) * Pz0 ^ 2 * (4 * w0 * QFQQ0 z + dW0 * FQ0 - 2 * z * Pz0)) +
         (evalIntPoly numH2P z / (((1000 ^ 3) * (tfK ^ 5) : Int) : ℝ) - hqv))
      have ht2 := abs_sub
        ((4 * W ^ 2 * (tfFQ Q z) ^ 3 - 4 * w0 ^ 2 * FQ0 ^ 3) +
          (2 * (W * (tfFQ Q z) ^ 2) * ((1 - 3 * z) * tfPz Q z + 2 * z * (1 - z) * tfPzz Q z) -
           2 * (w0 * FQ0 ^ 2) * ((1 - 3 * z) * Pz0 + 2 * z * (1 - z) * Pzz0 z)))
        (8 * W * z * (1 - z) * tfFQ Q z * tfPz Q z * tfQPQz Q z -
          8 * w0 * z * (1 - z) * FQ0 * Pz0 * QPQz0 z)
      have ht3 := abs_add_le
        (4 * W ^ 2 * (tfFQ Q z) ^ 3 - 4 * w0 ^ 2 * FQ0 ^ 3)
        (2 * (W * (tfFQ Q z) ^ 2) * ((1 - 3 * z) * tfPz Q z + 2 * z * (1 - z) * tfPzz Q z) -
          2 * (w0 * FQ0 ^ 2) * ((1 - 3 * z) * Pz0 + 2 * z * (1 - z) * Pzz0 z))
      have ht4 := abs_add_le
        (z * (1 - z) * (tfPz Q z) ^ 2 * (4 * W * tfQFQQ Q z + dW * tfFQ Q z - 2 * z * tfPz Q z) -
          z * (1 - z) * Pz0 ^ 2 * (4 * w0 * QFQQ0 z + dW0 * FQ0 - 2 * z * Pz0))
        (evalIntPoly numH2P z / (((1000 ^ 3) * (tfK ^ 5) : Int) : ℝ) - hqv)
      have hrw : (eH : ℝ) / (seedB : ℝ) =
          (dtH1 : ℝ) / (seedB : ℝ) + (dtH2 : ℝ) / (seedB : ℝ) + (dtH3 : ℝ) / (seedB : ℝ) +
            (dtH4 : ℝ) / (seedB : ℝ) + (hRem : ℝ) / (seedB : ℝ) := by
        dsimp [eH]; push_cast; rw [add_div, add_div, add_div, add_div]
      rw [hrw]
      have hd1 : |4 * W ^ 2 * (tfFQ Q z) ^ 3 - 4 * w0 ^ 2 * FQ0 ^ 3| ≤ (dtH1 : ℝ) / (seedB : ℝ) := by
        simpa [mul_assoc] using hptH1.2
      linarith [hd1, hptH2.2, hdtH3, hptH4.2, hqNH.2.2.1]
    have hNH_pos : 0 < tfNumH2 W dW Q z := quad_min_pos_of_check hξ hNH_err hcH
    -- `NumKt2` perturbation bound & degree-6 Chebyshev margin positivity:
    have hpiZ_m : |pi0 + z - 1| ≤ ((piM + seedB : Int) : ℝ) / (seedB : ℝ) := by
      have hzm1 : |z - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have heq_p : pi0 + z - 1 = pi0 + (z - 1) := by ring
      rw [heq_p]
      have ht := abs_add_le pi0 (z - 1)
      have hrw : ((piM + seedB : Int) : ℝ) / (seedB : ℝ) = (piM : ℝ) / (seedB : ℝ) + 1 := by
        push_cast; field_simp [ne_of_gt hBR]
      rw [hrw]; linarith
    have hpiZ_d : |(Pi + z - 1) - (pi0 + z - 1)| ≤ (piRb : ℝ) / (seedB : ℝ) := by
      have : (Pi + z - 1) - (pi0 + z - 1) = Pi - pi0 := by ring
      rw [this]; exact hpiR
    have hptK1 := pmulInt_spec h2WFQ2_m h2WFQ2_d hpiZ_m hpiZ_d
    set dtK1 := (pmulInt (2 * mWFQ2) (2 * dWFQ2) (piM + seedB) piRb).2
    have hpFQPz := pmulInt_spec hqFQ.2.2.2 (hFQ_err z hz_mem) hqPz.2.2.2 (hPz_err z hz_mem)
    have hptK2Raw := pmulInt_spec hWsT.1 hWsT.2 hpFQPz.1 hpFQPz.2
    set dtK2Raw := (pmulInt mWsT dWsT (pmulInt fqLoc dFQ pzLoc dPz).1
      (pmulInt fqLoc dFQ pzLoc dPz).2).2
    set dtK2 := mulHi (4 * z1mzB) dtK2Raw
    have hdtK2 : |4 * W * s * T * z * (1 - z) * tfFQ Q z * tfPz Q z -
        4 * w0 * (s0 * t0) * z * (1 - z) * FQ0 * Pz0| ≤ (dtK2 : ℝ) / (seedB : ℝ) := by
      have hid : 4 * W * s * T * z * (1 - z) * tfFQ Q z * tfPz Q z -
          4 * w0 * (s0 * t0) * z * (1 - z) * FQ0 * Pz0 =
          (4 * (z * (1 - z))) * ((W * (s * T)) * (tfFQ Q z * tfPz Q z) -
            (w0 * (s0 * t0)) * (FQ0 * Pz0)) := by ring
      have h4z : 4 * (z * (1 - z)) ≤ ((4 * z1mzB : Int) : ℝ) / (seedB : ℝ) := by
        calc 4 * (z * (1 - z)) ≤ 4 * ((z1mzB : ℝ) / (seedB : ℝ)) :=
              mul_le_mul_of_nonneg_left hz1mz_hi (by norm_num)
          _ = _ := by push_cast; ring
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul h4z hptK2Raw.2 (abs_nonneg _)
        (le_trans (by positivity) h4z)).trans (mulHi_ge (4 * z1mzB) dtK2Raw)
    have hptK3 := pmulInt_spec hzPz2_m hzPz2_err (hBrkK z hz_mem).1 (hBrkK z hz_mem).2
    set dtK3 := (pmulInt (mulHi z1mzB mPz2) (mulHi z1mzB dPz2) mBrkK dBrkK).2
    set eK : Int := dtK1 + dtK2 + dtK3 + kRem
    set kqv : ℝ := ((k0 : ℝ) + (k1 : ℝ) * ξ + (k2 : ℝ) * ξ ^ 2) / (seedB : ℝ)
    have hNK_err : |tfNumKt2 W s Pi T rho sig Q z - kqv| ≤ (eK : ℝ) / (seedB : ℝ) := by
      have hid : tfNumKt2 W s Pi T rho sig Q z - kqv =
          ((2 * (W * (tfFQ Q z) ^ 2) * (Pi + z - 1) - 2 * (w0 * FQ0 ^ 2) * (pi0 + z - 1)) +
           (4 * W * s * T * z * (1 - z) * tfFQ Q z * tfPz Q z -
            4 * w0 * (s0 * t0) * z * (1 - z) * FQ0 * Pz0)) +
          ((z * (1 - z) * (tfPz Q z) ^ 2 *
              (((sig - 1 + 3 * (s * T)) * Pi - 2 * T ^ 2) +
                (1 - z) * (-2 + sig + 3 * (s * T) + 2 * rho)) -
            z * (1 - z) * Pz0 ^ 2 *
              (((sig0 - 1 + 3 * (s0 * t0)) * pi0 - 2 * t0 ^ 2) +
                (1 - z) * (-2 + sig0 + 3 * (s0 * t0) + 2 * rho0))) +
           (evalIntPoly numKt2P z / (((1000 ^ 2) * (tfK ^ 5) : Int) : ℝ) - kqv)) := by
        unfold tfNumKt2; rw [hnk2_id z]; ring
      rw [hid]
      have ht1 := abs_add_le
        ((2 * (W * (tfFQ Q z) ^ 2) * (Pi + z - 1) - 2 * (w0 * FQ0 ^ 2) * (pi0 + z - 1)) +
         (4 * W * s * T * z * (1 - z) * tfFQ Q z * tfPz Q z -
          4 * w0 * (s0 * t0) * z * (1 - z) * FQ0 * Pz0))
        ((z * (1 - z) * (tfPz Q z) ^ 2 *
            (((sig - 1 + 3 * (s * T)) * Pi - 2 * T ^ 2) +
              (1 - z) * (-2 + sig + 3 * (s * T) + 2 * rho)) -
          z * (1 - z) * Pz0 ^ 2 *
            (((sig0 - 1 + 3 * (s0 * t0)) * pi0 - 2 * t0 ^ 2) +
              (1 - z) * (-2 + sig0 + 3 * (s0 * t0) + 2 * rho0))) +
         (evalIntPoly numKt2P z / (((1000 ^ 2) * (tfK ^ 5) : Int) : ℝ) - kqv))
      have ht2 := abs_add_le
        (2 * (W * (tfFQ Q z) ^ 2) * (Pi + z - 1) - 2 * (w0 * FQ0 ^ 2) * (pi0 + z - 1))
        (4 * W * s * T * z * (1 - z) * tfFQ Q z * tfPz Q z -
          4 * w0 * (s0 * t0) * z * (1 - z) * FQ0 * Pz0)
      have ht3 := abs_add_le
        (z * (1 - z) * (tfPz Q z) ^ 2 *
            (((sig - 1 + 3 * (s * T)) * Pi - 2 * T ^ 2) +
              (1 - z) * (-2 + sig + 3 * (s * T) + 2 * rho)) -
          z * (1 - z) * Pz0 ^ 2 *
            (((sig0 - 1 + 3 * (s0 * t0)) * pi0 - 2 * t0 ^ 2) +
              (1 - z) * (-2 + sig0 + 3 * (s0 * t0) + 2 * rho0)))
        (evalIntPoly numKt2P z / (((1000 ^ 2) * (tfK ^ 5) : Int) : ℝ) - kqv)
      have hrw : (eK : ℝ) / (seedB : ℝ) =
          (dtK1 : ℝ) / (seedB : ℝ) + (dtK2 : ℝ) / (seedB : ℝ) +
            (dtK3 : ℝ) / (seedB : ℝ) + (kRem : ℝ) / (seedB : ℝ) := by
        dsimp [eK]; push_cast; rw [add_div, add_div, add_div]
      rw [hrw]; linarith [hptK1.2, hdtK2, hptK3.2, hqNK.2.2.1]
    set gMax : Int := |g0| + |g1| + |g2|
    set hMax : Int := |h0| + |h1| + |h2|
    set kMax : Int := |k0| + |k1| + |k2|
    have hpH2 := pmulInt_spec hqNH.2.1 hNH_err hqNH.2.1 hNH_err
    have hpK2 := pmulInt_spec hqNK.2.1 hNK_err hqNK.2.1 hNK_err
    have hpK2_sq : |kqv ^ 2| ≤ ((pmulInt kMax eK kMax eK).1 : ℝ) / (seedB : ℝ) ∧
        |(tfNumKt2 W s Pi T rho sig Q z) ^ 2 - kqv ^ 2| ≤
          ((pmulInt kMax eK kMax eK).2 : ℝ) / (seedB : ℝ) := by
      simpa only [sq] using hpK2
    have hpGK2 := pmulInt_spec hqG2.2.1 hG2_err hpK2_sq.1 hpK2_sq.2
    have hq0_abs : |q0| ≤ ((|qM| : Int) : ℝ) / (seedB : ℝ) := by
      rw [hqM, abs_div, abs_of_pos hBR, Int.cast_abs]
    have hpqGK2 := pmulInt_spec hq0_abs hqR hpGK2.1 hpGK2.2
    set eH2 := (pmulInt hMax eH hMax eH).2
    set mK2 := (pmulInt kMax eK kMax eK).1; set eK2 := (pmulInt kMax eK kMax eK).2
    set mGK2 := (pmulInt gMax eG mK2 eK2).1; set eGK2 := (pmulInt gMax eG mK2 eK2).2
    set eqGK2 := (pmulInt |qM| qRb mGK2 eGK2).2
    set eTot : Int := eH2 + eqGK2
    have hmargin_err :
        |((tfNumH2 W dW Q z) ^ 2 - qS1Sq * tfG2 W Q z * (tfNumKt2 W s Pi T rho sig Q z) ^ 2) -
          (hqv ^ 2 - ((qM : ℝ) / (seedB : ℝ)) * gqv * kqv ^ 2)| ≤
        (eTot : ℝ) / (seedB : ℝ) := by
      rw [← hqM]
      have hid : ((tfNumH2 W dW Q z) ^ 2 - qS1Sq * tfG2 W Q z * (tfNumKt2 W s Pi T rho sig Q z) ^ 2) -
          (hqv ^ 2 - q0 * gqv * kqv ^ 2) =
          ((tfNumH2 W dW Q z) ^ 2 - hqv ^ 2) -
          (qS1Sq * (tfG2 W Q z * (tfNumKt2 W s Pi T rho sig Q z) ^ 2) - q0 * (gqv * kqv ^ 2)) := by ring
      rw [hid]
      have ht := abs_sub ((tfNumH2 W dW Q z) ^ 2 - hqv ^ 2)
        (qS1Sq * (tfG2 W Q z * (tfNumKt2 W s Pi T rho sig Q z) ^ 2) - q0 * (gqv * kqv ^ 2))
      have hd1 : |(tfNumH2 W dW Q z) ^ 2 - hqv ^ 2| ≤ (eH2 : ℝ) / (seedB : ℝ) := by
        rw [sq, sq]; exact hpH2.2
      have hrw : (eTot : ℝ) / (seedB : ℝ) = (eH2 : ℝ) / (seedB : ℝ) + (eqGK2 : ℝ) / (seedB : ℝ) := by
        dsimp [eTot]; push_cast; rw [add_div]
      rw [hrw]; linarith [hpqGK2.2]
    have hcM := of_decide_eq_true hchk
    exact ⟨hG2_pos, hNH_pos, cheb6_margin_pos_of_check hξ hmargin_err hcM⟩

set_option maxHeartbeats 800000 in
private lemma checkBarrierBox_sound {bx : BarrierBox} {zt : ZTree}
    {W dW s Pi T rho sig qS1Sq Q z : ℝ}
    (hchk : checkBarrierBox bx zt = true)
    (hbx : BarrierBoxContains bx W dW s Pi T rho sig qS1Sq Q)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    BarrierPointValid W dW s Pi T rho sig qS1Sq Q z := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hKR : (0 : ℝ) < (tfK : ℝ) := tfK_pos
  unfold checkBarrierBox at hchk
  have hguard_bool : decide (0 ≤ bx.al1Lo ∧ bx.al1Lo ≤ bx.al1Hi ∧ bx.al1Hi ≤ seedB ∧
      0 ≤ bx.al2Lo ∧ bx.al2Lo ≤ bx.al2Hi ∧ bx.al2Hi ≤ seedB ∧
      bx.wLo ≤ bx.wHi ∧ bx.dWLo ≤ bx.dWHi ∧ bx.sLo ≤ bx.sHi ∧
      bx.piLo ≤ bx.piHi ∧ bx.tLo ≤ bx.tHi ∧ bx.rhoLo ≤ bx.rhoHi ∧
      bx.sigLo ≤ bx.sigHi ∧ 0 ≤ bx.qS1Lo ∧ bx.qS1Lo ≤ bx.qS1Hi) = true := by
    cases h : decide (0 ≤ bx.al1Lo ∧ bx.al1Lo ≤ bx.al1Hi ∧ bx.al1Hi ≤ seedB ∧
        0 ≤ bx.al2Lo ∧ bx.al2Lo ≤ bx.al2Hi ∧ bx.al2Hi ≤ seedB ∧
        bx.wLo ≤ bx.wHi ∧ bx.dWLo ≤ bx.dWHi ∧ bx.sLo ≤ bx.sHi ∧
        bx.piLo ≤ bx.piHi ∧ bx.tLo ≤ bx.tHi ∧ bx.rhoLo ≤ bx.rhoHi ∧
        bx.sigLo ≤ bx.sigHi ∧ 0 ≤ bx.qS1Lo ∧ bx.qS1Lo ≤ bx.qS1Hi)
    · simp [h] at hchk
    · rfl
  simp only [hguard_bool, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rcases of_decide_eq_true hguard_bool with
    ⟨hal1_0, hal1_le, hal1_B, hal2_0, hal2_le, hal2_B,
     _, _, _, _, _, _, _, hqS1_0, hqS1_le⟩
  rcases hbx with ⟨hA1_lo, hA1_hi, hA2_lo, hA2_hi, hw_lo, hw_hi, hdW_lo, hdW_hi,
    hs_lo, hs_hi, hpi_lo, hpi_hi, ht_lo, ht_hi, hrho_lo, hrho_hi, hsig_lo, hsig_hi,
    hq_lo, hq_hi⟩
  -- Derived `[0, 1]` interval bounds for `f1, f2, h1, h2, g1, g2`:
  set α1 := tfAlpha1 Q; set α2 := tfAlpha2 Q
  set om1Lo := seedB - bx.al1Hi; set om1Hi := seedB - bx.al1Lo
  set om2Lo := seedB - bx.al2Hi; set om2Hi := seedB - bx.al2Lo
  have hom1_0 : 0 ≤ om1Lo := by dsimp [om1Lo]; omega
  have hom2_0 : 0 ≤ om2Lo := by dsimp [om2Lo]; omega
  have h1mα1_lo : (om1Lo : ℝ) / (seedB : ℝ) ≤ 1 - α1 := by
    have : (om1Lo : ℝ) / (seedB : ℝ) = 1 - (bx.al1Hi : ℝ) / (seedB : ℝ) := by
      dsimp [om1Lo]; push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith
  have h1mα1_hi : 1 - α1 ≤ (om1Hi : ℝ) / (seedB : ℝ) := by
    have : (om1Hi : ℝ) / (seedB : ℝ) = 1 - (bx.al1Lo : ℝ) / (seedB : ℝ) := by
      dsimp [om1Hi]; push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith
  have h1mα2_lo : (om2Lo : ℝ) / (seedB : ℝ) ≤ 1 - α2 := by
    have : (om2Lo : ℝ) / (seedB : ℝ) = 1 - (bx.al2Hi : ℝ) / (seedB : ℝ) := by
      dsimp [om2Lo]; push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith
  have h1mα2_hi : 1 - α2 ≤ (om2Hi : ℝ) / (seedB : ℝ) := by
    have : (om2Hi : ℝ) / (seedB : ℝ) = 1 - (bx.al2Lo : ℝ) / (seedB : ℝ) := by
      dsimp [om2Hi]; push_cast; field_simp [ne_of_gt hBR]
    rw [this]; linarith
  have hα1_nn : 0 ≤ α1 := le_trans (div_nonneg (by exact_mod_cast hal1_0) (le_of_lt hBR)) hA1_lo
  have hα2_nn : 0 ≤ α2 := le_trans (div_nonneg (by exact_mod_cast hal2_0) (le_of_lt hBR)) hA2_lo
  have h1mα1_nn : 0 ≤ 1 - α1 := le_trans (div_nonneg (by exact_mod_cast hom1_0) (le_of_lt hBR)) h1mα1_lo
  have h1mα2_nn : 0 ≤ 1 - α2 := le_trans (div_nonneg (by exact_mod_cast hom2_0) (le_of_lt hBR)) h1mα2_lo
  have hom1_sq_lo : ((edivLo (om1Lo * om1Lo) seedB : Int) : ℝ) / (seedB : ℝ) ≤ (1 - α1) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right (edivLo_le_div (om1Lo * om1Lo) seedB (by decide)) (le_of_lt hBR)
    have h2 : (((om1Lo * om1Lo : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) = ((om1Lo : ℝ) / (seedB : ℝ)) ^ 2 := by
      push_cast; ring
    rw [h2] at h1
    exact h1.trans (pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hom1_0) (le_of_lt hBR)) h1mα1_lo 2)
  have hom1_sq_hi : (1 - α1) ^ 2 ≤ ((mulHi om1Hi om1Hi : Int) : ℝ) / (seedB : ℝ) :=
    (pow_le_pow_left₀ h1mα1_nn h1mα1_hi 2).trans (by simpa [sq] using mulHi_ge om1Hi om1Hi)
  have hom2_sq_lo : ((edivLo (om2Lo * om2Lo) seedB : Int) : ℝ) / (seedB : ℝ) ≤ (1 - α2) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right (edivLo_le_div (om2Lo * om2Lo) seedB (by decide)) (le_of_lt hBR)
    have h2 : (((om2Lo * om2Lo : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) = ((om2Lo : ℝ) / (seedB : ℝ)) ^ 2 := by
      push_cast; ring
    rw [h2] at h1
    exact h1.trans (pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hom2_0) (le_of_lt hBR)) h1mα2_lo 2)
  have hom2_sq_hi : (1 - α2) ^ 2 ≤ ((mulHi om2Hi om2Hi : Int) : ℝ) / (seedB : ℝ) :=
    (pow_le_pow_left₀ h1mα2_nn h1mα2_hi 2).trans (by simpa [sq] using mulHi_ge om2Hi om2Hi)
  set f1Lo := seedB - mulHi om1Hi om1Hi; set f1Hi := seedB - edivLo (om1Lo * om1Lo) seedB
  set f2Lo := seedB - mulHi om2Hi om2Hi; set f2Hi := seedB - edivLo (om2Lo * om2Lo) seedB
  set h1Lo := edivLo (bx.al1Lo * om1Lo) seedB; set h1Hi := mulHi bx.al1Hi om1Hi
  set h2Lo := edivLo (bx.al2Lo * om2Lo) seedB; set h2Hi := mulHi bx.al2Hi om2Hi
  set g1Lo := edivLo (2 * bx.al1Lo * edivLo (om1Lo * om1Lo) seedB) seedB
  set g1Hi := mulHi (2 * bx.al1Hi) (mulHi om1Hi om1Hi)
  set g2Lo := edivLo (2 * bx.al2Lo * edivLo (om2Lo * om2Lo) seedB) seedB
  set g2Hi := mulHi (2 * bx.al2Hi) (mulHi om2Hi om2Hi)
  have hf1_b : (f1Lo : ℝ) / (seedB : ℝ) ≤ 1 - (1 - α1) ^ 2 ∧
      1 - (1 - α1) ^ 2 ≤ (f1Hi : ℝ) / (seedB : ℝ) := by
    have r1 : (f1Lo : ℝ) / (seedB : ℝ) = 1 - ((mulHi om1Hi om1Hi : Int) : ℝ) / (seedB : ℝ) := by
      dsimp [f1Lo]; push_cast; field_simp [ne_of_gt hBR]
    have r2 : (f1Hi : ℝ) / (seedB : ℝ) = 1 - ((edivLo (om1Lo * om1Lo) seedB : Int) : ℝ) / (seedB : ℝ) := by
      dsimp [f1Hi]; push_cast; field_simp [ne_of_gt hBR]
    rw [r1, r2]; exact ⟨by linarith, by linarith⟩
  have hf2_b : (f2Lo : ℝ) / (seedB : ℝ) ≤ 1 - (1 - α2) ^ 2 ∧
      1 - (1 - α2) ^ 2 ≤ (f2Hi : ℝ) / (seedB : ℝ) := by
    have r1 : (f2Lo : ℝ) / (seedB : ℝ) = 1 - ((mulHi om2Hi om2Hi : Int) : ℝ) / (seedB : ℝ) := by
      dsimp [f2Lo]; push_cast; field_simp [ne_of_gt hBR]
    have r2 : (f2Hi : ℝ) / (seedB : ℝ) = 1 - ((edivLo (om2Lo * om2Lo) seedB : Int) : ℝ) / (seedB : ℝ) := by
      dsimp [f2Hi]; push_cast; field_simp [ne_of_gt hBR]
    rw [r1, r2]; exact ⟨by linarith, by linarith⟩
  have hh1_b : (h1Lo : ℝ) / (seedB : ℝ) ≤ α1 * (1 - α1) ∧
      α1 * (1 - α1) ≤ (h1Hi : ℝ) / (seedB : ℝ) := by
    have hlo1 := div_le_div_of_nonneg_right (edivLo_le_div (bx.al1Lo * om1Lo) seedB (by decide)) (le_of_lt hBR)
    have hr1 : (((bx.al1Lo * om1Lo : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
        ((bx.al1Lo : ℝ) / (seedB : ℝ)) * ((om1Lo : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [hr1] at hlo1
    exact ⟨hlo1.trans (mul_le_mul hA1_lo h1mα1_lo (div_nonneg (by exact_mod_cast hom1_0) (le_of_lt hBR)) hα1_nn),
      (mul_le_mul hA1_hi h1mα1_hi h1mα1_nn (le_trans hα1_nn hA1_hi)).trans (mulHi_ge bx.al1Hi om1Hi)⟩
  have hh2_b : (h2Lo : ℝ) / (seedB : ℝ) ≤ α2 * (1 - α2) ∧
      α2 * (1 - α2) ≤ (h2Hi : ℝ) / (seedB : ℝ) := by
    have hlo1 := div_le_div_of_nonneg_right (edivLo_le_div (bx.al2Lo * om2Lo) seedB (by decide)) (le_of_lt hBR)
    have hr1 : (((bx.al2Lo * om2Lo : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
        ((bx.al2Lo : ℝ) / (seedB : ℝ)) * ((om2Lo : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [hr1] at hlo1
    exact ⟨hlo1.trans (mul_le_mul hA2_lo h1mα2_lo (div_nonneg (by exact_mod_cast hom2_0) (le_of_lt hBR)) hα2_nn),
      (mul_le_mul hA2_hi h1mα2_hi h1mα2_nn (le_trans hα2_nn hA2_hi)).trans (mulHi_ge bx.al2Hi om2Hi)⟩
  have hg1_b : (g1Lo : ℝ) / (seedB : ℝ) ≤ 2 * α1 * (1 - α1) ^ 2 ∧
      2 * α1 * (1 - α1) ^ 2 ≤ (g1Hi : ℝ) / (seedB : ℝ) := by
    have hsq0 : 0 ≤ edivLo (om1Lo * om1Lo) seedB :=
      Int.ediv_nonneg (mul_nonneg hom1_0 hom1_0) (by decide)
    have hlo1 := div_le_div_of_nonneg_right
      (edivLo_le_div (2 * bx.al1Lo * edivLo (om1Lo * om1Lo) seedB) seedB (by decide)) (le_of_lt hBR)
    have hr1 : (((2 * bx.al1Lo * edivLo (om1Lo * om1Lo) seedB : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
        (2 * ((bx.al1Lo : ℝ) / (seedB : ℝ))) * (((edivLo (om1Lo * om1Lo) seedB : Int) : ℝ) / (seedB : ℝ)) := by
      push_cast; ring
    rw [hr1] at hlo1
    have h2lo : 2 * ((bx.al1Lo : ℝ) / (seedB : ℝ)) ≤ 2 * α1 := by linarith
    have h2hi : 2 * α1 ≤ ((2 * bx.al1Hi : Int) : ℝ) / (seedB : ℝ) := by push_cast; rw [mul_div_assoc]; linarith
    exact ⟨hlo1.trans (mul_le_mul h2lo hom1_sq_lo (div_nonneg (by exact_mod_cast hsq0) (le_of_lt hBR)) (by positivity)),
      (mul_le_mul h2hi hom1_sq_hi (sq_nonneg _) (le_trans (by positivity) h2hi)).trans
        (mulHi_ge (2 * bx.al1Hi) (mulHi om1Hi om1Hi))⟩
  have hg2_b : (g2Lo : ℝ) / (seedB : ℝ) ≤ 2 * α2 * (1 - α2) ^ 2 ∧
      2 * α2 * (1 - α2) ^ 2 ≤ (g2Hi : ℝ) / (seedB : ℝ) := by
    have hsq0 : 0 ≤ edivLo (om2Lo * om2Lo) seedB :=
      Int.ediv_nonneg (mul_nonneg hom2_0 hom2_0) (by decide)
    have hlo1 := div_le_div_of_nonneg_right
      (edivLo_le_div (2 * bx.al2Lo * edivLo (om2Lo * om2Lo) seedB) seedB (by decide)) (le_of_lt hBR)
    have hr1 : (((2 * bx.al2Lo * edivLo (om2Lo * om2Lo) seedB : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
        (2 * ((bx.al2Lo : ℝ) / (seedB : ℝ))) * (((edivLo (om2Lo * om2Lo) seedB : Int) : ℝ) / (seedB : ℝ)) := by
      push_cast; ring
    rw [hr1] at hlo1
    have h2lo : 2 * ((bx.al2Lo : ℝ) / (seedB : ℝ)) ≤ 2 * α2 := by linarith
    have h2hi : 2 * α2 ≤ ((2 * bx.al2Hi : Int) : ℝ) / (seedB : ℝ) := by push_cast; rw [mul_div_assoc]; linarith
    exact ⟨hlo1.trans (mul_le_mul h2lo hom2_sq_lo (div_nonneg (by exact_mod_cast hsq0) (le_of_lt hBR)) (by positivity)),
      (mul_le_mul h2hi hom2_sq_hi (sq_nonneg _) (le_trans (by positivity) h2hi)).trans
        (mulHi_ge (2 * bx.al2Hi) (mulHi om2Hi om2Hi))⟩
  -- Midpoint-radius decompositions:
  have hm_al1 := ivMidRadK_spec hA1_lo hA1_hi
  have hm_al2 := ivMidRadK_spec hA2_lo hA2_hi
  have hm_f1 := ivMidRadK_spec hf1_b.1 hf1_b.2
  have hm_f2 := ivMidRadK_spec hf2_b.1 hf2_b.2
  have hm_h1 := ivMidRadK_spec hh1_b.1 hh1_b.2
  have hm_h2 := ivMidRadK_spec hh2_b.1 hh2_b.2
  have hm_g1 := ivMidRadK_spec hg1_b.1 hg1_b.2
  have hm_g2 := ivMidRadK_spec hg2_b.1 hg2_b.2
  have hm_w := ivMidRadK_spec hw_lo hw_hi
  have hm_dW := ivMidRadK_spec hdW_lo hdW_hi
  have hm_s := ivMidRadK_spec hs_lo hs_hi
  have hm_pi := ivMidRadK_spec hpi_lo hpi_hi
  have hm_t := ivMidRadK_spec ht_lo ht_hi
  have hm_rho := ivMidRadK_spec hrho_lo hrho_hi
  have hm_sig := ivMidRadK_spec hsig_lo hsig_hi
  have hm_q := ivMidRadK_spec hq_lo hq_hi
  have hqMk_nn : 0 ≤ (ivMidRadK bx.qS1Lo bx.qS1Hi).1 := ivMidRadK_fst_nonneg hqS1_0 hqS1_le
  set al1Mk := (ivMidRadK bx.al1Lo bx.al1Hi).1; set al1Rb := (ivMidRadK bx.al1Lo bx.al1Hi).2
  set al2Mk := (ivMidRadK bx.al2Lo bx.al2Hi).1; set al2Rb := (ivMidRadK bx.al2Lo bx.al2Hi).2
  set f1Mk := (ivMidRadK f1Lo f1Hi).1; set f1Rb := (ivMidRadK f1Lo f1Hi).2
  set f2Mk := (ivMidRadK f2Lo f2Hi).1; set f2Rb := (ivMidRadK f2Lo f2Hi).2
  set h1Mk := (ivMidRadK h1Lo h1Hi).1; set h1Rb := (ivMidRadK h1Lo h1Hi).2
  set h2Mk := (ivMidRadK h2Lo h2Hi).1; set h2Rb := (ivMidRadK h2Lo h2Hi).2
  set g1Mk := (ivMidRadK g1Lo g1Hi).1; set g1Rb := (ivMidRadK g1Lo g1Hi).2
  set g2Mk := (ivMidRadK g2Lo g2Hi).1; set g2Rb := (ivMidRadK g2Lo g2Hi).2
  set wMk := (ivMidRadK bx.wLo bx.wHi).1; set wRb := (ivMidRadK bx.wLo bx.wHi).2
  set dWMk := (ivMidRadK bx.dWLo bx.dWHi).1; set dWRb := (ivMidRadK bx.dWLo bx.dWHi).2
  set sMk := (ivMidRadK bx.sLo bx.sHi).1; set sRb := (ivMidRadK bx.sLo bx.sHi).2
  set piMk := (ivMidRadK bx.piLo bx.piHi).1; set piRb := (ivMidRadK bx.piLo bx.piHi).2
  set tMk := (ivMidRadK bx.tLo bx.tHi).1; set tRb := (ivMidRadK bx.tLo bx.tHi).2
  set rhoMk := (ivMidRadK bx.rhoLo bx.rhoHi).1; set rhoRb := (ivMidRadK bx.rhoLo bx.rhoHi).2
  set sigMk := (ivMidRadK bx.sigLo bx.sigHi).1; set sigRb := (ivMidRadK bx.sigLo bx.sigHi).2
  set qMk := (ivMidRadK bx.qS1Lo bx.qS1Hi).1; set qRb := (ivMidRadK bx.qS1Lo bx.qS1Hi).2
  set fqP := polyAdd (polyScale tfK tfPolyA) (polyAdd (polyScale f1Mk tfPolyB) (polyScale f2Mk tfPolyD))
  set qfqqP := polyAdd (polyScale g1Mk tfPolyB) (polyScale g2Mk tfPolyD)
  set pzP := polyAdd (polyScale tfK tfPolyAp) (polyAdd (polyScale al1Mk tfPolyBp) (polyScale al2Mk tfPolyDp))
  set qpqzP := polyAdd (polyScale h1Mk tfPolyBp) (polyScale h2Mk tfPolyDp)
  set pzzP := polyAdd (polyScale tfK tfPolyApp) (polyAdd (polyScale al1Mk tfPolyBpp) (polyScale al2Mk tfPolyDpp))
  set wM := |wMk| * tfShBK; set dWM := |dWMk| * tfShBK; set sM := |sMk| * tfShBK
  set piM := |piMk| * tfShBK; set tM := |tMk| * tfShBK; set rhoM := |rhoMk| * tfShBK
  set sigM := |sigMk| * tfShBK; set qM := qMk * tfShBK
  let QFQQ0 : ℝ → ℝ := fun w => evalIntPoly qfqqP w / ((1000 * tfK : Int) : ℝ)
  let QPQz0 : ℝ → ℝ := fun w => evalIntPoly qpqzP w / ((1000 * tfK : Int) : ℝ)
  let Pzz0 : ℝ → ℝ := fun w => evalIntPoly pzzP w / ((1000 * tfK : Int) : ℝ)
  have hlin2_err : ∀ {a a0 b b0 P Qv : ℝ} {ra rb pM qMv : Int},
      |a - a0| ≤ (ra : ℝ) / (seedB : ℝ) → |b - b0| ≤ (rb : ℝ) / (seedB : ℝ) →
      |P| ≤ (pM : ℝ) / (seedB : ℝ) → |Qv| ≤ (qMv : ℝ) / (seedB : ℝ) →
      |(a * P + b * Qv) - (a0 * P + b0 * Qv)| ≤
        ((mulHi ra pM + mulHi rb qMv : Int) : ℝ) / (seedB : ℝ) := by
    intro a a0 b b0 P Qv ra rb pM qMv ha hb hP hQ
    have hid : (a * P + b * Qv) - (a0 * P + b0 * Qv) = (a - a0) * P + (b - b0) * Qv := by ring
    rw [hid]
    have h1 : |(a - a0) * P| ≤ ((mulHi ra pM : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul]; exact (mul_le_mul ha hP (abs_nonneg _) (le_trans (abs_nonneg _) ha)).trans (mulHi_ge ra pM)
    have h2 : |(b - b0) * Qv| ≤ ((mulHi rb qMv : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul]; exact (mul_le_mul hb hQ (abs_nonneg _) (le_trans (abs_nonneg _) hb)).trans (mulHi_ge rb qMv)
    have ht := abs_add_le ((a - a0) * P) ((b - b0) * Qv)
    push_cast; rw [add_div]; linarith
  have hFQ_err : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |tfFQ Q w - evalIntPoly fqP w / ((1000 * tfK : Int) : ℝ)| ≤
        ((mulHi f1Rb tfBMHi + mulHi f2Rb tfDMHi : Int) : ℝ) / (seedB : ℝ) := by
    intro w hw
    have hid : evalIntPoly fqP w / ((1000 * tfK : Int) : ℝ) =
        tfA w + ((f1Mk : ℝ) / (tfK : ℝ)) * tfB w + ((f2Mk : ℝ) / (tfK : ℝ)) * tfD w := by
      dsimp [fqP, tfA, tfB, tfD]
      simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale]
      push_cast; field_simp [ne_of_gt hKR]; ring
    rw [hid]; unfold tfFQ
    have hsub : (tfA w + (1 - (1 - tfAlpha1 Q) ^ 2) * tfB w + (1 - (1 - tfAlpha2 Q) ^ 2) * tfD w) -
        (tfA w + (f1Mk : ℝ) / (tfK : ℝ) * tfB w + (f2Mk : ℝ) / (tfK : ℝ) * tfD w) =
        ((1 - (1 - α1) ^ 2) * tfB w + (1 - (1 - α2) ^ 2) * tfD w) -
        (((f1Mk : ℝ) / (tfK : ℝ)) * tfB w + ((f2Mk : ℝ) / (tfK : ℝ)) * tfD w) := by dsimp [α1, α2]; ring
    rw [hsub]
    have hB : |tfB w| ≤ (tfBMHi : ℝ) / (seedB : ℝ) := by
      unfold tfB tfBMHi; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      exact supOn01B_spec hw tfPolyB 1000 (by decide)
    have hD : |tfD w| ≤ (tfDMHi : ℝ) / (seedB : ℝ) := by
      unfold tfD tfDMHi; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      exact supOn01B_spec hw tfPolyD 1000 (by decide)
    exact hlin2_err hm_f1.2 hm_f2.2 hB hD
  have hPz_err : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |tfPz Q w - evalIntPoly pzP w / ((1000 * tfK : Int) : ℝ)| ≤
        ((mulHi al1Rb tfBpMHi + mulHi al2Rb tfDpMHi : Int) : ℝ) / (seedB : ℝ) := by
    intro w hw
    have hid : evalIntPoly pzP w / ((1000 * tfK : Int) : ℝ) =
        tfAp w + ((al1Mk : ℝ) / (tfK : ℝ)) * tfBp w + ((al2Mk : ℝ) / (tfK : ℝ)) * tfDp w := by
      dsimp [pzP, tfAp, tfBp, tfDp]
      simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale]
      push_cast; field_simp [ne_of_gt hKR]; ring
    rw [hid]; unfold tfPz
    have hsub : (tfAp w + tfAlpha1 Q * tfBp w + tfAlpha2 Q * tfDp w) -
        (tfAp w + (al1Mk : ℝ) / (tfK : ℝ) * tfBp w + (al2Mk : ℝ) / (tfK : ℝ) * tfDp w) =
        (α1 * tfBp w + α2 * tfDp w) -
        (((al1Mk : ℝ) / (tfK : ℝ)) * tfBp w + ((al2Mk : ℝ) / (tfK : ℝ)) * tfDp w) := by dsimp [α1, α2]; ring
    rw [hsub]
    have hBp : |tfBp w| ≤ (tfBpMHi : ℝ) / (seedB : ℝ) := by
      unfold tfBp tfBpMHi; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      exact supOn01B_spec hw tfPolyBp 1000 (by decide)
    have hDp : |tfDp w| ≤ (tfDpMHi : ℝ) / (seedB : ℝ) := by
      unfold tfDp tfDpMHi; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      exact supOn01B_spec hw tfPolyDp 1000 (by decide)
    exact hlin2_err hm_al1.2 hm_al2.2 hBp hDp
  have hQFQQ_b : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |QFQQ0 w| ≤ ((supOn01B qfqqP (1000 * tfK) : Int) : ℝ) / (seedB : ℝ) ∧
      |tfQFQQ Q w - QFQQ0 w| ≤ ((mulHi g1Rb tfBMHi + mulHi g2Rb tfDMHi : Int) : ℝ) / (seedB : ℝ) := by
    intro w hw
    refine ⟨?_, ?_⟩
    · dsimp [QFQQ0]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < ((1000 * tfK : Int) : ℝ) by norm_num [tfK])]
      exact supOn01B_spec hw qfqqP (1000 * tfK) (by decide)
    · have hid : QFQQ0 w = ((g1Mk : ℝ) / (tfK : ℝ)) * tfB w + ((g2Mk : ℝ) / (tfK : ℝ)) * tfD w := by
        dsimp [QFQQ0, qfqqP, tfB, tfD]
        simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale]
        push_cast; field_simp [ne_of_gt hKR]
      rw [hid]; unfold tfQFQQ
      have hB : |tfB w| ≤ (tfBMHi : ℝ) / (seedB : ℝ) := by
        unfold tfB tfBMHi; rw [abs_div, abs_of_pos (show (0 : ℝ) < 1000 by norm_num)]
        exact supOn01B_spec hw tfPolyB 1000 (by decide)
      have hD : |tfD w| ≤ (tfDMHi : ℝ) / (seedB : ℝ) := by
        unfold tfD tfDMHi; rw [abs_div, abs_of_pos (show (0 : ℝ) < 1000 by norm_num)]
        exact supOn01B_spec hw tfPolyD 1000 (by decide)
      exact hlin2_err hm_g1.2 hm_g2.2 hB hD
  have hQPQz_b : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |QPQz0 w| ≤ ((supOn01B qpqzP (1000 * tfK) : Int) : ℝ) / (seedB : ℝ) ∧
      |tfQPQz Q w - QPQz0 w| ≤ ((mulHi h1Rb tfBpMHi + mulHi h2Rb tfDpMHi : Int) : ℝ) / (seedB : ℝ) := by
    intro w hw
    refine ⟨?_, ?_⟩
    · dsimp [QPQz0]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < ((1000 * tfK : Int) : ℝ) by norm_num [tfK])]
      exact supOn01B_spec hw qpqzP (1000 * tfK) (by decide)
    · have hid : QPQz0 w = ((h1Mk : ℝ) / (tfK : ℝ)) * tfBp w + ((h2Mk : ℝ) / (tfK : ℝ)) * tfDp w := by
        dsimp [QPQz0, qpqzP, tfBp, tfDp]
        simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale]
        push_cast; field_simp [ne_of_gt hKR]
      rw [hid]; unfold tfQPQz
      have hBp : |tfBp w| ≤ (tfBpMHi : ℝ) / (seedB : ℝ) := by
        unfold tfBp tfBpMHi; rw [abs_div, abs_of_pos (show (0 : ℝ) < 1000 by norm_num)]
        exact supOn01B_spec hw tfPolyBp 1000 (by decide)
      have hDp : |tfDp w| ≤ (tfDpMHi : ℝ) / (seedB : ℝ) := by
        unfold tfDp tfDpMHi; rw [abs_div, abs_of_pos (show (0 : ℝ) < 1000 by norm_num)]
        exact supOn01B_spec hw tfPolyDp 1000 (by decide)
      exact hlin2_err hm_h1.2 hm_h2.2 hBp hDp
  have hPzz_b : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |Pzz0 w| ≤ ((supOn01B pzzP (1000 * tfK) : Int) : ℝ) / (seedB : ℝ) ∧
      |tfPzz Q w - Pzz0 w| ≤ ((mulHi al1Rb tfBppMHi + mulHi al2Rb tfDppMHi : Int) : ℝ) / (seedB : ℝ) := by
    intro w hw
    refine ⟨?_, ?_⟩
    · dsimp [Pzz0]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < ((1000 * tfK : Int) : ℝ) by norm_num [tfK])]
      exact supOn01B_spec hw pzzP (1000 * tfK) (by decide)
    · have hid : Pzz0 w = tfApp w + ((al1Mk : ℝ) / (tfK : ℝ)) * tfBpp w + ((al2Mk : ℝ) / (tfK : ℝ)) * tfDpp w := by
        dsimp [Pzz0, pzzP, tfApp, tfBpp, tfDpp]
        simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale]
        push_cast; field_simp [ne_of_gt hKR]; ring
      rw [hid]; unfold tfPzz
      have hsub : (tfApp w + tfAlpha1 Q * tfBpp w + tfAlpha2 Q * tfDpp w) -
          (tfApp w + (al1Mk : ℝ) / (tfK : ℝ) * tfBpp w + (al2Mk : ℝ) / (tfK : ℝ) * tfDpp w) =
          (α1 * tfBpp w + α2 * tfDpp w) -
          (((al1Mk : ℝ) / (tfK : ℝ)) * tfBpp w + ((al2Mk : ℝ) / (tfK : ℝ)) * tfDpp w) := by dsimp [α1, α2]; ring
      rw [hsub]
      have hBpp : |tfBpp w| ≤ (tfBppMHi : ℝ) / (seedB : ℝ) := by
        unfold tfBpp tfBppMHi; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
        exact supOn01B_spec hw tfPolyBpp 1000 (by decide)
      have hDpp : |tfDpp w| ≤ (tfDppMHi : ℝ) / (seedB : ℝ) := by
        unfold tfDpp tfDppMHi; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
        exact supOn01B_spec hw tfPolyDpp 1000 (by decide)
      exact hlin2_err hm_al1.2 hm_al2.2 hBpp hDpp
  -- Scalar product propagators:
  have hW2 := pmulInt_spec (le_of_eq hm_w.1) hm_w.2 (le_of_eq hm_w.1) hm_w.2
  have hsT := pmulInt_spec (le_of_eq hm_s.1) hm_s.2 (le_of_eq hm_t.1) hm_t.2
  have hWsT := pmulInt_spec (le_of_eq hm_w.1) hm_w.2 hsT.1 hsT.2
  have h4W_m : |4 * ((wMk : ℝ) / (tfK : ℝ))| ≤ ((4 * wM : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hm_w.1]
    exact le_of_eq (by push_cast; ring)
  have h4W_d : |4 * W - 4 * ((wMk : ℝ) / (tfK : ℝ))| ≤ ((4 * wRb : Int) : ℝ) / (seedB : ℝ) := by
    have : 4 * W - 4 * ((wMk : ℝ) / (tfK : ℝ)) = 4 * (W - (wMk : ℝ) / (tfK : ℝ)) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc 4 * |W - (wMk : ℝ) / (tfK : ℝ)| ≤ 4 * ((wRb : ℝ) / (seedB : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_w.2 (by norm_num)
      _ = _ := by push_cast; ring
  have h4WQFQQ : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |4 * ((wMk : ℝ) / (tfK : ℝ)) * QFQQ0 w| ≤
        (((pmulInt (4 * wM) (4 * wRb) (supOn01B qfqqP (1000 * tfK))
          (mulHi g1Rb tfBMHi + mulHi g2Rb tfDMHi)).1 : Int) : ℝ) / (seedB : ℝ) ∧
      |4 * W * tfQFQQ Q w - 4 * ((wMk : ℝ) / (tfK : ℝ)) * QFQQ0 w| ≤
        (((pmulInt (4 * wM) (4 * wRb) (supOn01B qfqqP (1000 * tfK))
          (mulHi g1Rb tfBMHi + mulHi g2Rb tfDMHi)).2 : Int) : ℝ) / (seedB : ℝ) :=
    fun w hw => pmulInt_spec h4W_m h4W_d (hQFQQ_b w hw).1 (hQFQQ_b w hw).2
  set msT := (pmulInt sM sRb tM tRb).1; set dsT := (pmulInt sM sRb tM tRb).2
  set mInK := sigM + seedB + 3 * msT; set dInK := sigRb + 3 * dsT
  have hInK_m : |((sigMk : ℝ) / (tfK : ℝ)) - 1 + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ)))| ≤
      (mInK : ℝ) / (seedB : ℝ) := by
    have ht1 := abs_add_le (((sigMk : ℝ) / (tfK : ℝ)) - 1)
      (3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))))
    have ht2 := abs_add_le ((sigMk : ℝ) / (tfK : ℝ)) (-1 : ℝ)
    rw [← sub_eq_add_neg, abs_neg, abs_one, hm_sig.1] at ht2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ht1
    have hrw : (mInK : ℝ) / (seedB : ℝ) =
        (sigM : ℝ) / (seedB : ℝ) + 1 + 3 * ((msT : ℝ) / (seedB : ℝ)) := by
      dsimp [mInK]; push_cast; field_simp [ne_of_gt hBR]
    rw [hrw]; linarith [hsT.1]
  have hInK_d : |(sig - 1 + 3 * (s * T)) -
      (((sigMk : ℝ) / (tfK : ℝ)) - 1 + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))))| ≤
      (dInK : ℝ) / (seedB : ℝ) := by
    have hid : (sig - 1 + 3 * (s * T)) -
        (((sigMk : ℝ) / (tfK : ℝ)) - 1 + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ)))) =
        (sig - (sigMk : ℝ) / (tfK : ℝ)) +
          3 * (s * T - ((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))) := by ring
    rw [hid]
    have ht1 := abs_add_le (sig - (sigMk : ℝ) / (tfK : ℝ))
      (3 * (s * T - ((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ht1
    have hrw : (dInK : ℝ) / (seedB : ℝ) = (sigRb : ℝ) / (seedB : ℝ) + 3 * ((dsT : ℝ) / (seedB : ℝ)) := by
      dsimp [dInK]; push_cast; rw [add_div]; ring
    rw [hrw]; linarith [hm_sig.2, hsT.2]
  have hInKPi := pmulInt_spec hInK_m hInK_d (le_of_eq hm_pi.1) hm_pi.2
  have hT2 := pmulInt_spec (le_of_eq hm_t.1) hm_t.2 (le_of_eq hm_t.1) hm_t.2
  set mInKPi := (pmulInt mInK dInK piM piRb).1; set dInKPi := (pmulInt mInK dInK piM piRb).2
  set mT2 := (pmulInt tM tRb tM tRb).1; set dT2 := (pmulInt tM tRb tM tRb).2
  set mBrkK := mInKPi + 2 * mT2 + (2 * seedB + sigM + 3 * msT + 2 * rhoM)
  set dBrkK := dInKPi + 2 * dT2 + (sigRb + 3 * dsT + 2 * rhoRb)
  have hBrkK : ∀ w ∈ Set.Icc (0 : ℝ) 1,
      |((((sigMk : ℝ) / (tfK : ℝ)) - 1 + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ)))) *
          ((piMk : ℝ) / (tfK : ℝ)) - 2 * ((tMk : ℝ) / (tfK : ℝ)) ^ 2) +
          (1 - w) * (-2 + ((sigMk : ℝ) / (tfK : ℝ)) +
            3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))) +
            2 * ((rhoMk : ℝ) / (tfK : ℝ)))| ≤ (mBrkK : ℝ) / (seedB : ℝ) ∧
      |(((sig - 1 + 3 * (s * T)) * Pi - 2 * T ^ 2) +
          (1 - w) * (-2 + sig + 3 * (s * T) + 2 * rho)) -
        (((((sigMk : ℝ) / (tfK : ℝ)) - 1 + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ)))) *
          ((piMk : ℝ) / (tfK : ℝ)) - 2 * ((tMk : ℝ) / (tfK : ℝ)) ^ 2) +
          (1 - w) * (-2 + ((sigMk : ℝ) / (tfK : ℝ)) +
            3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))) +
            2 * ((rhoMk : ℝ) / (tfK : ℝ))))| ≤ (dBrkK : ℝ) / (seedB : ℝ) := by
    intro w hw
    have h1mw : |1 - w| ≤ 1 := abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have ht2m : |((tMk : ℝ) / (tfK : ℝ)) ^ 2| ≤ (mT2 : ℝ) / (seedB : ℝ) := by simpa only [sq] using hT2.1
    have ht2d : |T ^ 2 - ((tMk : ℝ) / (tfK : ℝ)) ^ 2| ≤ (dT2 : ℝ) / (seedB : ℝ) := by simpa only [sq] using hT2.2
    constructor
    · set B1 := (((sigMk : ℝ) / (tfK : ℝ)) - 1 + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ)))) *
          ((piMk : ℝ) / (tfK : ℝ))
      set B2 := 2 * ((tMk : ℝ) / (tfK : ℝ)) ^ 2
      set B3 := -2 + ((sigMk : ℝ) / (tfK : ℝ)) +
          3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))) + 2 * ((rhoMk : ℝ) / (tfK : ℝ))
      have hb2 : |B2| ≤ 2 * ((mT2 : ℝ) / (seedB : ℝ)) := by
        dsimp [B2]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left ht2m (by norm_num)
      have hb3 : |(1 - w) * B3| ≤
          ((2 * seedB + sigM + 3 * msT + 2 * rhoM : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        have hb3' : |B3| ≤ ((2 * seedB + sigM + 3 * msT + 2 * rhoM : Int) : ℝ) / (seedB : ℝ) := by
          dsimp [B3]
          have k1 := abs_add_le
            (-2 + ((sigMk : ℝ) / (tfK : ℝ)) + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))))
            (2 * ((rhoMk : ℝ) / (tfK : ℝ)))
          have k2 := abs_add_le (-2 + ((sigMk : ℝ) / (tfK : ℝ)))
            (3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))))
          have k3 := abs_add_le (-2 : ℝ) ((sigMk : ℝ) / (tfK : ℝ))
          rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), hm_sig.1] at k3
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at k2
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hm_rho.1] at k1
          have hrw : ((2 * seedB + sigM + 3 * msT + 2 * rhoM : Int) : ℝ) / (seedB : ℝ) =
              2 + (sigM : ℝ) / (seedB : ℝ) + 3 * ((msT : ℝ) / (seedB : ℝ)) +
                2 * ((rhoM : ℝ) / (seedB : ℝ)) := by
            push_cast; field_simp [ne_of_gt hBR]
          rw [hrw]; linarith [hsT.1]
        calc |1 - w| * |B3| ≤ 1 * (((2 * seedB + sigM + 3 * msT + 2 * rhoM : Int) : ℝ) / (seedB : ℝ)) :=
              mul_le_mul h1mw hb3' (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have ha1 := abs_add_le (B1 - B2) ((1 - w) * B3)
      have ha2 := abs_sub B1 B2
      have hrw : (mBrkK : ℝ) / (seedB : ℝ) =
          (mInKPi : ℝ) / (seedB : ℝ) + 2 * ((mT2 : ℝ) / (seedB : ℝ)) +
            ((2 * seedB + sigM + 3 * msT + 2 * rhoM : Int) : ℝ) / (seedB : ℝ) := by
        dsimp [mBrkK]; push_cast; rw [add_div, add_div]; ring
      rw [hrw]; linarith [hInKPi.1]
    · set D1 := (sig - 1 + 3 * (s * T)) * Pi -
        ((((sigMk : ℝ) / (tfK : ℝ)) - 1 + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ)))) *
          ((piMk : ℝ) / (tfK : ℝ)))
      set D2 := 2 * (T ^ 2 - ((tMk : ℝ) / (tfK : ℝ)) ^ 2)
      set D3 := (sig - (sigMk : ℝ) / (tfK : ℝ)) +
        3 * (s * T - ((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))) +
        2 * (rho - (rhoMk : ℝ) / (tfK : ℝ))
      have hid : (((sig - 1 + 3 * (s * T)) * Pi - 2 * T ^ 2) +
            (1 - w) * (-2 + sig + 3 * (s * T) + 2 * rho)) -
          (((((sigMk : ℝ) / (tfK : ℝ)) - 1 + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ)))) *
            ((piMk : ℝ) / (tfK : ℝ)) - 2 * ((tMk : ℝ) / (tfK : ℝ)) ^ 2) +
            (1 - w) * (-2 + ((sigMk : ℝ) / (tfK : ℝ)) +
              3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))) +
              2 * ((rhoMk : ℝ) / (tfK : ℝ)))) = (D1 - D2) + (1 - w) * D3 := by
        dsimp [D1, D2, D3]; ring
      rw [hid]
      have hd2 : |D2| ≤ 2 * ((dT2 : ℝ) / (seedB : ℝ)) := by
        dsimp [D2]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left ht2d (by norm_num)
      have hd3 : |(1 - w) * D3| ≤ ((sigRb + 3 * dsT + 2 * rhoRb : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        have hd3' : |D3| ≤ ((sigRb + 3 * dsT + 2 * rhoRb : Int) : ℝ) / (seedB : ℝ) := by
          dsimp [D3]
          have k1 := abs_add_le
            ((sig - (sigMk : ℝ) / (tfK : ℝ)) +
              3 * (s * T - ((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))))
            (2 * (rho - (rhoMk : ℝ) / (tfK : ℝ)))
          have k2 := abs_add_le (sig - (sigMk : ℝ) / (tfK : ℝ))
            (3 * (s * T - ((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))))
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at k2
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at k1
          have hrw : ((sigRb + 3 * dsT + 2 * rhoRb : Int) : ℝ) / (seedB : ℝ) =
              (sigRb : ℝ) / (seedB : ℝ) + 3 * ((dsT : ℝ) / (seedB : ℝ)) +
                2 * ((rhoRb : ℝ) / (seedB : ℝ)) := by
            push_cast; rw [add_div, add_div]; ring
          rw [hrw]; linarith [hm_sig.2, hsT.2, hm_rho.2]
        calc |1 - w| * |D3| ≤ 1 * (((sigRb + 3 * dsT + 2 * rhoRb : Int) : ℝ) / (seedB : ℝ)) :=
              mul_le_mul h1mw hd3' (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have ha1 := abs_add_le (D1 - D2) ((1 - w) * D3)
      have ha2 := abs_sub D1 D2
      have hrw : (dBrkK : ℝ) / (seedB : ℝ) =
          (dInKPi : ℝ) / (seedB : ℝ) + 2 * ((dT2 : ℝ) / (seedB : ℝ)) +
            ((sigRb + 3 * dsT + 2 * rhoRb : Int) : ℝ) / (seedB : ℝ) := by
        dsimp [dBrkK]; push_cast; rw [add_div, add_div]; ring
      rw [hrw]; linarith [hInKPi.2]
  have hq0_eq : (qMk : ℝ) / (tfK : ℝ) = (qM : ℝ) / (seedB : ℝ) := by
    dsimp [qM]; push_cast; norm_num [tfK, tfShBK, seedB]; ring
  set g2P := polyAdd (polyScale wMk (polyMul fqP fqP)) (polyScale tfK (polyMul [0, 1, -1] (polyMul pzP pzP)))
  set numH2P := polyAdd
    (polyAdd (polyScale (4 * wMk * wMk) (polyMul (polyMul fqP fqP) fqP))
      (polyScale (2 * wMk * tfK) (polyMul (polyMul fqP fqP)
        (polyAdd (polyMul [1, -3] pzP) (polyScale 2 (polyMul [0, 1, -1] pzzP))))))
    (polyAdd (polyScale (-(8 * wMk * tfK))
        (polyMul [0, 1, -1] (polyMul fqP (polyMul pzP qpqzP))))
      (polyScale tfK (polyMul [0, 1, -1] (polyMul (polyMul pzP pzP)
        (polySub (polyAdd (polyScale (4 * wMk) qfqqP) (polyScale dWMk fqP))
          (polyScale (2 * tfK) (polyMul [0, 1] pzP)))))))
  set numKt2P := polyAdd
    (polyScale (2 * wMk * tfK) (polyMul (polyMul fqP fqP) [piMk - tfK, tfK]))
    (polyAdd (polyScale (4 * wMk * sMk * tMk) (polyMul [0, 1, -1] (polyMul fqP pzP)))
      (polyMul [0, 1, -1] (polyMul (polyMul pzP pzP)
        (polyAdd [((sigMk - tfK) * tfK + 3 * (sMk * tMk)) * piMk - 2 * tfK * tMk * tMk]
          (polyScale (((-2 * tfK + sigMk + 2 * rhoMk) * tfK + 3 * (sMk * tMk)) * tfK) [1, -1])))))
  have hg2_id : ∀ w : ℝ,
      evalIntPoly g2P w / (((1000 ^ 2) * (tfK ^ 3) : Int) : ℝ) =
        ((wMk : ℝ) / (tfK : ℝ)) * (evalIntPoly fqP w / ((1000 * tfK : Int) : ℝ)) ^ 2 +
          w * (1 - w) * (evalIntPoly pzP w / ((1000 * tfK : Int) : ℝ)) ^ 2 := by
    intro w
    dsimp [g2P]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale, evalIntPoly_polyMul, evalIntPoly]
    push_cast; field_simp [ne_of_gt hKR]; ring
  have hnh2_id : ∀ w : ℝ,
      let FQ0 := evalIntPoly fqP w / ((1000 * tfK : Int) : ℝ)
      let Pz0 := evalIntPoly pzP w / ((1000 * tfK : Int) : ℝ)
      evalIntPoly numH2P w / (((1000 ^ 3) * (tfK ^ 5) : Int) : ℝ) =
        4 * ((wMk : ℝ) / (tfK : ℝ)) ^ 2 * FQ0 ^ 3 +
          2 * ((wMk : ℝ) / (tfK : ℝ)) * FQ0 ^ 2 * ((1 - 3 * w) * Pz0 + 2 * w * (1 - w) * Pzz0 w) -
          8 * ((wMk : ℝ) / (tfK : ℝ)) * w * (1 - w) * FQ0 * Pz0 * QPQz0 w +
          w * (1 - w) * Pz0 ^ 2 *
            (4 * ((wMk : ℝ) / (tfK : ℝ)) * QFQQ0 w + ((dWMk : ℝ) / (tfK : ℝ)) * FQ0 - 2 * w * Pz0) := by
    intro w
    dsimp [numH2P, Pzz0, QPQz0, QFQQ0, polySub]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale, evalIntPoly_polyMul, evalIntPoly]
    push_cast; field_simp [ne_of_gt hKR]; ring
  have hnk2_id : ∀ w : ℝ,
      let FQ0 := evalIntPoly fqP w / ((1000 * tfK : Int) : ℝ)
      let Pz0 := evalIntPoly pzP w / ((1000 * tfK : Int) : ℝ)
      evalIntPoly numKt2P w / (((1000 ^ 2) * (tfK ^ 5) : Int) : ℝ) =
        2 * ((wMk : ℝ) / (tfK : ℝ)) * FQ0 ^ 2 * (((piMk : ℝ) / (tfK : ℝ)) + w - 1) +
          4 * ((wMk : ℝ) / (tfK : ℝ)) * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))) *
            w * (1 - w) * FQ0 * Pz0 +
          w * (1 - w) * Pz0 ^ 2 *
            (((((sigMk : ℝ) / (tfK : ℝ)) - 1 + 3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ)))) *
                ((piMk : ℝ) / (tfK : ℝ)) - 2 * ((tMk : ℝ) / (tfK : ℝ)) ^ 2) +
              (1 - w) * (-2 + ((sigMk : ℝ) / (tfK : ℝ)) +
                3 * (((sMk : ℝ) / (tfK : ℝ)) * ((tMk : ℝ) / (tfK : ℝ))) +
                2 * ((rhoMk : ℝ) / (tfK : ℝ)))) := by
    intro w
    dsimp [numKt2P]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale, evalIntPoly_polyMul, evalIntPoly]
    push_cast; field_simp [ne_of_gt hKR]; ring
  exact checkZTreeQuad_sound
    (le_of_eq hm_w.1) hm_w.2 (le_of_eq hm_dW.1) hm_dW.2 (le_of_eq hm_pi.1) hm_pi.2
    hq0_eq hm_q.2 (by simpa only [sq] using hW2) hWsT h4WQFQQ hBrkK hFQ_err hPz_err hQPQz_b hPzz_b
    hg2_id hnh2_id hnk2_id zt 1 2 (by decide) (by decide) hchk z
    (by simpa using hz.1) (by norm_num; exact hz.2)

/-! ### 3. Soundness of `CoreQTree`, `tailBarrierBox`, `JumpWitness`, and `SegUTree` on `(0, ∞)` -/

private lemma tfAlpha1_eq_half (Q : ℝ) (hQ : 0 ≤ Q) :
    tfAlpha1 Q = Q / (Q + (9 / 2 : ℝ)) := by
  unfold tfAlpha1
  have h1 : 2 * Q + 9 ≠ 0 := by linarith
  have h2 : Q + (9 / 2 : ℝ) ≠ 0 := by linarith
  field_simp [h1, h2]

private lemma exp_quartic_bounds_01 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x ∧
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16 := by
  let P_lo : ℝ → ℝ := fun s => 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24
  let P_hi : ℝ → ℝ := fun s => 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 16
  have hd_lo : ∀ s : ℝ, HasDerivAt (fun w => Real.exp (-w) * P_lo w)
      (-(Real.exp (-s) * (s ^ 4 / 24))) s := by
    intro s
    have hexp : HasDerivAt (fun w => Real.exp (-w)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have hP : HasDerivAt P_lo (1 + s + s ^ 2 / 2 + s ^ 3 / 6) s := by
      have h1 := ((hasDerivAt_id s).const_add 1).add (((hasDerivAt_id s).pow 2).div_const 2)
      have h2 := (((hasDerivAt_id s).pow 3).div_const 6).add (((hasDerivAt_id s).pow 4).div_const 24)
      have hsum : HasDerivAt (fun w : ℝ => (1 + w + w ^ 2 / 2) + (w ^ 3 / 6 + w ^ 4 / 24))
          ((1 + ((2 : ℕ) : ℝ) * s ^ (2 - 1) * 1 / 2) +
            (((3 : ℕ) : ℝ) * s ^ (3 - 1) * 1 / 6 + ((4 : ℕ) : ℝ) * s ^ (4 - 1) * 1 / 24)) s :=
        h1.add h2
      exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun w => by dsimp [P_lo]; ring)).congr_deriv
        (by push_cast; ring)
    exact (hexp.mul hP).congr_deriv (by dsimp [P_lo]; ring)
  have hd_hi : ∀ s : ℝ, HasDerivAt (fun w => Real.exp (-w) * P_hi w)
      (Real.exp (-s) * (s ^ 3 * (4 - 3 * s) / 48)) s := by
    intro s
    have hexp : HasDerivAt (fun w => Real.exp (-w)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have hP : HasDerivAt P_hi (1 + s + s ^ 2 / 2 + s ^ 3 / 4) s := by
      have h1 := ((hasDerivAt_id s).const_add 1).add (((hasDerivAt_id s).pow 2).div_const 2)
      have h2 := (((hasDerivAt_id s).pow 3).div_const 6).add (((hasDerivAt_id s).pow 4).div_const 16)
      have hsum : HasDerivAt (fun w : ℝ => (1 + w + w ^ 2 / 2) + (w ^ 3 / 6 + w ^ 4 / 16))
          ((1 + ((2 : ℕ) : ℝ) * s ^ (2 - 1) * 1 / 2) +
            (((3 : ℕ) : ℝ) * s ^ (3 - 1) * 1 / 6 + ((4 : ℕ) : ℝ) * s ^ (4 - 1) * 1 / 16)) s :=
        h1.add h2
      exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun w => by dsimp [P_hi]; ring)).congr_deriv
        (by push_cast; ring)
    exact (hexp.mul hP).congr_deriv (by dsimp [P_hi]; ring)
  have hanti : AntitoneOn (fun w => Real.exp (-w) * P_lo w) (Set.Icc 0 x) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun s _ => (hd_lo s).continuousAt.continuousWithinAt)
      (fun s _ => (hd_lo s).differentiableAt.differentiableWithinAt)
      (fun s _ => by
        rw [(hd_lo s).deriv]
        have : 0 ≤ Real.exp (-s) * (s ^ 4 / 24) :=
          mul_nonneg (le_of_lt (Real.exp_pos _)) (div_nonneg ( by positivity ) (by norm_num))
        linarith)
  have hmono : MonotoneOn (fun w => Real.exp (-w) * P_hi w) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun s _ => (hd_hi s).continuousAt.continuousWithinAt)
      (fun s _ => (hd_hi s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hd_hi s).deriv]
        have hs0 : 0 ≤ s := (interior_subset hs).1
        have hs1 : s ≤ 1 := le_trans (interior_subset hs).2 hx1
        exact mul_nonneg (le_of_lt (Real.exp_pos _))
          (div_nonneg (mul_nonneg (pow_nonneg hs0 3) (by linarith)) (by norm_num)))
  have hlo0 : Real.exp (-x) * P_lo x ≤ 1 := by
    have h := hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simpa [P_lo] using h
  have hhi0 : 1 ≤ Real.exp (-x) * P_hi x := by
    have h := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simpa [P_hi] using h
  have hexp_cancel : ∀ v : ℝ, Real.exp x * (Real.exp (-x) * v) = v := fun v => by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  constructor
  · have hm := mul_le_mul_of_nonneg_left hlo0 (le_of_lt (Real.exp_pos x))
    rwa [hexp_cancel, mul_one] at hm
  · have hm := mul_le_mul_of_nonneg_left hhi0 (le_of_lt (Real.exp_pos x))
    rwa [hexp_cancel, mul_one] at hm

private lemma alphaFromE64AndDx_spec {e64Lo e64Hi dxLoNs dxHiNs : Int} {t0 t : ℝ}
    (he64_pos : 0 < e64Lo)
    (he64_lo : (e64Lo : ℝ) / (seedS : ℝ) ≤ Real.exp (2 * t0))
    (he64_hi : Real.exp (2 * t0) ≤ (e64Hi : ℝ) / (seedS : ℝ))
    (hdx0 : 0 ≤ dxLoNs) (_hdx_le : dxLoNs ≤ dxHiNs) (hdx1 : dxHiNs ≤ tfTDen)
    (ht_lo : (dxLoNs : ℝ) / (tfTDen : ℝ) ≤ 2 * (t - t0))
    (ht_hi : 2 * (t - t0) ≤ (dxHiNs : ℝ) / (tfTDen : ℝ)) :
    let Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
    let (al1Lo, al1Hi, al2Lo, al2Hi) := alphaFromE64AndDx e64Lo e64Hi dxLoNs dxHiNs
    (al1Lo : ℝ) / (seedB : ℝ) ≤ tfAlpha1 Q ∧ tfAlpha1 Q ≤ (al1Hi : ℝ) / (seedB : ℝ) ∧
    (al2Lo : ℝ) / (seedB : ℝ) ≤ tfAlpha2 Q ∧ tfAlpha2 Q ≤ (al2Hi : ℝ) / (seedB : ℝ) := by
  dsimp only
  unfold alphaFromE64AndDx
  dsimp only
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hTD : (0 : ℝ) < (tfTDen : ℝ) := tfTDen_pos
  set x : ℝ := 2 * (t - t0)
  have hx0 : 0 ≤ x := le_trans (div_nonneg (by exact_mod_cast hdx0) (le_of_lt hTD)) ht_lo
  have hx1 : x ≤ 1 := ht_hi.trans ((div_le_one hTD).mpr (by exact_mod_cast hdx1))
  set xLoB := edivLo (dxLoNs * seedB) tfTDen
  set xHiB := edivHi (dxHiNs * seedB) tfTDen
  have hxLoB_nn : 0 ≤ xLoB := Int.ediv_nonneg (mul_nonneg hdx0 (by decide)) (by decide)
  have hxLo : (xLoB : ℝ) / (seedB : ℝ) ≤ x := by
    have h1 := div_le_div_of_nonneg_right (edivLo_le_div (dxLoNs * seedB) tfTDen (by decide)) (le_of_lt hBR)
    have h2 : (((dxLoNs * seedB : Int) : ℝ) / (tfTDen : ℝ)) / (seedB : ℝ) =
        (dxLoNs : ℝ) / (tfTDen : ℝ) := by push_cast; field_simp [ne_of_gt hBR, ne_of_gt hTD]
    rw [h2] at h1; exact h1.trans ht_lo
  have hxHi : x ≤ (xHiB : ℝ) / (seedB : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (div_le_edivHi (dxHiNs * seedB) tfTDen (by decide)) (le_of_lt hBR)
    have h2 : (((dxHiNs * seedB : Int) : ℝ) / (tfTDen : ℝ)) / (seedB : ℝ) =
        (dxHiNs : ℝ) / (tfTDen : ℝ) := by push_cast; field_simp [ne_of_gt hBR, ne_of_gt hTD]
    rw [h2] at h1; exact ht_hi.trans h1
  set x2LoB := edivLo (xLoB * xLoB) seedB
  set x3LoB := edivLo (x2LoB * xLoB) seedB
  set x4LoB := edivLo (x3LoB * xLoB) seedB
  have hx2Lo_nn : 0 ≤ x2LoB := Int.ediv_nonneg (mul_nonneg hxLoB_nn hxLoB_nn) (by decide)
  have hx3Lo_nn : 0 ≤ x3LoB := Int.ediv_nonneg (mul_nonneg hx2Lo_nn hxLoB_nn) (by decide)
  have hx4Lo_nn : 0 ≤ x4LoB := Int.ediv_nonneg (mul_nonneg hx3Lo_nn hxLoB_nn) (by decide)
  have hstep_lo : ∀ {a b : Int} {va vb : ℝ}, 0 ≤ a → 0 ≤ b →
      (a : ℝ) / (seedB : ℝ) ≤ va → (b : ℝ) / (seedB : ℝ) ≤ vb →
      ((edivLo (a * b) seedB : Int) : ℝ) / (seedB : ℝ) ≤ va * vb := by
    intro a b va vb ha hb hva hvb
    have h1 := div_le_div_of_nonneg_right (edivLo_le_div (a * b) seedB (by decide)) (le_of_lt hBR)
    have h2 : (((a * b : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
        ((a : ℝ) / (seedB : ℝ)) * ((b : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul hva hvb (div_nonneg (by exact_mod_cast hb) (le_of_lt hBR))
      (le_trans (div_nonneg (by exact_mod_cast ha) (le_of_lt hBR)) hva))
  have hx2_lo : (x2LoB : ℝ) / (seedB : ℝ) ≤ x ^ 2 := by
    simpa only [sq] using hstep_lo hxLoB_nn hxLoB_nn hxLo hxLo
  have hx3_lo : (x3LoB : ℝ) / (seedB : ℝ) ≤ x ^ 3 := by
    simpa only [pow_succ] using hstep_lo hx2Lo_nn hxLoB_nn hx2_lo hxLo
  have hx4_lo : (x4LoB : ℝ) / (seedB : ℝ) ≤ x ^ 4 := by
    simpa only [pow_succ] using hstep_lo hx3Lo_nn hxLoB_nn hx3_lo hxLo
  set x2HiB := mulHi xHiB xHiB
  set x3HiB := mulHi x2HiB xHiB
  set x4HiB := mulHi x3HiB xHiB
  have hstep_hi : ∀ {a b : Int} {va vb : ℝ}, 0 ≤ va → 0 ≤ vb →
      va ≤ (a : ℝ) / (seedB : ℝ) → vb ≤ (b : ℝ) / (seedB : ℝ) →
      va * vb ≤ ((mulHi a b : Int) : ℝ) / (seedB : ℝ) := by
    intro a b va vb hva hvb ha hb
    exact (mul_le_mul ha hb hvb (le_trans hva ha)).trans (mulHi_ge a b)
  have hx2_hi : x ^ 2 ≤ (x2HiB : ℝ) / (seedB : ℝ) := by
    simpa only [sq] using hstep_hi hx0 hx0 hxHi hxHi
  have hx3_hi : x ^ 3 ≤ (x3HiB : ℝ) / (seedB : ℝ) := by
    simpa only [pow_succ] using hstep_hi (pow_nonneg hx0 2) hx0 hx2_hi hxHi
  have hx4_hi : x ^ 4 ≤ (x4HiB : ℝ) / (seedB : ℝ) := by
    simpa only [pow_succ] using hstep_hi (pow_nonneg hx0 3) hx0 hx3_hi hxHi
  obtain ⟨hexp_qlo, hexp_qhi⟩ := exp_quartic_bounds_01 hx0 hx1
  set fLoB := seedB + xLoB + edivLo x2LoB 2 + edivLo x3LoB 6 + edivLo x4LoB 24
  set fHiB := seedB + xHiB + edivHi x2HiB 2 + edivHi x3HiB 6 + edivHi x4HiB 16
  have hfLoB_nn : 0 ≤ fLoB := by
    have h2 : 0 ≤ edivLo x2LoB 2 := Int.ediv_nonneg hx2Lo_nn (by decide)
    have h3 : 0 ≤ edivLo x3LoB 6 := Int.ediv_nonneg hx3Lo_nn (by decide)
    have h4 : 0 ≤ edivLo x4LoB 24 := Int.ediv_nonneg hx4Lo_nn (by decide)
    dsimp [fLoB]; unfold seedB; omega
  have hfLo : (fLoB : ℝ) / (seedB : ℝ) ≤ Real.exp x := by
    have d2 := div_le_div_of_nonneg_right (edivLo_le_div x2LoB 2 (by decide)) (le_of_lt hBR)
    have d3 := div_le_div_of_nonneg_right (edivLo_le_div x3LoB 6 (by decide)) (le_of_lt hBR)
    have d4 := div_le_div_of_nonneg_right (edivLo_le_div x4LoB 24 (by decide)) (le_of_lt hBR)
    have hrw : (fLoB : ℝ) / (seedB : ℝ) =
        1 + (xLoB : ℝ) / (seedB : ℝ) + ((edivLo x2LoB 2 : Int) : ℝ) / (seedB : ℝ) +
          ((edivLo x3LoB 6 : Int) : ℝ) / (seedB : ℝ) + ((edivLo x4LoB 24 : Int) : ℝ) / (seedB : ℝ) := by
      dsimp [fLoB]; push_cast; field_simp [ne_of_gt hBR]
    have r2 : ((x2LoB : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) ≤ x ^ 2 / 2 := by
      push_cast; rw [div_right_comm]; linarith
    have r3 : ((x3LoB : ℝ) / ((6 : Int) : ℝ)) / (seedB : ℝ) ≤ x ^ 3 / 6 := by
      push_cast; rw [div_right_comm]; linarith
    have r4 : ((x4LoB : ℝ) / ((24 : Int) : ℝ)) / (seedB : ℝ) ≤ x ^ 4 / 24 := by
      push_cast; rw [div_right_comm]; linarith
    rw [hrw]; linarith
  have hfHi : Real.exp x ≤ (fHiB : ℝ) / (seedB : ℝ) := by
    have d2 := div_le_div_of_nonneg_right (div_le_edivHi x2HiB 2 (by decide)) (le_of_lt hBR)
    have d3 := div_le_div_of_nonneg_right (div_le_edivHi x3HiB 6 (by decide)) (le_of_lt hBR)
    have d4 := div_le_div_of_nonneg_right (div_le_edivHi x4HiB 16 (by decide)) (le_of_lt hBR)
    have hrw : (fHiB : ℝ) / (seedB : ℝ) =
        1 + (xHiB : ℝ) / (seedB : ℝ) + ((edivHi x2HiB 2 : Int) : ℝ) / (seedB : ℝ) +
          ((edivHi x3HiB 6 : Int) : ℝ) / (seedB : ℝ) + ((edivHi x4HiB 16 : Int) : ℝ) / (seedB : ℝ) := by
      dsimp [fHiB]; push_cast; field_simp [ne_of_gt hBR]
    have r2 : x ^ 2 / 2 ≤ ((x2HiB : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by
      push_cast; rw [div_right_comm]; linarith
    have r3 : x ^ 3 / 6 ≤ ((x3HiB : ℝ) / ((6 : Int) : ℝ)) / (seedB : ℝ) := by
      push_cast; rw [div_right_comm]; linarith
    have r4 : x ^ 4 / 16 ≤ ((x4HiB : ℝ) / ((16 : Int) : ℝ)) / (seedB : ℝ) := by
      push_cast; rw [div_right_comm]; linarith
    rw [hrw]; linarith
  set eLo := edivLo (e64Lo * fLoB) seedB
  set eHi := edivHi (e64Hi * fHiB) seedB
  have heLo_nn : 0 ≤ eLo := Int.ediv_nonneg (mul_nonneg (le_of_lt he64_pos) hfLoB_nn) (by decide)
  have hexp2t_eq : Real.exp (2 * t) = Real.exp (2 * t0) * Real.exp x := by
    rw [← Real.exp_add]; congr 1; dsimp [x]; ring
  have he_lo : (eLo : ℝ) / (seedS : ℝ) ≤ Real.exp (2 * t) := by
    rw [hexp2t_eq]
    have h1 := div_le_div_of_nonneg_right (edivLo_le_div (e64Lo * fLoB) seedB (by decide)) (le_of_lt hSR)
    have h2 : (((e64Lo * fLoB : Int) : ℝ) / (seedB : ℝ)) / (seedS : ℝ) =
        ((e64Lo : ℝ) / (seedS : ℝ)) * ((fLoB : ℝ) / (seedB : ℝ)) := by
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR]
    rw [h2] at h1
    exact h1.trans (mul_le_mul he64_lo hfLo (div_nonneg (by exact_mod_cast hfLoB_nn) (le_of_lt hBR))
      (le_of_lt (Real.exp_pos _)))
  have he_hi : Real.exp (2 * t) ≤ (eHi : ℝ) / (seedS : ℝ) := by
    rw [hexp2t_eq]
    have h1 := div_le_div_of_nonneg_right (div_le_edivHi (e64Hi * fHiB) seedB (by decide)) (le_of_lt hSR)
    have h2 : (((e64Hi * fHiB : Int) : ℝ) / (seedB : ℝ)) / (seedS : ℝ) =
        ((e64Hi : ℝ) / (seedS : ℝ)) * ((fHiB : ℝ) / (seedB : ℝ)) := by
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR]
    rw [h2] at h1
    exact (mul_le_mul he64_hi hfHi (le_of_lt (Real.exp_pos _))
      (le_trans (le_of_lt (Real.exp_pos _)) he64_hi)).trans h1
  have heHi_nn : 0 ≤ eHi := by
    have : (0 : ℝ) < (eHi : ℝ) / (seedS : ℝ) := lt_of_lt_of_le (Real.exp_pos _) he_hi
    have hm := mul_pos this hSR; rw [div_mul_cancel₀ _ (ne_of_gt hSR)] at hm
    exact le_of_lt (by exact_mod_cast hm)
  set Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
  have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ_lo : (441 / 100 : ℝ) * ((eLo : ℝ) / (seedS : ℝ)) ≤ Q :=
    mul_le_mul_of_nonneg_left he_lo (by norm_num)
  have hQ_hi : Q ≤ (441 / 100 : ℝ) * ((eHi : ℝ) / (seedS : ℝ)) :=
    mul_le_mul_of_nonneg_left he_hi (by norm_num)
  have hlo_nn : 0 ≤ (441 / 100 : ℝ) * ((eLo : ℝ) / (seedS : ℝ)) :=
    mul_nonneg (by norm_num) (div_nonneg (by exact_mod_cast heLo_nn) (le_of_lt hSR))
  have hS_pos_int : (0 : Int) < seedS := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tfAlpha1_eq_half Q hQ_nn]
    have hd : 0 < 882 * eLo + 900 * seedS := by omega
    have hdR : (0 : ℝ) < ((882 * eLo + 900 * seedS : Int) : ℝ) := by exact_mod_cast hd
    have h1 := div_le_div_of_nonneg_right
      (edivLo_le_div (882 * eLo * seedB) (882 * eLo + 900 * seedS) hd) (le_of_lt hBR)
    have h2 : (((882 * eLo * seedB : Int) : ℝ) / ((882 * eLo + 900 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        ((441 / 100 : ℝ) * ((eLo : ℝ) / (seedS : ℝ))) /
          (((441 / 100 : ℝ) * ((eLo : ℝ) / (seedS : ℝ))) + (9 / 2 : ℝ)) := by
      have h3 : 0 < ((441 / 100 : ℝ) * ((eLo : ℝ) / (seedS : ℝ))) + (9 / 2 : ℝ) := by linarith
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR, ne_of_gt hdR, ne_of_gt h3]; ring
    rw [h2] at h1
    exact h1.trans (frac_alpha_mono hlo_nn hQ_lo (by norm_num))
  · rw [tfAlpha1_eq_half Q hQ_nn]
    have hd : 0 < 882 * eHi + 900 * seedS := by omega
    have hdR : (0 : ℝ) < ((882 * eHi + 900 * seedS : Int) : ℝ) := by exact_mod_cast hd
    have h1 := div_le_div_of_nonneg_right
      (div_le_edivHi (882 * eHi * seedB) (882 * eHi + 900 * seedS) hd) (le_of_lt hBR)
    have h2 : (((882 * eHi * seedB : Int) : ℝ) / ((882 * eHi + 900 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        ((441 / 100 : ℝ) * ((eHi : ℝ) / (seedS : ℝ))) /
          (((441 / 100 : ℝ) * ((eHi : ℝ) / (seedS : ℝ))) + (9 / 2 : ℝ)) := by
      have h3 : 0 < ((441 / 100 : ℝ) * ((eHi : ℝ) / (seedS : ℝ))) + (9 / 2 : ℝ) := by
        linarith [le_trans hQ_nn hQ_hi]
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR, ne_of_gt hdR, ne_of_gt h3]; ring
    rw [h2] at h1
    exact (frac_alpha_mono hQ_nn hQ_hi (by norm_num)).trans h1
  · unfold tfAlpha2
    have hd : 0 < 441 * eLo + 90000 * seedS := by omega
    have hdR : (0 : ℝ) < ((441 * eLo + 90000 * seedS : Int) : ℝ) := by exact_mod_cast hd
    have h1 := div_le_div_of_nonneg_right
      (edivLo_le_div (441 * eLo * seedB) (441 * eLo + 90000 * seedS) hd) (le_of_lt hBR)
    have h2 : (((441 * eLo * seedB : Int) : ℝ) / ((441 * eLo + 90000 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        ((441 / 100 : ℝ) * ((eLo : ℝ) / (seedS : ℝ))) /
          (((441 / 100 : ℝ) * ((eLo : ℝ) / (seedS : ℝ))) + 900) := by
      have h3 : 0 < ((441 / 100 : ℝ) * ((eLo : ℝ) / (seedS : ℝ))) + 900 := by linarith
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR, ne_of_gt hdR, ne_of_gt h3]; ring
    rw [h2] at h1
    exact h1.trans (frac_alpha_mono hlo_nn hQ_lo (by norm_num))
  · unfold tfAlpha2
    have hd : 0 < 441 * eHi + 90000 * seedS := by omega
    have hdR : (0 : ℝ) < ((441 * eHi + 90000 * seedS : Int) : ℝ) := by exact_mod_cast hd
    have h1 := div_le_div_of_nonneg_right
      (div_le_edivHi (441 * eHi * seedB) (441 * eHi + 90000 * seedS) hd) (le_of_lt hBR)
    have h2 : (((441 * eHi * seedB : Int) : ℝ) / ((441 * eHi + 90000 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        ((441 / 100 : ℝ) * ((eHi : ℝ) / (seedS : ℝ))) /
          (((441 / 100 : ℝ) * ((eHi : ℝ) / (seedS : ℝ))) + 900) := by
      have h3 : 0 < ((441 / 100 : ℝ) * ((eHi : ℝ) / (seedS : ℝ))) + 900 := by
        linarith [le_trans hQ_nn hQ_hi]
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR, ne_of_gt hdR, ne_of_gt h3]; ring
    rw [h2] at h1
    exact (frac_alpha_mono hQ_nn hQ_hi (by norm_num)).trans h1

private lemma checkCoreQTree_sound :
    ∀ (ct : CoreQTree) (qLo qHi qDen : Int),
      0 ≤ qLo → qLo ≤ qHi → 0 < qDen →
      checkCoreQTree qLo qHi qDen ct = true →
      ∀ {Q z : ℝ}, (qLo : ℝ) / (qDen : ℝ) ≤ Q → Q ≤ (qHi : ℝ) / (qDen : ℝ) →
        z ∈ Set.Icc (0 : ℝ) 1 →
        BarrierPointValid 1 0 1 (4 / 3 : ℝ) 1 (1 / 2 : ℝ) 0 ((1296 / 625 : ℝ) * Q) Q z := by
  intro ct
  induction ct with
  | split l r ihl ihr =>
    intro qLo qHi qDen hq0 hqle hqd hchk Q z hQ_lo hQ_hi hz
    simp only [checkCoreQTree, Bool.and_eq_true] at hchk
    have hqdR : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqd
    rcases le_total Q (((qLo + qHi : Int) : ℝ) / (((2 * qDen : Int)) : ℝ)) with hleft | hright
    · apply ihl (2 * qLo) (qLo + qHi) (2 * qDen) (by omega) (by omega) (by omega) hchk.1 _ hleft hz
      have : (((2 * qLo : Int)) : ℝ) / (((2 * qDen : Int)) : ℝ) = (qLo : ℝ) / (qDen : ℝ) := by
        push_cast; field_simp [ne_of_gt hqdR]
      rw [this]; exact hQ_lo
    · apply ihr (qLo + qHi) (2 * qHi) (2 * qDen) (by omega) (by omega) (by omega) hchk.2 hright _ hz
      have : (((2 * qHi : Int)) : ℝ) / (((2 * qDen : Int)) : ℝ) = (qHi : ℝ) / (qDen : ℝ) := by
        push_cast; field_simp [ne_of_gt hqdR]
      rw [this]; exact hQ_hi
  | box zt =>
    intro qLo qHi qDen hq0 hqle hqd hchk Q z hQ_lo hQ_hi hz
    simp only [checkCoreQTree] at hchk
    refine checkBarrierBox_sound hchk ?_ hz
    have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
    have hqdR : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqd
    have hlo_nn : (0 : ℝ) ≤ (qLo : ℝ) / (qDen : ℝ) :=
      div_nonneg (by exact_mod_cast hq0) (le_of_lt hqdR)
    have hQ_nn : 0 ≤ Q := le_trans hlo_nn hQ_lo
    unfold BarrierBoxContains coreQSubBox
    dsimp only
    have hal1_lo : ((edivLo (qLo * 2 * seedB) (2 * qLo + 9 * qDen) : Int) : ℝ) / (seedB : ℝ) ≤ tfAlpha1 Q := by
      rw [tfAlpha1_eq_half Q hQ_nn]
      have hd : 0 < 2 * qLo + 9 * qDen := by omega
      have hdR : (0 : ℝ) < ((2 * qLo + 9 * qDen : Int) : ℝ) := by exact_mod_cast hd
      have h1 := div_le_div_of_nonneg_right
        (edivLo_le_div (qLo * 2 * seedB) (2 * qLo + 9 * qDen) hd) (le_of_lt hBR)
      have h2 : (((qLo * 2 * seedB : Int) : ℝ) / ((2 * qLo + 9 * qDen : Int) : ℝ)) / (seedB : ℝ) =
          ((qLo : ℝ) / (qDen : ℝ)) / (((qLo : ℝ) / (qDen : ℝ)) + (9 / 2 : ℝ)) := by
        have h3 : 0 < ((qLo : ℝ) / (qDen : ℝ)) + (9 / 2 : ℝ) := by linarith
        push_cast; field_simp [ne_of_gt hBR, ne_of_gt hqdR, ne_of_gt hdR, ne_of_gt h3]
      rw [h2] at h1
      exact h1.trans (frac_alpha_mono hlo_nn hQ_lo (by norm_num))
    have hal1_hi : tfAlpha1 Q ≤ ((edivHi (qHi * 2 * seedB) (2 * qHi + 9 * qDen) : Int) : ℝ) / (seedB : ℝ) := by
      rw [tfAlpha1_eq_half Q hQ_nn]
      have hd : 0 < 2 * qHi + 9 * qDen := by omega
      have hdR : (0 : ℝ) < ((2 * qHi + 9 * qDen : Int) : ℝ) := by exact_mod_cast hd
      have h1 := div_le_div_of_nonneg_right
        (div_le_edivHi (qHi * 2 * seedB) (2 * qHi + 9 * qDen) hd) (le_of_lt hBR)
      have h2 : (((qHi * 2 * seedB : Int) : ℝ) / ((2 * qHi + 9 * qDen : Int) : ℝ)) / (seedB : ℝ) =
          ((qHi : ℝ) / (qDen : ℝ)) / (((qHi : ℝ) / (qDen : ℝ)) + (9 / 2 : ℝ)) := by
        have h3 : 0 < ((qHi : ℝ) / (qDen : ℝ)) + (9 / 2 : ℝ) := by linarith [le_trans hQ_nn hQ_hi]
        push_cast; field_simp [ne_of_gt hBR, ne_of_gt hqdR, ne_of_gt hdR, ne_of_gt h3]
      rw [h2] at h1
      exact (frac_alpha_mono hQ_nn hQ_hi (by norm_num)).trans h1
    have hal2_lo : ((edivLo (qLo * seedB) (qLo + 900 * qDen) : Int) : ℝ) / (seedB : ℝ) ≤ tfAlpha2 Q := by
      unfold tfAlpha2
      have hd : 0 < qLo + 900 * qDen := by omega
      have hdR : (0 : ℝ) < ((qLo + 900 * qDen : Int) : ℝ) := by exact_mod_cast hd
      have h1 := div_le_div_of_nonneg_right
        (edivLo_le_div (qLo * seedB) (qLo + 900 * qDen) hd) (le_of_lt hBR)
      have h2 : (((qLo * seedB : Int) : ℝ) / ((qLo + 900 * qDen : Int) : ℝ)) / (seedB : ℝ) =
          ((qLo : ℝ) / (qDen : ℝ)) / (((qLo : ℝ) / (qDen : ℝ)) + 900) := by
        have h3 : 0 < ((qLo : ℝ) / (qDen : ℝ)) + 900 := by linarith
        push_cast; field_simp [ne_of_gt hBR, ne_of_gt hqdR, ne_of_gt hdR, ne_of_gt h3]
      rw [h2] at h1
      exact h1.trans (frac_alpha_mono hlo_nn hQ_lo (by norm_num))
    have hal2_hi : tfAlpha2 Q ≤ ((edivHi (qHi * seedB) (qHi + 900 * qDen) : Int) : ℝ) / (seedB : ℝ) := by
      unfold tfAlpha2
      have hd : 0 < qHi + 900 * qDen := by omega
      have hdR : (0 : ℝ) < ((qHi + 900 * qDen : Int) : ℝ) := by exact_mod_cast hd
      have h1 := div_le_div_of_nonneg_right
        (div_le_edivHi (qHi * seedB) (qHi + 900 * qDen) hd) (le_of_lt hBR)
      have h2 : (((qHi * seedB : Int) : ℝ) / ((qHi + 900 * qDen : Int) : ℝ)) / (seedB : ℝ) =
          ((qHi : ℝ) / (qDen : ℝ)) / (((qHi : ℝ) / (qDen : ℝ)) + 900) := by
        have h3 : 0 < ((qHi : ℝ) / (qDen : ℝ)) + 900 := by linarith [le_trans hQ_nn hQ_hi]
        push_cast; field_simp [ne_of_gt hBR, ne_of_gt hqdR, ne_of_gt hdR, ne_of_gt h3]
      rw [h2] at h1
      exact (frac_alpha_mono hQ_nn hQ_hi (by norm_num)).trans h1
    have hqS1_lo : ((edivLo (1296 * qLo * seedB) (625 * qDen) : Int) : ℝ) / (seedB : ℝ) ≤
        (1296 / 625 : ℝ) * Q := by
      have hd : 0 < 625 * qDen := by omega
      have h1 := div_le_div_of_nonneg_right
        (edivLo_le_div (1296 * qLo * seedB) (625 * qDen) hd) (le_of_lt hBR)
      have h2 : (((1296 * qLo * seedB : Int) : ℝ) / ((625 * qDen : Int) : ℝ)) / (seedB : ℝ) =
          (1296 / 625 : ℝ) * ((qLo : ℝ) / (qDen : ℝ)) := by
        push_cast; field_simp [ne_of_gt hBR, ne_of_gt hqdR]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hQ_lo (by norm_num))
    have hqS1_hi : (1296 / 625 : ℝ) * Q ≤
        ((edivHi (1296 * qHi * seedB) (625 * qDen) : Int) : ℝ) / (seedB : ℝ) := by
      have hd : 0 < 625 * qDen := by omega
      have h1 := div_le_div_of_nonneg_right
        (div_le_edivHi (1296 * qHi * seedB) (625 * qDen) hd) (le_of_lt hBR)
      have h2 : (((1296 * qHi * seedB : Int) : ℝ) / ((625 * qDen : Int) : ℝ)) / (seedB : ℝ) =
          (1296 / 625 : ℝ) * ((qHi : ℝ) / (qDen : ℝ)) := by
        push_cast; field_simp [ne_of_gt hBR, ne_of_gt hqdR]
      rw [h2] at h1
      exact (mul_le_mul_of_nonneg_left hQ_hi (by norm_num)).trans h1
    refine ⟨hal1_lo, hal1_hi, hal2_lo, hal2_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hqS1_lo, hqS1_hi⟩ <;>
      norm_num [seedB, edivLo, edivHi]

private lemma tailBarrierBox_sound {Q z : ℝ}
    (ht : (10 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ)))
    (hQ_pos : 0 < Q) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let t : ℝ := (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))
    BarrierPointValid
      (tfW t) (deriv tfW t) ((Real.sqrt (tfW t))⁻¹) (tfPi t) (tfT t) (tfRho t)
      (tfSigma t) (Q * (tfS1 t) ^ 2) Q z := by
  dsimp only
  set t : ℝ := (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))
  have hQ_eq : Q = (441 / 100 : ℝ) * Real.exp (2 * t) := by
    have h2t : 2 * t = Real.log (Q / (441 / 100 : ℝ)) := by dsimp [t]; ring
    rw [h2t, Real.exp_log (div_pos hQ_pos (by norm_num))]
    ring
  have hQ_ge_2e9 : (2000000000 : ℝ) ≤ Q := by
    have h20 : (20 : ℝ) ≤ 2 * t := by linarith
    have hexp_half : (211 / 128 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have hq := (exp_quartic_bounds_01 (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).1
      linarith
    have hpow40 : ((211 / 128 : ℝ) ^ 40) ≤ Real.exp 20 := by
      have h1 : ((211 / 128 : ℝ) ^ 40) ≤ (Real.exp (1 / 2 : ℝ)) ^ 40 :=
        pow_le_pow_left₀ (by norm_num) hexp_half 40
      have h2 : (Real.exp (1 / 2 : ℝ)) ^ 40 = Real.exp 20 := by
        rw [← Real.exp_nat_mul]; norm_num
      rwa [h2] at h1
    have hexp_le : Real.exp 20 ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr h20
    have hnum : (2000000000 : ℝ) ≤ (441 / 100 : ℝ) * ((211 / 128 : ℝ) ^ 40) := by norm_num
    rw [hQ_eq]
    exact hnum.trans (mul_le_mul_of_nonneg_left (hpow40.trans hexp_le) (by norm_num))
  have hqS1_eq : Q * (tfS1 t) ^ 2 = tfQS1Sq t := by
    have h1 := tfQS1Sq_eq_mul_tfS1_sq t
    rw [hQ_eq]; linarith
  obtain ⟨hsig, hw0, hw1, hs0, hs1, hpi0, hpi1, ht0, ht1, hrho0, hrho1, hq0, hq1⟩ :=
    tfTail_encloses ht
  refine checkBarrierBox_sound checkTailBarrier_eq_true ?_ hz
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hQ_nn : 0 ≤ Q := le_of_lt hQ_pos
  unfold BarrierBoxContains tailBarrierBox
  dsimp only
  have hal1_lo : ((edivLo (2 * 2000000000 * seedB) (2 * 2000000000 + 9) : Int) : ℝ) / (seedB : ℝ) ≤
      tfAlpha1 Q := by
    rw [tfAlpha1_eq_half Q hQ_nn]
    have h1 := div_le_div_of_nonneg_right
      (edivLo_le_div (2 * 2000000000 * seedB) (2 * 2000000000 + 9) (by decide)) (le_of_lt hBR)
    have h2 : (((2 * 2000000000 * seedB : Int) : ℝ) / ((2 * 2000000000 + 9 : Int) : ℝ)) / (seedB : ℝ) =
        (2000000000 : ℝ) / ((2000000000 : ℝ) + (9 / 2 : ℝ)) := by
      push_cast; norm_num [seedB]
    rw [h2] at h1
    exact h1.trans (frac_alpha_mono (by norm_num) hQ_ge_2e9 (by norm_num))
  have hal1_hi : tfAlpha1 Q ≤ (seedB : ℝ) / (seedB : ℝ) := by
    rw [div_self (ne_of_gt hBR)]; unfold tfAlpha1
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hal2_lo : ((edivLo (2000000000 * seedB) (2000000000 + 900) : Int) : ℝ) / (seedB : ℝ) ≤
      tfAlpha2 Q := by
    unfold tfAlpha2
    have h1 := div_le_div_of_nonneg_right
      (edivLo_le_div (2000000000 * seedB) (2000000000 + 900) (by decide)) (le_of_lt hBR)
    have h2 : (((2000000000 * seedB : Int) : ℝ) / ((2000000000 + 900 : Int) : ℝ)) / (seedB : ℝ) =
        (2000000000 : ℝ) / ((2000000000 : ℝ) + 900) := by
      push_cast; norm_num [seedB]
    rw [h2] at h1
    exact h1.trans (frac_alpha_mono (by norm_num) hQ_ge_2e9 (by norm_num))
  have hal2_hi : tfAlpha2 Q ≤ (seedB : ℝ) / (seedB : ℝ) := by
    rw [div_self (ne_of_gt hBR)]; unfold tfAlpha2
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hw0' : ((edivLo (99 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) ≤ tfW t :=
    le_trans (by norm_num [seedB, edivLo]) hw0
  have hw1' : tfW t ≤ ((edivHi (101 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) :=
    le_trans hw1 (by norm_num [seedB, edivHi])
  have hs0' : ((edivLo (99 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) ≤ (Real.sqrt (tfW t))⁻¹ :=
    le_trans (by norm_num [seedB, edivLo]) hs0
  have hs1' : (Real.sqrt (tfW t))⁻¹ ≤ ((edivHi (101 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) :=
    le_trans hs1 (by norm_num [seedB, edivHi])
  have hpi0' : ((-(5 * seedB) : Int) : ℝ) / (seedB : ℝ) ≤ tfPi t :=
    le_trans (by norm_num [seedB]) hpi0
  have hpi1' : tfPi t ≤ ((edivHi (3 * seedB) 2 : Int) : ℝ) / (seedB : ℝ) :=
    le_trans hpi1 (by norm_num [seedB, edivHi])
  have ht0' : ((-(edivHi (18 * seedB) 1000) : Int) : ℝ) / (seedB : ℝ) ≤ tfT t :=
    le_trans (by norm_num [seedB, edivHi]) ht0
  have ht1' : tfT t ≤ ((-(edivLo (33 * seedB) 2000) : Int) : ℝ) / (seedB : ℝ) :=
    le_trans ht1 (by norm_num [seedB, edivLo])
  have hrho0' : ((edivLo (12 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) ≤ tfRho t :=
    le_trans (by norm_num [seedB, edivLo]) hrho0
  have hrho1' : tfRho t ≤ ((edivHi (14 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) :=
    le_trans hrho1 (by norm_num [seedB, edivHi])
  have hsig0' : ((edivLo (152 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) ≤ tfSigma t := by
    rw [hsig]; norm_num [seedB, edivLo]
  have hsig1' : tfSigma t ≤ ((edivHi (152 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) := by
    rw [hsig]; norm_num [seedB, edivHi]
  have hq0' : ((0 : Int) : ℝ) / (seedB : ℝ) ≤ Q * (tfS1 t) ^ 2 := by
    rw [hqS1_eq]; simpa using hq0
  have hq1' : Q * (tfS1 t) ^ 2 ≤ ((edivHi seedB 100 : Int) : ℝ) / (seedB : ℝ) := by
    rw [hqS1_eq]; exact le_trans hq1 (by norm_num [seedB, edivHi])
  have hdW_eq : deriv tfW t = (1 - tfW t) + (1 / 4 : ℝ) * (Q * (tfS1 t) ^ 2) * tfPi t *
      ((2 * tfSigma t - 3 + 6 * (Real.sqrt (tfW t))⁻¹ * tfT t) * tfPi t - 4 * (tfT t) ^ 2) := by
    rw [(hasDerivAt_tfW t).deriv, hqS1_eq]
  have hdW_b := dWBoundsFromBox_spec hw0' hw1' hs0' hs1' hpi0' hpi1' ht0' ht1' hsig0' hsig1' hq0' hq1'
  rw [← hdW_eq] at hdW_b
  exact ⟨hal1_lo, hal1_hi, hal2_lo, hal2_hi, hw0', hw1', hdW_b.1, hdW_b.2,
    hs0', hs1', hpi0', hpi1', ht0', ht1', hrho0', hrho1', hsig0', hsig1', hq0', hq1'⟩

private lemma checkJumpStepsAux_sound
    {al1Lo al1Hi al2Lo al2Hi wLo wHi sLo sHi piLo piHi tLo tHi qLo qHi sTLo sTHi t2Lo t2Hi : Int}
    {W s Pi T rho sig qS1Sq Q z : ℝ}
    (hal1 : (al1Lo : ℝ) / (seedB : ℝ) ≤ tfAlpha1 Q ∧ tfAlpha1 Q ≤ (al1Hi : ℝ) / (seedB : ℝ))
    (hal2 : (al2Lo : ℝ) / (seedB : ℝ) ≤ tfAlpha2 Q ∧ tfAlpha2 Q ≤ (al2Hi : ℝ) / (seedB : ℝ))
    (hw : (wLo : ℝ) / (seedB : ℝ) ≤ W ∧ W ≤ (wHi : ℝ) / (seedB : ℝ))
    (hs : (sLo : ℝ) / (seedB : ℝ) ≤ s ∧ s ≤ (sHi : ℝ) / (seedB : ℝ))
    (hpi : (piLo : ℝ) / (seedB : ℝ) ≤ Pi ∧ Pi ≤ (piHi : ℝ) / (seedB : ℝ))
    (ht : (tLo : ℝ) / (seedB : ℝ) ≤ T ∧ T ≤ (tHi : ℝ) / (seedB : ℝ))
    (hq : (qLo : ℝ) / (seedB : ℝ) ≤ qS1Sq ∧ qS1Sq ≤ (qHi : ℝ) / (seedB : ℝ))
    (hsT : (sTLo : ℝ) / (seedB : ℝ) ≤ s * T ∧ s * T ≤ (sTHi : ℝ) / (seedB : ℝ))
    (ht2 : (t2Lo : ℝ) / (seedB : ℝ) ≤ T ^ 2 ∧ T ^ 2 ≤ (t2Hi : ℝ) / (seedB : ℝ))
    (hrho_nn : 0 ≤ rho)
    (hrho_sq : rho ^ 2 = T ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - sig - 3 * s * T))
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let dW := (1 - W) + (1 / 4 : ℝ) * qS1Sq * Pi * ((2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)
    ∀ (steps : List (Int × Int × ZTree)) (sigCur100 sigEnd100 : Int),
      steps ≠ [] →
      sigCur100 ≤ sigEnd100 →
      (sigCur100 : ℝ) / 100 ≤ sig → sig ≤ (sigEnd100 : ℝ) / 100 →
      checkJumpStepsAux al1Lo al1Hi al2Lo al2Hi wLo wHi sLo sHi piLo piHi tLo tHi qLo qHi
        sTLo sTHi t2Lo t2Hi sigCur100 sigEnd100 steps = true →
      BarrierPointValid W dW s Pi T rho sig qS1Sq Q z := by
  dsimp only
  intro steps
  induction steps with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons hd rest ih =>
    rcases hd with ⟨rhoLo, rhoHi, zt⟩
    intro sigCur100 sigEnd100 _ hcur_le hsig_lo hsig_hi hchk
    have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
    rw [checkJumpStepsAux] at hchk
    dsimp only at hchk
    set skHi := if sigCur100 < sigEnd100 then sigCur100 + 1 else sigCur100
    set sigLo := edivLo (sigCur100 * seedB) 100
    set sigHi := edivHi (skHi * seedB) 100
    set rLo := t2Lo + edivLo (edivLo (3 * seedB) 2 - sigHi - 3 * sTHi) 2
    set rHi := t2Hi + edivHi (edivHi (3 * seedB) 2 - sigLo - 3 * sTLo) 2
    have hguard : decide (0 < rhoLo ∧ mulHi rhoLo rhoLo ≤ rLo ∧
        rHi ≤ edivLo (rhoHi * rhoHi) seedB) = true := by
      cases h : decide (0 < rhoLo ∧ mulHi rhoLo rhoLo ≤ rLo ∧ rHi ≤ edivLo (rhoHi * rhoHi) seedB)
      · simp only [h, Bool.not_false, ↓reduceIte] at hchk; cases hchk
      · rfl
    simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    rcases of_decide_eq_true hguard with ⟨hrhoLo_pos, hrho_sq_lo, hrho_sq_hi⟩
    rcases le_or_gt sig ((skHi : ℝ) / 100) with hhere | hnext
    · have hsig0 : (sigLo : ℝ) / (seedB : ℝ) ≤ sig := by
        have h1 := div_le_div_of_nonneg_right (edivLo_le_div (sigCur100 * seedB) 100 (by decide)) (le_of_lt hBR)
        have h2 : (((sigCur100 * seedB : Int) : ℝ) / ((100 : Int) : ℝ)) / (seedB : ℝ) =
            (sigCur100 : ℝ) / 100 := by push_cast; field_simp [ne_of_gt hBR]
        rw [h2] at h1; exact h1.trans hsig_lo
      have hsig1 : sig ≤ (sigHi : ℝ) / (seedB : ℝ) := by
        have h1 := div_le_div_of_nonneg_right (div_le_edivHi (skHi * seedB) 100 (by decide)) (le_of_lt hBR)
        have h2 : (((skHi * seedB : Int) : ℝ) / ((100 : Int) : ℝ)) / (seedB : ℝ) =
            (skHi : ℝ) / 100 := by push_cast; field_simp [ne_of_gt hBR]
        rw [h2] at h1; exact hhere.trans h1
      have h32_lo : ((edivLo (3 * seedB) 2 : Int) : ℝ) / (seedB : ℝ) ≤ (3 / 2 : ℝ) := by
        norm_num [seedB, edivLo]
      have h32_hi : (3 / 2 : ℝ) ≤ ((edivHi (3 * seedB) 2 : Int) : ℝ) / (seedB : ℝ) := by
        norm_num [seedB, edivHi]
      have hrLo_le : (rLo : ℝ) / (seedB : ℝ) ≤ rho ^ 2 := by
        rw [hrho_sq]
        have hd := div_le_div_of_nonneg_right
          (edivLo_le_div (edivLo (3 * seedB) 2 - sigHi - 3 * sTHi) 2 (by decide)) (le_of_lt hBR)
        have hrw1 : (rLo : ℝ) / (seedB : ℝ) =
            (t2Lo : ℝ) / (seedB : ℝ) +
              ((edivLo (edivLo (3 * seedB) 2 - sigHi - 3 * sTHi) 2 : Int) : ℝ) / (seedB : ℝ) := by
          dsimp [rLo]; push_cast; rw [add_div]
        have hrw2 : ((((edivLo (3 * seedB) 2 - sigHi - 3 * sTHi : Int)) : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) =
            (1 / 2 : ℝ) * (((edivLo (3 * seedB) 2 : Int) : ℝ) / (seedB : ℝ) -
              (sigHi : ℝ) / (seedB : ℝ) - 3 * ((sTHi : ℝ) / (seedB : ℝ))) := by
          push_cast; field_simp [ne_of_gt hBR]
        rw [hrw1]; rw [hrw2] at hd
        linarith [ht2.1, hsT.2]
      have hrHi_ge : rho ^ 2 ≤ (rHi : ℝ) / (seedB : ℝ) := by
        rw [hrho_sq]
        have hd := div_le_div_of_nonneg_right
          (div_le_edivHi (edivHi (3 * seedB) 2 - sigLo - 3 * sTLo) 2 (by decide)) (le_of_lt hBR)
        have hrw1 : (rHi : ℝ) / (seedB : ℝ) =
            (t2Hi : ℝ) / (seedB : ℝ) +
              ((edivHi (edivHi (3 * seedB) 2 - sigLo - 3 * sTLo) 2 : Int) : ℝ) / (seedB : ℝ) := by
          dsimp [rHi]; push_cast; rw [add_div]
        have hrw2 : ((((edivHi (3 * seedB) 2 - sigLo - 3 * sTLo : Int)) : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) =
            (1 / 2 : ℝ) * (((edivHi (3 * seedB) 2 : Int) : ℝ) / (seedB : ℝ) -
              (sigLo : ℝ) / (seedB : ℝ) - 3 * ((sTLo : ℝ) / (seedB : ℝ))) := by
          push_cast; field_simp [ne_of_gt hBR]
        rw [hrw1]; rw [hrw2] at hd
        linarith [ht2.2, hsT.1]
      have hrho0 : (rhoLo : ℝ) / (seedB : ℝ) ≤ rho := by
        have hsq : ((rhoLo : ℝ) / (seedB : ℝ)) ^ 2 ≤ rho ^ 2 := by
          calc ((rhoLo : ℝ) / (seedB : ℝ)) ^ 2
              ≤ ((mulHi rhoLo rhoLo : Int) : ℝ) / (seedB : ℝ) := by
                simpa only [sq] using mulHi_ge rhoLo rhoLo
            _ ≤ (rLo : ℝ) / (seedB : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast hrho_sq_lo) (le_of_lt hBR)
            _ ≤ rho ^ 2 := hrLo_le
        have hnn : 0 ≤ (rhoLo : ℝ) / (seedB : ℝ) :=
          div_nonneg (by exact_mod_cast (le_of_lt hrhoLo_pos)) (le_of_lt hBR)
        nlinarith [sq_nonneg (rho - (rhoLo : ℝ) / (seedB : ℝ))]
      have hrho1 : rho ≤ (rhoHi : ℝ) / (seedB : ℝ) := by
        have hsq : rho ^ 2 ≤ ((rhoHi : ℝ) / (seedB : ℝ)) ^ 2 := by
          have hed := div_le_div_of_nonneg_right (edivLo_le_div (rhoHi * rhoHi) seedB (by decide)) (le_of_lt hBR)
          have hid : (((rhoHi * rhoHi : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
              ((rhoHi : ℝ) / (seedB : ℝ)) ^ 2 := by push_cast; ring
          rw [hid] at hed
          exact hrHi_ge.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hrho_sq_hi) (le_of_lt hBR)).trans hed)
        have hbx_le : rhoLo ≤ rhoHi := by
          have hc1 := hchk.1
          unfold checkBarrierBox at hc1
          cases hg : decide (0 ≤ al1Lo ∧ al1Lo ≤ al1Hi ∧ al1Hi ≤ seedB ∧
              0 ≤ al2Lo ∧ al2Lo ≤ al2Hi ∧ al2Hi ≤ seedB ∧
              wLo ≤ wHi ∧
              (dWBoundsFromBox wLo wHi sLo sHi piLo piHi tLo tHi sigLo sigHi qLo qHi).1 ≤
                (dWBoundsFromBox wLo wHi sLo sHi piLo piHi tLo tHi sigLo sigHi qLo qHi).2 ∧
              sLo ≤ sHi ∧ piLo ≤ piHi ∧ tLo ≤ tHi ∧ rhoLo ≤ rhoHi ∧
              sigLo ≤ sigHi ∧ 0 ≤ qLo ∧ qLo ≤ qHi)
          · simp [hg] at hc1
          · exact (of_decide_eq_true hg).2.2.2.2.2.2.2.2.2.2.2.1
        have hrhoHi_nn : 0 ≤ (rhoHi : ℝ) / (seedB : ℝ) :=
          div_nonneg (by exact_mod_cast (by omega : 0 ≤ rhoHi)) (le_of_lt hBR)
        nlinarith [sq_nonneg ((rhoHi : ℝ) / (seedB : ℝ) - rho)]
      have hdW_b := dWBoundsFromBox_spec hw.1 hw.2 hs.1 hs.2 hpi.1 hpi.2 ht.1 ht.2 hsig0 hsig1 hq.1 hq.2
      exact checkBarrierBox_sound hchk.1
        ⟨hal1.1, hal1.2, hal2.1, hal2.2, hw.1, hw.2, hdW_b.1, hdW_b.2,
         hs.1, hs.2, hpi.1, hpi.2, ht.1, ht.2, hrho0, hrho1, hsig0, hsig1, hq.1, hq.2⟩ hz
    · have hlt_cur : sigCur100 < sigEnd100 := by
        by_contra hnot
        have heq : sigCur100 = sigEnd100 := by omega
        have hsk : skHi = sigEnd100 := by dsimp [skHi]; simp [heq]
        rw [hsk] at hnext
        linarith
      have hsk : skHi = sigCur100 + 1 := by
        dsimp [skHi]; simp [hlt_cur]
      rw [hsk] at hnext
      have hlt_plus1 : sigCur100 + 1 < sigEnd100 := by
        have : (((sigCur100 + 1 : Int)) : ℝ) < (sigEnd100 : ℝ) := by
          have := hnext.trans_le hsig_hi
          linarith
        exact_mod_cast this
      have hrest_ne : rest ≠ [] := by
        intro heq
        rw [heq] at hchk
        simp [checkJumpStepsAux, show ¬ (sigEnd100 ≤ sigCur100 + 1) by omega] at hchk
      exact ih (sigCur100 + 1) sigEnd100 hrest_ne (by omega) (le_of_lt hnext) hsig_hi hchk.2

private lemma checkBarrierBox_sLo_le_sHi {bx : BarrierBox} {zt : ZTree}
    (h : checkBarrierBox bx zt = true) : bx.sLo ≤ bx.sHi := by
  unfold checkBarrierBox at h
  cases hg : decide (0 ≤ bx.al1Lo ∧ bx.al1Lo ≤ bx.al1Hi ∧ bx.al1Hi ≤ seedB ∧
      0 ≤ bx.al2Lo ∧ bx.al2Lo ≤ bx.al2Hi ∧ bx.al2Hi ≤ seedB ∧
      bx.wLo ≤ bx.wHi ∧ bx.dWLo ≤ bx.dWHi ∧ bx.sLo ≤ bx.sHi ∧
      bx.piLo ≤ bx.piHi ∧ bx.tLo ≤ bx.tHi ∧ bx.rhoLo ≤ bx.rhoHi ∧
      bx.sigLo ≤ bx.sigHi ∧ 0 ≤ bx.qS1Lo ∧ bx.qS1Lo ≤ bx.qS1Hi)
  · simp [hg] at h
  · exact (of_decide_eq_true hg).2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 800000 in
private lemma checkOneJumpBarrier_sound {prevSig100 : Int} {seg : TfSeg} {jw : JumpWitness}
    {t z : ℝ}
    (hchk : checkOneJumpBarrier prevSig100 seg jw = true)
    (henc : TfJumpEncloses prevSig100 seg t)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
    BarrierPointValid
      (tfW t) (deriv tfW t) ((Real.sqrt (tfW t))⁻¹) (tfPi t) (tfT t) (tfRho t)
      (tfSigma t) (Q * (tfS1 t) ^ 2) Q z := by
  dsimp only
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hTD : (0 : ℝ) < (tfTDen : ℝ) := tfTDen_pos
  rcases henc with ⟨hj, _, ht_lo, ht_hi, hsig_lo, hsig_hi, his_lo, his_hi, hY_rad⟩
  unfold checkOneJumpBarrier at hchk
  simp only [hj, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  set tp := seg.tPrevNs; set t0 := seg.t0Ns
  have hg1 : decide (0 ≤ tp ∧ t0 = tp + 1 ∧ t0 ≤ 10 * tfTDen) = true := by
    cases h : decide (0 ≤ tp ∧ t0 = tp + 1 ∧ t0 ≤ 10 * tfTDen)
    · simp [h] at hchk
    · rfl
  simp only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rcases of_decide_eq_true hg1 with ⟨htp_nn, _, ht0_le⟩
  rcases eq_al : tfExp2tAlphaBounds tp t0 with ⟨al1Lo, al1Hi, al2Lo, al2Hi⟩
  rw [eq_al] at hchk
  dsimp only at hchk
  have hg2 : decide (0 < al1Lo ∧ 0 < al2Lo) = true := by
    cases h : decide (0 < al1Lo ∧ 0 < al2Lo)
    · simp [h] at hchk
    · rfl
  simp only [hg2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hal1_pos : 0 < (tfExp2tAlphaBounds tp t0).1 := by rw [eq_al]; exact (of_decide_eq_true hg2).1
  have hal_spec := tfExp2tAlphaBounds_spec htp_nn ht0_le ht_lo ht_hi hal1_pos
  rw [eq_al] at hal_spec
  dsimp only at hal_spec
  set Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
  have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
  rw [← tfAlpha1_eq_half Q hQ_nn] at hal_spec
  set rInB := seg.rPrevB + edivHi (4000 * seedB) tfTDen
  set wLo := edivLo (seg.prevW3S * seedB) (3 * seedS) - 8 * rInB
  set wHi := edivHi (seg.prevW3S * seedB) (3 * seedS) + 8 * rInB
  set piLo := edivLo (seg.prevPi3S * seedB) (3 * seedS) - rInB
  set piHi := edivHi (seg.prevPi3S * seedB) (3 * seedS) + rInB
  set tLo := edivLo (seg.prevT3S * seedB) (3 * seedS) - edivHi rInB 2
  set tHi := edivHi (seg.prevT3S * seedB) (3 * seedS) + edivHi rInB 2
  have hg3 : decide (0 < wLo ∧ 0 < jw.sLo ∧
      mulHi wHi (mulHi jw.sLo jw.sLo) ≤ seedB ∧
      seedB ≤ edivLo (wLo * edivLo (jw.sHi * jw.sHi) seedB) seedB) = true := by
    cases h : decide (0 < wLo ∧ 0 < jw.sLo ∧
        mulHi wHi (mulHi jw.sLo jw.sLo) ≤ seedB ∧
        seedB ≤ edivLo (wLo * edivLo (jw.sHi * jw.sHi) seedB) seedB)
    · simp [h] at hchk
    · rfl
  simp only [hg3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rcases of_decide_eq_true hg3 with ⟨hwLo_pos, hsLo_pos, hws_lo, hws_hi⟩
  set zLo := 200 * tp - 2 * (seg.is100HiIn + 200)
  set zHi := 200 * t0 - 2 * seg.is100LoIn
  have hg4 : decide (|zLo| ≤ 800 * tfTDen ∧ |zHi| ≤ 800 * tfTDen) = true := by
    cases h : decide (|zLo| ≤ 800 * tfTDen ∧ |zHi| ≤ 800 * tfTDen)
    · simp [h] at hchk
    · rfl
  simp only [hg4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rcases of_decide_eq_true hg4 with ⟨hzLo_abs, hzHi_abs⟩
  rcases eq_q : tfExp16SBounds zLo zHi with ⟨qLoS, qHiS⟩
  rw [eq_q] at hchk
  dsimp only at hchk
  have hg5 : decide (0 < qLoS) = true := by
    cases h : decide (0 < qLoS)
    · simp [h] at hchk
    · rfl
  simp only [hg5, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  have hqLoS_pos : 0 < (tfExp16SBounds zLo zHi).1 := by rw [eq_q]; exact of_decide_eq_true hg5
  -- Extract `W, Pi, T` bounds from `hY_rad`:
  obtain ⟨hdW_abs, hdPi_abs, hdT_abs⟩ := abs_comp_le_of_norm_seedDVec_le hY_rad
  have hv0 : (tfY t - vec3Mk ((seg.prevW3S : ℝ) / (3 * (seedS : ℝ)))
      ((seg.prevPi3S : ℝ) / (3 * (seedS : ℝ))) ((seg.prevT3S : ℝ) / (3 * (seedS : ℝ)))) 0 =
      tfW t - (seg.prevW3S : ℝ) / (3 * (seedS : ℝ)) := by simp [tfW]
  have hv1 : (tfY t - vec3Mk ((seg.prevW3S : ℝ) / (3 * (seedS : ℝ)))
      ((seg.prevPi3S : ℝ) / (3 * (seedS : ℝ))) ((seg.prevT3S : ℝ) / (3 * (seedS : ℝ)))) 1 =
      tfPi t - (seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)) := by simp [tfPi]
  have hv2 : (tfY t - vec3Mk ((seg.prevW3S : ℝ) / (3 * (seedS : ℝ)))
      ((seg.prevPi3S : ℝ) / (3 * (seedS : ℝ))) ((seg.prevT3S : ℝ) / (3 * (seedS : ℝ)))) 2 =
      tfT t - (seg.prevT3S : ℝ) / (3 * (seedS : ℝ)) := by simp [tfT]
  rw [hv0] at hdW_abs; rw [hv1] at hdPi_abs; rw [hv2] at hdT_abs
  have hw_b : (wLo : ℝ) / (seedB : ℝ) ≤ tfW t ∧ tfW t ≤ (wHi : ℝ) / (seedB : ℝ) := by
    have hlo1 := div_le_div_of_nonneg_right
      (edivLo_le_div (seg.prevW3S * seedB) (3 * seedS) (by decide)) (le_of_lt hBR)
    have hhi1 := div_le_div_of_nonneg_right
      (div_le_edivHi (seg.prevW3S * seedB) (3 * seedS) (by decide)) (le_of_lt hBR)
    have hid : (((seg.prevW3S * seedB : Int) : ℝ) / ((3 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        (seg.prevW3S : ℝ) / (3 * (seedS : ℝ)) := by push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR]
    rw [hid] at hlo1 hhi1
    have rl : (wLo : ℝ) / (seedB : ℝ) =
        ((edivLo (seg.prevW3S * seedB) (3 * seedS) : Int) : ℝ) / (seedB : ℝ) -
          8 * ((rInB : ℝ) / (seedB : ℝ)) := by dsimp [wLo]; push_cast; field_simp [ne_of_gt hBR]
    have rh : (wHi : ℝ) / (seedB : ℝ) =
        ((edivHi (seg.prevW3S * seedB) (3 * seedS) : Int) : ℝ) / (seedB : ℝ) +
          8 * ((rInB : ℝ) / (seedB : ℝ)) := by dsimp [wHi]; push_cast; field_simp [ne_of_gt hBR]
    rw [rl, rh]; exact ⟨by linarith [(abs_le.mp hdW_abs).1], by linarith [(abs_le.mp hdW_abs).2]⟩
  have hpi_b : (piLo : ℝ) / (seedB : ℝ) ≤ tfPi t ∧ tfPi t ≤ (piHi : ℝ) / (seedB : ℝ) := by
    have hlo1 := div_le_div_of_nonneg_right
      (edivLo_le_div (seg.prevPi3S * seedB) (3 * seedS) (by decide)) (le_of_lt hBR)
    have hhi1 := div_le_div_of_nonneg_right
      (div_le_edivHi (seg.prevPi3S * seedB) (3 * seedS) (by decide)) (le_of_lt hBR)
    have hid : (((seg.prevPi3S * seedB : Int) : ℝ) / ((3 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        (seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)) := by push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR]
    rw [hid] at hlo1 hhi1
    have rl : (piLo : ℝ) / (seedB : ℝ) =
        ((edivLo (seg.prevPi3S * seedB) (3 * seedS) : Int) : ℝ) / (seedB : ℝ) -
          (rInB : ℝ) / (seedB : ℝ) := by dsimp [piLo]; push_cast; rw [sub_div]
    have rh : (piHi : ℝ) / (seedB : ℝ) =
        ((edivHi (seg.prevPi3S * seedB) (3 * seedS) : Int) : ℝ) / (seedB : ℝ) +
          (rInB : ℝ) / (seedB : ℝ) := by dsimp [piHi]; push_cast; rw [add_div]
    rw [rl, rh]; exact ⟨by linarith [(abs_le.mp hdPi_abs).1], by linarith [(abs_le.mp hdPi_abs).2]⟩
  have ht_b : (tLo : ℝ) / (seedB : ℝ) ≤ tfT t ∧ tfT t ≤ (tHi : ℝ) / (seedB : ℝ) := by
    have hlo1 := div_le_div_of_nonneg_right
      (edivLo_le_div (seg.prevT3S * seedB) (3 * seedS) (by decide)) (le_of_lt hBR)
    have hhi1 := div_le_div_of_nonneg_right
      (div_le_edivHi (seg.prevT3S * seedB) (3 * seedS) (by decide)) (le_of_lt hBR)
    have hid : (((seg.prevT3S * seedB : Int) : ℝ) / ((3 * seedS : Int) : ℝ)) / (seedB : ℝ) =
        (seg.prevT3S : ℝ) / (3 * (seedS : ℝ)) := by push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR]
    rw [hid] at hlo1 hhi1
    have hr2 := div_le_div_of_nonneg_right (div_le_edivHi rInB 2 (by decide)) (le_of_lt hBR)
    have hr2_eq : (((rInB : ℝ) / ((2 : Int) : ℝ))) / (seedB : ℝ) = ((rInB : ℝ) / (seedB : ℝ)) / 2 := by
      push_cast; ring
    rw [hr2_eq] at hr2
    have rl : (tLo : ℝ) / (seedB : ℝ) =
        ((edivLo (seg.prevT3S * seedB) (3 * seedS) : Int) : ℝ) / (seedB : ℝ) -
          ((edivHi rInB 2 : Int) : ℝ) / (seedB : ℝ) := by dsimp [tLo]; push_cast; rw [sub_div]
    have rh : (tHi : ℝ) / (seedB : ℝ) =
        ((edivHi (seg.prevT3S * seedB) (3 * seedS) : Int) : ℝ) / (seedB : ℝ) +
          ((edivHi rInB 2 : Int) : ℝ) / (seedB : ℝ) := by dsimp [tHi]; push_cast; rw [add_div]
    rw [rl, rh]; exact ⟨by linarith [(abs_le.mp hdT_abs).1], by linarith [(abs_le.mp hdT_abs).2]⟩
  -- `s = (Real.sqrt (tfW t))⁻¹` bounds:
  have hW_pos : 0 < tfW t := lt_of_lt_of_le (div_pos (by exact_mod_cast hwLo_pos) hBR) hw_b.1
  set s : ℝ := (Real.sqrt (tfW t))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hW_pos)
  have hWs2 : tfW t * s ^ 2 = 1 := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt (le_of_lt hW_pos), mul_inv_cancel₀ (ne_of_gt hW_pos)]
  have hsteps_ne : jw.steps ≠ [] := by
    intro heq; rw [heq] at hchk; simp at hchk
  have hsLo_le_sHi : jw.sLo ≤ jw.sHi := by
    cases hst : jw.steps with
    | nil => exact absurd hst hsteps_ne
    | cons hd tl =>
      rcases hd with ⟨rL, rH, zt0⟩
      have hc2 := hchk.2
      rw [hst] at hc2
      unfold checkJumpStepsAux at hc2
      dsimp only at hc2
      split_ifs at hc2 <;> simp only [Bool.and_eq_true] at hc2
      · exact checkBarrierBox_sLo_le_sHi hc2.1
      · exact checkBarrierBox_sLo_le_sHi hc2.1
  have hs_b : (jw.sLo : ℝ) / (seedB : ℝ) ≤ s ∧ s ≤ (jw.sHi : ℝ) / (seedB : ℝ) := by
    constructor
    · have h1 : tfW t * ((jw.sLo : ℝ) / (seedB : ℝ)) ^ 2 ≤ 1 := by
        calc tfW t * ((jw.sLo : ℝ) / (seedB : ℝ)) ^ 2
            ≤ ((wHi : ℝ) / (seedB : ℝ)) * (((mulHi jw.sLo jw.sLo : Int) : ℝ) / (seedB : ℝ)) :=
              mul_le_mul hw_b.2 (by simpa only [sq] using mulHi_ge jw.sLo jw.sLo)
                (sq_nonneg _) (le_trans (le_of_lt hW_pos) hw_b.2)
          _ ≤ ((mulHi wHi (mulHi jw.sLo jw.sLo) : Int) : ℝ) / (seedB : ℝ) :=
              mulHi_ge wHi (mulHi jw.sLo jw.sLo)
          _ ≤ (seedB : ℝ) / (seedB : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hws_lo) (le_of_lt hBR)
          _ = 1 := div_self (ne_of_gt hBR)
      rw [← hWs2] at h1
      have hsq : ((jw.sLo : ℝ) / (seedB : ℝ)) ^ 2 ≤ s ^ 2 :=
        le_of_mul_le_mul_left h1 hW_pos
      have hsLo_nn : 0 ≤ (jw.sLo : ℝ) / (seedB : ℝ) :=
        div_nonneg (by exact_mod_cast (le_of_lt hsLo_pos)) (le_of_lt hBR)
      nlinarith [sq_nonneg (s - (jw.sLo : ℝ) / (seedB : ℝ))]
    · have hsHi_nn_int : 0 ≤ jw.sHi := by omega
      have hsq0 : 0 ≤ edivLo (jw.sHi * jw.sHi) seedB :=
        Int.ediv_nonneg (mul_nonneg hsHi_nn_int hsHi_nn_int) (by decide)
      have h1 : (1 : ℝ) ≤ tfW t * ((jw.sHi : ℝ) / (seedB : ℝ)) ^ 2 := by
        have hd1 := div_le_div_of_nonneg_right
          (edivLo_le_div (wLo * edivLo (jw.sHi * jw.sHi) seedB) seedB (by decide)) (le_of_lt hBR)
        have hid1 : (((wLo * edivLo (jw.sHi * jw.sHi) seedB : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
            ((wLo : ℝ) / (seedB : ℝ)) * (((edivLo (jw.sHi * jw.sHi) seedB : Int) : ℝ) / (seedB : ℝ)) := by
          push_cast; ring
        rw [hid1] at hd1
        have hd2 := div_le_div_of_nonneg_right
          (edivLo_le_div (jw.sHi * jw.sHi) seedB (by decide)) (le_of_lt hBR)
        have hid2 : (((jw.sHi * jw.sHi : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
            ((jw.sHi : ℝ) / (seedB : ℝ)) ^ 2 := by push_cast; ring
        rw [hid2] at hd2
        calc (1 : ℝ) = (seedB : ℝ) / (seedB : ℝ) := (div_self (ne_of_gt hBR)).symm
          _ ≤ ((edivLo (wLo * edivLo (jw.sHi * jw.sHi) seedB) seedB : Int) : ℝ) / (seedB : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hws_hi) (le_of_lt hBR)
          _ ≤ ((wLo : ℝ) / (seedB : ℝ)) * (((edivLo (jw.sHi * jw.sHi) seedB : Int) : ℝ) / (seedB : ℝ)) := hd1
          _ ≤ tfW t * ((jw.sHi : ℝ) / (seedB : ℝ)) ^ 2 :=
              mul_le_mul hw_b.1 hd2 (div_nonneg (by exact_mod_cast hsq0) (le_of_lt hBR)) (le_of_lt hW_pos)
      rw [← hWs2] at h1
      have hsq : s ^ 2 ≤ ((jw.sHi : ℝ) / (seedB : ℝ)) ^ 2 :=
        le_of_mul_le_mul_left h1 hW_pos
      have hsHi_nn : 0 ≤ (jw.sHi : ℝ) / (seedB : ℝ) :=
        div_nonneg (by exact_mod_cast hsHi_nn_int) (le_of_lt hBR)
      nlinarith [sq_nonneg ((jw.sHi : ℝ) / (seedB : ℝ) - s)]
  -- `qS1Sq` bounds via `tfExp16SBounds_spec`:
  have hexp_lo : (zLo : ℝ) / (100 * (tfTDen : ℝ)) ≤ 2 * t - 2 * tfIsig t := by
    have : (zLo : ℝ) / (100 * (tfTDen : ℝ)) =
        2 * ((tp : ℝ) / (tfTDen : ℝ)) - 2 * (((seg.is100HiIn + 200 : Int) : ℝ) / (100 * (tfTDen : ℝ))) := by
      dsimp [zLo]; push_cast; field_simp [ne_of_gt hTD]; ring
    rw [this]; linarith
  have hexp_hi : 2 * t - 2 * tfIsig t ≤ (zHi : ℝ) / (100 * (tfTDen : ℝ)) := by
    have : (zHi : ℝ) / (100 * (tfTDen : ℝ)) =
        2 * ((t0 : ℝ) / (tfTDen : ℝ)) - 2 * ((seg.is100LoIn : ℝ) / (100 * (tfTDen : ℝ))) := by
      dsimp [zHi]; push_cast; field_simp [ne_of_gt hTD]; ring
    rw [this]; linarith
  have hqS_spec := tfExp16SBounds_spec hzLo_abs hzHi_abs hexp_lo hexp_hi hqLoS_pos
  rw [eq_q] at hqS_spec
  dsimp only at hqS_spec
  have hqS1_eq : Q * (tfS1 t) ^ 2 = (142884 / 15625 : ℝ) * Real.exp (2 * t - 2 * tfIsig t) := by
    have h1 := tfQS1Sq_eq_mul_tfS1_sq t
    unfold tfQS1Sq at h1
    calc Q * (tfS1 t) ^ 2 = (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (tfS1 t) ^ 2 := by dsimp [Q]; ring
      _ = (142884 / 15625 : ℝ) * Real.exp (2 * t - 2 * tfIsig t) := h1
  set qLo := edivLo (qLoS * seedB) seedS
  set qHi := edivHi (qHiS * seedB) seedS
  have hq_b : (qLo : ℝ) / (seedB : ℝ) ≤ Q * (tfS1 t) ^ 2 ∧
      Q * (tfS1 t) ^ 2 ≤ (qHi : ℝ) / (seedB : ℝ) := by
    rw [hqS1_eq]
    have h1 := div_le_div_of_nonneg_right (edivLo_le_div (qLoS * seedB) seedS (by decide)) (le_of_lt hBR)
    have h2 := div_le_div_of_nonneg_right (div_le_edivHi (qHiS * seedB) seedS (by decide)) (le_of_lt hBR)
    have r1 : (((qLoS * seedB : Int) : ℝ) / (seedS : ℝ)) / (seedB : ℝ) = (qLoS : ℝ) / (seedS : ℝ) := by
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR]
    have r2 : (((qHiS * seedB : Int) : ℝ) / (seedS : ℝ)) / (seedB : ℝ) = (qHiS : ℝ) / (seedS : ℝ) := by
      push_cast; field_simp [ne_of_gt hBR, ne_of_gt hSR]
    rw [r1] at h1; rw [r2] at h2
    exact ⟨h1.trans hqS_spec.1, hqS_spec.2.trans h2⟩
  have hsT := ivMulB_spec hs_b.1 hs_b.2 ht_b.1 ht_b.2
  have ht2_raw := ivMulB_spec ht_b.1 ht_b.2 ht_b.1 ht_b.2
  have ht2_lo : (((max 0 (ivMulB tLo tHi tLo tHi).1 : Int)) : ℝ) / (seedB : ℝ) ≤ (tfT t) ^ 2 := by
    rw [Int.cast_max, Int.cast_zero]
    rcases max_cases (0 : ℝ) (((ivMulB tLo tHi tLo tHi).1 : Int) : ℝ) with h | h
    · rw [h.1, zero_div]; exact sq_nonneg _
    · rw [h.1]; simpa only [sq] using ht2_raw.1
  have ht2_hi : (tfT t) ^ 2 ≤ (((ivMulB tLo tHi tLo tHi).2 : Int) : ℝ) / (seedB : ℝ) := by
    simpa only [sq] using ht2_raw.2
  have hrho_nn : 0 ≤ tfRho t := le_trans (by norm_num) (tfRho_bounds t).1
  have hrho_sq : (tfRho t) ^ 2 =
      (tfT t) ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - tfSigma t - 3 * s * tfT t) := by
    simpa [s, seedDiscRRaw] using tfRho_sq t
  have hdW_eq : deriv tfW t = (1 - tfW t) + (1 / 4 : ℝ) * (Q * (tfS1 t) ^ 2) * tfPi t *
      ((2 * tfSigma t - 3 + 6 * s * tfT t) * tfPi t - 4 * (tfT t) ^ 2) := by
    rw [(hasDerivAt_tfW t).deriv]
    have : tfQS1Sq t = Q * (tfS1 t) ^ 2 := by
      calc tfQS1Sq t = (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (tfS1 t) ^ 2 :=
            (tfQS1Sq_eq_mul_tfS1_sq t).symm
        _ = Q * (tfS1 t) ^ 2 := by dsimp [Q]; ring
    rw [this]
  rw [hdW_eq]
  exact checkJumpStepsAux_sound ⟨hal_spec.1, hal_spec.2.1⟩ ⟨hal_spec.2.2.1, hal_spec.2.2.2⟩
    hw_b hs_b hpi_b ht_b hq_b hsT ⟨ht2_lo, ht2_hi⟩ hrho_nn hrho_sq hz
    jw.steps (min prevSig100 seg.sig100) (max prevSig100 seg.sig100)
    hsteps_ne (le_trans (min_le_left _ _) (le_max_left _ _)) hsig_lo hsig_hi hchk.2

private lemma shifted_poly_pad_bounds {u val : ℝ} {uC0 uDen padB : Int} (pS : List Int)
    (huDen : 0 < uDen)
    (hu_lo : ((uC0 - 1 : Int) : ℝ) / (uDen : ℝ) ≤ u)
    (hu_hi : u ≤ ((uC0 + 1 : Int) : ℝ) / (uDen : ℝ))
    (herr : |val - evalIntPoly pS u / (seedS : ℝ)| ≤ (padB : ℝ) / (seedB : ℝ)) :
    let (pu, upow) := polyShiftHorner pS uC0 uDen
    ((fastPolyLoB 1 upow pu - padB : Int) : ℝ) / (seedB : ℝ) ≤ val ∧
    val ≤ ((-(fastPolyLoB 1 upow (polyScale (-1) pu)) + padB : Int) : ℝ) / (seedB : ℝ) := by
  dsimp only
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have huDenR : (0 : ℝ) < (uDen : ℝ) := by exact_mod_cast huDen
  set ξ : ℝ := u * (uDen : ℝ) - (uC0 : ℝ)
  have hξ : ξ ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [ξ]
    have h1 := (div_le_iff₀ huDenR).mp hu_lo
    have h2 := (le_div_iff₀ huDenR).mp hu_hi
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hu_eq : u = ((uC0 : ℝ) + ξ) / (uDen : ℝ) := by
    dsimp [ξ]; field_simp [ne_of_gt huDenR]; ring
  obtain ⟨hupow, hshift⟩ := polyShiftHorner_spec pS uC0 uDen huDen ξ
  set pu := (polyShiftHorner pS uC0 uDen).1
  set upow := (polyShiftHorner pS uC0 uDen).2
  have hupowR : (0 : ℝ) < (upow : ℝ) := by exact_mod_cast hupow
  have hid : evalIntPoly pS u / (seedS : ℝ) =
      evalIntPoly pu ξ / (((seedS : ℝ) ^ (1 : Nat)) * (upow : ℝ)) := by
    rw [hu_eq, hshift]; simp [div_div, mul_comm (upow : ℝ) (seedS : ℝ)]
  have hlo := fastPolyLoB_spec hξ 1 upow hupow pu
  have hhi_neg := fastPolyLoB_spec hξ 1 upow hupow (polyScale (-1) pu)
  rw [← hid] at hlo
  have hneg_id : evalIntPoly (polyScale (-1) pu) ξ / (((seedS : ℝ) ^ (1 : Nat)) * (upow : ℝ)) =
      -(evalIntPoly pS u / (seedS : ℝ)) := by
    rw [evalIntPoly_polyScale, hid]; push_cast; ring
  rw [hneg_id] at hhi_neg
  have rl : ((fastPolyLoB 1 upow pu - padB : Int) : ℝ) / (seedB : ℝ) =
      ((fastPolyLoB 1 upow pu : Int) : ℝ) / (seedB : ℝ) - (padB : ℝ) / (seedB : ℝ) := by
    push_cast; rw [sub_div]
  have rh : ((-(fastPolyLoB 1 upow (polyScale (-1) pu)) + padB : Int) : ℝ) / (seedB : ℝ) =
      -(((fastPolyLoB 1 upow (polyScale (-1) pu) : Int) : ℝ) / (seedB : ℝ)) + (padB : ℝ) / (seedB : ℝ) := by
    push_cast; field_simp [ne_of_gt hBR]
  rw [rl, rh]
  exact ⟨by linarith [(abs_le.mp herr).1], by linarith [(abs_le.mp herr).2]⟩

private lemma checkSegUTreeWithE64_sound {seg : TfSeg} {e64Lo e64Hi : Int}
    (ht0_le_t1 : seg.t0Ns ≤ seg.t1Ns)
    (he64_pos : 0 < e64Lo)
    (he64_lo : (e64Lo : ℝ) / (seedS : ℝ) ≤ Real.exp (2 * ((seg.t0Ns : ℝ) / (tfTDen : ℝ))))
    (he64_hi : Real.exp (2 * ((seg.t0Ns : ℝ) / (tfTDen : ℝ))) ≤ (e64Hi : ℝ) / (seedS : ℝ))
    {t z : ℝ} (henc : TfSegEncloses seg t) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let t0 : ℝ := (seg.t0Ns : ℝ) / (tfTDen : ℝ)
    let t1 : ℝ := (seg.t1Ns : ℝ) / (tfTDen : ℝ)
    let dtR : ℝ := ((seg.t1Ns - seg.t0Ns : Int) : ℝ) / (tfTDen : ℝ)
    let u : ℝ := (2 * t - (t0 + t1)) / dtR
    let Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
    ∀ (ut : SegUTree) (uC0 uDen : Int),
      0 < uDen →
      ((uC0 - 1 : Int) : ℝ) / (uDen : ℝ) ≤ u → u ≤ ((uC0 + 1 : Int) : ℝ) / (uDen : ℝ) →
      checkSegUTreeWithE64 seg e64Lo e64Hi uC0 uDen ut = true →
      BarrierPointValid
        (tfW t) (deriv tfW t) ((Real.sqrt (tfW t))⁻¹) (tfPi t) (tfT t) (tfRho t)
        (tfSigma t) (Q * (tfS1 t) ^ 2) Q z := by
  dsimp only
  intro ut
  induction ut with
  | split l r ihl ihr =>
    intro uC0 uDen huDen hu_lo hu_hi hchk
    simp only [checkSegUTreeWithE64, Bool.and_eq_true] at hchk
    have huDenR : (0 : ℝ) < (uDen : ℝ) := by exact_mod_cast huDen
    set u : ℝ := (2 * t - ((seg.t0Ns : ℝ) / (tfTDen : ℝ) + (seg.t1Ns : ℝ) / (tfTDen : ℝ))) /
      (((seg.t1Ns - seg.t0Ns : Int) : ℝ) / (tfTDen : ℝ))
    rcases le_total u ((uC0 : ℝ) / (uDen : ℝ)) with hleft | hright
    · apply ihl (2 * uC0 - 1) (2 * uDen) (by omega) _ _ hchk.1
      · have : (((2 * uC0 - 1 - 1 : Int)) : ℝ) / (((2 * uDen : Int)) : ℝ) =
            ((uC0 - 1 : Int) : ℝ) / (uDen : ℝ) := by push_cast; field_simp [ne_of_gt huDenR]; ring
        rw [this]; exact hu_lo
      · have : (((2 * uC0 - 1 + 1 : Int)) : ℝ) / (((2 * uDen : Int)) : ℝ) =
            (uC0 : ℝ) / (uDen : ℝ) := by push_cast; field_simp [ne_of_gt huDenR]; ring
        rw [this]; exact hleft
    · apply ihr (2 * uC0 + 1) (2 * uDen) (by omega) _ _ hchk.2
      · have : (((2 * uC0 + 1 - 1 : Int)) : ℝ) / (((2 * uDen : Int)) : ℝ) =
            (uC0 : ℝ) / (uDen : ℝ) := by push_cast; field_simp [ne_of_gt huDenR]; ring
        rw [this]; exact hright
      · have : (((2 * uC0 + 1 + 1 : Int)) : ℝ) / (((2 * uDen : Int)) : ℝ) =
            ((uC0 + 1 : Int) : ℝ) / (uDen : ℝ) := by push_cast; field_simp [ne_of_gt huDenR]; ring
        rw [this]; exact hu_hi
  | box zt =>
    intro uC0 uDen huDen hu_lo hu_hi hchk
    simp only [checkSegUTreeWithE64, Bool.and_eq_true] at hchk
    rcases of_decide_eq_true hchk.1 with ⟨hdx0, hdx_le, hdx1⟩
    refine checkBarrierBox_sound hchk.2 ?_ hz
    have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
    have hTD : (0 : ℝ) < (tfTDen : ℝ) := tfTDen_pos
    have huDenR : (0 : ℝ) < (uDen : ℝ) := by exact_mod_cast huDen
    rcases henc with ⟨_, ht0_le_t, ht_le_t1, _, hsig_eq, _, _, hw_err, hpi_err, ht_err,
      hs_err, hrho_err, hq_nn, hq_err⟩
    set t0 : ℝ := (seg.t0Ns : ℝ) / (tfTDen : ℝ)
    set t1 : ℝ := (seg.t1Ns : ℝ) / (tfTDen : ℝ)
    set dt : Int := seg.t1Ns - seg.t0Ns
    set dtR : ℝ := (dt : ℝ) / (tfTDen : ℝ)
    set u : ℝ := (2 * t - (t0 + t1)) / dtR
    have hdt_nn : (0 : ℝ) ≤ (dt : ℝ) := by exact_mod_cast (by dsimp [dt]; omega : 0 ≤ dt)
    have h2t_sub : 2 * (t - t0) = dtR * (u + 1) := by
      rcases eq_or_lt_of_le ht0_le_t1 with heq | hlt
      · have ht01 : t0 = t1 := by dsimp [t0, t1]; rw [heq]
        have htt0 : t = t0 := by linarith
        have hdt0 : dtR = 0 := by dsimp [dtR, dt]; rw [heq]; simp
        rw [htt0, hdt0]; ring
      · have hdtR_pos : 0 < dtR :=
          div_pos (by exact_mod_cast (by dsimp [dt]; omega : 0 < dt)) hTD
        dsimp [u]
        have : dtR * ((2 * t - (t0 + t1)) / dtR + 1) = (2 * t - (t0 + t1)) + dtR := by
          field_simp [ne_of_gt hdtR_pos]
        rw [this]
        dsimp [dtR, dt, t0, t1]; push_cast; field_simp [ne_of_gt hTD]; ring
    set dxLoNs := edivLo (dt * (uC0 - 1 + uDen)) uDen
    set dxHiNs := edivHi (dt * (uC0 + 1 + uDen)) uDen
    have hdx_lo_t : (dxLoNs : ℝ) / (tfTDen : ℝ) ≤ 2 * (t - t0) := by
      rw [h2t_sub]
      have h1 := div_le_div_of_nonneg_right (edivLo_le_div (dt * (uC0 - 1 + uDen)) uDen huDen) (le_of_lt hTD)
      have h2 : (((dt * (uC0 - 1 + uDen) : Int) : ℝ) / (uDen : ℝ)) / (tfTDen : ℝ) =
          dtR * (((uC0 - 1 : Int) : ℝ) / (uDen : ℝ) + 1) := by
        dsimp [dtR]; push_cast; field_simp [ne_of_gt huDenR, ne_of_gt hTD]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hdt_nn (le_of_lt hTD)))
    have hdx_hi_t : 2 * (t - t0) ≤ (dxHiNs : ℝ) / (tfTDen : ℝ) := by
      rw [h2t_sub]
      have h1 := div_le_div_of_nonneg_right (div_le_edivHi (dt * (uC0 + 1 + uDen)) uDen huDen) (le_of_lt hTD)
      have h2 : (((dt * (uC0 + 1 + uDen) : Int) : ℝ) / (uDen : ℝ)) / (tfTDen : ℝ) =
          dtR * (((uC0 + 1 : Int) : ℝ) / (uDen : ℝ) + 1) := by
        dsimp [dtR]; push_cast; field_simp [ne_of_gt huDenR, ne_of_gt hTD]
      rw [h2] at h1
      exact (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hdt_nn (le_of_lt hTD))).trans h1
    have hal_b := alphaFromE64AndDx_spec he64_pos he64_lo he64_hi hdx0 hdx_le hdx1 hdx_lo_t hdx_hi_t
    set Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
    have hqS1_eq : Q * (tfS1 t) ^ 2 = tfQS1Sq t := by
      calc Q * (tfS1 t) ^ 2 = (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (tfS1 t) ^ 2 := by dsimp [Q]; ring
        _ = tfQS1Sq t := tfQS1Sq_eq_mul_tfS1_sq t
    have hw_b := shifted_poly_pad_bounds seg.pW huDen hu_lo hu_hi hw_err
    have hpi_b := shifted_poly_pad_bounds seg.pPi huDen hu_lo hu_hi hpi_err
    have ht_b := shifted_poly_pad_bounds seg.pT huDen hu_lo hu_hi ht_err
    have hs_b := shifted_poly_pad_bounds seg.ps huDen hu_lo hu_hi hs_err
    have hrho_b := shifted_poly_pad_bounds seg.prho huDen hu_lo hu_hi
      (by simpa only [tfRho] using hrho_err)
    have hq_b_raw := shifted_poly_pad_bounds seg.pq huDen hu_lo hu_hi hq_err
    unfold BarrierBoxContains segSubBox
    dsimp only at hal_b ⊢
    rcases eq_al : alphaFromE64AndDx e64Lo e64Hi dxLoNs dxHiNs with ⟨al1Lo, al1Hi, al2Lo, al2Hi⟩
    rw [eq_al] at hal_b
    dsimp only at hal_b ⊢
    have hsig_lo : ((edivLo (seg.sig100 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) ≤ tfSigma t := by
      rw [hsig_eq]
      have h1 := div_le_div_of_nonneg_right (edivLo_le_div (seg.sig100 * seedB) 100 (by decide)) (le_of_lt hBR)
      have h2 : (((seg.sig100 * seedB : Int) : ℝ) / ((100 : Int) : ℝ)) / (seedB : ℝ) =
          (seg.sig100 : ℝ) / 100 := by push_cast; field_simp [ne_of_gt hBR]
      rwa [h2] at h1
    have hsig_hi : tfSigma t ≤ ((edivHi (seg.sig100 * seedB) 100 : Int) : ℝ) / (seedB : ℝ) := by
      rw [hsig_eq]
      have h1 := div_le_div_of_nonneg_right (div_le_edivHi (seg.sig100 * seedB) 100 (by decide)) (le_of_lt hBR)
      have h2 : (((seg.sig100 * seedB : Int) : ℝ) / ((100 : Int) : ℝ)) / (seedB : ℝ) =
          (seg.sig100 : ℝ) / 100 := by push_cast; field_simp [ne_of_gt hBR]
      rwa [h2] at h1
    set qLoRaw := fastPolyLoB 1 (polyShiftHorner seg.pq uC0 uDen).2
      (polyShiftHorner seg.pq uC0 uDen).1 - seg.dqBCert
    have hq_lo : ((max 0 qLoRaw : Int) : ℝ) / (seedB : ℝ) ≤ Q * (tfS1 t) ^ 2 := by
      rw [hqS1_eq, Int.cast_max, Int.cast_zero]
      rcases max_cases (0 : ℝ) (qLoRaw : ℝ) with h | h
      · rw [h.1, zero_div]; exact hq_nn
      · rw [h.1]; exact hq_b_raw.1
    have hq_hi : Q * (tfS1 t) ^ 2 ≤
        ((-(fastPolyLoB 1 (polyShiftHorner seg.pq uC0 uDen).2
          (polyScale (-1) (polyShiftHorner seg.pq uC0 uDen).1)) + seg.dqBCert : Int) : ℝ) / (seedB : ℝ) := by
      rw [hqS1_eq]; exact hq_b_raw.2
    have hdW_b := dWBoundsFromBox_spec hw_b.1 hw_b.2 hs_b.1 hs_b.2 hpi_b.1 hpi_b.2
      ht_b.1 ht_b.2 hsig_lo hsig_hi hq_lo hq_hi
    have hdW_eq : deriv tfW t = (1 - tfW t) + (1 / 4 : ℝ) * (Q * (tfS1 t) ^ 2) * tfPi t *
        ((2 * tfSigma t - 3 + 6 * (Real.sqrt (tfW t))⁻¹ * tfT t) * tfPi t - 4 * (tfT t) ^ 2) := by
      rw [(hasDerivAt_tfW t).deriv, hqS1_eq]
    rw [← hdW_eq] at hdW_b
    exact ⟨hal_b.1, hal_b.2.1, hal_b.2.2.1, hal_b.2.2.2, hw_b.1, hw_b.2, hdW_b.1, hdW_b.2,
      hs_b.1, hs_b.2, hpi_b.1, hpi_b.2, ht_b.1, ht_b.2, hrho_b.1, hrho_b.2,
      hsig_lo, hsig_hi, hq_lo, hq_hi⟩

private lemma checkOneSegBarrier_sound {seg : TfSeg} {ut : SegUTree} {t z : ℝ}
    (hchk : checkOneSegBarrier seg ut = true)
    (henc : TfSegEncloses seg t)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
    BarrierPointValid
      (tfW t) (deriv tfW t) ((Real.sqrt (tfW t))⁻¹) (tfPi t) (tfT t) (tfRho t)
      (tfSigma t) (Q * (tfS1 t) ^ 2) Q z := by
  unfold checkOneSegBarrier at hchk
  rcases eq_e : tfExp64SBounds seg.t0Ns with ⟨e64Lo, e64Hi⟩
  rw [eq_e] at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases of_decide_eq_true hchk.1 with ⟨ht0_nn, ht0_le_t1, ht1_le, he64_pos⟩
  have he64_pos' : 0 < (tfExp64SBounds seg.t0Ns).1 := by rw [eq_e]; exact he64_pos
  have he_spec := tfExp64SBounds_spec ht0_nn (le_trans ht0_le_t1 ht1_le) he64_pos'
  rw [eq_e] at he_spec
  dsimp only at he_spec
  have h2t0 : 2 * ((seg.t0Ns : ℝ) / (tfTDen : ℝ)) = 2 * (seg.t0Ns : ℝ) / (tfTDen : ℝ) := by ring
  rw [← h2t0] at he_spec
  have hu_mem : (2 * t - ((seg.t0Ns : ℝ) / (tfTDen : ℝ) + (seg.t1Ns : ℝ) / (tfTDen : ℝ))) /
      (((seg.t1Ns - seg.t0Ns : Int) : ℝ) / (tfTDen : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 :=
    henc.2.2.2.1
  exact checkSegUTreeWithE64_sound ht0_le_t1 he64_pos he_spec.1 he_spec.2 henc hz
    ut 0 1 (by decide) (by simpa using hu_mem.1) (by simpa using hu_mem.2) hchk.2

private lemma checkChunkBarriers_sound :
    ∀ (segs : List TfSeg) (uts : List SegUTree) (jws : List JumpWitness)
      (prevSig outSig tStartNs tEndNs : Int),
      TfListCovers prevSig tStartNs tEndNs segs →
      checkChunkBarriers prevSig segs uts jws = some outSig →
      ∀ {t z : ℝ}, (tStartNs : ℝ) / (tfTDen : ℝ) < t → t ≤ (tEndNs : ℝ) / (tfTDen : ℝ) →
        z ∈ Set.Icc (0 : ℝ) 1 →
        let Q : ℝ := (441 / 100 : ℝ) * Real.exp (2 * t)
        BarrierPointValid
          (tfW t) (deriv tfW t) ((Real.sqrt (tfW t))⁻¹) (tfPi t) (tfT t) (tfRho t)
          (tfSigma t) (Q * (tfS1 t) ^ 2) Q z := by
  intro segs
  induction segs with
  | nil =>
    intro uts jws prevSig outSig tStartNs tEndNs hcov _ t z ht_lo ht_hi _
    simp only [TfListCovers] at hcov
    rw [hcov] at ht_lo
    exact absurd (lt_of_lt_of_le ht_lo ht_hi) (lt_irrefl _)
  | cons seg srest ih =>
    intro uts jws prevSig outSig tStartNs tEndNs hcov hchk t z ht_lo ht_hi hz
    rcases hcov with ⟨rfl, _, _, hjump_or, hseg_enc, hrest_cov⟩
    cases uts with
    | nil => simp [checkChunkBarriers] at hchk
    | cons ut urest =>
      by_cases hj : seg.hasJump = true
      · cases jws with
        | nil => simp [checkChunkBarriers, hj] at hchk
        | cons jw jrest =>
          simp only [checkChunkBarriers, hj, ↓reduceIte] at hchk
          cases hboth : (checkOneJumpBarrier prevSig seg jw && checkOneSegBarrier seg ut)
          · simp [hboth] at hchk
          · simp only [hboth, ↓reduceIte] at hchk
            rcases Bool.and_eq_true_iff.mp hboth with ⟨hjw_ok, hseg_ok⟩
            rcases le_or_gt t ((seg.t1Ns : ℝ) / (tfTDen : ℝ)) with ht_le1 | ht_gt1
            · rcases le_or_gt t ((seg.t0Ns : ℝ) / (tfTDen : ℝ)) with ht_le0 | ht_gt0
              · rcases hjump_or with ⟨_, hje⟩ | ⟨hnj, _⟩
                · exact checkOneJumpBarrier_sound hjw_ok (hje t ⟨le_of_lt ht_lo, ht_le0⟩) hz
                · rw [hj] at hnj; cases hnj
              · exact checkOneSegBarrier_sound hseg_ok (hseg_enc t ⟨le_of_lt ht_gt0, ht_le1⟩) hz
            · exact ih urest jrest seg.sig100 outSig seg.t1Ns tEndNs hrest_cov hchk ht_gt1 ht_hi hz
      · have hnj : seg.hasJump = false := Bool.eq_false_iff.mpr hj
        simp only [checkChunkBarriers, hnj, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hseg_ok : checkOneSegBarrier seg ut
        · simp [hseg_ok] at hchk
        · simp only [hseg_ok, ↓reduceIte] at hchk
          rcases hjump_or with ⟨hj', _⟩ | ⟨_, ht0_eq⟩
          · rw [hnj] at hj'; cases hj'
          · rcases le_or_gt t ((seg.t1Ns : ℝ) / (tfTDen : ℝ)) with ht_le1 | ht_gt1
            · rw [← ht0_eq] at ht_lo
              exact checkOneSegBarrier_sound hseg_ok (hseg_enc t ⟨le_of_lt ht_lo, ht_le1⟩) hz
            · exact ih urest jws seg.sig100 outSig seg.t1Ns tEndNs hrest_cov hchk ht_gt1 ht_hi hz

/-- Master global point validity theorem across all `Q ∈ (0, ∞)` and `z ∈ [0, 1]`. -/
private theorem tf_barrier_point_valid_all {Q z : ℝ} (hQ : 0 < Q) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let t : ℝ := (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))
    BarrierPointValid
      (tfW t) (deriv tfW t) ((Real.sqrt (tfW t))⁻¹) (tfPi t) (tfT t) (tfRho t)
      (tfSigma t) (Q * (tfS1 t) ^ 2) Q z := by
  dsimp only
  set t : ℝ := (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))
  rcases le_or_gt Q (441 / 100 : ℝ) with hQ_core | hQ_ext
  · have ht_np : t ≤ 0 := by
      dsimp [t]
      have hlog : Real.log (Q / (441 / 100 : ℝ)) ≤ 0 :=
        Real.log_nonpos (le_of_lt (div_pos hQ (by norm_num)))
          ((div_le_one (by norm_num)).mpr hQ_core)
      linarith
    obtain ⟨hsig, hs1, hW, hPi, hT, hRho⟩ := tf_eq_kasner_of_nonpos ht_np
    have hdW : deriv tfW t = 0 := by
      rw [(hasDerivAt_tfW t).deriv, hW, hsig, hPi, hT, Real.sqrt_one, inv_one]
      ring
    have hqS1 : Q * (tfS1 t) ^ 2 = (1296 / 625 : ℝ) * Q := by rw [hs1]; ring
    rw [hW, hdW, Real.sqrt_one, inv_one, hPi, hT, hRho, hsig, hqS1]
    exact checkCoreQTree_sound tfCoreQTree 0 441 100 (by decide) (by decide) (by decide)
      checkCoreBarrier_eq_true (by simpa using le_of_lt hQ) (by norm_num at hQ_core ⊢; exact hQ_core) hz
  · have ht_pos : 0 < t := by
      dsimp [t]
      have hgt1 : 1 < Q / (441 / 100 : ℝ) := (one_lt_div (by norm_num)).mpr hQ_ext
      have hlog : 0 < Real.log (Q / (441 / 100 : ℝ)) := Real.log_pos hgt1
      linarith
    rcases le_or_gt t (10 : ℝ) with ht_mid | ht_tail
    · have hQ_eq : Q = (441 / 100 : ℝ) * Real.exp (2 * t) := by
        have h2t : 2 * t = Real.log (Q / (441 / 100 : ℝ)) := by dsimp [t]; ring
        rw [h2t, Real.exp_log (div_pos hQ (by norm_num))]; ring
      have ht_lo : ((0 : Int) : ℝ) / (tfTDen : ℝ) < t := by simpa using ht_pos
      have ht_hi : t ≤ (((10 * tfTDen : Int)) : ℝ) / (tfTDen : ℝ) := by
        have : (((10 * tfTDen : Int)) : ℝ) / (tfTDen : ℝ) = 10 := by
          push_cast; field_simp [ne_of_gt tfTDen_pos]
        rwa [this]
      have hv := checkChunkBarriers_sound allTfSegs allTfOdeUTrees tfJumpWitnesses
        0 152 0 (10 * tfTDen) allTfSegs_covers checkAllChunkBarriers_eq_some ht_lo ht_hi hz
      dsimp only at hv
      rwa [← hQ_eq] at hv
    · exact tailBarrierBox_sound (le_of_lt ht_tail) hQ hz

/-! ### 4. Global punctured-domain rational barrier `tfBarrierFn` and absence of trapped surfaces -/

def tfQFn (y : Vec3) : ℝ :=
  (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2

def tfZFn (y : Vec3) : ℝ :=
  (y 2) ^ 2 / tfQFn y

/-- Globally continuous punctured-domain (`ℝ³ \ {0}`) rational level-set barrier
$$\Phi(y) = \|y\|^2 \bigl(A(z) + \alpha_1(\|y\|^2) B(z) + \alpha_2(\|y\|^2) D(z)\bigr), \qquad
  z = \frac{y_2^2}{\|y\|^2}.$$ -/
def tfBarrierFn (y : Vec3) : ℝ :=
  let Q : ℝ := tfQFn y
  let z : ℝ := tfZFn y
  Q * (tfA z + tfAlpha1 Q * tfB z + tfAlpha2 Q * tfD z)

private lemma tfQFn_eq_norm_sq (y : Vec3) : tfQFn y = ‖y‖ ^ 2 :=
  (norm_sq_eq_sum_fin3 y).symm

private lemma tfQFn_pos {y : Vec3} (hy : y ≠ 0) : 0 < tfQFn y := by
  rw [tfQFn_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hy)

private lemma tfZFn_mem_Icc {y : Vec3} (hy : y ≠ 0) : tfZFn y ∈ Set.Icc (0 : ℝ) 1 := by
  have hQ : 0 < tfQFn y := tfQFn_pos hy
  unfold tfZFn
  refine ⟨div_nonneg (sq_nonneg _) (le_of_lt hQ), (div_le_one hQ).mpr ?_⟩
  unfold tfQFn
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

private lemma tfAlpha1_mem_Icc {Q : ℝ} (hQ : 0 ≤ Q) : tfAlpha1 Q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tfAlpha1
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma tfAlpha2_mem_Icc {Q : ℝ} (hQ : 0 ≤ Q) : tfAlpha2 Q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tfAlpha2
  exact ⟨div_nonneg hQ (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma tf_angular_factor_bounds {z α1 α2 : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hα1 : α1 ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : α2 ∈ Set.Icc (0 : ℝ) 1) :
    (149 / 1000 : ℝ) ≤ tfA z + α1 * tfB z + α2 * tfD z ∧
    tfA z + α1 * tfB z + α2 * tfD z ≤ 2 := by
  set u : ℝ := 1 - z
  have hu : 0 ≤ u := by dsimp [u]; linarith [hz.2]
  have hz0 : 0 ≤ z := hz.1
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hzu3 : 0 ≤ z * u ^ 3 := by positivity
  have hz2u2 : 0 ≤ z ^ 2 * u ^ 2 := by positivity
  have hz3u : 0 ≤ z ^ 3 * u := by positivity
  have hz4 : 0 ≤ z ^ 4 := by positivity
  have hsum1 : u ^ 4 + 4 * (z * u ^ 3) + 6 * (z ^ 2 * u ^ 2) + 4 * (z ^ 3 * u) + z ^ 4 = 1 := by
    calc u ^ 4 + 4 * (z * u ^ 3) + 6 * (z ^ 2 * u ^ 2) + 4 * (z ^ 3 * u) + z ^ 4
        = (u + z) ^ 4 := by ring
      _ = 1 := by dsimp [u]; ring
  set P00 : ℝ := tfA z
  set P10 : ℝ := tfA z + tfB z
  set P01 : ℝ := tfA z + tfD z
  set P11 : ℝ := tfA z + tfB z + tfD z
  have hb00 : 12000 * P00 =
      12000 * u ^ 4 + 42084 * (z * u ^ 3) + 46500 * (z ^ 2 * u ^ 2) +
        17184 * (z ^ 3 * u) + 2064 * z ^ 4 := by
    dsimp [P00, u, tfA, tfPolyA, evalIntPoly]; norm_num; ring
  have hb10 : 12000 * P10 =
      12000 * u ^ 4 + 30816 * (z * u ^ 3) + 29532 * (z ^ 2 * u ^ 2) +
        12168 * (z ^ 3 * u) + 1788 * z ^ 4 := by
    dsimp [P10, u, tfA, tfB, tfPolyA, tfPolyB, evalIntPoly]; norm_num; ring
  have hb01 : 12000 * P01 =
      12000 * u ^ 4 + 54492 * (z * u ^ 3) + 87660 * (z ^ 2 * u ^ 2) +
        41832 * (z ^ 3 * u) + 7536 * z ^ 4 := by
    dsimp [P01, u, tfA, tfD, tfPolyA, tfPolyD, evalIntPoly]; norm_num; ring
  have hb11 : 12000 * P11 =
      12000 * u ^ 4 + 43224 * (z * u ^ 3) + 70692 * (z ^ 2 * u ^ 2) +
        36816 * (z ^ 3 * u) + 7260 * z ^ 4 := by
    dsimp [P11, u, tfA, tfB, tfD, tfPolyA, tfPolyB, tfPolyD, evalIntPoly]; norm_num; ring
  have hP00 : (149 / 1000 : ℝ) ≤ P00 ∧ P00 ≤ 2 := ⟨by linarith, by linarith⟩
  have hP10 : (149 / 1000 : ℝ) ≤ P10 ∧ P10 ≤ 2 := ⟨by linarith, by linarith⟩
  have hP01 : (149 / 1000 : ℝ) ≤ P01 ∧ P01 ≤ 2 := ⟨by linarith, by linarith⟩
  have hP11 : (149 / 1000 : ℝ) ≤ P11 ∧ P11 ≤ 2 := ⟨by linarith, by linarith⟩
  set w00 : ℝ := (1 - α1) * (1 - α2)
  set w10 : ℝ := α1 * (1 - α2)
  set w01 : ℝ := (1 - α1) * α2
  set w11 : ℝ := α1 * α2
  have hw00 : 0 ≤ w00 := mul_nonneg (by linarith [hα1.2]) (by linarith [hα2.2])
  have hw10 : 0 ≤ w10 := mul_nonneg hα1.1 (by linarith [hα2.2])
  have hw01 : 0 ≤ w01 := mul_nonneg (by linarith [hα1.2]) hα2.1
  have hw11 : 0 ≤ w11 := mul_nonneg hα1.1 hα2.1
  have hw_sum : w00 + w10 + w01 + w11 = 1 := by dsimp [w00, w10, w01, w11]; ring
  have hconv : tfA z + α1 * tfB z + α2 * tfD z =
      w00 * P00 + w10 * P10 + w01 * P01 + w11 * P11 := by
    dsimp [w00, w10, w01, w11, P00, P10, P01, P11]; ring
  rw [hconv]
  exact ⟨by nlinarith, by nlinarith⟩

lemma tfBarrierFn_zero : tfBarrierFn 0 = 0 := by
  simp [tfBarrierFn, tfQFn]

/-- Global quadratic sandwich `(149 / 1000) ‖y‖² ≤ tfBarrierFn y ≤ 2 ‖y‖²` on `ℝ³`. -/
lemma tfBarrierFn_bounds (y : Vec3) :
    (149 / 1000 : ℝ) * ‖y‖ ^ 2 ≤ tfBarrierFn y ∧ tfBarrierFn y ≤ 2 * ‖y‖ ^ 2 := by
  by_cases hy : y = 0
  · subst hy; simp [tfBarrierFn_zero]
  · have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
    have hP := tf_angular_factor_bounds (tfZFn_mem_Icc hy)
      (tfAlpha1_mem_Icc (le_of_lt hQ_pos)) (tfAlpha2_mem_Icc (le_of_lt hQ_pos))
    unfold tfBarrierFn
    dsimp only
    rw [← tfQFn_eq_norm_sq y]
    exact ⟨by nlinarith [hP.1], by nlinarith [hP.2]⟩

lemma tfBarrierFn_pos {y : Vec3} (hy : y ≠ 0) : 0 < tfBarrierFn y := by
  have h1 : 0 < (149 / 1000 : ℝ) * ‖y‖ ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hy))
  exact lt_of_lt_of_le h1 (tfBarrierFn_bounds y).1

private lemma contDiff_evalIntPoly (k : ℕ∞) (p : List Int) :
    ContDiff ℝ k (evalIntPoly p) := by
  induction p with
  | nil => exact contDiff_const
  | cons c cs ih =>
    change ContDiff ℝ k (fun x : ℝ => (c : ℝ) + x * evalIntPoly cs x)
    exact contDiff_const.add (contDiff_id.mul ih)

private lemma contDiff_tfQFn (k : ℕ∞) : ContDiff ℝ k tfQFn := by
  unfold tfQFn
  exact ((((coordCLM3 0).contDiff.pow 2).add ((coordCLM3 1).contDiff.pow 2)).add
    ((coordCLM3 2).contDiff.pow 2))

private lemma contDiffAt_tfZFn (k : ℕ∞) {y : Vec3} (hy : y ≠ 0) :
    ContDiffAt ℝ k tfZFn y :=
  (((coordCLM3 2).contDiff.pow 2).contDiffAt).div
    (contDiff_tfQFn k).contDiffAt (ne_of_gt (tfQFn_pos hy))

lemma contDiffAt_tfBarrierFn {y : Vec3} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 tfBarrierFn y := by
  unfold tfBarrierFn
  have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
  have hQ_cd : ContDiffAt ℝ 2 tfQFn y := (contDiff_tfQFn 2).contDiffAt
  have hZ_cd : ContDiffAt ℝ 2 tfZFn y := contDiffAt_tfZFn 2 hy
  have hA_cd : ContDiffAt ℝ 2 (fun w => tfA (tfZFn w)) y :=
    (((contDiff_evalIntPoly 2 tfPolyA).div_const 1000).contDiffAt).comp y hZ_cd
  have hB_cd : ContDiffAt ℝ 2 (fun w => tfB (tfZFn w)) y :=
    (((contDiff_evalIntPoly 2 tfPolyB).div_const 1000).contDiffAt).comp y hZ_cd
  have hD_cd : ContDiffAt ℝ 2 (fun w => tfD (tfZFn w)) y :=
    (((contDiff_evalIntPoly 2 tfPolyD).div_const 1000).contDiffAt).comp y hZ_cd
  have hal1_cd : ContDiffAt ℝ 2 (fun w => tfAlpha1 (tfQFn w)) y :=
    (contDiffAt_const.mul hQ_cd).div ((contDiffAt_const.mul hQ_cd).add contDiffAt_const) (by linarith)
  have hal2_cd : ContDiffAt ℝ 2 (fun w => tfAlpha2 (tfQFn w)) y :=
    hQ_cd.div (hQ_cd.add contDiffAt_const) (by linarith)
  exact hQ_cd.mul ((hA_cd.add (hal1_cd.mul hB_cd)).add (hal2_cd.mul hD_cd))

lemma continuous_tfBarrierFn : Continuous tfBarrierFn := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨Real.sqrt (ε / 2), Real.sqrt_pos.mpr (half_pos hε), fun w hw => ?_⟩
    rw [dist_zero_right] at hw
    rw [Real.dist_eq, tfBarrierFn_zero, sub_zero]
    have hnn : 0 ≤ tfBarrierFn w :=
      le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) (tfBarrierFn_bounds w).1
    rw [abs_of_nonneg hnn]
    have hsq : ‖w‖ ^ 2 < ε / 2 := by
      have := sq_lt_sq' (by linarith [norm_nonneg w, Real.sqrt_nonneg (ε / 2)]) hw
      rwa [Real.sq_sqrt (le_of_lt (half_pos hε))] at this
    linarith [(tfBarrierFn_bounds w).2]
  · exact (contDiffAt_tfBarrierFn hy).continuousAt

/-! #### Exact 1st and 2nd Cartesian partial derivatives of `tfBarrierFn` on `ℝ³ \ {0}` -/

private lemma pderiv3_comp_scalar_rb (a : Fin 3) {F : ℝ → ℝ} {F' : ℝ} {u : Vec3 → ℝ} {y : Vec3}
    (hF : HasDerivAt F F' (u y)) (hu : DifferentiableAt ℝ u y) :
    pderiv3 a (fun w => F (u w)) y = F' * pderiv3 a u y := by
  unfold pderiv3
  change fderiv ℝ (F ∘ u) y (basisVec3 a) = _
  rw [(hF.hasFDerivAt.comp y hu.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  simp [mul_comm]

private lemma pderiv3_sub_rb {f₁ f₂ : Vec3 → ℝ} {x : Vec3}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 3) :
    pderiv3 i (fun y => f₁ y - f₂ y) x = pderiv3 i f₁ x - pderiv3 i f₂ x := by
  have hfn : (fun y => f₁ y - f₂ y) = fun y => f₁ y + (-1 : ℝ) * f₂ y := by ext y; ring
  rw [hfn, pderiv3_add h₁ (h₂.const_mul (-1)) i, pderiv3_const_mul h₂ (-1) i]
  ring

private lemma pderiv3_tfQFn (a : Fin 3) (y : Vec3) :
    pderiv3 a tfQFn y = 2 * y a := by
  have hfn : tfQFn = fun w : Vec3 => ‖w‖ ^ 2 - 0 := by
    ext w; rw [sub_zero, tfQFn_eq_norm_sq]
  rw [hfn]
  exact pderiv3_norm_sq_sub a 0 y

private lemma pderiv3_tfZFn (a : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    pderiv3 a tfZFn y =
      (2 * y 2 * (if a = 2 then (1 : ℝ) else 0) - 2 * tfZFn y * y a) / tfQFn y := by
  have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
  have hQ_ne : tfQFn y ≠ 0 := ne_of_gt hQ_pos
  have hd2 : DifferentiableAt ℝ (fun w : Vec3 => w 2) y := (coordCLM3 2).differentiableAt
  have hd_y2 : DifferentiableAt ℝ (fun w : Vec3 => (w 2) ^ 2) y := hd2.pow 2
  have hd_Q : DifferentiableAt ℝ tfQFn y :=
    (contDiff_tfQFn 1).differentiable one_ne_zero y
  have hd_invQ : DifferentiableAt ℝ (fun w : Vec3 => (tfQFn w)⁻¹) y := by
    have hinv : HasDerivAt Inv.inv (-(tfQFn y) ^ 2)⁻¹ (tfQFn y) := by
      simpa using hasDerivAt_inv hQ_ne
    exact hinv.differentiableAt.comp y hd_Q
  have hfn : tfZFn = fun w : Vec3 => (w 2) ^ 2 * (tfQFn w)⁻¹ := by
    ext w; unfold tfZFn; rw [div_eq_mul_inv]
  have hz_val : tfZFn y = (y 2) ^ 2 / tfQFn y := rfl
  rw [hz_val, hfn, pderiv3_mul hd_y2 hd_invQ a]
  have hp_y2 : pderiv3 a (fun w : Vec3 => (w 2) ^ 2) y =
      2 * y 2 * (if a = 2 then (1 : ℝ) else 0) := by
    have hsq : (fun w : Vec3 => (w 2) ^ 2) = fun w => w 2 * w 2 := by ext w; ring
    rw [hsq, pderiv3_mul hd2 hd2 a, pderiv3_coord a 2 y]
    fin_cases a <;> (simp; try ring)
  have hp_invQ : pderiv3 a (fun w : Vec3 => (tfQFn w)⁻¹) y = -(2 * y a) / (tfQFn y) ^ 2 := by
    rw [pderiv3_comp_scalar_rb a (hasDerivAt_inv hQ_ne) hd_Q, pderiv3_tfQFn a y]
    ring
  rw [hp_y2, hp_invQ]
  field_simp [hQ_ne]
  ring

private lemma hasDerivAt_tfA (z : ℝ) : HasDerivAt tfA (tfAp z) z := by
  unfold tfA tfAp tfPolyAp; exact (hasDerivAt_evalIntPoly tfPolyA z).div_const 1000

private lemma hasDerivAt_tfB (z : ℝ) : HasDerivAt tfB (tfBp z) z := by
  unfold tfB tfBp tfPolyBp; exact (hasDerivAt_evalIntPoly tfPolyB z).div_const 1000

private lemma hasDerivAt_tfD (z : ℝ) : HasDerivAt tfD (tfDp z) z := by
  unfold tfD tfDp tfPolyDp; exact (hasDerivAt_evalIntPoly tfPolyD z).div_const 1000

private lemma hasDerivAt_tfAp (z : ℝ) : HasDerivAt tfAp (tfApp z) z := by
  unfold tfAp tfApp tfPolyApp; exact (hasDerivAt_evalIntPoly tfPolyAp z).div_const 1000

private lemma hasDerivAt_tfBp (z : ℝ) : HasDerivAt tfBp (tfBpp z) z := by
  unfold tfBp tfBpp tfPolyBpp; exact (hasDerivAt_evalIntPoly tfPolyBp z).div_const 1000

private lemma hasDerivAt_tfDp (z : ℝ) : HasDerivAt tfDp (tfDpp z) z := by
  unfold tfDp tfDpp tfPolyDpp; exact (hasDerivAt_evalIntPoly tfPolyDp z).div_const 1000

private lemma hasDerivAt_tfAlpha1 {Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt tfAlpha1 ((tfAlpha1 Q * (1 - tfAlpha1 Q)) / Q) Q := by
  unfold tfAlpha1
  have hden : 2 * Q + 9 ≠ 0 := by linarith
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ
  have hnum : HasDerivAt (fun q : ℝ => 2 * q) 2 Q := by
    simpa using (hasDerivAt_id' Q).const_mul 2
  have hden_d : HasDerivAt (fun q : ℝ => 2 * q + 9) 2 Q := by
    simpa using hnum.add_const 9
  refine (hnum.div hden_d hden).congr_deriv ?_
  field_simp [hden, hQ_ne]

private lemma hasDerivAt_tfAlpha2 {Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt tfAlpha2 ((tfAlpha2 Q * (1 - tfAlpha2 Q)) / Q) Q := by
  unfold tfAlpha2
  have hden : Q + 900 ≠ 0 := by linarith
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ
  refine ((hasDerivAt_id' Q).div ((hasDerivAt_id' Q).add_const 900) hden).congr_deriv ?_
  field_simp [hden, hQ_ne]

private lemma hasDerivAt_one_sub_sq_tfAlpha1 {Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt (fun q : ℝ => 1 - (1 - tfAlpha1 q) ^ 2)
      ((2 * tfAlpha1 Q * (1 - tfAlpha1 Q) ^ 2) / Q) Q := by
  have hd1 := (hasDerivAt_tfAlpha1 hQ).const_sub 1
  have hd2 := (hd1.pow 2).const_sub 1
  refine hd2.congr_deriv ?_
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ
  field_simp [hQ_ne]; ring

private lemma hasDerivAt_one_sub_sq_tfAlpha2 {Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt (fun q : ℝ => 1 - (1 - tfAlpha2 q) ^ 2)
      ((2 * tfAlpha2 Q * (1 - tfAlpha2 Q) ^ 2) / Q) Q := by
  have hd1 := (hasDerivAt_tfAlpha2 hQ).const_sub 1
  have hd2 := (hd1.pow 2).const_sub 1
  refine hd2.congr_deriv ?_
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ
  field_simp [hQ_ne]; ring

private lemma pderiv3_tfBarrierFn (b : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    pderiv3 b tfBarrierFn y =
      2 * (tfFQ Q z - z * tfPz Q z) * y b +
      2 * tfPz Q z * y 2 * (if b = 2 then (1 : ℝ) else 0) := by
  dsimp only
  have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
  have hQ_ne : tfQFn y ≠ 0 := ne_of_gt hQ_pos
  have hd_Q : DifferentiableAt ℝ tfQFn y := (contDiff_tfQFn 1).differentiable one_ne_zero y
  have hd_Z : DifferentiableAt ℝ tfZFn y := (contDiffAt_tfZFn 1 hy).differentiableAt one_ne_zero
  have hd_A : DifferentiableAt ℝ (fun w => tfA (tfZFn w)) y :=
    (hasDerivAt_tfA (tfZFn y)).differentiableAt.comp y hd_Z
  have hd_B : DifferentiableAt ℝ (fun w => tfB (tfZFn w)) y :=
    (hasDerivAt_tfB (tfZFn y)).differentiableAt.comp y hd_Z
  have hd_D : DifferentiableAt ℝ (fun w => tfD (tfZFn w)) y :=
    (hasDerivAt_tfD (tfZFn y)).differentiableAt.comp y hd_Z
  have hd_al1 : DifferentiableAt ℝ (fun w => tfAlpha1 (tfQFn w)) y :=
    (hasDerivAt_tfAlpha1 hQ_pos).differentiableAt.comp y hd_Q
  have hd_al2 : DifferentiableAt ℝ (fun w => tfAlpha2 (tfQFn w)) y :=
    (hasDerivAt_tfAlpha2 hQ_pos).differentiableAt.comp y hd_Q
  have hd_P : DifferentiableAt ℝ
      (fun w => tfA (tfZFn w) + tfAlpha1 (tfQFn w) * tfB (tfZFn w) +
        tfAlpha2 (tfQFn w) * tfD (tfZFn w)) y :=
    (hd_A.fun_add (hd_al1.fun_mul hd_B)).fun_add (hd_al2.fun_mul hd_D)
  unfold tfBarrierFn
  rw [pderiv3_mul hd_Q hd_P b,
      pderiv3_add (hd_A.fun_add (hd_al1.fun_mul hd_B)) (hd_al2.fun_mul hd_D) b,
      pderiv3_add hd_A (hd_al1.fun_mul hd_B) b,
      pderiv3_mul hd_al1 hd_B b,
      pderiv3_mul hd_al2 hd_D b,
      pderiv3_comp_scalar_rb b (hasDerivAt_tfA (tfZFn y)) hd_Z,
      pderiv3_comp_scalar_rb b (hasDerivAt_tfB (tfZFn y)) hd_Z,
      pderiv3_comp_scalar_rb b (hasDerivAt_tfD (tfZFn y)) hd_Z,
      pderiv3_comp_scalar_rb b (hasDerivAt_tfAlpha1 hQ_pos) hd_Q,
      pderiv3_comp_scalar_rb b (hasDerivAt_tfAlpha2 hQ_pos) hd_Q,
      pderiv3_tfQFn b y, pderiv3_tfZFn b hy]
  unfold tfFQ tfPz
  field_simp [hQ_ne]
  ring

private lemma pderiv3_tfFQ_comp (a : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    let va := 2 * y 2 * (if a = 2 then (1 : ℝ) else 0) - 2 * z * y a
    DifferentiableAt ℝ (fun w => tfFQ (tfQFn w) (tfZFn w)) y ∧
    pderiv3 a (fun w => tfFQ (tfQFn w) (tfZFn w)) y =
      (2 * tfQFQQ Q z * y a + (tfPz Q z + tfQPQz Q z) * va) / Q := by
  dsimp only
  have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
  have hQ_ne : tfQFn y ≠ 0 := ne_of_gt hQ_pos
  have hd_Q : DifferentiableAt ℝ tfQFn y := (contDiff_tfQFn 1).differentiable one_ne_zero y
  have hd_Z : DifferentiableAt ℝ tfZFn y := (contDiffAt_tfZFn 1 hy).differentiableAt one_ne_zero
  let c1 : ℝ → ℝ := fun q => 1 - (1 - tfAlpha1 q) ^ 2
  let c2 : ℝ → ℝ := fun q => 1 - (1 - tfAlpha2 q) ^ 2
  have hd_A : DifferentiableAt ℝ (fun w => tfA (tfZFn w)) y :=
    (hasDerivAt_tfA (tfZFn y)).differentiableAt.comp y hd_Z
  have hd_B : DifferentiableAt ℝ (fun w => tfB (tfZFn w)) y :=
    (hasDerivAt_tfB (tfZFn y)).differentiableAt.comp y hd_Z
  have hd_D : DifferentiableAt ℝ (fun w => tfD (tfZFn w)) y :=
    (hasDerivAt_tfD (tfZFn y)).differentiableAt.comp y hd_Z
  have hd_c1 : DifferentiableAt ℝ (fun w => c1 (tfQFn w)) y :=
    (hasDerivAt_one_sub_sq_tfAlpha1 hQ_pos).differentiableAt.comp y hd_Q
  have hd_c2 : DifferentiableAt ℝ (fun w => c2 (tfQFn w)) y :=
    (hasDerivAt_one_sub_sq_tfAlpha2 hQ_pos).differentiableAt.comp y hd_Q
  have hd_FQ : DifferentiableAt ℝ (fun w => tfFQ (tfQFn w) (tfZFn w)) y :=
    (hd_A.fun_add (hd_c1.fun_mul hd_B)).fun_add (hd_c2.fun_mul hd_D)
  refine ⟨hd_FQ, ?_⟩
  change pderiv3 a (fun w => (tfA (tfZFn w) + c1 (tfQFn w) * tfB (tfZFn w)) +
      c2 (tfQFn w) * tfD (tfZFn w)) y = _
  rw [pderiv3_add (hd_A.fun_add (hd_c1.fun_mul hd_B)) (hd_c2.fun_mul hd_D) a,
      pderiv3_add hd_A (hd_c1.fun_mul hd_B) a,
      pderiv3_mul hd_c1 hd_B a,
      pderiv3_mul hd_c2 hd_D a,
      pderiv3_comp_scalar_rb a (hasDerivAt_tfA (tfZFn y)) hd_Z,
      pderiv3_comp_scalar_rb a (hasDerivAt_tfB (tfZFn y)) hd_Z,
      pderiv3_comp_scalar_rb a (hasDerivAt_tfD (tfZFn y)) hd_Z,
      pderiv3_comp_scalar_rb a (hasDerivAt_one_sub_sq_tfAlpha1 hQ_pos) hd_Q,
      pderiv3_comp_scalar_rb a (hasDerivAt_one_sub_sq_tfAlpha2 hQ_pos) hd_Q,
      pderiv3_tfQFn a y, pderiv3_tfZFn a hy]
  dsimp only [c1, c2]
  unfold tfQFQQ tfPz tfQPQz
  field_simp [hQ_ne]
  ring

private lemma pderiv3_tfPz_comp (a : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    let va := 2 * y 2 * (if a = 2 then (1 : ℝ) else 0) - 2 * z * y a
    DifferentiableAt ℝ (fun w => tfPz (tfQFn w) (tfZFn w)) y ∧
    pderiv3 a (fun w => tfPz (tfQFn w) (tfZFn w)) y =
      (2 * tfQPQz Q z * y a + tfPzz Q z * va) / Q := by
  dsimp only
  have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
  have hQ_ne : tfQFn y ≠ 0 := ne_of_gt hQ_pos
  have hd_Q : DifferentiableAt ℝ tfQFn y := (contDiff_tfQFn 1).differentiable one_ne_zero y
  have hd_Z : DifferentiableAt ℝ tfZFn y := (contDiffAt_tfZFn 1 hy).differentiableAt one_ne_zero
  have hd_Ap : DifferentiableAt ℝ (fun w => tfAp (tfZFn w)) y :=
    (hasDerivAt_tfAp (tfZFn y)).differentiableAt.comp y hd_Z
  have hd_Bp : DifferentiableAt ℝ (fun w => tfBp (tfZFn w)) y :=
    (hasDerivAt_tfBp (tfZFn y)).differentiableAt.comp y hd_Z
  have hd_Dp : DifferentiableAt ℝ (fun w => tfDp (tfZFn w)) y :=
    (hasDerivAt_tfDp (tfZFn y)).differentiableAt.comp y hd_Z
  have hd_al1 : DifferentiableAt ℝ (fun w => tfAlpha1 (tfQFn w)) y :=
    (hasDerivAt_tfAlpha1 hQ_pos).differentiableAt.comp y hd_Q
  have hd_al2 : DifferentiableAt ℝ (fun w => tfAlpha2 (tfQFn w)) y :=
    (hasDerivAt_tfAlpha2 hQ_pos).differentiableAt.comp y hd_Q
  have hd_Pz : DifferentiableAt ℝ (fun w => tfPz (tfQFn w) (tfZFn w)) y :=
    (hd_Ap.fun_add (hd_al1.fun_mul hd_Bp)).fun_add (hd_al2.fun_mul hd_Dp)
  refine ⟨hd_Pz, ?_⟩
  change pderiv3 a (fun w => (tfAp (tfZFn w) + tfAlpha1 (tfQFn w) * tfBp (tfZFn w)) +
      tfAlpha2 (tfQFn w) * tfDp (tfZFn w)) y = _
  rw [pderiv3_add (hd_Ap.fun_add (hd_al1.fun_mul hd_Bp)) (hd_al2.fun_mul hd_Dp) a,
      pderiv3_add hd_Ap (hd_al1.fun_mul hd_Bp) a,
      pderiv3_mul hd_al1 hd_Bp a,
      pderiv3_mul hd_al2 hd_Dp a,
      pderiv3_comp_scalar_rb a (hasDerivAt_tfAp (tfZFn y)) hd_Z,
      pderiv3_comp_scalar_rb a (hasDerivAt_tfBp (tfZFn y)) hd_Z,
      pderiv3_comp_scalar_rb a (hasDerivAt_tfDp (tfZFn y)) hd_Z,
      pderiv3_comp_scalar_rb a (hasDerivAt_tfAlpha1 hQ_pos) hd_Q,
      pderiv3_comp_scalar_rb a (hasDerivAt_tfAlpha2 hQ_pos) hd_Q,
      pderiv3_tfQFn a y, pderiv3_tfZFn a hy]
  unfold tfQPQz tfPzz
  field_simp [hQ_ne]
  ring

private lemma pderiv3_pderiv3_tfBarrierFn (a b : Fin 3) {y : Vec3} (hy : y ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    let va := 2 * y 2 * (if a = 2 then (1 : ℝ) else 0) - 2 * z * y a
    let dFQ_a := (2 * tfQFQQ Q z * y a + (tfPz Q z + tfQPQz Q z) * va) / Q
    let dPz_a := (2 * tfQPQz Q z * y a + tfPzz Q z * va) / Q
    let dz_a := va / Q
    pderiv3 a (pderiv3 b tfBarrierFn) y =
      2 * (dFQ_a - dz_a * tfPz Q z - z * dPz_a) * y b +
      2 * (tfFQ Q z - z * tfPz Q z) * (if b = a then (1 : ℝ) else 0) +
      2 * dPz_a * y 2 * (if b = 2 then (1 : ℝ) else 0) +
      2 * tfPz Q z * (if a = 2 then (1 : ℝ) else 0) * (if b = 2 then (1 : ℝ) else 0) := by
  dsimp only
  have hev : pderiv3 b tfBarrierFn =ᶠ[𝓝 y] fun w =>
      2 * (tfFQ (tfQFn w) (tfZFn w) - tfZFn w * tfPz (tfQFn w) (tfZFn w)) * w b +
      2 * tfPz (tfQFn w) (tfZFn w) * w 2 * (if b = 2 then (1 : ℝ) else 0) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with w hw
    exact pderiv3_tfBarrierFn b hw
  rw [pderiv3_eq_of_eventuallyEq hev a]
  obtain ⟨hd_FQ, hp_FQ⟩ := pderiv3_tfFQ_comp a hy
  obtain ⟨hd_Pz, hp_Pz⟩ := pderiv3_tfPz_comp a hy
  have hd_Z : DifferentiableAt ℝ tfZFn y := (contDiffAt_tfZFn 1 hy).differentiableAt one_ne_zero
  have hd_yb : DifferentiableAt ℝ (fun w : Vec3 => w b) y := (coordCLM3 b).differentiableAt
  have hd_y2 : DifferentiableAt ℝ (fun w : Vec3 => w 2) y := (coordCLM3 2).differentiableAt
  have hd_diff : DifferentiableAt ℝ
      (fun w => tfFQ (tfQFn w) (tfZFn w) - tfZFn w * tfPz (tfQFn w) (tfZFn w)) y :=
    hd_FQ.fun_sub (hd_Z.fun_mul hd_Pz)
  have hd_t1 : DifferentiableAt ℝ
      (fun w => (2 * (tfFQ (tfQFn w) (tfZFn w) - tfZFn w * tfPz (tfQFn w) (tfZFn w))) * w b) y :=
    (hd_diff.const_mul 2).fun_mul hd_yb
  have hd_t2 : DifferentiableAt ℝ
      (fun w => (if b = 2 then (1 : ℝ) else 0) * ((2 * tfPz (tfQFn w) (tfZFn w)) * w 2)) y :=
    ((hd_Pz.const_mul 2).fun_mul hd_y2).const_mul _
  have hfn : (fun w : Vec3 =>
      2 * (tfFQ (tfQFn w) (tfZFn w) - tfZFn w * tfPz (tfQFn w) (tfZFn w)) * w b +
      2 * tfPz (tfQFn w) (tfZFn w) * w 2 * (if b = 2 then (1 : ℝ) else 0)) =
      fun w : Vec3 =>
        (2 * (tfFQ (tfQFn w) (tfZFn w) - tfZFn w * tfPz (tfQFn w) (tfZFn w))) * w b +
        (if b = 2 then (1 : ℝ) else 0) * ((2 * tfPz (tfQFn w) (tfZFn w)) * w 2) := by
    ext w; ring
  rw [hfn, pderiv3_add hd_t1 hd_t2 a,
      pderiv3_mul (hd_diff.const_mul 2) hd_yb a,
      pderiv3_const_mul hd_diff 2 a,
      pderiv3_sub_rb hd_FQ (hd_Z.fun_mul hd_Pz) a,
      pderiv3_mul hd_Z hd_Pz a,
      pderiv3_const_mul ((hd_Pz.const_mul 2).fun_mul hd_y2) (if b = 2 then (1 : ℝ) else 0) a,
      pderiv3_mul (hd_Pz.const_mul 2) hd_y2 a,
      pderiv3_const_mul hd_Pz 2 a,
      hp_FQ, hp_Pz, pderiv3_tfZFn a hy, pderiv3_coord a b y, pderiv3_coord a 2 y]
  have h2a : (if (2 : Fin 3) = a then (1 : ℝ) else 0) = (if a = 2 then (1 : ℝ) else 0) := by
    simp [eq_comm]
  rw [h2a]
  ring

/-! #### Denominator-free polynomial radial-anisotropic tensor contraction identities -/

private def rbGInvModel (y : Vec3) (Q W : ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then (1 : ℝ) else 0) + ((W - 1) / Q) * (y i * y j)

private def rbChrisModel (y : Vec3) (Q W dW : ℝ) (c a b : Fin 3) : ℝ :=
  y c * (((1 - W) / Q) * (if a = b then (1 : ℝ) else 0) +
         (((2 * W ^ 2 - 2 * W - dW) / (2 * W)) / Q ^ 2) * (y a * y b))

private def rbKModel (y : Vec3) (Q W s Pi T rho sig s1 : ℝ) (i j : Fin 3) : ℝ :=
  let u := W⁻¹
  let X := s * T
  let Pk := s1 * Pi
  let Bk := s1 * X
  let S2k := 2 * s1 * rho
  let Ptk := s1 * ((sig - 3 + 3 * X) * Pi + 2 * X - 2 * T ^ 2)
  let S1tk := -sig * s1
  let A0 := (Ptk - S1tk + Pk - s1 + Bk) / 2
  let A2 := (S1tk + s1 - 3 * Bk) / 2
  let E0 := (Pk - s1 + S2k) / 2
  let E2 := (s1 - S2k) / 2
  E0 * (if i = j then (1 : ℝ) else 0) +
    (E2 / Q) * ((y 2) ^ 2 * (if i = j then (1 : ℝ) else 0)) +
    ((u * A0 - E0) / Q) * (y i * y j) +
    ((u * A2 + 2 * Bk - S2k - E2) / Q ^ 2) * ((y 2) ^ 2 * (y i * y j)) +
    (-S2k) * (if i = 2 ∧ j = 2 then (1 : ℝ) else 0) +
    ((S2k - Bk) / Q) *
      (y 2 * (y i * (if j = 2 then (1 : ℝ) else 0) +
              y j * (if i = 2 then (1 : ℝ) else 0)))

private def rbD1Model (y : Vec3) (z FQ Pz : ℝ) (b : Fin 3) : ℝ :=
  2 * (FQ - z * Pz) * y b + 2 * Pz * y 2 * (if b = 2 then (1 : ℝ) else 0)

private def rbD2Model (y : Vec3) (Q z FQ QFQQ Pz QPQz Pzz : ℝ) (a b : Fin 3) : ℝ :=
  let va := 2 * y 2 * (if a = 2 then (1 : ℝ) else 0) - 2 * z * y a
  let dFQ_a := (2 * QFQQ * y a + (Pz + QPQz) * va) / Q
  let dPz_a := (2 * QPQz * y a + Pzz * va) / Q
  let dz_a := va / Q
  2 * (dFQ_a - dz_a * Pz - z * dPz_a) * y b +
    2 * (FQ - z * Pz) * (if b = a then (1 : ℝ) else 0) +
    2 * dPz_a * y 2 * (if b = 2 then (1 : ℝ) else 0) +
    2 * Pz * (if a = 2 then (1 : ℝ) else 0) * (if b = 2 then (1 : ℝ) else 0)

/-- Denominator-cleared (`Q^2`) tangential projector numerator:
`rbProjNum y W FQ Pz a b = 4 * Q^5 * G2 * P^{ab}` with zero divisions. -/
private def rbProjNum (y : Vec3) (W FQ Pz : ℝ) (a b : Fin 3) : ℝ :=
  let Q := (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2
  let G2Q2 := W * (Q * FQ) ^ 2 + (y 2) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) * Pz ^ 2
  let gQ := Q * (if a = b then (1 : ℝ) else 0) + (W - 1) * (y a * y b)
  let d1Q : Fin 3 → ℝ := fun m =>
    2 * (Q * FQ - (y 2) ^ 2 * Pz) * y m + 2 * Q * Pz * y 2 * (if m = 2 then (1 : ℝ) else 0)
  let VaQ2 := ∑ m : Fin 3, (Q * (if a = m then (1 : ℝ) else 0) + (W - 1) * (y a * y m)) * d1Q m
  let VbQ2 := ∑ m : Fin 3, (Q * (if b = m then (1 : ℝ) else 0) + (W - 1) * (y b * y m)) * d1Q m
  4 * Q ^ 2 * G2Q2 * gQ - VaQ2 * VbQ2

/-- Denominator-cleared (`2 * W * Q^2`) extrinsic curvature numerator with zero divisions. -/
private def rbKNum (y : Vec3) (W s Pi T rho sig s1 : ℝ) (i j : Fin 3) : ℝ :=
  let Q := (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2
  let X := s * T
  let Pk := s1 * Pi
  let Bk := s1 * X
  let S2k := 2 * s1 * rho
  let Ptk := s1 * ((sig - 3 + 3 * X) * Pi + 2 * X - 2 * T ^ 2)
  let S1tk := -sig * s1
  let A02 := Ptk - S1tk + Pk - s1 + Bk
  let A22 := S1tk + s1 - 3 * Bk
  let E02 := Pk - s1 + S2k
  let E22 := s1 - S2k
  W * Q ^ 2 * E02 * (if i = j then (1 : ℝ) else 0) +
    W * Q * E22 * ((y 2) ^ 2 * (if i = j then (1 : ℝ) else 0)) +
    Q * (A02 - W * E02) * (y i * y j) +
    (A22 + W * (4 * Bk - 2 * S2k - E22)) * ((y 2) ^ 2 * (y i * y j)) +
    (-2 * W * Q ^ 2 * S2k) * (if i = 2 ∧ j = 2 then (1 : ℝ) else 0) +
    (2 * W * Q * (S2k - Bk)) *
      (y 2 * (y i * (if j = 2 then (1 : ℝ) else 0) +
              y j * (if i = 2 then (1 : ℝ) else 0)))

/-- Denominator-cleared (`2 * W * Q^3`) covariant Hessian numerator with zero divisions. -/
private def rbCovHNum (y : Vec3) (W dW FQ QFQQ Pz QPQz Pzz : ℝ) (a b : Fin 3) : ℝ :=
  let Q := (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2
  let vaQ := 2 * Q * y 2 * (if a = 2 then (1 : ℝ) else 0) - 2 * (y 2) ^ 2 * y a
  let dFQ_Q2 := 2 * Q * QFQQ * y a + (Pz + QPQz) * vaQ
  let dPz_Q2 := 2 * Q * QPQz * y a + Pzz * vaQ
  let d2_Q3 :=
    2 * (Q * dFQ_Q2 - Q * vaQ * Pz - (y 2) ^ 2 * dPz_Q2) * y b +
      2 * Q ^ 2 * (Q * FQ - (y 2) ^ 2 * Pz) * (if b = a then (1 : ℝ) else 0) +
      2 * Q * dPz_Q2 * y 2 * (if b = 2 then (1 : ℝ) else 0) +
      2 * Q ^ 3 * Pz * (if a = 2 then (1 : ℝ) else 0) * (if b = 2 then (1 : ℝ) else 0)
  let d1Q : Fin 3 → ℝ := fun c =>
    2 * (Q * FQ - (y 2) ^ 2 * Pz) * y c + 2 * Q * Pz * y 2 * (if c = 2 then (1 : ℝ) else 0)
  let chris_2WQ3 := ∑ c : Fin 3,
    y c * (2 * W * Q * (1 - W) * (if a = b then (1 : ℝ) else 0) +
           (2 * W ^ 2 - 2 * W - dW) * (y a * y b)) * d1Q c
  2 * W * d2_Q3 - chris_2WQ3

private def rbG2 (W z FQ Pz : ℝ) : ℝ :=
  W * FQ ^ 2 + z * (1 - z) * Pz ^ 2

private def rbNumKt2 (W s Pi T rho sig z FQ Pz : ℝ) : ℝ :=
  2 * W * FQ ^ 2 * (Pi + z - 1) +
    4 * W * s * T * z * (1 - z) * FQ * Pz +
    z * (1 - z) * Pz ^ 2 *
      ((sig - 1 + 3 * s * T) * Pi - 2 * T ^ 2 +
        (1 - z) * (-2 + sig + 3 * s * T + 2 * rho))

private def rbNumH2 (W dW z FQ QFQQ Pz QPQz Pzz : ℝ) : ℝ :=
  4 * W ^ 2 * FQ ^ 3 +
    2 * W * FQ ^ 2 * ((1 - 3 * z) * Pz + 2 * z * (1 - z) * Pzz) -
    8 * W * z * (1 - z) * FQ * Pz * QPQz +
    z * (1 - z) * Pz ^ 2 * (4 * W * QFQQ + dW * FQ - 2 * z * Pz)

private lemma rb_proj_eq_div (y : Vec3) (W FQ Pz : ℝ)
    (hQ_ne : tfQFn y ≠ 0)
    (hG2_ne : rbG2 W (tfZFn y) FQ Pz ≠ 0) (a b : Fin 3) :
    let Q := tfQFn y
    let z := tfZFn y
    rbGInvModel y Q W a b -
      ((∑ m : Fin 3, rbGInvModel y Q W a m * rbD1Model y z FQ Pz m) *
       (∑ m : Fin 3, rbGInvModel y Q W b m * rbD1Model y z FQ Pz m)) /
        (4 * (Q * rbG2 W z FQ Pz)) =
    rbProjNum y W FQ Pz a b / (4 * Q ^ 5 * rbG2 W z FQ Pz) := by
  dsimp only [rbGInvModel, rbD1Model, rbProjNum]
  have hG2_id : tfQFn y ^ 2 * rbG2 W (tfZFn y) FQ Pz =
      W * (tfQFn y * FQ) ^ 2 + (y 2) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) * Pz ^ 2 := by
    have hQ0 : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≠ 0 := hQ_ne
    unfold rbG2 tfZFn tfQFn
    field_simp [hQ0]; ring
  set G2 := rbG2 W (tfZFn y) FQ Pz
  have hQ_def : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = tfQFn y := rfl
  have hz_def : tfZFn y = (y 2) ^ 2 / tfQFn y := rfl
  rw [hQ_def, ← hG2_id, hz_def]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hQ_ne, hG2_ne]

private lemma rb_kModel_eq_div (y : Vec3) (W s Pi T rho sig s1 : ℝ)
    (hQ_ne : tfQFn y ≠ 0) (hW_ne : W ≠ 0) (a b : Fin 3) :
    rbKModel y (tfQFn y) W s Pi T rho sig s1 a b =
      rbKNum y W s Pi T rho sig s1 a b / (2 * W * (tfQFn y) ^ 2) := by
  dsimp only [rbKModel, rbKNum]
  have hQ_def : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = tfQFn y := rfl
  rw [hQ_def]
  fin_cases a <;> fin_cases b <;>
    simp <;>
    field_simp [hQ_ne, hW_ne] <;>
    ring

private lemma rb_covH_eq_div (y : Vec3) (W dW FQ QFQQ Pz QPQz Pzz : ℝ)
    (hQ_ne : tfQFn y ≠ 0) (hW_ne : W ≠ 0) (a b : Fin 3) :
    let Q := tfQFn y
    let z := tfZFn y
    rbD2Model y Q z FQ QFQQ Pz QPQz Pzz a b -
      (∑ c : Fin 3, rbChrisModel y Q W dW c a b * rbD1Model y z FQ Pz c) =
    rbCovHNum y W dW FQ QFQQ Pz QPQz Pzz a b / (2 * W * Q ^ 3) := by
  dsimp only [rbD2Model, rbChrisModel, rbD1Model, rbCovHNum]
  have hQ_def : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 = tfQFn y := rfl
  have hz_def : tfZFn y = (y 2) ^ 2 / tfQFn y := rfl
  rw [hQ_def, hz_def]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    field_simp [hQ_ne, hW_ne]

private lemma rb_gradSq_algebra (y : Vec3) (W FQ Pz : ℝ)
    (hQ_ne : tfQFn y ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    (∑ a : Fin 3, ∑ b : Fin 3,
      rbGInvModel y Q W a b * rbD1Model y z FQ Pz a * rbD1Model y z FQ Pz b) =
    (2 : ℝ) ^ 2 * (Q * rbG2 W z FQ Pz) := by
  dsimp only [rbGInvModel, rbD1Model, rbG2, tfZFn]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  unfold tfQFn at hQ_ne ⊢
  field_simp [hQ_ne]
  ring

private lemma rb_surfaceTrace_algebra (y : Vec3) (W s Pi T rho sig s1 FQ Pz : ℝ)
    (hQ_ne : tfQFn y ≠ 0) (hW_ne : W ≠ 0)
    (hG2_ne : rbG2 W (tfZFn y) FQ Pz ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    (∑ a : Fin 3, ∑ b : Fin 3,
      (rbGInvModel y Q W a b -
        ((∑ m : Fin 3, rbGInvModel y Q W a m * rbD1Model y z FQ Pz m) *
         (∑ m : Fin 3, rbGInvModel y Q W b m * rbD1Model y z FQ Pz m)) /
          (4 * (Q * rbG2 W z FQ Pz))) *
      rbKModel y Q W s Pi T rho sig s1 a b) =
    (s1 * rbNumKt2 W s Pi T rho sig z FQ Pz) / (2 * rbG2 W z FQ Pz) := by
  dsimp only
  have hentry : ∀ a b : Fin 3,
      (rbGInvModel y (tfQFn y) W a b -
        ((∑ m : Fin 3, rbGInvModel y (tfQFn y) W a m * rbD1Model y (tfZFn y) FQ Pz m) *
         (∑ m : Fin 3, rbGInvModel y (tfQFn y) W b m * rbD1Model y (tfZFn y) FQ Pz m)) /
          (4 * (tfQFn y * rbG2 W (tfZFn y) FQ Pz))) *
      rbKModel y (tfQFn y) W s Pi T rho sig s1 a b =
      (rbProjNum y W FQ Pz a b * rbKNum y W s Pi T rho sig s1 a b) /
        (8 * W * (tfQFn y) ^ 7 * rbG2 W (tfZFn y) FQ Pz) := by
    intro a b
    rw [rb_proj_eq_div y W FQ Pz hQ_ne hG2_ne a b,
        rb_kModel_eq_div y W s Pi T rho sig s1 hQ_ne hW_ne a b]
    ring
  have hsum_div :
      (∑ a : Fin 3, ∑ b : Fin 3,
        (rbGInvModel y (tfQFn y) W a b -
          ((∑ m : Fin 3, rbGInvModel y (tfQFn y) W a m * rbD1Model y (tfZFn y) FQ Pz m) *
           (∑ m : Fin 3, rbGInvModel y (tfQFn y) W b m * rbD1Model y (tfZFn y) FQ Pz m)) /
            (4 * (tfQFn y * rbG2 W (tfZFn y) FQ Pz))) *
        rbKModel y (tfQFn y) W s Pi T rho sig s1 a b) =
      (∑ a : Fin 3, ∑ b : Fin 3,
        rbProjNum y W FQ Pz a b * rbKNum y W s Pi T rho sig s1 a b) /
        (8 * W * (tfQFn y) ^ 7 * rbG2 W (tfZFn y) FQ Pz) := by
    simp_rw [hentry, ← Finset.sum_div]
  rw [hsum_div]
  have hpoly :
      (∑ a : Fin 3, ∑ b : Fin 3,
        rbProjNum y W FQ Pz a b * rbKNum y W s Pi T rho sig s1 a b) =
      4 * W * (tfQFn y) ^ 4 * s1 * ((tfQFn y) ^ 3 * rbNumKt2 W s Pi T rho sig (tfZFn y) FQ Pz) := by
    have hK_poly : (tfQFn y) ^ 3 * rbNumKt2 W s Pi T rho sig (tfZFn y) FQ Pz =
        2 * W * (tfQFn y) ^ 2 * FQ ^ 2 * ((tfQFn y) * (Pi - 1) + (y 2) ^ 2) +
          4 * W * s * T * (tfQFn y) * (y 2) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) * FQ * Pz +
          (y 2) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) * Pz ^ 2 *
            ((tfQFn y) * ((sig - 1 + 3 * s * T) * Pi - 2 * T ^ 2) +
              ((y 0) ^ 2 + (y 1) ^ 2) * (-2 + sig + 3 * s * T + 2 * rho)) := by
      have hQ0 : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≠ 0 := hQ_ne
      unfold rbNumKt2 tfZFn tfQFn
      field_simp [hQ0]; ring
    rw [hK_poly]
    simp only [Fin.sum_univ_three, rbProjNum, rbKNum, tfQFn,
      Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    ring
  rw [hpoly]
  field_simp [hQ_ne, hW_ne, hG2_ne]
  ring

private lemma rb_meanCurvature_algebra (y : Vec3) (W dW FQ QFQQ Pz QPQz Pzz : ℝ)
    (hQ_ne : tfQFn y ≠ 0) (hW_ne : W ≠ 0)
    (hG2_ne : rbG2 W (tfZFn y) FQ Pz ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    (∑ a : Fin 3, ∑ b : Fin 3,
      (rbGInvModel y Q W a b -
        ((∑ m : Fin 3, rbGInvModel y Q W a m * rbD1Model y z FQ Pz m) *
         (∑ m : Fin 3, rbGInvModel y Q W b m * rbD1Model y z FQ Pz m)) /
          (4 * (Q * rbG2 W z FQ Pz))) *
      (rbD2Model y Q z FQ QFQQ Pz QPQz Pzz a b -
        ∑ c : Fin 3, rbChrisModel y Q W dW c a b * rbD1Model y z FQ Pz c)) =
    rbNumH2 W dW z FQ QFQQ Pz QPQz Pzz / rbG2 W z FQ Pz := by
  dsimp only
  have hentry : ∀ a b : Fin 3,
      (rbGInvModel y (tfQFn y) W a b -
        ((∑ m : Fin 3, rbGInvModel y (tfQFn y) W a m * rbD1Model y (tfZFn y) FQ Pz m) *
         (∑ m : Fin 3, rbGInvModel y (tfQFn y) W b m * rbD1Model y (tfZFn y) FQ Pz m)) /
          (4 * (tfQFn y * rbG2 W (tfZFn y) FQ Pz))) *
      (rbD2Model y (tfQFn y) (tfZFn y) FQ QFQQ Pz QPQz Pzz a b -
        ∑ c : Fin 3, rbChrisModel y (tfQFn y) W dW c a b * rbD1Model y (tfZFn y) FQ Pz c) =
      (rbProjNum y W FQ Pz a b * rbCovHNum y W dW FQ QFQQ Pz QPQz Pzz a b) /
        (8 * W * (tfQFn y) ^ 8 * rbG2 W (tfZFn y) FQ Pz) := by
    intro a b
    rw [rb_proj_eq_div y W FQ Pz hQ_ne hG2_ne a b,
        rb_covH_eq_div y W dW FQ QFQQ Pz QPQz Pzz hQ_ne hW_ne a b]
    ring
  have hsum_div :
      (∑ a : Fin 3, ∑ b : Fin 3,
        (rbGInvModel y (tfQFn y) W a b -
          ((∑ m : Fin 3, rbGInvModel y (tfQFn y) W a m * rbD1Model y (tfZFn y) FQ Pz m) *
           (∑ m : Fin 3, rbGInvModel y (tfQFn y) W b m * rbD1Model y (tfZFn y) FQ Pz m)) /
            (4 * (tfQFn y * rbG2 W (tfZFn y) FQ Pz))) *
        (rbD2Model y (tfQFn y) (tfZFn y) FQ QFQQ Pz QPQz Pzz a b -
          ∑ c : Fin 3, rbChrisModel y (tfQFn y) W dW c a b * rbD1Model y (tfZFn y) FQ Pz c)) =
      (∑ a : Fin 3, ∑ b : Fin 3,
        rbProjNum y W FQ Pz a b * rbCovHNum y W dW FQ QFQQ Pz QPQz Pzz a b) /
        (8 * W * (tfQFn y) ^ 8 * rbG2 W (tfZFn y) FQ Pz) := by
    simp_rw [hentry, ← Finset.sum_div]
  rw [hsum_div]
  have hpoly :
      (∑ a : Fin 3, ∑ b : Fin 3,
        rbProjNum y W FQ Pz a b * rbCovHNum y W dW FQ QFQQ Pz QPQz Pzz a b) =
      8 * W * (tfQFn y) ^ 5 * ((tfQFn y) ^ 3 * rbNumH2 W dW (tfZFn y) FQ QFQQ Pz QPQz Pzz) := by
    have hH_poly : (tfQFn y) ^ 3 * rbNumH2 W dW (tfZFn y) FQ QFQQ Pz QPQz Pzz =
        4 * W ^ 2 * (tfQFn y) ^ 3 * FQ ^ 3 +
          2 * W * (tfQFn y) * FQ ^ 2 *
            ((tfQFn y) * ((tfQFn y - 3 * (y 2) ^ 2) * Pz) +
              2 * (y 2) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) * Pzz) -
          8 * W * (tfQFn y) * (y 2) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) * FQ * Pz * QPQz +
          (y 2) ^ 2 * ((y 0) ^ 2 + (y 1) ^ 2) * Pz ^ 2 *
            ((tfQFn y) * (4 * W * QFQQ + dW * FQ) - 2 * (y 2) ^ 2 * Pz) := by
      have hQ0 : (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≠ 0 := hQ_ne
      unfold rbNumH2 tfZFn tfQFn
      field_simp [hQ0]; ring
    rw [hH_poly]
    simp only [Fin.sum_univ_three, rbProjNum, rbCovHNum, tfQFn,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  rw [hpoly]
  field_simp [hQ_ne, hW_ne, hG2_ne]

/-! #### Unified `(g⁻¹, Γ, k)` formula on all `y ≠ 0` and strict barrier positivity -/

private lemma trapFreeAfSeed_geometry_nonzero {y : Vec3} (hy : y ≠ 0) :
    let Q := tfQFn y
    let t := (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))
    let W := tfW t
    let dW := deriv tfW t
    (∀ i j : Fin 3, (trapFreeAfSeed.gSeed y)⁻¹ i j = rbGInvModel y Q W i j) ∧
    (∀ c a b : Fin 3, christoffel3 trapFreeAfSeed.gSeed y c a b = rbChrisModel y Q W dW c a b) ∧
    (∀ i j : Fin 3,
      trapFreeAfSeed.kSeed y i j =
        rbKModel y Q W ((Real.sqrt W)⁻¹) (tfPi t) (tfT t) (tfRho t) (tfSigma t) (tfS1 t) i j) := by
  dsimp only
  rcases lt_or_ge (2 : ℝ) (‖y‖ ^ 2) with h_ext | h_core
  · have hext := seedDecayOfAfProfile_exterior_geometry tfProfile tfAsymptotics h_ext
    dsimp only [trapFreeAfSeed, tfProfile, profileTau3, tfQFn,
      rbGInvModel, rbChrisModel, rbKModel] at hext ⊢
    exact hext
  · have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
    have hQ_ne : tfQFn y ≠ 0 := ne_of_gt hQ_pos
    have hQ_le2 : tfQFn y ≤ 2 := by rwa [tfQFn_eq_norm_sq]
    have hy_lt : ‖y‖ < (21 / 10 : ℝ) := by
      have hsq : ‖y‖ ^ 2 < (21 / 10 : ℝ) ^ 2 := by linarith
      nlinarith [norm_nonneg y]
    set t : ℝ := (1 / 2 : ℝ) * Real.log (tfQFn y / (441 / 100 : ℝ))
    have ht_np : t ≤ 0 := by
      dsimp [t]
      have hdiv : tfQFn y / (441 / 100 : ℝ) ≤ 1 :=
        (div_le_one (by norm_num)).mpr (by linarith)
      have hlog := Real.log_nonpos (le_of_lt (div_pos hQ_pos (by norm_num))) hdiv
      linarith
    obtain ⟨hsig, hs1, hW, hPi, hT, hRho⟩ := tf_eq_kasner_of_nonpos ht_np
    have hdW : deriv tfW t = 0 := by
      rw [(hasDerivAt_tfW t).deriv, hW, hsig, hPi, hT, Real.sqrt_one, inv_one]
      ring
    obtain ⟨hg_y, hk_y⟩ := seedDecayOfAfProfile_core tfProfile tfAsymptotics (le_of_lt hy_lt)
    change trapFreeAfSeed.gSeed y = 1 at hg_y
    change trapFreeAfSeed.kSeed y = (12 / 25 : ℝ) • kasnerMat3 at hk_y
    have hchris0 : ∀ c a b : Fin 3, christoffel3 trapFreeAfSeed.gSeed y c a b = 0 := by
      intro c a b
      have hopen : IsOpen (Metric.ball (0 : Vec3) (21 / 10 : ℝ)) := Metric.isOpen_ball
      have hy_mem : y ∈ Metric.ball (0 : Vec3) (21 / 10 : ℝ) := by
        simpa [Metric.mem_ball, dist_zero_right] using hy_lt
      have heqOn : Set.EqOn trapFreeAfSeed.gSeed euclidMetric3
          (Metric.ball (0 : Vec3) (21 / 10 : ℝ)) := by
        intro w hw
        have hw_le : ‖w‖ ≤ (21 / 10 : ℝ) :=
          le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
        exact (seedDecayOfAfProfile_core tfProfile tfAsymptotics hw_le).1
      rw [christoffel3_eq_of_eqOn_open hopen heqOn hy_mem c a b]
      unfold christoffel3 euclidMetric3
      simp [pderiv3_const]
    rw [hW, hdW, Real.sqrt_one, inv_one, hPi, hT, hRho, hsig, hs1]
    refine ⟨fun i j => ?_, fun c a b => ?_, fun i j => ?_⟩
    · rw [hg_y, inv_one]
      unfold rbGInvModel
      fin_cases i <;> fin_cases j <;> simp
    · rw [hchris0 c a b]
      unfold rbChrisModel
      fin_cases a <;> fin_cases b <;> simp
    · rw [hk_y]
      unfold rbKModel
      fin_cases i <;> fin_cases j <;>
        simp [kasnerMat3] <;>
        field_simp [hQ_ne] <;> ring

private lemma trapFreeAfSeed_gradNorm3_eq {y : Vec3} (hy : y ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    let t := (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))
    0 < tfG2 (tfW t) Q z ∧
    gradNorm3 trapFreeAfSeed.gSeed tfBarrierFn y = 2 * Real.sqrt (Q * tfG2 (tfW t) Q z) := by
  dsimp only
  have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
  have hQ_ne : tfQFn y ≠ 0 := ne_of_gt hQ_pos
  have hz : tfZFn y ∈ Set.Icc (0 : ℝ) 1 := tfZFn_mem_Icc hy
  have hvalid := tf_barrier_point_valid_all hQ_pos hz
  dsimp only at hvalid
  have hG2_pos := hvalid.1
  obtain ⟨hginv, _, _⟩ := trapFreeAfSeed_geometry_nonzero hy
  refine ⟨hG2_pos, ?_⟩
  unfold gradNorm3
  set t : ℝ := (1 / 2 : ℝ) * Real.log (tfQFn y / (441 / 100 : ℝ))
  have hsum : (∑ a : Fin 3, ∑ b : Fin 3,
      (trapFreeAfSeed.gSeed y)⁻¹ a b * pderiv3 a tfBarrierFn y * pderiv3 b tfBarrierFn y) =
      (2 : ℝ) ^ 2 * (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)) := by
    have hcongr : (∑ a : Fin 3, ∑ b : Fin 3,
        (trapFreeAfSeed.gSeed y)⁻¹ a b * pderiv3 a tfBarrierFn y * pderiv3 b tfBarrierFn y) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          rbGInvModel y (tfQFn y) (tfW t) a b *
            rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) a *
            rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) b := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hginv a b, pderiv3_tfBarrierFn a hy, pderiv3_tfBarrierFn b hy]
      rfl
    rw [hcongr]
    exact rb_gradSq_algebra y (tfW t) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) hQ_ne
  rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma trapFreeAfSeed_pderiv3_regular {y : Vec3} (hy : y ≠ 0) :
    ∑ i : Fin 3, (pderiv3 i tfBarrierFn y) ^ 2 ≠ 0 := by
  intro hzero
  simp only [Fin.sum_univ_three] at hzero
  have h0 : pderiv3 0 tfBarrierFn y = 0 := by
    nlinarith [sq_nonneg (pderiv3 0 tfBarrierFn y),
               sq_nonneg (pderiv3 1 tfBarrierFn y),
               sq_nonneg (pderiv3 2 tfBarrierFn y)]
  have h1 : pderiv3 1 tfBarrierFn y = 0 := by
    nlinarith [sq_nonneg (pderiv3 0 tfBarrierFn y),
               sq_nonneg (pderiv3 1 tfBarrierFn y),
               sq_nonneg (pderiv3 2 tfBarrierFn y)]
  have h2 : pderiv3 2 tfBarrierFn y = 0 := by
    nlinarith [sq_nonneg (pderiv3 0 tfBarrierFn y),
               sq_nonneg (pderiv3 1 tfBarrierFn y),
               sq_nonneg (pderiv3 2 tfBarrierFn y)]
  have hi0 : ∀ i : Fin 3, pderiv3 i tfBarrierFn y = 0 := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨hG2_pos, hgrad⟩ := trapFreeAfSeed_gradNorm3_eq hy
  have hgrad_pos : 0 < gradNorm3 trapFreeAfSeed.gSeed tfBarrierFn y := by
    rw [hgrad]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (tfQFn_pos hy) hG2_pos))
  have hgrad_zero : gradNorm3 trapFreeAfSeed.gSeed tfBarrierFn y = 0 := by
    unfold gradNorm3; simp [hi0]
  linarith

private lemma trapFreeAfSeed_surfaceTrace3_eq {y : Vec3} (hy : y ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    let t := (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))
    let W := tfW t
    surfaceTrace3 trapFreeAfSeed.gSeed trapFreeAfSeed.kSeed tfBarrierFn y =
      (tfS1 t * tfNumKt2 W ((Real.sqrt W)⁻¹) (tfPi t) (tfT t) (tfRho t) (tfSigma t) Q z) /
        (2 * tfG2 W Q z) := by
  dsimp only
  set t : ℝ := (1 / 2 : ℝ) * Real.log (tfQFn y / (441 / 100 : ℝ))
  have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
  have hQ_ne : tfQFn y ≠ 0 := ne_of_gt hQ_pos
  have hW_pos : 0 < tfW t := lt_of_lt_of_le (by norm_num) (tfW_bounds t).1
  have hW_ne : tfW t ≠ 0 := ne_of_gt hW_pos
  obtain ⟨hG2_pos, hgrad⟩ := trapFreeAfSeed_gradNorm3_eq hy
  have hG2_ne : tfG2 (tfW t) (tfQFn y) (tfZFn y) ≠ 0 := ne_of_gt hG2_pos
  have hsq_sqrt : (Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))) ^ 2 =
      tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y) :=
    Real.sq_sqrt (le_of_lt (mul_pos hQ_pos hG2_pos))
  obtain ⟨hginv, _, hk⟩ := trapFreeAfSeed_geometry_nonzero hy
  unfold surfaceTrace3 tangentialProj3 unitNormal3
  rw [hgrad]
  have hcongr :
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((trapFreeAfSeed.gSeed y)⁻¹ a b -
          ((∑ m : Fin 3, (trapFreeAfSeed.gSeed y)⁻¹ a m * pderiv3 m tfBarrierFn y) /
            (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) *
          ((∑ m : Fin 3, (trapFreeAfSeed.gSeed y)⁻¹ b m * pderiv3 m tfBarrierFn y) /
            (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))))) *
        trapFreeAfSeed.kSeed y a b) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (rbGInvModel y (tfQFn y) (tfW t) a b -
          ((∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) a m *
              rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m) *
           (∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) b m *
              rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m)) /
            (4 * (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) *
        rbKModel y (tfQFn y) (tfW t) ((Real.sqrt (tfW t))⁻¹) (tfPi t) (tfT t) (tfRho t)
          (tfSigma t) (tfS1 t) a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hsum_a : (∑ m : Fin 3, (trapFreeAfSeed.gSeed y)⁻¹ a m * pderiv3 m tfBarrierFn y) =
        ∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) a m *
          rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m :=
      Finset.sum_congr rfl fun m _ => by rw [hginv a m, pderiv3_tfBarrierFn m hy]; rfl
    have hsum_b : (∑ m : Fin 3, (trapFreeAfSeed.gSeed y)⁻¹ b m * pderiv3 m tfBarrierFn y) =
        ∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) b m *
          rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m :=
      Finset.sum_congr rfl fun m _ => by rw [hginv b m, pderiv3_tfBarrierFn m hy]; rfl
    rw [hginv a b, hk a b, hsum_a, hsum_b]
    set Va := ∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) a m *
      rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m
    set Vb := ∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) b m *
      rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m
    have hprod : (Va / (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) *
        (Vb / (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) =
        (Va * Vb) / (4 * (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))) := by
      calc (Va / (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) *
              (Vb / (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))))
          = (Va * Vb) / (4 * (Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))) ^ 2) := by ring
        _ = _ := by rw [hsq_sqrt]
    rw [hprod]
  rw [hcongr]
  exact rb_surfaceTrace_algebra y (tfW t) ((Real.sqrt (tfW t))⁻¹) (tfPi t) (tfT t) (tfRho t)
    (tfSigma t) (tfS1 t) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) hQ_ne hW_ne hG2_ne

private lemma trapFreeAfSeed_meanCurvature3_eq {y : Vec3} (hy : y ≠ 0) :
    let Q := tfQFn y
    let z := tfZFn y
    let t := (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))
    let W := tfW t
    meanCurvature3 trapFreeAfSeed.gSeed tfBarrierFn y =
      tfNumH2 W (deriv tfW t) Q z /
        (2 * tfG2 W Q z * Real.sqrt (Q * tfG2 W Q z)) := by
  dsimp only
  set t : ℝ := (1 / 2 : ℝ) * Real.log (tfQFn y / (441 / 100 : ℝ))
  have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
  have hQ_ne : tfQFn y ≠ 0 := ne_of_gt hQ_pos
  have hW_pos : 0 < tfW t := lt_of_lt_of_le (by norm_num) (tfW_bounds t).1
  have hW_ne : tfW t ≠ 0 := ne_of_gt hW_pos
  obtain ⟨hG2_pos, hgrad⟩ := trapFreeAfSeed_gradNorm3_eq hy
  change gradNorm3 trapFreeAfSeed.gSeed tfBarrierFn y =
      2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)) at hgrad
  have hG2_ne : tfG2 (tfW t) (tfQFn y) (tfZFn y) ≠ 0 := ne_of_gt hG2_pos
  have hsqrt_pos : 0 < Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)) :=
    Real.sqrt_pos.mpr (mul_pos hQ_pos hG2_pos)
  have hsqrt_ne : Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)) ≠ 0 :=
    ne_of_gt hsqrt_pos
  have hsq_sqrt : (Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))) ^ 2 =
      tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y) :=
    Real.sq_sqrt (le_of_lt (mul_pos hQ_pos hG2_pos))
  obtain ⟨hginv, hchris, _⟩ := trapFreeAfSeed_geometry_nonzero hy
  unfold meanCurvature3 tangentialProj3 unitNormal3
  rw [hgrad]
  have hcongr :
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((trapFreeAfSeed.gSeed y)⁻¹ a b -
          ((∑ m : Fin 3, (trapFreeAfSeed.gSeed y)⁻¹ a m * pderiv3 m tfBarrierFn y) /
            (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) *
          ((∑ m : Fin 3, (trapFreeAfSeed.gSeed y)⁻¹ b m * pderiv3 m tfBarrierFn y) /
            (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))))) *
        (pderiv3 a (pderiv3 b tfBarrierFn) y -
          ∑ c : Fin 3, christoffel3 trapFreeAfSeed.gSeed y c a b * pderiv3 c tfBarrierFn y)) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        (rbGInvModel y (tfQFn y) (tfW t) a b -
          ((∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) a m *
              rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m) *
           (∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) b m *
              rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m)) /
            (4 * (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) *
        (rbD2Model y (tfQFn y) (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfQFQQ (tfQFn y) (tfZFn y))
            (tfPz (tfQFn y) (tfZFn y)) (tfQPQz (tfQFn y) (tfZFn y)) (tfPzz (tfQFn y) (tfZFn y)) a b -
          ∑ c : Fin 3, rbChrisModel y (tfQFn y) (tfW t) (deriv tfW t) c a b *
            rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) c) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hsum_a : (∑ m : Fin 3, (trapFreeAfSeed.gSeed y)⁻¹ a m * pderiv3 m tfBarrierFn y) =
        ∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) a m *
          rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m :=
      Finset.sum_congr rfl fun m _ => by rw [hginv a m, pderiv3_tfBarrierFn m hy]; rfl
    have hsum_b : (∑ m : Fin 3, (trapFreeAfSeed.gSeed y)⁻¹ b m * pderiv3 m tfBarrierFn y) =
        ∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) b m *
          rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m :=
      Finset.sum_congr rfl fun m _ => by rw [hginv b m, pderiv3_tfBarrierFn m hy]; rfl
    have hsum_c : (∑ c : Fin 3, christoffel3 trapFreeAfSeed.gSeed y c a b * pderiv3 c tfBarrierFn y) =
        ∑ c : Fin 3, rbChrisModel y (tfQFn y) (tfW t) (deriv tfW t) c a b *
          rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) c :=
      Finset.sum_congr rfl fun c _ => by rw [hchris c a b, pderiv3_tfBarrierFn c hy]; rfl
    have hd2 : pderiv3 a (pderiv3 b tfBarrierFn) y =
        rbD2Model y (tfQFn y) (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfQFQQ (tfQFn y) (tfZFn y))
          (tfPz (tfQFn y) (tfZFn y)) (tfQPQz (tfQFn y) (tfZFn y)) (tfPzz (tfQFn y) (tfZFn y)) a b :=
      pderiv3_pderiv3_tfBarrierFn a b hy
    rw [hginv a b, hsum_a, hsum_b, hd2, hsum_c]
    set Va := ∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) a m *
      rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m
    set Vb := ∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) b m *
      rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m
    have hprod : (Va / (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) *
        (Vb / (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) =
        (Va * Vb) / (4 * (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))) := by
      calc (Va / (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) *
              (Vb / (2 * Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))))
          = (Va * Vb) / (4 * (Real.sqrt (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y))) ^ 2) := by ring
        _ = _ := by rw [hsq_sqrt]
    rw [hprod]
  have halg :
      (∑ a : Fin 3, ∑ b : Fin 3,
        (rbGInvModel y (tfQFn y) (tfW t) a b -
          ((∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) a m *
              rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m) *
           (∑ m : Fin 3, rbGInvModel y (tfQFn y) (tfW t) b m *
              rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) m)) /
            (4 * (tfQFn y * tfG2 (tfW t) (tfQFn y) (tfZFn y)))) *
        (rbD2Model y (tfQFn y) (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfQFQQ (tfQFn y) (tfZFn y))
            (tfPz (tfQFn y) (tfZFn y)) (tfQPQz (tfQFn y) (tfZFn y)) (tfPzz (tfQFn y) (tfZFn y)) a b -
          ∑ c : Fin 3, rbChrisModel y (tfQFn y) (tfW t) (deriv tfW t) c a b *
            rbD1Model y (tfZFn y) (tfFQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) c)) =
      tfNumH2 (tfW t) (deriv tfW t) (tfQFn y) (tfZFn y) / tfG2 (tfW t) (tfQFn y) (tfZFn y) :=
    rb_meanCurvature_algebra y (tfW t) (deriv tfW t) (tfFQ (tfQFn y) (tfZFn y))
      (tfQFQQ (tfQFn y) (tfZFn y)) (tfPz (tfQFn y) (tfZFn y)) (tfQPQz (tfQFn y) (tfZFn y))
      (tfPzz (tfQFn y) (tfZFn y)) hQ_ne hW_ne hG2_ne
  rw [hcongr, halg]
  field_simp [hG2_ne, hsqrt_ne]

/-- Strict pointwise barrier inequality
`0 < surfaceTrace3 trapFreeAfSeed.gSeed trapFreeAfSeed.kSeed tfBarrierFn y + meanCurvature3 trapFreeAfSeed.gSeed tfBarrierFn y`
for every `y ∈ ℝ³ \ {0}`. -/
lemma trapFreeAfSeed_barrier_pos {y : Vec3} (hy : y ≠ 0) :
    0 < surfaceTrace3 trapFreeAfSeed.gSeed trapFreeAfSeed.kSeed tfBarrierFn y +
        meanCurvature3 trapFreeAfSeed.gSeed tfBarrierFn y := by
  have hQ_pos : 0 < tfQFn y := tfQFn_pos hy
  have hz : tfZFn y ∈ Set.Icc (0 : ℝ) 1 := tfZFn_mem_Icc hy
  have hvalid := tf_barrier_point_valid_all hQ_pos hz
  dsimp only at hvalid
  rcases hvalid with ⟨hG2_pos, hH_pos, hDom⟩
  rw [trapFreeAfSeed_surfaceTrace3_eq hy, trapFreeAfSeed_meanCurvature3_eq hy]
  set Q := tfQFn y
  set z := tfZFn y
  set t := (1 / 2 : ℝ) * Real.log (Q / (441 / 100 : ℝ))
  set G2 := tfG2 (tfW t) Q z
  set H2 := tfNumH2 (tfW t) (deriv tfW t) Q z
  set K2 := tfNumKt2 (tfW t) ((Real.sqrt (tfW t))⁻¹) (tfPi t) (tfT t) (tfRho t) (tfSigma t) Q z
  set sqQG := Real.sqrt (Q * G2)
  have hsq_pos : 0 < sqQG := Real.sqrt_pos.mpr (mul_pos hQ_pos hG2_pos)
  have hsq2 : sqQG ^ 2 = Q * G2 := Real.sq_sqrt (le_of_lt (mul_pos hQ_pos hG2_pos))
  have hden_pos : 0 < 2 * G2 * sqQG := by positivity
  have hcomb : (tfS1 t * K2) / (2 * G2) + H2 / (2 * G2 * sqQG) =
      (tfS1 t * K2 * sqQG + H2) / (2 * G2 * sqQG) := by
    field_simp [ne_of_gt hG2_pos, ne_of_gt hsq_pos]
  rw [hcomb]
  apply div_pos _ hden_pos
  have hsq_lt : (tfS1 t * K2 * sqQG) ^ 2 < H2 ^ 2 := by
    have : (tfS1 t * K2 * sqQG) ^ 2 = (Q * (tfS1 t) ^ 2) * G2 * K2 ^ 2 := by
      calc (tfS1 t * K2 * sqQG) ^ 2 = (tfS1 t) ^ 2 * K2 ^ 2 * sqQG ^ 2 := by ring
        _ = (Q * (tfS1 t) ^ 2) * G2 * K2 ^ 2 := by rw [hsq2]; ring
    linarith
  nlinarith [sq_nonneg (tfS1 t * K2 * sqQG + H2)]

/-- **Global absence of compact embedded `C²` trapped `2`-surfaces of arbitrary topology in
`(gNeck n trapFreeAfSeed.gSeed, kNeck n trapFreeAfSeed.kSeed)`**:
For every neck compression index `n : ℕ`, every domain `Ω ⊆ ℝ³`, and every compact embedded `C²`
closed `2`-surface `S : ClosedSurface3` of *any* topology, genus, convexity, or location,
`(gNeck n trapFreeAfSeed.gSeed, kNeck n trapFreeAfSeed.kSeed)` contains **no** trapped surface! -/
theorem no_trapped_surface_trapFreeNeck3 (n : ℕ) (Ω : Set Vec3) (S : ClosedSurface3) :
    ¬ IsTrappedSurface3 (gNeck n trapFreeAfSeed.gSeed) (kNeck n trapFreeAfSeed.kSeed) S Ω :=
  no_trapped_surface_gNeck_kNeck_of_punctured_barrier3 n
    trapFreeAfSeed.vac.riemannian
    (fun p q => (trapFreeAfSeed.g_smooth p q).of_le (by simp))
    continuous_tfBarrierFn
    tfBarrierFn_zero
    (fun _ hy => tfBarrierFn_pos hy)
    (fun _ hy => contDiffAt_tfBarrierFn hy)
    (fun _ hy => trapFreeAfSeed_pderiv3_regular hy)
    (fun _ hy => le_of_lt (trapFreeAfSeed_barrier_pos hy))
    Ω S

/-! ### 5. Exact synchronous `3 + 1` Cauchy data matching to `kasnerMetric4` on `B(0, (126/125) r₀)` -/

/-- Rescaled Kasner characteristic scale `r_{0,n} = (25 / 12) / μ_n` of the compressed inner core. -/
def trapFreeCoreRadius (n : ℕ) : ℝ :=
  (25 / 12 : ℝ) / muNeck n

lemma trapFreeCoreRadius_pos (n : ℕ) : 0 < trapFreeCoreRadius n :=
  div_pos (by norm_num) (muNeck_pos n)

lemma trapFreeCoreRadius_outer_lt_lambdaCore {n : ℕ} (hn : 1 ≤ n) :
    (126 / 125 : ℝ) * trapFreeCoreRadius n < lambdaCore n := by
  unfold trapFreeCoreRadius muNeck lambdaCore
  have hpow : (64 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (5 * n + 2 ^ n) := by
    have hexp : 6 + n ≤ 5 * n + 2 ^ n := by
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      omega
    calc (64 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (6 + n) := by rw [pow_add]; norm_num
      _ ≤ (2 : ℝ) ^ (5 * n + 2 ^ n) := pow_le_pow_right₀ one_le_two hexp
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmu_pos : (0 : ℝ) < (2 : ℝ) ^ (5 * n + 2 ^ n) := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ hmu_pos]
  calc (126 / 125 : ℝ) * (25 / 12 : ℝ) = (21 / 10 : ℝ) := by norm_num
    _ < 64 := by norm_num
    _ = ((2 : ℝ) ^ n)⁻¹ * ((64 : ℝ) * (2 : ℝ) ^ n) := by field_simp [ne_of_gt h2n_pos]
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (5 * n + 2 ^ n) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

lemma trapFreeCoreRadius_lt_lambdaCore {n : ℕ} (hn : 1 ≤ n) :
    trapFreeCoreRadius n < lambdaCore n := by
  have hpos := trapFreeCoreRadius_pos n
  linarith [trapFreeCoreRadius_outer_lt_lambdaCore hn]

/-- On the compressed inner core ball `B(0, (126 / 125) * trapFreeCoreRadius n)` (`= B(0, (21/10) / μ_n)`),
the 4D Lorentzian Einstein vacuum spacetime
`kasnerMetric4 (lambdaCore n) (trapFreeCoreRadius n / 3)` induces at `t = 0` the exact synchronous
`3 + 1` Cauchy initial data `(gNeck n trapFreeAfSeed.gSeed, kNeck n trapFreeAfSeed.kSeed)`. -/
theorem inducesSynchronousData3_trapFreeNeck_core {n : ℕ} (hn : 1 ≤ n) :
    let c := lambdaCore n
    let r₀ := trapFreeCoreRadius n
    InducesSynchronousData3 (kasnerMetric4 c (r₀ / 3)) c
      (gNeck n trapFreeAfSeed.gSeed) (kNeck n trapFreeAfSeed.kSeed)
      (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)) := by
  dsimp only
  set c : ℝ := lambdaCore n
  set r₀ : ℝ := trapFreeCoreRadius n
  have hc : 0 < c := lambdaCore_pos n
  have hr₀ : 0 < r₀ := trapFreeCoreRadius_pos n
  set rBall : ℝ := (126 / 125 : ℝ) * r₀
  have hrBall_eq : rBall = (21 / 10 : ℝ) / muNeck n := by
    dsimp [rBall, r₀, trapFreeCoreRadius]; ring
  have hpow4 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 * n) := by
    have h4 : 4 ≤ 4 * n := by omega
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * n) := pow_le_pow_right₀ one_le_two h4
  have hrBall_lt_r1 : rBall < r1Neck n := by
    rw [hrBall_eq, div_lt_iff₀ (muNeck_pos n), mul_comm (r1Neck n), muNeck_mul_r1Neck n]
    linarith
  let U : Set Vec3 := Metric.ball (0 : Vec3) rBall
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hPhi_eqOn : ∀ x ∈ U, neckDiffeo3 n x = muNeck n • x := by
    intro x hx
    have hnx : ‖x‖ < r1Neck n := by
      have : ‖x‖ < rBall := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
      linarith
    have hq : |‖x‖ ^ 2| ≤ (r1Neck n) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg x) (le_of_lt hnx) 2
    unfold neckDiffeo3
    rw [neckScale_eq_core hq, lamNeck_mul_lambdaCore n]
  have hJ_eqOn : ∀ x ∈ U,
      jacobianMat3 (neckDiffeo3 n) x = muNeck n • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro x hx
    have hev : neckDiffeo3 n =ᶠ[nhds x] fun y : Vec3 => muNeck n • y :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx) hPhi_eqOn
    ext i j
    unfold jacobianMat3 pderiv3
    have hev_i : (fun y : Vec3 => neckDiffeo3 n y i) =ᶠ[nhds x]
        fun y : Vec3 => muNeck n * coordCLM3 i y := by
      filter_upwards [hev] with y hy
      simp [hy, PiLp.smul_apply, coordCLM3]
    rw [hev_i.fderiv_eq,
        fderiv_const_mul (coordCLM3 i).differentiableAt,
        _root_.smul_apply, (coordCLM3 i).fderiv]
    by_cases hij : i = j
    · subst hij; simp [coordCLM3, basisVec3]
    · simp [coordCLM3, basisVec3, hij]
  have hnorm_le : ∀ x ∈ U, ‖neckDiffeo3 n x‖ ≤ (21 / 10 : ℝ) := by
    intro x hx
    rw [hPhi_eqOn x hx, norm_smul, Real.norm_eq_abs, abs_of_pos (muNeck_pos n)]
    have hlt : ‖x‖ < rBall := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
    have hle : muNeck n * ‖x‖ ≤ muNeck n * rBall :=
      mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt (muNeck_pos n))
    have hr : muNeck n * rBall = (21 / 10 : ℝ) := by
      rw [hrBall_eq]; exact mul_div_cancel₀ _ (ne_of_gt (muNeck_pos n))
    linarith
  have hg_eqOn : ∀ x ∈ U, gNeck n trapFreeAfSeed.gSeed x = flatScaledMetric3 c x := by
    intro x hx
    have hcore_g : trapFreeAfSeed.gSeed (neckDiffeo3 n x) = 1 :=
      (seedDecayOfAfProfile_core tfProfile tfAsymptotics (hnorm_le x hx)).1
    unfold gNeck pullbackSym2_3 flatScaledMetric3
    rw [hJ_eqOn x hx, hcore_g]
    have hrel : (lamNeck n)⁻¹ * muNeck n = c := by
      dsimp [c]; rw [← lamNeck_mul_lambdaCore n]; field_simp [ne_of_gt (lamNeck_pos n)]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, ↓reduceIte, mul_one]; rw [← hrel]; ring
    · simp [Matrix.one_apply_ne hij, hij]
  have hk_eqOn : ∀ x ∈ U, kNeck n trapFreeAfSeed.kSeed x = kasnerCoreSecondFund3 c r₀ x := by
    intro x hx
    have hcore_k : trapFreeAfSeed.kSeed (neckDiffeo3 n x) = (12 / 25 : ℝ) • kasnerMat3 :=
      (seedDecayOfAfProfile_core tfProfile tfAsymptotics (hnorm_le x hx)).2
    unfold kNeck pullbackSym2_3 kasnerCoreSecondFund3
    rw [hJ_eqOn x hx, hcore_k]
    have hrel : (lamNeck n)⁻¹ * (muNeck n * muNeck n) * (12 / 25 : ℝ) = c * r₀⁻¹ := by
      have h1 : (lamNeck n)⁻¹ * muNeck n = c := by
        dsimp [c]; rw [← lamNeck_mul_lambdaCore n]; field_simp [ne_of_gt (lamNeck_pos n)]
      have h2 : muNeck n * (12 / 25 : ℝ) = r₀⁻¹ := by
        dsimp [r₀, trapFreeCoreRadius]
        field_simp [ne_of_gt (muNeck_pos n)]
      calc (lamNeck n)⁻¹ * (muNeck n * muNeck n) * (12 / 25 : ℝ)
          = ((lamNeck n)⁻¹ * muNeck n) * (muNeck n * (12 / 25 : ℝ)) := by ring
        _ = c * r₀⁻¹ := by rw [h1, h2]
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp [kasnerMat3, div_eq_mul_inv]; linear_combination 2 * hrel
      · simp [kasnerMat3, div_eq_mul_inv]; linear_combination 2 * hrel
      · simp [kasnerMat3, div_eq_mul_inv]; linear_combination hrel
    · simp [kasnerMat3, hij]
  have hbase := inducesSynchronousData3_kasnerMetric4 hc hr₀
  refine
    { c_pos := hc
      lapse_eq := fun x _ => hbase.lapse_eq x trivial
      shift_eq := fun x _ i => hbase.shift_eq x trivial i
      metric_eq := fun x hx i j => by rw [hg_eqOn x hx]; exact hbase.metric_eq x trivial i j
      secondFund_eq := fun x hx i j => by rw [hk_eqOn x hx]; exact hbase.secondFund_eq x trivial i j }

end TruthMines.WeakCosmicCensorship
