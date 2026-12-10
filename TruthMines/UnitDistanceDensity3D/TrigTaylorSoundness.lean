import TruthMines.UnitDistanceDensity3D.TrigHornerSoundness

/-!
# Soundness of Macro-Block Taylor Polynomials, Dyadic Subdivision, and Block-Chain Coverage

Completes the formal verification bridge from the computable pure-`Nat`/`Bool` verifier in
`TrigTaylorChecker.lean` to the real-analytic dual profile in `SpectralDual.lean`:

1. Algebraic soundness of degree-9 polynomial evaluation (`Poly10.eval`), Ruffini-Horner Taylor
   shift (`taylorShiftPoly10_eval`), `[-1, 1]` lower bound (`polyLowerBoundUnit_le`), and dyadic
   subdivision coverage (`checkSubdivCells_sound`).
2. Soundness of per-radius Taylor polynomial approximation (`buildRadiusPoly`, `sumRadiiPolyCount`)
   and macro-block error aggregation (`buildBlockPolyAndErr_sound`), proving
   `|(B_W : ℝ) * t * dualProfile ... t - pPoly.eval s| ≤ errTotal` for `t = t₀ + h * s`, `|s| ≤ 1`.
3. Soundness of `checkMacroBlock` and `checkBlockChain`, culminating in
   `dualProfile_valid_of_global_and_chain`: whenever `checkGlobalData hdr cuts rads tiers = true`
   and `checkBlockChain hdr rads tiers 16 T_TAIL_NUM blocks = true`, there exist certified
   `validCuts : List ValidRealCut` such that `1 ≤ dualProfile ... 0` and
   `∀ t > 0, 0 ≤ dualProfile ... t`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity3D

noncomputable section

/-! ### `Poly10` Evaluation, Ruffini-Horner Taylor Shift, and Unit-Interval Lower Bound -/

/-- Real polynomial evaluation `c₀ + c₁ x + ... + c₉ x⁹` of a `Poly10` record. -/
def Poly10.eval (p : Poly10) (x : ℝ) : ℝ :=
  p.c0.toReal + p.c1.toReal * x + p.c2.toReal * x ^ 2 + p.c3.toReal * x ^ 3 +
  p.c4.toReal * x ^ 4 + p.c5.toReal * x ^ 5 + p.c6.toReal * x ^ 6 +
  p.c7.toReal * x ^ 7 + p.c8.toReal * x ^ 8 + p.c9.toReal * x ^ 9

theorem Poly10.eval_eq_sum (p : Poly10) (x : ℝ) :
    p.eval x = ∑ m ∈ Finset.range 10, (p.coeff m).toReal * x ^ m := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Poly10.coeff, Poly10.eval]
  ring

theorem zeroPoly10_coeff_toReal (m : Nat) : (zeroPoly10.coeff m).toReal = 0 := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [zeroPoly10, Poly10.coeff]

theorem addPoly10_coeff_toReal (a b : Poly10) (m : Nat) :
    ((addPoly10 a b).coeff m).toReal = (a.coeff m).toReal + (b.coeff m).toReal := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [addPoly10, Poly10.coeff, sAdd_toReal]

theorem taylorShiftPoly10_eval (r : Poly10) (c : SInt) (σ : ℝ) :
    (taylorShiftPoly10 r c).eval σ = r.eval (c.toReal + σ) := by
  unfold taylorShiftPoly10 Poly10.eval
  simp only [sAdd_toReal, sMul_toReal]
  ring

private theorem abs_term_lb (a σ : ℝ) (hσ : |σ| ≤ 1) (m : Nat) :
    -|a| ≤ a * σ ^ m := by
  have hpow : |σ ^ m| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg σ) hσ
  have hmul : |a * σ ^ m| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) hpow
  exact (abs_le.mp hmul).1

private theorem even_term_lb (a σ : ℝ) (hσ : |σ| ≤ 1) (j : Nat) :
    min 0 a ≤ a * σ ^ (2 * j) := by
  have hpow_nn : 0 ≤ σ ^ (2 * j) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg σ) j
  have hpow_le : σ ^ (2 * j) ≤ 1 := by
    have habs : |σ ^ (2 * j)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg σ) hσ
    rwa [abs_of_nonneg hpow_nn] at habs
  rcases le_or_gt 0 a with ha | ha
  · rw [min_eq_left ha]
    exact mul_nonneg ha hpow_nn
  · rw [min_eq_right ha.le]
    nlinarith only [ha, hpow_le]

theorem polyLowerBoundUnit_le (q : Poly10) {σ : ℝ} (hσ : |σ| ≤ 1) :
    (polyLowerBoundUnit q).toReal ≤ q.eval σ := by
  unfold polyLowerBoundUnit Poly10.eval
  simp only [sSubAbs_toReal, sAdd_toReal, sMinZero_toReal]
  have h1 : -|q.c1.toReal| ≤ q.c1.toReal * σ := by simpa using abs_term_lb q.c1.toReal σ hσ 1
  have h2 : min 0 q.c2.toReal ≤ q.c2.toReal * σ ^ 2 := even_term_lb q.c2.toReal σ hσ 1
  have h3 : -|q.c3.toReal| ≤ q.c3.toReal * σ ^ 3 := abs_term_lb q.c3.toReal σ hσ 3
  have h4 : min 0 q.c4.toReal ≤ q.c4.toReal * σ ^ 4 := even_term_lb q.c4.toReal σ hσ 2
  have h5 : -|q.c5.toReal| ≤ q.c5.toReal * σ ^ 5 := abs_term_lb q.c5.toReal σ hσ 5
  have h6 : min 0 q.c6.toReal ≤ q.c6.toReal * σ ^ 6 := even_term_lb q.c6.toReal σ hσ 3
  have h7 : -|q.c7.toReal| ≤ q.c7.toReal * σ ^ 7 := abs_term_lb q.c7.toReal σ hσ 7
  have h8 : min 0 q.c8.toReal ≤ q.c8.toReal * σ ^ 8 := even_term_lb q.c8.toReal σ hσ 4
  have h9 : -|q.c9.toReal| ≤ q.c9.toReal * σ ^ 9 := abs_term_lb q.c9.toReal σ hσ 9
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem checkSubdivCells_at {rScaled : Poly10} {nSub target : Nat} :
    ∀ {rem k : Nat}, k < rem → checkSubdivCells rScaled nSub target rem = true →
      let ci : SInt := sAdd ⟨true, nSub⟩ ⟨false, 2 * k + 1⟩
      (target : ℝ) ≤ (polyLowerBoundUnit (taylorShiftPoly10 rScaled ci)).toReal
  | 0, _, hk, _ => by omega
  | rem + 1, k, hk, h => by
    unfold checkSubdivCells at h
    simp only [Bool.and_eq_true, nat_add_def, nat_mul_def] at h
    by_cases heq : k = rem
    · subst heq
      exact sGeNat_sound h.1
    · exact checkSubdivCells_at (rem := rem) (by omega) h.2

theorem checkSubdivCells_sound {pPoly : Poly10} {nSub errTotal : Nat}
    (hnSub : 1 ≤ nSub)
    (hcells :
      checkSubdivCells
        ⟨true,
          sMulNat pPoly.c0 (powNat nSub 9),
          sMulNat pPoly.c1 (powNat nSub 8),
          sMulNat pPoly.c2 (powNat nSub 7),
          sMulNat pPoly.c3 (powNat nSub 6),
          sMulNat pPoly.c4 (powNat nSub 5),
          sMulNat pPoly.c5 (powNat nSub 4),
          sMulNat pPoly.c6 (powNat nSub 3),
          sMulNat pPoly.c7 (powNat nSub 2),
          sMulNat pPoly.c8 nSub,
          pPoly.c9⟩
        nSub (Nat.mul (powNat nSub 9) errTotal) nSub = true) :
    ∀ s : ℝ, |s| ≤ 1 → (errTotal : ℝ) ≤ pPoly.eval s := by
  intro s hs
  let rScaled : Poly10 :=
    ⟨true,
      sMulNat pPoly.c0 (powNat nSub 9),
      sMulNat pPoly.c1 (powNat nSub 8),
      sMulNat pPoly.c2 (powNat nSub 7),
      sMulNat pPoly.c3 (powNat nSub 6),
      sMulNat pPoly.c4 (powNat nSub 5),
      sMulNat pPoly.c5 (powNat nSub 4),
      sMulNat pPoly.c6 (powNat nSub 3),
      sMulNat pPoly.c7 (powNat nSub 2),
      sMulNat pPoly.c8 nSub,
      pPoly.c9⟩
  let N : ℝ := (nSub : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hrScaled_eval : rScaled.eval (N * s) = N ^ 9 * pPoly.eval s := by
    dsimp [rScaled, N, Poly10.eval]
    simp only [sMulNat_toReal, powNat_eq, Nat.cast_pow]
    ring
  have hs_bounds := abs_le.mp hs
  let x : ℝ := (N * s + N) / 2
  have hx0 : 0 ≤ x := by dsimp [x]; nlinarith only [hN_pos, hs_bounds.1]
  have hxN : x ≤ N := by dsimp [x]; nlinarith only [hN_pos, hs_bounds.2]
  have ⟨k, hk_lt, hk_lo, hk_hi⟩ : ∃ k : Nat, k < nSub ∧ (k : ℝ) ≤ x ∧ x ≤ (k : ℝ) + 1 := by
    let j : Nat := ⌊x⌋₊
    have hj_le : (j : ℝ) ≤ x := Nat.floor_le hx0
    have hx_lt : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
    by_cases hj : j < nSub
    · exact ⟨j, hj, hj_le, hx_lt.le⟩
    · have hj_ge : (nSub : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hj)
      have hx_eq : x = N := le_antisymm hxN (hj_ge.trans hj_le)
      refine ⟨nSub - 1, by omega, ?_, ?_⟩
      · rw [Nat.cast_sub hnSub, Nat.cast_one, hx_eq]
        dsimp [N]; linarith
      · rw [Nat.cast_sub hnSub, Nat.cast_one, sub_add_cancel, hx_eq]
  have hcell := checkSubdivCells_at (rScaled := rScaled) (nSub := nSub)
    (target := Nat.mul (powNat nSub 9) errTotal) hk_lt hcells
  dsimp only at hcell
  let ci : SInt := sAdd ⟨true, nSub⟩ ⟨false, 2 * k + 1⟩
  have hci_real : ci.toReal = -N + 2 * (k : ℝ) + 1 := by
    dsimp [ci, N]
    rw [sAdd_toReal]
    simp only [SInt.toReal, ↓reduceIte, Bool.false_eq_true, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  let σ : ℝ := N * s - ci.toReal
  have hσ_abs : |σ| ≤ 1 := by
    dsimp [σ]
    rw [hci_real]
    have hx_def : N * s + N = 2 * x := by dsimp [x]; ring
    rw [abs_le]
    constructor <;> linarith only [hk_lo, hk_hi, hx_def]
  have hshift_eq : ci.toReal + σ = N * s := by dsimp [σ]; ring
  have hlb := polyLowerBoundUnit_le (taylorShiftPoly10 rScaled ci) hσ_abs
  rw [taylorShiftPoly10_eval, hshift_eq, hrScaled_eval] at hlb
  have htarget_eq : ((Nat.mul (powNat nSub 9) errTotal : Nat) : ℝ) = N ^ 9 * (errTotal : ℝ) := by
    simp only [nat_mul_def, powNat_eq, Nat.cast_mul, Nat.cast_pow]
    rfl
  rw [htarget_eq] at hcell
  have hN9_pos : 0 < N ^ 9 := pow_pos hN_pos 9
  have hcomb : N ^ 9 * (errTotal : ℝ) ≤ N ^ 9 * pPoly.eval s := hcell.trans hlb
  exact le_of_mul_le_mul_left hcomb hN9_pos

/-! ### Per-Radius Taylor Coefficient Soundness (`buildRadiusPoly` and `sumRadiiPolyCount`) -/

/-- Exact `m`-th derivative at `t₀` of `(B_W * d_r / W_DEN) / r * sin(r t)`. -/
def exactRadiusDeriv (r : RadiusEntry) (t₀ : ℝ) (m : Nat) : ℝ :=
  (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) *
    ((radReal r) ^ m / radReal r) * sinSeq m (radReal r * t₀)

private theorem signed_trunc_mul_err {p1 p2 flip : Bool} {mag w : Nat} {trigVal W wSlack : ℝ}
    (hmag : mag ≤ B_LO)
    (htrig : |(sSigned p2 mag).toReal - (B_LO : ℝ) * trigVal| ≤ 5)
    (hw_lo : (w : ℝ) ≤ W) (hw_hi : W ≤ (w : ℝ) + wSlack) (hSlack : 0 ≤ wSlack) :
    |(sSigned (if flip then !(Bool.beq p1 p2) else Bool.beq p1 p2) ((mag * w) / B_LO)).toReal -
      (if flip then -1 else 1) * (if p1 then 1 else -1) * W * trigVal| ≤
      1 + wSlack + 5 * ((w : ℝ) + wSlack) / (B_LO : ℝ) := by
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; norm_num
  let ε : ℝ := (if flip then (-1 : ℝ) else 1) * (if p1 then (1 : ℝ) else -1)
  have hε_abs : |ε| = 1 := by
    dsimp [ε]; cases flip <;> cases p1 <;> norm_num
  have hsign_split :
      (sSigned (if flip then !(Bool.beq p1 p2) else Bool.beq p1 p2) ((mag * w) / B_LO)).toReal =
      ε * ((if p2 then (1 : ℝ) else -1) * (((mag * w) / B_LO : Nat) : ℝ)) := by
    rw [sSigned_toReal]
    dsimp [ε]
    cases flip <;> cases p1 <;> cases p2 <;> simp
  rw [hsign_split]
  have hfactor :
      ε * ((if p2 then (1 : ℝ) else -1) * (((mag * w) / B_LO : Nat) : ℝ)) - ε * W * trigVal =
      ε * (((if p2 then (1 : ℝ) else -1) * (((mag * w) / B_LO : Nat) : ℝ)) - W * trigVal) := by
    ring
  change |ε * ((if p2 then (1 : ℝ) else -1) * (((mag * w) / B_LO : Nat) : ℝ)) - ε * W * trigVal| ≤ _
  rw [hfactor, abs_mul, hε_abs, one_mul]
  let sReal : ℝ := (sSigned p2 mag).toReal
  have hsReal_eq : sReal = (if p2 then (1 : ℝ) else -1) * (mag : ℝ) := by
    dsimp [sReal]; rw [sSigned_toReal]; cases p2 <;> simp
  have hsReal_abs : |sReal| ≤ (B_LO : ℝ) := by
    dsimp [sReal]; rw [abs_sInt_toReal]; exact_mod_cast hmag
  have hp2_abs : |(if p2 then (1 : ℝ) else -1)| = 1 := by cases p2 <;> norm_num
  have ⟨hd0, hd1⟩ := nat_div_sub_le_one (mag * w) B_LO (by unfold B_LO; norm_num)
  rw [Nat.cast_mul] at hd0 hd1
  have hdiv_abs : |(((mag * w) / B_LO : Nat) : ℝ) - ((mag : ℝ) * (w : ℝ)) / (B_LO : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith only [hd0, hd1], by linarith only [hd0, hd1]⟩
  have hdecomp :
      (if p2 then (1 : ℝ) else -1) * (((mag * w) / B_LO : Nat) : ℝ) - W * trigVal =
      (if p2 then (1 : ℝ) else -1) *
        ((((mag * w) / B_LO : Nat) : ℝ) - ((mag : ℝ) * (w : ℝ)) / (B_LO : ℝ)) +
      (sReal / (B_LO : ℝ)) * ((w : ℝ) - W) +
      W * ((sReal - (B_LO : ℝ) * trigVal) / (B_LO : ℝ)) := by
    rw [hsReal_eq]
    field_simp [hBLO_pos.ne']
    ring
  rw [hdecomp]
  have hW_nn : 0 ≤ W := (Nat.cast_nonneg w).trans hw_lo
  have h1 : |(if p2 then (1 : ℝ) else -1) *
      ((((mag * w) / B_LO : Nat) : ℝ) - ((mag : ℝ) * (w : ℝ)) / (B_LO : ℝ))| ≤ 1 := by
    rw [abs_mul, hp2_abs, one_mul]; exact hdiv_abs
  have h2 : |(sReal / (B_LO : ℝ)) * ((w : ℝ) - W)| ≤ wSlack := by
    rw [abs_mul, abs_div, abs_of_pos hBLO_pos]
    have hq : |sReal| / (B_LO : ℝ) ≤ 1 := (div_le_one hBLO_pos).mpr hsReal_abs
    have hw_abs : |(w : ℝ) - W| ≤ wSlack := by
      rw [abs_le]
      exact ⟨by linarith only [hw_lo, hw_hi, hSlack], by linarith only [hw_lo, hw_hi, hSlack]⟩
    calc (|sReal| / (B_LO : ℝ)) * |(w : ℝ) - W|
      _ ≤ 1 * wSlack := mul_le_mul hq hw_abs (abs_nonneg _) zero_le_one
      _ = wSlack := one_mul _
  have h3 : |W * ((sReal - (B_LO : ℝ) * trigVal) / (B_LO : ℝ))| ≤
      5 * ((w : ℝ) + wSlack) / (B_LO : ℝ) := by
    rw [abs_mul, abs_of_nonneg hW_nn, abs_div, abs_of_pos hBLO_pos, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hBLO_pos.le
    calc W * |sReal - (B_LO : ℝ) * trigVal|
      _ ≤ ((w : ℝ) + wSlack) * 5 := mul_le_mul hw_hi htrig (abs_nonneg _) (by positivity)
      _ = 5 * ((w : ℝ) + wSlack) := mul_comm _ _
  calc |(if p2 then (1 : ℝ) else -1) *
          ((((mag * w) / B_LO : Nat) : ℝ) - ((mag : ℝ) * (w : ℝ)) / (B_LO : ℝ)) +
        (sReal / (B_LO : ℝ)) * ((w : ℝ) - W) +
        W * ((sReal - (B_LO : ℝ) * trigVal) / (B_LO : ℝ))|
    _ ≤ |(if p2 then (1 : ℝ) else -1) *
          ((((mag * w) / B_LO : Nat) : ℝ) - ((mag : ℝ) * (w : ℝ)) / (B_LO : ℝ)) +
        (sReal / (B_LO : ℝ)) * ((w : ℝ) - W)| +
        |W * ((sReal - (B_LO : ℝ) * trigVal) / (B_LO : ℝ))| := abs_add_le _ _
    _ ≤ (|(if p2 then (1 : ℝ) else -1) *
          ((((mag * w) / B_LO : Nat) : ℝ) - ((mag : ℝ) * (w : ℝ)) / (B_LO : ℝ))| +
        |(sReal / (B_LO : ℝ)) * ((w : ℝ) - W)|) +
        |W * ((sReal - (B_LO : ℝ) * trigVal) / (B_LO : ℝ))| :=
        add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ (1 + wSlack) + 5 * ((w : ℝ) + wSlack) / (B_LO : ℝ) := add_le_add (add_le_add h1 h2) h3
    _ = 1 + wSlack + 5 * ((w : ℝ) + wSlack) / (B_LO : ℝ) := by ring

private theorem buildRadiusPoly_coeff_err_of_sc {r : RadiusEntry} {t₀ : ℝ} {sc : SinCosVal}
    (hRS : RadiusSound r) (hsc_ok : sc.ok = true)
    (hsinMag : sc.sinMag ≤ B_LO) (hcosMag : sc.cosMag ≤ B_LO)
    (hsin_err : |(sSigned (!sc.sinNeg) sc.sinMag).toReal - (B_LO : ℝ) * Real.sin (radReal r * t₀)| ≤ 5)
    (hcos_err : |(sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * Real.cos (radReal r * t₀)| ≤ 5) :
    let p := buildRadiusPoly r sc
    (∀ j : Nat, j < 5 →
      |(p.coeff (2 * j)).toReal - exactRadiusDeriv r t₀ (2 * j)| ≤
        3 + 5 * ((evenWeightEntry r j : ℝ) + 2) / (B_LO : ℝ)) ∧
    (∀ j : Nat, j < 5 →
      |(p.coeff (2 * j + 1)).toReal - exactRadiusDeriv r t₀ (2 * j + 1)| ≤
        2 + 5 * ((oddWeightEntry r j : ℝ) + 1) / (B_LO : ℝ)) := by
  dsimp only
  have hdSigned_split : (sSigned r.dPos r.dMag).toReal =
      (if r.dPos then (1 : ℝ) else -1) * (r.dMag : ℝ) := by
    rw [sSigned_toReal]; cases r.dPos <;> simp
  have hp_def :
      buildRadiusPoly r sc =
        ⟨true,
          sSigned (Bool.beq r.dPos (!sc.sinNeg)) ((sc.sinMag * r.we0) / B_LO),
          sSigned (Bool.beq r.dPos (!sc.cosNeg)) ((sc.cosMag * r.wo0) / B_LO),
          sSigned (!(Bool.beq r.dPos (!sc.sinNeg))) ((sc.sinMag * r.we1) / B_LO),
          sSigned (!(Bool.beq r.dPos (!sc.cosNeg))) ((sc.cosMag * r.wo1) / B_LO),
          sSigned (Bool.beq r.dPos (!sc.sinNeg)) ((sc.sinMag * r.we2) / B_LO),
          sSigned (Bool.beq r.dPos (!sc.cosNeg)) ((sc.cosMag * r.wo2) / B_LO),
          sSigned (!(Bool.beq r.dPos (!sc.sinNeg))) ((sc.sinMag * r.we3) / B_LO),
          sSigned (!(Bool.beq r.dPos (!sc.cosNeg))) ((sc.cosMag * r.wo3) / B_LO),
          sSigned (Bool.beq r.dPos (!sc.sinNeg)) ((sc.sinMag * r.we4) / B_LO),
          sSigned (Bool.beq r.dPos (!sc.cosNeg)) ((sc.cosMag * r.wo4) / B_LO)⟩ := by
    unfold buildRadiusPoly
    simp only [hsc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nat_mul_def, nat_div_def]
  rw [hp_def]
  constructor
  · intro j hj
    rcases hRS.even_bounds j hj with ⟨he_lo, he_hi⟩
    let flip : Bool := decide (j % 2 = 1)
    have hsinSeq_eq : sinSeq (2 * j) (radReal r * t₀) =
        (if flip then (-1 : ℝ) else 1) * Real.sin (radReal r * t₀) := by
      dsimp [flip]
      rcases j with _ | _ | _ | _ | _ | j5
      · simp [sinSeq]
      · simp [sinSeq]
      · simp [sinSeq]
      · simp [sinSeq]
      · simp [sinSeq]
      · omega
    have hexact_eq : exactRadiusDeriv r t₀ (2 * j) =
        (if flip then (-1 : ℝ) else 1) * (if r.dPos then (1 : ℝ) else -1) *
          ((B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) / radReal r) *
          Real.sin (radReal r * t₀) := by
      unfold exactRadiusDeriv
      rw [hdSigned_split, hsinSeq_eq]
      ring
    have herr := signed_trunc_mul_err (p1 := r.dPos) (p2 := !sc.sinNeg) (flip := flip)
      (mag := sc.sinMag) (w := evenWeightEntry r j)
      (trigVal := Real.sin (radReal r * t₀))
      (W := (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j) / radReal r)
      (wSlack := 2)
      hsinMag hsin_err he_lo he_hi (by norm_num)
    rw [hexact_eq]
    rcases j with _ | _ | _ | _ | _ | j5
    · simp [flip, Poly10.coeff, evenWeightEntry] at herr ⊢; linarith only [herr]
    · simp [flip, Poly10.coeff, evenWeightEntry] at herr ⊢; linarith only [herr]
    · simp [flip, Poly10.coeff, evenWeightEntry] at herr ⊢; linarith only [herr]
    · simp [flip, Poly10.coeff, evenWeightEntry] at herr ⊢; linarith only [herr]
    · simp [flip, Poly10.coeff, evenWeightEntry] at herr ⊢; linarith only [herr]
    · omega
  · intro j hj
    rcases hRS.odd_bounds j hj with ⟨ho_lo, ho_hi⟩
    let flip : Bool := decide (j % 2 = 1)
    have hsinSeq_eq : sinSeq (2 * j + 1) (radReal r * t₀) =
        (if flip then (-1 : ℝ) else 1) * Real.cos (radReal r * t₀) := by
      dsimp [flip]
      rcases j with _ | _ | _ | _ | _ | j5
      · simp [sinSeq]
      · simp [sinSeq]
      · simp [sinSeq]
      · simp [sinSeq]
      · simp [sinSeq]
      · omega
    have hpow_div : (radReal r) ^ (2 * j + 1) / radReal r = (radReal r) ^ (2 * j) := by
      rw [pow_succ, mul_div_cancel_right₀ _ hRS.rad_pos.ne']
    have hexact_eq : exactRadiusDeriv r t₀ (2 * j + 1) =
        (if flip then (-1 : ℝ) else 1) * (if r.dPos then (1 : ℝ) else -1) *
          ((B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j)) *
          Real.cos (radReal r * t₀) := by
      unfold exactRadiusDeriv
      rw [hdSigned_split, hpow_div, hsinSeq_eq]
      ring
    have herr := signed_trunc_mul_err (p1 := r.dPos) (p2 := !sc.cosNeg) (flip := flip)
      (mag := sc.cosMag) (w := oddWeightEntry r j)
      (trigVal := Real.cos (radReal r * t₀))
      (W := (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ (2 * j))
      (wSlack := 1)
      hcosMag hcos_err ho_lo ho_hi (by norm_num)
    rw [hexact_eq]
    rcases j with _ | _ | _ | _ | _ | j5
    · simp [flip, Poly10.coeff, oddWeightEntry] at herr ⊢; linarith only [herr]
    · simp [flip, Poly10.coeff, oddWeightEntry] at herr ⊢; linarith only [herr]
    · simp [flip, Poly10.coeff, oddWeightEntry] at herr ⊢; linarith only [herr]
    · simp [flip, Poly10.coeff, oddWeightEntry] at herr ⊢; linarith only [herr]
    · simp [flip, Poly10.coeff, oddWeightEntry] at herr ⊢; linarith only [herr]
    · omega

theorem buildRadiusPoly_coeff_err {r : RadiusEntry} {t0Num : Nat}
    (hRS : RadiusSound r) (ht0 : t0Num ≤ T_TAIL_NUM)
    (hok : (buildRadiusPoly r (evalSinCosNat r.rHi t0Num)).ok = true) :
    let p := buildRadiusPoly r (evalSinCosNat r.rHi t0Num)
    let t₀ : ℝ := (t0Num : ℝ) / 64
    (∀ j : Nat, j < 5 →
      |(p.coeff (2 * j)).toReal - exactRadiusDeriv r t₀ (2 * j)| ≤
        3 + 5 * ((evenWeightEntry r j : ℝ) + 2) / (B_LO : ℝ)) ∧
    (∀ j : Nat, j < 5 →
      |(p.coeff (2 * j + 1)).toReal - exactRadiusDeriv r t₀ (2 * j + 1)| ≤
        2 + 5 * ((oddWeightEntry r j : ℝ) + 1) / (B_LO : ℝ)) := by
  have hsc_ex : ∃ sc : SinCosVal, evalSinCosNat r.rHi t0Num = sc := ⟨_, rfl⟩
  rcases hsc_ex with ⟨sc, hsc_eq⟩
  have hok_sc : (buildRadiusPoly r sc).ok = true := by rwa [← hsc_eq]
  have hsc_ok : sc.ok = true := by
    unfold buildRadiusPoly at hok_sc
    cases h : sc.ok
    · simp [h, badPoly10] at hok_sc
    · rfl
  have hsc_ok_orig : (evalSinCosNat r.rHi t0Num).ok = true := by rwa [hsc_eq]
  have hsc := evalSinCosNat_sound hRS.rHi_le hRS.le_rHi1 ht0 hsc_ok_orig
  dsimp only at hsc
  rw [hsc_eq] at hsc
  rcases hsc with ⟨hsinMag, hcosMag, hsin_err, hcos_err⟩
  have hres := buildRadiusPoly_coeff_err_of_sc hRS hsc_ok hsinMag hcosMag hsin_err hcos_err
  dsimp only at hres ⊢
  rwa [hsc_eq]

theorem sumRadiiPolyCount_raw_err {t0Num : Nat} (ht0 : t0Num ≤ T_TAIL_NUM) :
    ∀ (rs : List RadiusEntry) (k : Nat),
      k ≤ rs.length →
      (∀ r ∈ rs, RadiusSound r) →
      (sumRadiiPolyCount t0Num rs k).ok = true →
      (∀ j : Nat, j < 5 →
        |((sumRadiiPolyCount t0Num rs k).coeff (2 * j)).toReal -
          ((rs.take k).map fun r => exactRadiusDeriv r ((t0Num : ℝ) / 64) (2 * j)).sum| ≤
          3 * (k : ℝ) + 5 * (sumWeJTake j rs k : ℝ) / (B_LO : ℝ)) ∧
      (∀ j : Nat, j < 5 →
        |((sumRadiiPolyCount t0Num rs k).coeff (2 * j + 1)).toReal -
          ((rs.take k).map fun r => exactRadiusDeriv r ((t0Num : ℝ) / 64) (2 * j + 1)).sum| ≤
          2 * (k : ℝ) + 5 * (sumWoJTake j rs k : ℝ) / (B_LO : ℝ))
  | _, 0, _, _, _ => by
    have hz : ∀ rs : List RadiusEntry, sumRadiiPolyCount t0Num rs 0 = zeroPoly10 := by
      intro rs; cases rs <;> rfl
    rw [hz]
    constructor
    · intro j hj
      rw [zeroPoly10_coeff_toReal, sumWeJTake_eq j hj]
      simp
    · intro j hj
      rw [zeroPoly10_coeff_toReal, sumWoJTake_eq j hj]
      simp
  | [], k + 1, hk, _, _ => by simp at hk
  | r :: rest, k + 1, hk, hrads, hok => by
    have hr : RadiusSound r := hrads r List.mem_cons_self
    have hrest : ∀ x ∈ rest, RadiusSound x :=
      fun x hx => hrads x (List.mem_cons_of_mem r hx)
    have hsum_def : sumRadiiPolyCount t0Num (r :: rest) (k + 1) =
        addPoly10 (buildRadiusPoly r (evalSinCosNat r.rHi t0Num))
                  (sumRadiiPolyCount t0Num rest k) := rfl
    rw [hsum_def] at hok ⊢
    have hok_split : (buildRadiusPoly r (evalSinCosNat r.rHi t0Num)).ok = true ∧
        (sumRadiiPolyCount t0Num rest k).ok = true := by
      unfold addPoly10 at hok
      simpa using hok
    rcases buildRadiusPoly_coeff_err hr ht0 hok_split.1 with ⟨hr_even, hr_odd⟩
    rcases sumRadiiPolyCount_raw_err ht0 rest k (by simpa using hk) hrest hok_split.2 with
      ⟨hih_even, hih_odd⟩
    constructor
    · intro j hj
      rw [addPoly10_coeff_toReal, List.take_succ_cons, List.map_cons, List.sum_cons]
      have hwe_cons : (sumWeJTake j (r :: rest) (k + 1) : ℝ) =
          ((evenWeightEntry r j : ℝ) + 2) + (sumWeJTake j rest k : ℝ) := by
        rw [sumWeJTake_eq j hj, sumWeJTake_eq j hj]
        simp
      rw [hwe_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hr_even j hj
      have h2 := hih_even j hj
      calc |((buildRadiusPoly r (evalSinCosNat r.rHi t0Num)).coeff (2 * j)).toReal +
              ((sumRadiiPolyCount t0Num rest k).coeff (2 * j)).toReal -
              (exactRadiusDeriv r ((t0Num : ℝ) / 64) (2 * j) +
                ((rest.take k).map fun x => exactRadiusDeriv x ((t0Num : ℝ) / 64) (2 * j)).sum)|
        _ = |(((buildRadiusPoly r (evalSinCosNat r.rHi t0Num)).coeff (2 * j)).toReal -
                exactRadiusDeriv r ((t0Num : ℝ) / 64) (2 * j)) +
              (((sumRadiiPolyCount t0Num rest k).coeff (2 * j)).toReal -
                ((rest.take k).map fun x => exactRadiusDeriv x ((t0Num : ℝ) / 64) (2 * j)).sum)| := by
            ring_nf
        _ ≤ |((buildRadiusPoly r (evalSinCosNat r.rHi t0Num)).coeff (2 * j)).toReal -
                exactRadiusDeriv r ((t0Num : ℝ) / 64) (2 * j)| +
              |((sumRadiiPolyCount t0Num rest k).coeff (2 * j)).toReal -
                ((rest.take k).map fun x => exactRadiusDeriv x ((t0Num : ℝ) / 64) (2 * j)).sum| :=
            abs_add_le _ _
        _ ≤ (3 + 5 * ((evenWeightEntry r j : ℝ) + 2) / (B_LO : ℝ)) +
              (3 * (k : ℝ) + 5 * (sumWeJTake j rest k : ℝ) / (B_LO : ℝ)) := add_le_add h1 h2
        _ = 3 * ((k : ℝ) + 1) +
              5 * (((evenWeightEntry r j : ℝ) + 2) + (sumWeJTake j rest k : ℝ)) / (B_LO : ℝ) := by
            ring
    · intro j hj
      rw [addPoly10_coeff_toReal, List.take_succ_cons, List.map_cons, List.sum_cons]
      have hwo_cons : (sumWoJTake j (r :: rest) (k + 1) : ℝ) =
          ((oddWeightEntry r j : ℝ) + 1) + (sumWoJTake j rest k : ℝ) := by
        rw [sumWoJTake_eq j hj, sumWoJTake_eq j hj]
        simp
      rw [hwo_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hr_odd j hj
      have h2 := hih_odd j hj
      calc |((buildRadiusPoly r (evalSinCosNat r.rHi t0Num)).coeff (2 * j + 1)).toReal +
              ((sumRadiiPolyCount t0Num rest k).coeff (2 * j + 1)).toReal -
              (exactRadiusDeriv r ((t0Num : ℝ) / 64) (2 * j + 1) +
                ((rest.take k).map fun x => exactRadiusDeriv x ((t0Num : ℝ) / 64) (2 * j + 1)).sum)|
        _ = |(((buildRadiusPoly r (evalSinCosNat r.rHi t0Num)).coeff (2 * j + 1)).toReal -
                exactRadiusDeriv r ((t0Num : ℝ) / 64) (2 * j + 1)) +
              (((sumRadiiPolyCount t0Num rest k).coeff (2 * j + 1)).toReal -
                ((rest.take k).map fun x => exactRadiusDeriv x ((t0Num : ℝ) / 64) (2 * j + 1)).sum)| := by
            ring_nf
        _ ≤ |((buildRadiusPoly r (evalSinCosNat r.rHi t0Num)).coeff (2 * j + 1)).toReal -
                exactRadiusDeriv r ((t0Num : ℝ) / 64) (2 * j + 1)| +
              |((sumRadiiPolyCount t0Num rest k).coeff (2 * j + 1)).toReal -
                ((rest.take k).map fun x => exactRadiusDeriv x ((t0Num : ℝ) / 64) (2 * j + 1)).sum| :=
            abs_add_le _ _
        _ ≤ (2 + 5 * ((oddWeightEntry r j : ℝ) + 1) / (B_LO : ℝ)) +
              (2 * (k : ℝ) + 5 * (sumWoJTake j rest k : ℝ) / (B_LO : ℝ)) := add_le_add h1 h2
        _ = 2 * ((k : ℝ) + 1) +
              5 * (((oddWeightEntry r j : ℝ) + 1) + (sumWoJTake j rest k : ℝ)) / (B_LO : ℝ) := by
            ring

theorem sumRadiiPolyCount_delta_err {t0Num : Nat} (ht0 : t0Num ≤ T_TAIL_NUM)
    {rads : List RadiusEntry} {ts : TierSpec}
    (hrads : ∀ r ∈ rads, RadiusSound r)
    (hts : checkTierSpec rads.length rads ts = true)
    (hok : (sumRadiiPolyCount t0Num rads ts.keepCount).ok = true) :
    ∀ m : Nat, m < 10 →
      |((sumRadiiPolyCount t0Num rads ts.keepCount).coeff m).toReal -
        ((rads.take ts.keepCount).map fun r => exactRadiusDeriv r ((t0Num : ℝ) / 64) m).sum| ≤
        (ts.delta m : ℝ) := by
  unfold checkTierSpec at hts
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, nat_add_def, nat_mul_def] at hts
  rcases hts with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_le, _⟩, _⟩, hd0⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩, hd7⟩, hd8⟩, hd9⟩
  rcases sumRadiiPolyCount_raw_err ht0 rads ts.keepCount hk_le hrads hok with ⟨heven, hodd⟩
  have hB : 1 ≤ B_LO := by unfold B_LO; norm_num
  have he_step : ∀ (j d : Nat), j < 5 →
      d = 3 * ts.keepCount + cdivNat (5 * sumWeJTake j rads ts.keepCount) B_LO →
      3 * (ts.keepCount : ℝ) + 5 * (sumWeJTake j rads ts.keepCount : ℝ) / (B_LO : ℝ) ≤ (d : ℝ) := by
    intro j d _ hd
    subst hd
    push_cast
    have hc := cdivNat_ge (5 * sumWeJTake j rads ts.keepCount) hB
    rw [Nat.cast_mul, Nat.cast_ofNat] at hc
    linarith only [hc]
  have ho_step : ∀ (j d : Nat), j < 5 →
      d = 2 * ts.keepCount + cdivNat (5 * sumWoJTake j rads ts.keepCount) B_LO →
      2 * (ts.keepCount : ℝ) + 5 * (sumWoJTake j rads ts.keepCount : ℝ) / (B_LO : ℝ) ≤ (d : ℝ) := by
    intro j d _ hd
    subst hd
    push_cast
    have hc := cdivNat_ge (5 * sumWoJTake j rads ts.keepCount) hB
    rw [Nat.cast_mul, Nat.cast_ofNat] at hc
    linarith only [hc]
  intro m hm
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m10
  · exact (heven 0 (by norm_num)).trans (he_step 0 ts.delta0 (by norm_num) hd0)
  · exact (hodd 0 (by norm_num)).trans (ho_step 0 ts.delta1 (by norm_num) hd1)
  · exact (heven 1 (by norm_num)).trans (he_step 1 ts.delta2 (by norm_num) hd2)
  · exact (hodd 1 (by norm_num)).trans (ho_step 1 ts.delta3 (by norm_num) hd3)
  · exact (heven 2 (by norm_num)).trans (he_step 2 ts.delta4 (by norm_num) hd4)
  · exact (hodd 2 (by norm_num)).trans (ho_step 2 ts.delta5 (by norm_num) hd5)
  · exact (heven 3 (by norm_num)).trans (he_step 3 ts.delta6 (by norm_num) hd6)
  · exact (hodd 3 (by norm_num)).trans (ho_step 3 ts.delta7 (by norm_num) hd7)
  · exact (heven 4 (by norm_num)).trans (he_step 4 ts.delta8 (by norm_num) hd8)
  · exact (hodd 4 (by norm_num)).trans (ho_step 4 ts.delta9 (by norm_num) hd9)
  · omega

/-! ### Macro-Block Polynomial and Total Error Enclosure (`buildBlockPolyAndErr_sound`) -/

private theorem drop_radii_sin_abs_le {rs : List RadiusEntry}
    (hrs : ∀ r ∈ rs, RadiusSound r) (t : ℝ) :
    |(rs.map fun r =>
      (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
        Real.sin (radReal r * t)).sum| ≤ (sumWe0Drop rs : ℝ) := by
  rw [sumWe0Drop_eq]
  induction rs with
  | nil => simp
  | cons r rest ih =>
    have hr := hrs r List.mem_cons_self
    have hrest : ∀ x ∈ rest, RadiusSound x := fun x hx => hrs x (List.mem_cons_of_mem r hx)
    simp only [List.map_cons, List.sum_cons]
    have hterm :
        |(B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
          Real.sin (radReal r * t)| ≤ (r.we0 : ℝ) + 2 := by
      have hW_pos : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; norm_num
      have hBW_pos : (0 : ℝ) < (B_W : ℝ) := by unfold B_W; norm_num
      rw [abs_mul, abs_div, abs_mul, abs_of_pos hBW_pos, abs_div, abs_sInt_toReal,
        abs_of_pos hW_pos, abs_of_pos hr.rad_pos]
      have hmag : ((sSigned r.dPos r.dMag).mag : ℝ) = (r.dMag : ℝ) := rfl
      rw [hmag]
      have hw0 := (hr.even_bounds 0 (by norm_num)).2
      simp only [Nat.mul_zero, pow_zero, mul_one, evenWeightEntry] at hw0
      have hrad_pos : 0 < radReal r := hr.rad_pos
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans hw0
    exact (abs_add_le _ _).trans (add_le_add hterm (ih hrest))

private theorem kept_radii_taylor_rem_le {rs : List RadiusEntry}
    (hrs : ∀ r ∈ rs, RadiusSound r) {t₀ h s : ℝ} (hh : 0 ≤ h) (hs : |s| ≤ 1) :
    |(rs.map fun r =>
        (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
          Real.sin (radReal r * (t₀ + h * s))).sum -
      ∑ m ∈ Finset.range 10,
        ((rs.map fun r => exactRadiusDeriv r t₀ m).sum) *
          (h ^ m / (m.factorial : ℝ)) * s ^ m| ≤
      ((rs.map fun r => (r.wr10Ub : ℝ)).sum) * (h ^ 10 / (Nat.factorial 10 : ℝ)) := by
  induction rs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero, sub_self, abs_zero,
      le_refl]
  | cons r rest ih =>
    have hr := hrs r List.mem_cons_self
    have hrest : ∀ x ∈ rest, RadiusSound x := fun x hx => hrs x (List.mem_cons_of_mem r hx)
    simp only [List.map_cons, List.sum_cons]
    have hsum_split :
        (∑ m ∈ Finset.range 10,
          (exactRadiusDeriv r t₀ m + (rest.map fun x => exactRadiusDeriv x t₀ m).sum) *
            (h ^ m / (m.factorial : ℝ)) * s ^ m) =
        (∑ m ∈ Finset.range 10,
          exactRadiusDeriv r t₀ m * (h ^ m / (m.factorial : ℝ)) * s ^ m) +
        (∑ m ∈ Finset.range 10,
          (rest.map fun x => exactRadiusDeriv x t₀ m).sum *
            (h ^ m / (m.factorial : ℝ)) * s ^ m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum_split]
    have hsingle :
        |(B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * (t₀ + h * s)) -
          ∑ m ∈ Finset.range 10,
            exactRadiusDeriv r t₀ m * (h ^ m / (m.factorial : ℝ)) * s ^ m| ≤
        (r.wr10Ub : ℝ) * (h ^ 10 / (Nat.factorial 10 : ℝ)) := by
      let coeffR : ℝ := (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r
      have hpoly_eq :
          (∑ m ∈ Finset.range 10,
            exactRadiusDeriv r t₀ m * (h ^ m / (m.factorial : ℝ)) * s ^ m) =
          coeffR * ∑ m ∈ Finset.range 10,
            sinSeq m (radReal r * t₀) * (radReal r * (h * s)) ^ m / (m.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp [coeffR, exactRadiusDeriv]
        rw [mul_pow, mul_pow]
        ring
      rw [hpoly_eq]
      change |coeffR * Real.sin (radReal r * (t₀ + h * s)) -
        coeffR * ∑ m ∈ Finset.range 10,
          sinSeq m (radReal r * t₀) * (radReal r * (h * s)) ^ m / (m.factorial : ℝ)| ≤ _
      rw [← mul_sub, abs_mul]
      have hW_pos : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; norm_num
      have hBW_pos : (0 : ℝ) < (B_W : ℝ) := by unfold B_W; norm_num
      have hcoeff_abs : |coeffR| =
          (B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) / radReal r := by
        dsimp [coeffR]
        rw [abs_div, abs_mul, abs_of_pos hBW_pos, abs_div, abs_sInt_toReal, abs_of_pos hW_pos,
          abs_of_pos hr.rad_pos]
        rfl
      rw [hcoeff_abs]
      have htay := abs_sin_taylor10_sub_le (radReal r) t₀ (h * s)
      have hpow_le : |radReal r * (h * s)| ^ 10 ≤ (radReal r) ^ 10 * h ^ 10 := by
        rw [abs_mul, abs_mul, abs_of_pos hr.rad_pos, abs_of_nonneg hh, mul_pow, mul_pow]
        have hs10 : |s| ^ 10 ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
        have : (radReal r) ^ 10 * (h ^ 10 * |s| ^ 10) ≤ (radReal r) ^ 10 * (h ^ 10 * 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hs10 (by positivity)
        linarith only [this]
      have h1 :
          ((B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) / radReal r) *
            |Real.sin (radReal r * (t₀ + h * s)) -
              ∑ m ∈ Finset.range 10,
                sinSeq m (radReal r * t₀) * (radReal r * (h * s)) ^ m / (m.factorial : ℝ)| ≤
          ((B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) / radReal r) *
            ((radReal r) ^ 10 * h ^ 10 / (Nat.factorial 10 : ℝ)) := by
        have hrad_pos : 0 < radReal r := hr.rad_pos
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact htay.trans (div_le_div_of_nonneg_right hpow_le (by positivity))
      have hpow9 : ((B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) / radReal r) *
          ((radReal r) ^ 10 * h ^ 10 / (Nat.factorial 10 : ℝ)) =
          ((B_W : ℝ) * ((r.dMag : ℝ) / (W_DEN : ℝ)) * (radReal r) ^ 9) *
            (h ^ 10 / (Nat.factorial 10 : ℝ)) := by
        have hp10 : (radReal r) ^ 10 = (radReal r) ^ 9 * radReal r := pow_succ (radReal r) 9
        rw [hp10]
        field_simp [hr.rad_pos.ne']
      rw [hpow9] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hr.wr10_bound (by positivity))
    calc |((B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
              Real.sin (radReal r * (t₀ + h * s)) +
            (rest.map fun x =>
              (B_W : ℝ) * ((sSigned x.dPos x.dMag).toReal / (W_DEN : ℝ)) / radReal x *
                Real.sin (radReal x * (t₀ + h * s))).sum) -
          ((∑ m ∈ Finset.range 10,
              exactRadiusDeriv r t₀ m * (h ^ m / (m.factorial : ℝ)) * s ^ m) +
            (∑ m ∈ Finset.range 10,
              (rest.map fun x => exactRadiusDeriv x t₀ m).sum *
                (h ^ m / (m.factorial : ℝ)) * s ^ m))|
      _ = |((B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
              Real.sin (radReal r * (t₀ + h * s)) -
            ∑ m ∈ Finset.range 10,
              exactRadiusDeriv r t₀ m * (h ^ m / (m.factorial : ℝ)) * s ^ m) +
          ((rest.map fun x =>
              (B_W : ℝ) * ((sSigned x.dPos x.dMag).toReal / (W_DEN : ℝ)) / radReal x *
                Real.sin (radReal x * (t₀ + h * s))).sum -
            ∑ m ∈ Finset.range 10,
              (rest.map fun x => exactRadiusDeriv x t₀ m).sum *
                (h ^ m / (m.factorial : ℝ)) * s ^ m)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (r.wr10Ub : ℝ) * (h ^ 10 / (Nat.factorial 10 : ℝ)) +
            ((rest.map fun x => (x.wr10Ub : ℝ)).sum) * (h ^ 10 / (Nat.factorial 10 : ℝ)) :=
          add_le_add hsingle (ih hrest)
      _ = ((r.wr10Ub : ℝ) + (rest.map fun x => (x.wr10Ub : ℝ)).sum) *
            (h ^ 10 / (Nat.factorial 10 : ℝ)) := by ring

private theorem scaled_div_coeff_err {approx : SInt} {exact : ℝ} {delta num den : Nat}
    (hden : 1 ≤ den)
    (herr : |approx.toReal - exact| ≤ (delta : ℝ)) :
    |(sTdivNat (sMulNat approx num) den).toReal - exact * ((num : ℝ) / (den : ℝ))| ≤
      (cdivNat (delta * num) den : ℝ) + 1 := by
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have htdiv := abs_sTdivNat_sub_div_le (sMulNat approx num) hden
  rw [sMulNat_toReal] at htdiv
  have hsplit :
      (sTdivNat (sMulNat approx num) den).toReal - exact * ((num : ℝ) / (den : ℝ)) =
      ((sTdivNat (sMulNat approx num) den).toReal - (approx.toReal * (num : ℝ)) / (den : ℝ)) +
      ((approx.toReal - exact) * (num : ℝ)) / (den : ℝ) := by
    ring
  rw [hsplit]
  have hq : |((approx.toReal - exact) * (num : ℝ)) / (den : ℝ)| ≤
      (cdivNat (delta * num) den : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos hden_pos, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) num)]
    have hmul : |approx.toReal - exact| * (num : ℝ) ≤ (delta : ℝ) * (num : ℝ) :=
      mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg num)
    have hdiv : |approx.toReal - exact| * (num : ℝ) / (den : ℝ) ≤
        ((delta * num : Nat) : ℝ) / (den : ℝ) := by
      rw [Nat.cast_mul]
      exact div_le_div_of_nonneg_right hmul hden_pos.le
    exact hdiv.trans (cdivNat_ge (delta * num) hden)
  calc |((sTdivNat (sMulNat approx num) den).toReal - (approx.toReal * (num : ℝ)) / (den : ℝ)) +
        ((approx.toReal - exact) * (num : ℝ)) / (den : ℝ)|
    _ ≤ |(sTdivNat (sMulNat approx num) den).toReal - (approx.toReal * (num : ℝ)) / (den : ℝ)| +
        |((approx.toReal - exact) * (num : ℝ)) / (den : ℝ)| := abs_add_le _ _
    _ ≤ 1 + (cdivNat (delta * num) den : ℝ) := add_le_add htdiv hq
    _ = (cdivNat (delta * num) den : ℝ) + 1 := add_comm _ _

private def blockGam (hdr : GlobalCertHeader) (sc0 : SinCosVal) : Nat → SInt :=
  let bInt : SInt := sSigned (!hdr.cosIsNeg) hdr.bScaled
  let c0Int : SInt := sSigned (!sc0.cosNeg) sc0.cosMag
  let s0Int : SInt := sSigned (!sc0.sinNeg) sc0.sinMag
  let betaC : SInt := sTdivNat (sMul bInt c0Int) B_LO
  let betaS : SInt := sTdivNat (sMul bInt s0Int) B_LO
  fun
  | 0 => betaC | 1 => sNeg betaS | 2 => sNeg betaC | 3 => betaS | 4 => betaC
  | 5 => sNeg betaS | 6 => sNeg betaC | 7 => betaS | 8 => betaC | _ => sNeg betaS

private def blockLin0 (hdr : GlobalCertHeader) (t0Num : Nat) : SInt :=
  sOfNat (Nat.div (Nat.mul (Nat.mul B_W hdr.zNum) t0Num) (Nat.mul 64 W_DEN))

private def blockLin1 (hdr : GlobalCertHeader) (hNum : Nat) : SInt :=
  sOfNat (Nat.div (Nat.mul (Nat.mul B_W hdr.zNum) hNum) (Nat.mul 64 W_DEN))

private def blockRadM (aPoly : Poly10) (hNum m : Nat) : SInt :=
  sTdivNat (sMulNat (aPoly.coeff m) (powNat hNum m)) (Nat.mul (powNat 64 m) (factNat m))

private def blockCosM (hdr : GlobalCertHeader) (sc0 : SinCosVal) (t0Num hNum m : Nat) : SInt :=
  if Nat.beq m 0 then
    sTdivNat (sMulNat (blockGam hdr sc0 0) t0Num) 64
  else
    let denC := Nat.mul (powNat 64 (Nat.add m 1)) (factNat m)
    let numC := sAdd (sMulNat (blockGam hdr sc0 m) t0Num)
                     (sMulNat (blockGam hdr sc0 (Nat.sub m 1)) (Nat.mul 64 m))
    sTdivNat (sMulNat numC (powNat hNum m)) denC

private def blockTermCoeff (hdr : GlobalCertHeader) (aPoly : Poly10) (sc0 : SinCosVal)
    (t0Num hNum m : Nat) : SInt :=
  let linM :=
    if Nat.beq m 0 then blockLin0 hdr t0Num
    else if Nat.beq m 1 then blockLin1 hdr hNum
    else sZero
  sAdd (sAdd (blockRadM aPoly hNum m) (blockCosM hdr sc0 t0Num hNum m)) linM

private def blockDeltaBeta (hdr : GlobalCertHeader) : Nat :=
  Nat.add 2 (cdivNat (Nat.mul 5 (Nat.add hdr.bScaled 1)) B_LO)

private def blockTermErr (hdr : GlobalCertHeader) (ts : TierSpec) (t0Num hNum m : Nat) : Nat :=
  let hm := powNat hNum m
  let denM := Nat.mul (powNat 64 m) (factNat m)
  let eRad := Nat.add (cdivNat (Nat.mul (ts.delta m) hm) denM) 1
  let eCos :=
    if Nat.beq m 0 then
      Nat.add (cdivNat (Nat.mul (blockDeltaBeta hdr) t0Num) 64) 1
    else
      let denC := Nat.mul (powNat 64 (Nat.add m 1)) (factNat m)
      Nat.add
        (cdivNat (Nat.mul (Nat.mul (blockDeltaBeta hdr) (Nat.add t0Num (Nat.mul 64 m))) hm) denC) 1
  Nat.add eRad eCos

private def blockPoly (hdr : GlobalCertHeader) (aPoly : Poly10) (sc0 : SinCosVal)
    (t0Num hNum : Nat) : Poly10 :=
  ⟨true,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 0,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 1,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 2,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 3,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 4,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 5,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 6,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 7,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 8,
    blockTermCoeff hdr aPoly sc0 t0Num hNum 9⟩

private def blockErrCoeffs (hdr : GlobalCertHeader) (ts : TierSpec) (t0Num hNum : Nat) : Nat :=
  Nat.add 2
    (Nat.add (blockTermErr hdr ts t0Num hNum 0)
    (Nat.add (blockTermErr hdr ts t0Num hNum 1)
    (Nat.add (blockTermErr hdr ts t0Num hNum 2)
    (Nat.add (blockTermErr hdr ts t0Num hNum 3)
    (Nat.add (blockTermErr hdr ts t0Num hNum 4)
    (Nat.add (blockTermErr hdr ts t0Num hNum 5)
    (Nat.add (blockTermErr hdr ts t0Num hNum 6)
    (Nat.add (blockTermErr hdr ts t0Num hNum 7)
    (Nat.add (blockTermErr hdr ts t0Num hNum 8)
             (blockTermErr hdr ts t0Num hNum 9))))))))))

private def blockETayRad (ts : TierSpec) (hNum : Nat) : Nat :=
  cdivNat (Nat.mul ts.prefWr10 (powNat hNum 10)) (Nat.mul (powNat 64 10) (factNat 10))

private def blockETayCos (hdr : GlobalCertHeader) (t0Num hNum : Nat) : Nat :=
  cdivNat
    (Nat.mul (Nat.mul (Nat.add hdr.bScaled 1) (Nat.add 640 (Nat.add t0Num hNum))) (powNat hNum 10))
    (Nat.mul (powNat 64 11) (factNat 10))

private def blockErrTotal (hdr : GlobalCertHeader) (ts : TierSpec) (t0Num hNum : Nat) : Nat :=
  Nat.add ts.remDrop
    (Nat.add (blockETayRad ts hNum)
      (Nat.add (blockETayCos hdr t0Num hNum) (blockErrCoeffs hdr ts t0Num hNum)))

private theorem buildBlockPolyAndErr_unfold_if (hdr : GlobalCertHeader) (rads : List RadiusEntry)
    (ts : TierSpec) (loNum hNum : Nat) :
    buildBlockPolyAndErr hdr rads ts loNum hNum =
      let t0Num := Nat.add loNum hNum
      let aPoly := sumRadiiPolyCount t0Num rads ts.keepCount
      let sc0 := evalSinCosNat B_HI t0Num
      if !(aPoly.ok && sc0.ok) then (badPoly10, 0)
      else (blockPoly hdr aPoly sc0 t0Num hNum, blockErrTotal hdr ts t0Num hNum) := rfl

private theorem buildBlockPolyAndErr_sound_core
    {hdr : GlobalCertHeader} {rads : List RadiusEntry}
    {ts : TierSpec} {loNum hNum : Nat} {validCuts : List ValidRealCut}
    {aPoly : Poly10} {sc0 : SinCosVal}
    (hrads : ∀ r ∈ rads, RadiusSound r)
    (hts_eqs : ts.keepCount ≤ rads.length ∧
      ts.remDrop = sumWe0Drop (rads.drop ts.keepCount) ∧
      (ts.prefWr10 : ℝ) = ((rads.take ts.keepCount).map fun r => (r.wr10Ub : ℝ)).sum)
    (haPoly_err : ∀ m : Nat, m < 10 →
      |(aPoly.coeff m).toReal -
        ((rads.take ts.keepCount).map fun r =>
          exactRadiusDeriv r (((loNum + hNum : Nat) : ℝ) / 64) m).sum| ≤
        (ts.delta m : ℝ))
    (hbScaled : (hdr.bScaled : ℝ) ≤ (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ∧
                (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ≤ (hdr.bScaled : ℝ) + 1)
    (h_scaled_eq : ∀ t : ℝ, 0 < t →
      (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
        ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * t +
        ((B_W : ℝ) * hdrCos hdr) * t * Real.cos t +
        (rads.map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * t)).sum)
    (hlo : 16 ≤ loNum)
    (hsin0_mag : sc0.sinMag ≤ B_LO) (hcos0_mag : sc0.cosMag ≤ B_LO)
    (hsin0_err : |(sSigned (!sc0.sinNeg) sc0.sinMag).toReal -
      (B_LO : ℝ) * Real.sin (((loNum + hNum : Nat) : ℝ) / 64)| ≤ 5)
    (hcos0_err : |(sSigned (!sc0.cosNeg) sc0.cosMag).toReal -
      (B_LO : ℝ) * Real.cos (((loNum + hNum : Nat) : ℝ) / 64)| ≤ 5) :
    let t0Num : Nat := loNum + hNum
    let t₀ : ℝ := (t0Num : ℝ) / 64
    let h : ℝ := (hNum : ℝ) / 64
    ∀ s : ℝ, |s| ≤ 1 →
      |(B_W : ℝ) * (t₀ + h * s) *
          dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts (t₀ + h * s) -
        (blockPoly hdr aPoly sc0 t0Num hNum).eval s| ≤
      (blockErrTotal hdr ts t0Num hNum : ℝ) := by
  dsimp only
  let t0Num : Nat := loNum + hNum
  let t₀ : ℝ := (t0Num : ℝ) / 64
  let h : ℝ := (hNum : ℝ) / 64
  let β : ℝ := (B_W : ℝ) * hdrCos hdr
  have hβ_eq : β = (if (!hdr.cosIsNeg) then (1 : ℝ) else -1) *
      ((B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ)) := by
    dsimp [β, hdrCos, hdrCosInt]
    rw [sSigned_toReal]
    cases hdr.cosIsNeg <;> simp <;> ring
  have hβ_abs : |β| ≤ ((hdr.bScaled + 1 : Nat) : ℝ) := by
    rw [hβ_eq, abs_mul]
    have h1 : |(if (!hdr.cosIsNeg) = true then (1 : ℝ) else -1)| = 1 := by
      cases hdr.cosIsNeg <;> norm_num
    have hW_nn : 0 ≤ (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) := by
      have hBW : (0 : ℝ) < (B_W : ℝ) := by unfold B_W; norm_num
      have hWD : (0 : ℝ) < (W_DEN : ℝ) := by unfold W_DEN; norm_num
      positivity
    rw [h1, one_mul, abs_of_nonneg hW_nn]
    push_cast
    exact hbScaled.2
  have hbeta_mul_eq : ∀ (p1 p2 : Bool) (w mag : Nat),
      sTdivNat (sMul (sSigned p1 w) (sSigned p2 mag)) B_LO =
      sSigned (Bool.beq p1 p2) ((mag * w) / B_LO) := by
    intro p1 p2 w mag
    cases p1 <;> cases p2 <;> simp [sTdivNat, sMul, sSigned, Nat.mul_comm]
  have hdeltaBeta_ge :
      1 + (1 : ℝ) + 5 * ((hdr.bScaled : ℝ) + 1) / (B_LO : ℝ) ≤ (blockDeltaBeta hdr : ℝ) := by
    unfold blockDeltaBeta
    simp only [nat_add_def, nat_mul_def]
    push_cast
    have hc := cdivNat_ge (5 * (hdr.bScaled + 1)) (b := B_LO) (by unfold B_LO; norm_num)
    push_cast at hc
    linarith only [hc]
  have hbetaC_err :
      |(sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
          (sSigned (!sc0.cosNeg) sc0.cosMag)) B_LO).toReal - β * Real.cos t₀| ≤
      (blockDeltaBeta hdr : ℝ) := by
    rw [hbeta_mul_eq, hβ_eq]
    have herr := signed_trunc_mul_err (p1 := !hdr.cosIsNeg) (p2 := !sc0.cosNeg) (flip := false)
      (mag := sc0.cosMag) (w := hdr.bScaled)
      (trigVal := Real.cos t₀)
      (W := (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ))
      (wSlack := 1)
      hcos0_mag hcos0_err hbScaled.1 hbScaled.2 zero_le_one
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at herr
    exact herr.trans hdeltaBeta_ge
  have hbetaS_err :
      |(sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
          (sSigned (!sc0.sinNeg) sc0.sinMag)) B_LO).toReal - β * Real.sin t₀| ≤
      (blockDeltaBeta hdr : ℝ) := by
    rw [hbeta_mul_eq, hβ_eq]
    have herr := signed_trunc_mul_err (p1 := !hdr.cosIsNeg) (p2 := !sc0.sinNeg) (flip := false)
      (mag := sc0.sinMag) (w := hdr.bScaled)
      (trigVal := Real.sin t₀)
      (W := (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ))
      (wSlack := 1)
      hsin0_mag hsin0_err hbScaled.1 hbScaled.2 zero_le_one
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at herr
    exact herr.trans hdeltaBeta_ge
  have hgam_err : ∀ m : Nat, m < 10 →
      |(blockGam hdr sc0 m).toReal - β * sinSeq (m + 1) t₀| ≤ (blockDeltaBeta hdr : ℝ) := by
    intro m hm
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m10
    · simpa [blockGam, sinSeq] using hbetaC_err
    · simp only [blockGam]; rw [sNeg_toReal]
      have : sinSeq 2 t₀ = -Real.sin t₀ := by simp [sinSeq]
      rw [this]
      have hneg : -(sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.sinNeg) sc0.sinMag)) B_LO).toReal - β * (-Real.sin t₀) =
          -((sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.sinNeg) sc0.sinMag)) B_LO).toReal - β * Real.sin t₀) := by ring
      rw [hneg, abs_neg]; exact hbetaS_err
    · simp only [blockGam]; rw [sNeg_toReal]
      have : sinSeq 3 t₀ = -Real.cos t₀ := by simp [sinSeq]
      rw [this]
      have hneg : -(sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.cosNeg) sc0.cosMag)) B_LO).toReal - β * (-Real.cos t₀) =
          -((sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.cosNeg) sc0.cosMag)) B_LO).toReal - β * Real.cos t₀) := by ring
      rw [hneg, abs_neg]; exact hbetaC_err
    · simpa [blockGam, sinSeq] using hbetaS_err
    · simpa [blockGam, sinSeq] using hbetaC_err
    · simp only [blockGam]; rw [sNeg_toReal]
      have : sinSeq 6 t₀ = -Real.sin t₀ := by simp [sinSeq]
      rw [this]
      have hneg : -(sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.sinNeg) sc0.sinMag)) B_LO).toReal - β * (-Real.sin t₀) =
          -((sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.sinNeg) sc0.sinMag)) B_LO).toReal - β * Real.sin t₀) := by ring
      rw [hneg, abs_neg]; exact hbetaS_err
    · simp only [blockGam]; rw [sNeg_toReal]
      have : sinSeq 7 t₀ = -Real.cos t₀ := by simp [sinSeq]
      rw [this]
      have hneg : -(sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.cosNeg) sc0.cosMag)) B_LO).toReal - β * (-Real.cos t₀) =
          -((sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.cosNeg) sc0.cosMag)) B_LO).toReal - β * Real.cos t₀) := by ring
      rw [hneg, abs_neg]; exact hbetaC_err
    · simpa [blockGam, sinSeq] using hbetaS_err
    · simpa [blockGam, sinSeq] using hbetaC_err
    · simp only [blockGam]; rw [sNeg_toReal]
      have : sinSeq 10 t₀ = -Real.sin t₀ := by simp [sinSeq]
      rw [this]
      have hneg : -(sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.sinNeg) sc0.sinMag)) B_LO).toReal - β * (-Real.sin t₀) =
          -((sTdivNat (sMul (sSigned (!hdr.cosIsNeg) hdr.bScaled)
            (sSigned (!sc0.sinNeg) sc0.sinMag)) B_LO).toReal - β * Real.sin t₀) := by ring
      rw [hneg, abs_neg]; exact hbetaS_err
    · omega
  intro s hs
  have hh_nn : 0 ≤ h := by dsimp [h]; positivity
  have hht : h ≤ t₀ := by
    dsimp [h, t₀, t0Num]
    have : (hNum : ℝ) ≤ ((loNum + hNum : Nat) : ℝ) := by exact_mod_cast (Nat.le_add_left hNum loNum)
    linarith only [this]
  have ht_pos : 0 < t₀ + h * s := by
    have hs_lo := (abs_le.mp hs).1
    have hhs_ge : -h ≤ h * s := by nlinarith only [hh_nn, hs_lo]
    have hloR : (16 : ℝ) ≤ (loNum : ℝ) := by exact_mod_cast hlo
    have ht0_sub : t₀ - h = (loNum : ℝ) / 64 := by dsimp [t₀, h, t0Num]; push_cast; ring
    linarith only [hhs_ge, hloR, ht0_sub]
  -- Per-degree coefficient bound `m < 10`
  have hrad_cos_coeff : ∀ m : Nat, m < 10 →
      let exactRadM :=
        ((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum *
          (h ^ m / (m.factorial : ℝ))
      let exactCosM :=
        β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) * (h ^ m / (m.factorial : ℝ))
      |(((blockRadM aPoly hNum m).toReal + (blockCosM hdr sc0 t0Num hNum m).toReal) -
        (exactRadM + exactCosM)) * s ^ m| ≤ (blockTermErr hdr ts t0Num hNum m : ℝ) := by
    intro m hm exactRadM exactCosM
    have hdenM_pos : 1 ≤ 64 ^ m * m.factorial :=
      Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.factorial_pos m)
    have hhm_div : ((hNum ^ m : Nat) : ℝ) / ((64 ^ m * m.factorial : Nat) : ℝ) =
        h ^ m / (m.factorial : ℝ) := by
      dsimp [h]; push_cast; rw [div_pow, div_div]
    have hradM_err : |(blockRadM aPoly hNum m).toReal - exactRadM| ≤
        (cdivNat (ts.delta m * hNum ^ m) (64 ^ m * m.factorial) : ℝ) + 1 := by
      unfold blockRadM
      simp only [nat_mul_def, powNat_eq, factNat_eq]
      dsimp [exactRadM]
      rw [← hhm_div]
      exact scaled_div_coeff_err hdenM_pos (haPoly_err m hm)
    have hcosM_err : |(blockCosM hdr sc0 t0Num hNum m).toReal - exactCosM| ≤
        (if m = 0 then (cdivNat (blockDeltaBeta hdr * t0Num) 64 : ℝ) + 1
         else (cdivNat (blockDeltaBeta hdr * (t0Num + 64 * m) * hNum ^ m)
                (64 ^ (m + 1) * m.factorial) : ℝ) + 1) := by
      unfold blockCosM
      simp only [nat_add_def, nat_mul_def, nat_sub_def, powNat_eq, factNat_eq, Nat.beq_eq]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [exactCosM, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        have hex : β * (t₀ * sinSeq 1 t₀) = (β * sinSeq 1 t₀) * ((t0Num : ℝ) / 64) := by
          dsimp [t₀]; ring
        rw [hex]
        exact scaled_div_coeff_err (by norm_num) (hgam_err 0 (by norm_num))
      · simp only [hm0, ↓reduceIte]
        have hm_pos : 1 ≤ m := by omega
        have hm1_lt : m - 1 < 10 := by omega
        have hm1_succ : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        let numC : SInt :=
          sAdd (sMulNat (blockGam hdr sc0 m) t0Num)
               (sMulNat (blockGam hdr sc0 (m - 1)) (64 * m))
        let exactNumC : ℝ :=
          (β * sinSeq (m + 1) t₀) * (t0Num : ℝ) + (β * sinSeq m t₀) * ((64 * m : Nat) : ℝ)
        have hnumC_err : |numC.toReal - exactNumC| ≤
            ((blockDeltaBeta hdr * (t0Num + 64 * m) : Nat) : ℝ) := by
          dsimp [numC, exactNumC]
          rw [sAdd_toReal, sMulNat_toReal, sMulNat_toReal]
          have hg1 := hgam_err m hm
          have hg2 := hgam_err (m - 1) hm1_lt
          rw [hm1_succ] at hg2
          have hsplit :
              (blockGam hdr sc0 m).toReal * (t0Num : ℝ) +
                (blockGam hdr sc0 (m - 1)).toReal * ((64 * m : Nat) : ℝ) -
                (β * sinSeq (m + 1) t₀ * (t0Num : ℝ) + β * sinSeq m t₀ * ((64 * m : Nat) : ℝ)) =
              ((blockGam hdr sc0 m).toReal - β * sinSeq (m + 1) t₀) * (t0Num : ℝ) +
              ((blockGam hdr sc0 (m - 1)).toReal - β * sinSeq m t₀) * ((64 * m : Nat) : ℝ) := by
            ring
          rw [hsplit]
          calc |((blockGam hdr sc0 m).toReal - β * sinSeq (m + 1) t₀) * (t0Num : ℝ) +
                ((blockGam hdr sc0 (m - 1)).toReal - β * sinSeq m t₀) * ((64 * m : Nat) : ℝ)|
            _ ≤ |((blockGam hdr sc0 m).toReal - β * sinSeq (m + 1) t₀) * (t0Num : ℝ)| +
                |((blockGam hdr sc0 (m - 1)).toReal - β * sinSeq m t₀) * ((64 * m : Nat) : ℝ)| :=
                abs_add_le _ _
            _ = |(blockGam hdr sc0 m).toReal - β * sinSeq (m + 1) t₀| * (t0Num : ℝ) +
                |(blockGam hdr sc0 (m - 1)).toReal - β * sinSeq m t₀| * ((64 * m : Nat) : ℝ) := by
                rw [abs_mul, abs_mul,
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t0Num),
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (64 * m))]
            _ ≤ (blockDeltaBeta hdr : ℝ) * (t0Num : ℝ) +
                (blockDeltaBeta hdr : ℝ) * ((64 * m : Nat) : ℝ) :=
                add_le_add
                  (mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg _))
                  (mul_le_mul_of_nonneg_right hg2 (Nat.cast_nonneg _))
            _ = ((blockDeltaBeta hdr * (t0Num + 64 * m) : Nat) : ℝ) := by push_cast; ring
        have hdenC_pos : 1 ≤ 64 ^ (m + 1) * m.factorial :=
          Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.factorial_pos m)
        have hexactCos_eq : exactCosM =
            exactNumC * (((hNum ^ m : Nat) : ℝ) / ((64 ^ (m + 1) * m.factorial : Nat) : ℝ)) := by
          dsimp [exactCosM, exactNumC, t₀, h]
          push_cast
          rw [pow_succ (64 : ℝ) m, div_pow]
          have h64m : (64 : ℝ) ^ m ≠ 0 := by positivity
          have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [h64m, hmf]
        rw [hexactCos_eq]
        exact scaled_div_coeff_err hdenC_pos hnumC_err
    have hsm_le : |s ^ m| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs
    have hsum_err :
        |((blockRadM aPoly hNum m).toReal + (blockCosM hdr sc0 t0Num hNum m).toReal) -
          (exactRadM + exactCosM)| ≤ (blockTermErr hdr ts t0Num hNum m : ℝ) := by
      have hsplit :
          ((blockRadM aPoly hNum m).toReal + (blockCosM hdr sc0 t0Num hNum m).toReal) -
            (exactRadM + exactCosM) =
          ((blockRadM aPoly hNum m).toReal - exactRadM) +
          ((blockCosM hdr sc0 t0Num hNum m).toReal - exactCosM) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have hboth := add_le_add hradM_err hcosM_err
      have hte : (blockTermErr hdr ts t0Num hNum m : ℝ) =
          ((cdivNat (ts.delta m * hNum ^ m) (64 ^ m * m.factorial) : ℝ) + 1) +
          (if m = 0 then (cdivNat (blockDeltaBeta hdr * t0Num) 64 : ℝ) + 1
           else (cdivNat (blockDeltaBeta hdr * (t0Num + 64 * m) * hNum ^ m)
                  (64 ^ (m + 1) * m.factorial) : ℝ) + 1) := by
        unfold blockTermErr
        simp only [nat_add_def, nat_mul_def, powNat_eq, factNat_eq, Nat.beq_eq]
        by_cases hm0 : m = 0
        · simp [hm0]
        · simp [hm0]
      rw [hte]
      exact hboth
    rw [abs_mul]
    calc |((blockRadM aPoly hNum m).toReal + (blockCosM hdr sc0 t0Num hNum m).toReal) -
          (exactRadM + exactCosM)| * |s ^ m|
      _ ≤ (blockTermErr hdr ts t0Num hNum m : ℝ) * 1 :=
          mul_le_mul hsum_err hsm_le (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (blockTermErr hdr ts t0Num hNum m : ℝ) := mul_one _
  -- Linear term bound (`≤ 2`)
  have hlin_err :
      |((blockLin0 hdr t0Num).toReal + (blockLin1 hdr hNum).toReal * s) -
        ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * (t₀ + h * s)| ≤ 2 := by
    have hdenL : 1 ≤ 64 * W_DEN := by unfold W_DEN; norm_num
    have ⟨hl0_a, hl0_b⟩ := nat_div_sub_le_one (B_W * hdr.zNum * t0Num) (64 * W_DEN) hdenL
    have ⟨hl1_a, hl1_b⟩ := nat_div_sub_le_one (B_W * hdr.zNum * hNum) (64 * W_DEN) hdenL
    have hl0_abs :
        |(blockLin0 hdr t0Num).toReal -
          ((B_W * hdr.zNum * t0Num : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)| ≤ 1 := by
      unfold blockLin0
      simp only [nat_mul_def, nat_div_def, sOfNat_toReal]
      rw [abs_le]
      exact ⟨by linarith only [hl0_a, hl0_b], by linarith only [hl0_a, hl0_b]⟩
    have hl1_abs :
        |(blockLin1 hdr hNum).toReal -
          ((B_W * hdr.zNum * hNum : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)| ≤ 1 := by
      unfold blockLin1
      simp only [nat_mul_def, nat_div_def, sOfNat_toReal]
      rw [abs_le]
      exact ⟨by linarith only [hl1_a, hl1_b], by linarith only [hl1_a, hl1_b]⟩
    have hlin_exact :
        ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * (t₀ + h * s) =
        ((B_W * hdr.zNum * t0Num : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ) +
        (((B_W * hdr.zNum * hNum : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)) * s := by
      dsimp [t₀, h]
      have hW_ne : (W_DEN : ℝ) ≠ 0 := by unfold W_DEN; norm_num
      push_cast
      field_simp [hW_ne]
    rw [hlin_exact]
    have hsplit :
        ((blockLin0 hdr t0Num).toReal + (blockLin1 hdr hNum).toReal * s) -
          (((B_W * hdr.zNum * t0Num : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ) +
            (((B_W * hdr.zNum * hNum : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)) * s) =
        ((blockLin0 hdr t0Num).toReal -
          ((B_W * hdr.zNum * t0Num : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)) +
        ((blockLin1 hdr hNum).toReal -
          ((B_W * hdr.zNum * hNum : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)) * s := by
      ring
    rw [hsplit]
    calc |((blockLin0 hdr t0Num).toReal -
            ((B_W * hdr.zNum * t0Num : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)) +
          ((blockLin1 hdr hNum).toReal -
            ((B_W * hdr.zNum * hNum : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)) * s|
      _ ≤ |(blockLin0 hdr t0Num).toReal -
            ((B_W * hdr.zNum * t0Num : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)| +
          |((blockLin1 hdr hNum).toReal -
            ((B_W * hdr.zNum * hNum : Nat) : ℝ) / ((64 * W_DEN : Nat) : ℝ)) * s| :=
          abs_add_le _ _
      _ ≤ 1 + 1 * 1 := by
          refine add_le_add hl0_abs ?_
          rw [abs_mul]
          exact mul_le_mul hl1_abs hs (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  -- Combine `(blockPoly ...).eval s` with the exact degree-9 Taylor polynomial + linear term
  let exactTayPoly : ℝ :=
    ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * (t₀ + h * s) +
    (∑ m ∈ Finset.range 10,
      (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum *
        (h ^ m / (m.factorial : ℝ)) +
       β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
        (h ^ m / (m.factorial : ℝ))) * s ^ m)
  have hpPoly_err :
      |(blockPoly hdr aPoly sc0 t0Num hNum).eval s - exactTayPoly| ≤
      (blockErrCoeffs hdr ts t0Num hNum : ℝ) := by
    have hp_eval :
        (blockPoly hdr aPoly sc0 t0Num hNum).eval s =
        ((blockLin0 hdr t0Num).toReal + (blockLin1 hdr hNum).toReal * s) +
        ∑ m ∈ Finset.range 10,
          ((blockRadM aPoly hNum m).toReal + (blockCosM hdr sc0 t0Num hNum m).toReal) * s ^ m := by
      unfold blockPoly Poly10.eval blockTermCoeff
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.beq_eq, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        sAdd_toReal, sZero_toReal]
      ring
    have hp_expand :
        (blockPoly hdr aPoly sc0 t0Num hNum).eval s - exactTayPoly =
        (((blockLin0 hdr t0Num).toReal + (blockLin1 hdr hNum).toReal * s) -
          ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * (t₀ + h * s)) +
        ∑ m ∈ Finset.range 10,
          (((blockRadM aPoly hNum m).toReal + (blockCosM hdr sc0 t0Num hNum m).toReal) -
           (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum *
              (h ^ m / (m.factorial : ℝ)) +
            β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
              (h ^ m / (m.factorial : ℝ)))) * s ^ m := by
      rw [hp_eval]
      dsimp [exactTayPoly]
      have hsub_sum :
          (∑ m ∈ Finset.range 10,
            ((blockRadM aPoly hNum m).toReal + (blockCosM hdr sc0 t0Num hNum m).toReal) * s ^ m) -
          (∑ m ∈ Finset.range 10,
            (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum *
              (h ^ m / (m.factorial : ℝ)) +
             β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
              (h ^ m / (m.factorial : ℝ))) * s ^ m) =
          ∑ m ∈ Finset.range 10,
            (((blockRadM aPoly hNum m).toReal + (blockCosM hdr sc0 t0Num hNum m).toReal) -
             (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum *
                (h ^ m / (m.factorial : ℝ)) +
              β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
                (h ^ m / (m.factorial : ℝ)))) * s ^ m := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      linarith only [hsub_sum]
    rw [hp_expand]
    have hsum10 :
        |∑ m ∈ Finset.range 10,
          (((blockRadM aPoly hNum m).toReal + (blockCosM hdr sc0 t0Num hNum m).toReal) -
           (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum *
              (h ^ m / (m.factorial : ℝ)) +
            β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
              (h ^ m / (m.factorial : ℝ)))) * s ^ m| ≤
        ∑ m ∈ Finset.range 10, (blockTermErr hdr ts t0Num hNum m : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun m hm => ?_
      exact hrad_cos_coeff m (Finset.mem_range.mp hm)
    have herrCoeffs_eq :
        (blockErrCoeffs hdr ts t0Num hNum : ℝ) =
        2 + ∑ m ∈ Finset.range 10, (blockTermErr hdr ts t0Num hNum m : ℝ) := by
      unfold blockErrCoeffs
      simp only [nat_add_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      push_cast
      ring
    rw [herrCoeffs_eq]
    exact (abs_add_le _ _).trans (add_le_add hlin_err hsum10)
  -- Bound the exact scaled `dualProfile` minus `exactTayPoly`
  have hscaled := h_scaled_eq (t₀ + h * s) ht_pos
  have hrads_split :
      (rads.map fun r =>
        (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
          Real.sin (radReal r * (t₀ + h * s))).sum =
      ((rads.take ts.keepCount).map fun r =>
        (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
          Real.sin (radReal r * (t₀ + h * s))).sum +
      ((rads.drop ts.keepCount).map fun r =>
        (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
          Real.sin (radReal r * (t₀ + h * s))).sum := by
    conv_lhs => rw [← List.take_append_drop ts.keepCount rads]
    rw [List.map_append, List.sum_append]
  have hdrop_err :
      |((rads.drop ts.keepCount).map fun r =>
        (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
          Real.sin (radReal r * (t₀ + h * s))).sum| ≤ (ts.remDrop : ℝ) := by
    rw [hts_eqs.2.1]
    exact drop_radii_sin_abs_le (fun r hr => hrads r (List.mem_of_mem_drop hr)) (t₀ + h * s)
  have hkept_err :
      |((rads.take ts.keepCount).map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * (t₀ + h * s))).sum -
        ∑ m ∈ Finset.range 10,
          (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum) *
            (h ^ m / (m.factorial : ℝ)) * s ^ m| ≤ (blockETayRad ts hNum : ℝ) := by
    have hraw := kept_radii_taylor_rem_le (rs := rads.take ts.keepCount) (t₀ := t₀)
      (fun r hr => hrads r (List.mem_of_mem_take hr)) hh_nn hs
    rw [← hts_eqs.2.2] at hraw
    have hrew :
        (ts.prefWr10 : ℝ) * (h ^ 10 / (Nat.factorial 10 : ℝ)) =
        ((ts.prefWr10 * hNum ^ 10 : Nat) : ℝ) / ((64 ^ 10 * Nat.factorial 10 : Nat) : ℝ) := by
      dsimp [h]; push_cast; rw [div_pow, mul_div_assoc, div_div]; ring
    rw [hrew] at hraw
    have hden10 : 1 ≤ 64 ^ 10 * Nat.factorial 10 :=
      Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.factorial_pos 10)
    have hdef : blockETayRad ts hNum =
        cdivNat (ts.prefWr10 * hNum ^ 10) (64 ^ 10 * Nat.factorial 10) := by
      unfold blockETayRad
      simp only [nat_mul_def, powNat_eq, factNat_eq]
    rw [hdef]
    exact hraw.trans (cdivNat_ge _ hden10)
  have hcos_tay_err :
      |β * (t₀ + h * s) * Real.cos (t₀ + h * s) -
        ∑ m ∈ Finset.range 10,
          β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
            (h ^ m / (m.factorial : ℝ)) * s ^ m| ≤ (blockETayCos hdr t0Num hNum : ℝ) := by
    have hfac_sum :
        (∑ m ∈ Finset.range 10,
          β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
            (h ^ m / (m.factorial : ℝ)) * s ^ m) =
        β * ∑ m ∈ Finset.range 10,
          (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) * (h * s) ^ m / (m.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    rw [hfac_sum, mul_assoc, ← mul_sub, abs_mul]
    have htay := abs_tCos_taylor10_sub_le hh_nn hht hs
    have hmul :
        |β| * |(t₀ + h * s) * Real.cos (t₀ + h * s) -
          ∑ m ∈ Finset.range 10,
            (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) * (h * s) ^ m / (m.factorial : ℝ)| ≤
        ((hdr.bScaled + 1 : Nat) : ℝ) * ((t₀ + h + 10) * h ^ 10 / (Nat.factorial 10 : ℝ)) :=
      mul_le_mul hβ_abs htay (abs_nonneg _) (Nat.cast_nonneg _)
    have hrew :
        ((hdr.bScaled + 1 : Nat) : ℝ) * ((t₀ + h + 10) * h ^ 10 / (Nat.factorial 10 : ℝ)) =
        (((hdr.bScaled + 1) * (640 + (t0Num + hNum)) * hNum ^ 10 : Nat) : ℝ) /
          ((64 ^ 11 * Nat.factorial 10 : Nat) : ℝ) := by
      dsimp [t₀, h]
      push_cast
      rw [div_pow]
      have hfac10_ne : (Nat.factorial 10 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 10)
      field_simp [hfac10_ne]
      ring
    rw [hrew] at hmul
    have hden11 : 1 ≤ 64 ^ 11 * Nat.factorial 10 :=
      Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.factorial_pos 10)
    have hdef : blockETayCos hdr t0Num hNum =
        cdivNat ((hdr.bScaled + 1) * (640 + (t0Num + hNum)) * hNum ^ 10)
          (64 ^ 11 * Nat.factorial 10) := by
      unfold blockETayCos
      simp only [nat_add_def, nat_mul_def, powNat_eq, factNat_eq]
    rw [hdef]
    exact hmul.trans (cdivNat_ge _ hden11)
  -- Final triangle inequality
  have htot_decomp :
      (B_W : ℝ) * (t₀ + h * s) *
        dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts (t₀ + h * s) -
        (blockPoly hdr aPoly sc0 t0Num hNum).eval s =
      ((rads.drop ts.keepCount).map fun r =>
        (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
          Real.sin (radReal r * (t₀ + h * s))).sum +
      (((rads.take ts.keepCount).map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * (t₀ + h * s))).sum -
        ∑ m ∈ Finset.range 10,
          (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum) *
            (h ^ m / (m.factorial : ℝ)) * s ^ m) +
      (β * (t₀ + h * s) * Real.cos (t₀ + h * s) -
        ∑ m ∈ Finset.range 10,
          β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
            (h ^ m / (m.factorial : ℝ)) * s ^ m) -
      ((blockPoly hdr aPoly sc0 t0Num hNum).eval s - exactTayPoly) := by
    rw [hscaled, hrads_split]
    dsimp [exactTayPoly, β]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    ring
  rw [htot_decomp]
  have herrTotal_eq :
      (blockErrTotal hdr ts t0Num hNum : ℝ) =
      (ts.remDrop : ℝ) + (blockETayRad ts hNum : ℝ) + (blockETayCos hdr t0Num hNum : ℝ) +
        (blockErrCoeffs hdr ts t0Num hNum : ℝ) := by
    unfold blockErrTotal
    simp only [nat_add_def]
    push_cast
    ring
  rw [herrTotal_eq]
  calc |((rads.drop ts.keepCount).map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * (t₀ + h * s))).sum +
        (((rads.take ts.keepCount).map fun r =>
            (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
              Real.sin (radReal r * (t₀ + h * s))).sum -
          ∑ m ∈ Finset.range 10,
            (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum) *
              (h ^ m / (m.factorial : ℝ)) * s ^ m) +
        (β * (t₀ + h * s) * Real.cos (t₀ + h * s) -
          ∑ m ∈ Finset.range 10,
            β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
              (h ^ m / (m.factorial : ℝ)) * s ^ m) -
        ((blockPoly hdr aPoly sc0 t0Num hNum).eval s - exactTayPoly)|
    _ ≤ |((rads.drop ts.keepCount).map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * (t₀ + h * s))).sum +
        (((rads.take ts.keepCount).map fun r =>
            (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
              Real.sin (radReal r * (t₀ + h * s))).sum -
          ∑ m ∈ Finset.range 10,
            (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum) *
              (h ^ m / (m.factorial : ℝ)) * s ^ m) +
        (β * (t₀ + h * s) * Real.cos (t₀ + h * s) -
          ∑ m ∈ Finset.range 10,
            β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
              (h ^ m / (m.factorial : ℝ)) * s ^ m)| +
        |(blockPoly hdr aPoly sc0 t0Num hNum).eval s - exactTayPoly| := abs_sub _ _
    _ ≤ (|((rads.drop ts.keepCount).map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * (t₀ + h * s))).sum +
        (((rads.take ts.keepCount).map fun r =>
            (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
              Real.sin (radReal r * (t₀ + h * s))).sum -
          ∑ m ∈ Finset.range 10,
            (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum) *
              (h ^ m / (m.factorial : ℝ)) * s ^ m)| +
        |β * (t₀ + h * s) * Real.cos (t₀ + h * s) -
          ∑ m ∈ Finset.range 10,
            β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
              (h ^ m / (m.factorial : ℝ)) * s ^ m|) +
        |(blockPoly hdr aPoly sc0 t0Num hNum).eval s - exactTayPoly| :=
        add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ ((|((rads.drop ts.keepCount).map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * (t₀ + h * s))).sum| +
        |((rads.take ts.keepCount).map fun r =>
            (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
              Real.sin (radReal r * (t₀ + h * s))).sum -
          ∑ m ∈ Finset.range 10,
            (((rads.take ts.keepCount).map fun r => exactRadiusDeriv r t₀ m).sum) *
              (h ^ m / (m.factorial : ℝ)) * s ^ m|) +
        |β * (t₀ + h * s) * Real.cos (t₀ + h * s) -
          ∑ m ∈ Finset.range 10,
            β * (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) *
              (h ^ m / (m.factorial : ℝ)) * s ^ m|) +
        |(blockPoly hdr aPoly sc0 t0Num hNum).eval s - exactTayPoly| :=
        add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)
    _ ≤ (((ts.remDrop : ℝ) + (blockETayRad ts hNum : ℝ)) + (blockETayCos hdr t0Num hNum : ℝ)) +
          (blockErrCoeffs hdr ts t0Num hNum : ℝ) :=
        add_le_add (add_le_add (add_le_add hdrop_err hkept_err) hcos_tay_err) hpPoly_err
    _ = (ts.remDrop : ℝ) + (blockETayRad ts hNum : ℝ) + (blockETayCos hdr t0Num hNum : ℝ) +
          (blockErrCoeffs hdr ts t0Num hNum : ℝ) := by ring

theorem buildBlockPolyAndErr_sound {hdr : GlobalCertHeader} {rads : List RadiusEntry}
    {ts : TierSpec} {loNum hNum : Nat} {validCuts : List ValidRealCut}
    (hrads : ∀ r ∈ rads, RadiusSound r)
    (hts : checkTierSpec rads.length rads ts = true)
    (hbScaled : (hdr.bScaled : ℝ) ≤ (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ∧
                (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ≤ (hdr.bScaled : ℝ) + 1)
    (h_scaled_eq : ∀ t : ℝ, 0 < t →
      (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
        ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * t +
        ((B_W : ℝ) * hdrCos hdr) * t * Real.cos t +
        (rads.map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * t)).sum)
    (hlo : 16 ≤ loNum) (_hh_pos : 1 ≤ hNum) (hhi : loNum + 2 * hNum ≤ T_TAIL_NUM)
    (hok : (buildBlockPolyAndErr hdr rads ts loNum hNum).1.ok = true) :
    let (pPoly, errTotal) := buildBlockPolyAndErr hdr rads ts loNum hNum
    let t₀ : ℝ := ((loNum + hNum : Nat) : ℝ) / 64
    let h : ℝ := (hNum : ℝ) / 64
    ∀ s : ℝ, |s| ≤ 1 →
      |(B_W : ℝ) * (t₀ + h * s) *
          dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts (t₀ + h * s) -
        pPoly.eval s| ≤ (errTotal : ℝ) := by
  have ht0_ub : loNum + hNum ≤ T_TAIL_NUM := by omega
  have hif := buildBlockPolyAndErr_unfold_if hdr rads ts loNum hNum
  dsimp only at hif
  rw [nat_add_def] at hif
  have ha_ex : ∃ aPoly : Poly10, sumRadiiPolyCount (loNum + hNum) rads ts.keepCount = aPoly :=
    ⟨_, rfl⟩
  have hsc_ex : ∃ sc0 : SinCosVal, evalSinCosNat B_HI (loNum + hNum) = sc0 := ⟨_, rfl⟩
  rcases ha_ex with ⟨aPoly, ha_eq⟩
  rcases hsc_ex with ⟨sc0, hsc_eq⟩
  rw [ha_eq, hsc_eq] at hif
  rw [hif] at hok ⊢
  have hok_pair : aPoly.ok = true ∧ sc0.ok = true := by
    cases ha : aPoly.ok <;> cases hs : sc0.ok
    · simp [ha, hs, badPoly10] at hok
    · simp [ha, hs, badPoly10] at hok
    · simp [ha, hs, badPoly10] at hok
    · exact ⟨rfl, rfl⟩
  have hcond_false : (!(aPoly.ok && sc0.ok)) = false := by
    rw [hok_pair.1, hok_pair.2]; rfl
  rw [hcond_false]
  dsimp only
  have hts_eqs : ts.keepCount ≤ rads.length ∧
      ts.remDrop = sumWe0Drop (rads.drop ts.keepCount) ∧
      (ts.prefWr10 : ℝ) = ((rads.take ts.keepCount).map fun r => (r.wr10Ub : ℝ)).sum := by
    unfold checkTierSpec at hts
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hts
    rcases hts with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk_le, hrem⟩, hwr10⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    rw [sumWe0DropAfter_eq] at hrem
    refine ⟨hk_le, hrem, ?_⟩
    rw [hwr10, sumWr10Take_eq]
  have ha_ok_orig : (sumRadiiPolyCount (loNum + hNum) rads ts.keepCount).ok = true := by
    rw [ha_eq]; exact hok_pair.1
  have haPoly_err := sumRadiiPolyCount_delta_err ht0_ub hrads hts ha_ok_orig
  rw [ha_eq] at haPoly_err
  have hsc_ok_orig : (evalSinCosNat B_HI (loNum + hNum)).ok = true := by
    rw [hsc_eq]; exact hok_pair.2
  have hsc0 := evalSinCosNat_sound (rHi := B_HI) (t0Num := loNum + hNum) (r := 1)
    (by simp) (by unfold B_HI; norm_num) ht0_ub hsc_ok_orig
  dsimp only at hsc0
  rw [one_mul, hsc_eq] at hsc0
  rcases hsc0 with ⟨hsin0_mag, hcos0_mag, hsin0_err, hcos0_err⟩
  exact buildBlockPolyAndErr_sound_core hrads hts_eqs haPoly_err hbScaled h_scaled_eq
    hlo hsin0_mag hcos0_mag hsin0_err hcos0_err

/-! ### `checkMacroBlock`, `checkBlockChain`, and Master Global + Block-Chain Soundness -/

theorem checkMacroBlock_sound {hdr : GlobalCertHeader} {rads : List RadiusEntry}
    {tiers : List TierSpec} {validCuts : List ValidRealCut}
    (hrads : ∀ r ∈ rads, RadiusSound r)
    (htiers : ∀ ts ∈ tiers, checkTierSpec rads.length rads ts = true)
    (hbScaled : (hdr.bScaled : ℝ) ≤ (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ∧
                (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ≤ (hdr.bScaled : ℝ) + 1)
    (h_scaled_eq : ∀ t : ℝ, 0 < t →
      (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
        ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * t +
        ((B_W : ℝ) * hdrCos hdr) * t * Real.cos t +
        (rads.map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * t)).sum)
    {blk : MacroBlock}
    (hblk : checkMacroBlock hdr rads tiers blk = true) :
    ∀ t : ℝ, (blk.loNum : ℝ) / 64 ≤ t → t ≤ ((blk.loNum + 2 * blk.hNum : Nat) : ℝ) / 64 →
      0 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t := by
  unfold checkMacroBlock at hblk
  simp only [nat_add_def, nat_mul_def, listNthNat_zero] at hblk
  by_cases hcond : (Nat.ble 16 blk.loNum && Nat.ble 1 blk.hNum &&
      Nat.ble (blk.loNum + 2 * blk.hNum) T_TAIL_NUM && Nat.ble blk.subDepth 6) = true
  · rw [hcond] at hblk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hblk
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
    rcases hcond with ⟨⟨⟨hlo16, hh1⟩, hhi⟩, _⟩
    cases hts_get : tiers[blk.tierIdx]? with
    | none => rw [hts_get] at hblk; simp at hblk
    | some ts =>
      rw [hts_get] at hblk
      dsimp only at hblk
      have hts_mem : ts ∈ tiers := List.mem_of_getElem? hts_get
      have hts_ok : checkTierSpec rads.length rads ts = true := htiers ts hts_mem
      cases hpe : buildBlockPolyAndErr hdr rads ts blk.loNum blk.hNum with
      | mk pPoly errTotal =>
        rw [hpe] at hblk
        dsimp only at hblk
        cases hp_ok : pPoly.ok with
        | false => rw [hp_ok] at hblk; simp at hblk
        | true =>
          rw [hp_ok] at hblk
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hblk
          have hpok' : (buildBlockPolyAndErr hdr rads ts blk.loNum blk.hNum).1.ok = true := by
            rw [hpe, hp_ok]
          have hpoly_err := buildBlockPolyAndErr_sound hrads hts_ok hbScaled h_scaled_eq
            hlo16 hh1 hhi hpok'
          dsimp only at hpoly_err
          rw [hpe] at hpoly_err
          dsimp only at hpoly_err
          have hnSub : 1 ≤ powNat 2 blk.subDepth := by
            rw [powNat_eq]; exact Nat.pow_pos (by norm_num)
          have hsub_lb := checkSubdivCells_sound hnSub hblk
          intro t ht_lo ht_hi
          let t₀ : ℝ := ((blk.loNum + blk.hNum : Nat) : ℝ) / 64
          let h : ℝ := (blk.hNum : ℝ) / 64
          have hh_pos : 0 < h := by
            dsimp [h]; have : (0 : ℝ) < (blk.hNum : ℝ) := by exact_mod_cast hh1
            linarith only [this]
          let s : ℝ := (t - t₀) / h
          have ht_eq : t = t₀ + h * s := by
            dsimp [s]; rw [mul_div_cancel₀ _ hh_pos.ne']; ring
          have hs_abs : |s| ≤ 1 := by
            dsimp [s, t₀, h]
            rw [abs_div, abs_of_pos hh_pos, div_le_one hh_pos, abs_le]
            dsimp [h]
            push_cast at ht_lo ht_hi ⊢
            constructor <;> linarith only [ht_lo, ht_hi]
          have herr_s := hpoly_err s hs_abs
          have hlb_s := hsub_lb s hs_abs
          rw [← ht_eq] at herr_s
          have hscaled_nn :
              0 ≤ (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t := by
            have hlow := (abs_le.mp herr_s).1
            linarith only [hlow, hlb_s]
          have ht_pos : 0 < t := by
            have : (16 : ℝ) ≤ (blk.loNum : ℝ) := by exact_mod_cast hlo16
            linarith only [ht_lo, this]
          have hBWt : 0 < (B_W : ℝ) * t := by
            have : (0 : ℝ) < (B_W : ℝ) := by unfold B_W; norm_num
            exact mul_pos this ht_pos
          exact nonneg_of_mul_nonneg_right hscaled_nn hBWt
  · have hcf : (Nat.ble 16 blk.loNum && Nat.ble 1 blk.hNum &&
        Nat.ble (blk.loNum + 2 * blk.hNum) T_TAIL_NUM && Nat.ble blk.subDepth 6) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [hcf] at hblk
    simp at hblk

theorem checkBlockChain_sound {hdr : GlobalCertHeader} {rads : List RadiusEntry}
    {tiers : List TierSpec} {validCuts : List ValidRealCut}
    (hrads : ∀ r ∈ rads, RadiusSound r)
    (htiers : ∀ ts ∈ tiers, checkTierSpec rads.length rads ts = true)
    (hbScaled : (hdr.bScaled : ℝ) ≤ (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ∧
                (B_W : ℝ) * (hdr.cosAbsNum : ℝ) / (W_DEN : ℝ) ≤ (hdr.bScaled : ℝ) + 1)
    (h_scaled_eq : ∀ t : ℝ, 0 < t →
      (B_W : ℝ) * t * dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t =
        ((B_W : ℝ) * (hdr.zNum : ℝ) / (W_DEN : ℝ)) * t +
        ((B_W : ℝ) * hdrCos hdr) * t * Real.cos t +
        (rads.map fun r =>
          (B_W : ℝ) * ((sSigned r.dPos r.dMag).toReal / (W_DEN : ℝ)) / radReal r *
            Real.sin (radReal r * t)).sum) :
    ∀ {curLo endHi : Nat} {blocks : List MacroBlock},
      checkBlockChain hdr rads tiers curLo endHi blocks = true →
      ∀ t : ℝ, (curLo : ℝ) / 64 < t → t ≤ (endHi : ℝ) / 64 →
        0 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t
  | curLo, endHi, [], hchain, t, ht_lo, ht_hi => by
    simp only [checkBlockChain, Nat.beq_eq] at hchain
    subst hchain
    linarith only [ht_lo, ht_hi]
  | curLo, endHi, blk :: rest, hchain, t, ht_lo, ht_hi => by
    simp only [checkBlockChain, Bool.and_eq_true, Nat.beq_eq, nat_add_def, nat_mul_def] at hchain
    rcases hchain with ⟨⟨hlo_eq, hblk⟩, hrest⟩
    subst hlo_eq
    rcases le_or_gt t (((blk.loNum + 2 * blk.hNum : Nat) : ℝ) / 64) with hmid | hmid
    · exact checkMacroBlock_sound hrads htiers hbScaled h_scaled_eq hblk t ht_lo.le hmid
    · exact checkBlockChain_sound hrads htiers hbScaled h_scaled_eq hrest t hmid ht_hi

/-- **Master Soundness Theorem of the Finite Fixed-Point Taylor Dual Verifier**:
If `checkGlobalData hdr cuts rads tiers = true` and
`checkBlockChain hdr rads tiers 16 T_TAIL_NUM blocks = true`, then there exists a finite list
`validCuts : List ValidRealCut` of certified Boolean quadric cuts on `ℝ³` such that the dual
profile `dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts` satisfies
`1 ≤ H(0)` and `∀ t > 0, 0 ≤ H(t)`. -/
theorem dualProfile_valid_of_global_and_chain
    {hdr : GlobalCertHeader} {cuts : List RawCut}
    {rads : List RadiusEntry} {tiers : List TierSpec} {blocks : List MacroBlock}
    (hglobal : checkGlobalData hdr cuts rads tiers = true)
    (hchain : checkBlockChain hdr rads tiers 16 T_TAIL_NUM blocks = true) :
    ∃ validCuts : List ValidRealCut,
      1 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts 0 ∧
      (∀ t : ℝ, 0 < t → 0 ≤ dualProfile (hdrB hdr) (hdrA hdr) (hdrCos hdr) validCuts t) := by
  rcases checkGlobalData_master hglobal with
    ⟨validCuts, hrads, htiers, hbScaled, h_zero, h_origin, h_tail, h_scaled_eq⟩
  refine ⟨validCuts, h_zero, ?_⟩
  intro t ht0
  rcases le_or_gt t (1 / 4) with ht4 | ht4
  · exact h_origin t ht0 ht4
  · rcases le_or_gt (T_TAIL : ℝ) t with htt | htt
    · exact h_tail t htt
    · have h16 : ((16 : Nat) : ℝ) / 64 < t := by
        have : ((16 : Nat) : ℝ) / 64 = 1 / 4 := by norm_num
        rwa [this]
      have h667 : t ≤ (T_TAIL_NUM : ℝ) / 64 := by
        have : (T_TAIL_NUM : ℝ) / 64 = (T_TAIL : ℝ) := by unfold T_TAIL_NUM T_TAIL; norm_num
        rw [this]; exact htt.le
      exact checkBlockChain_sound hrads htiers hbScaled h_scaled_eq hchain t h16 h667

end

end TruthMines.UnitDistanceDensity3D
