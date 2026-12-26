module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RoundHodge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. `R_π`-Even Subspaces `SphereEvenH`, `SphereEvenMeanZeroH`, `SphereEvenL2H` -/
/-- Spin parameter ratio `c_b = b² / (1 + b²) ∈ [0, 1/2)` for `|b| < 1`. -/
def thetaSpinCoeff (b : ℝ) : ℝ :=
  b ^ 2 / (1 + b ^ 2)

lemma thetaSpinCoeff_nonneg (b : ℝ) : 0 ≤ thetaSpinCoeff b := by
  unfold thetaSpinCoeff; positivity

lemma thetaSpinCoeff_lt_half {b : ℝ} (hb : |b| < 1) : thetaSpinCoeff b < 1 / 2 := by
  unfold thetaSpinCoeff
  have hb_lt := abs_lt.mp hb
  have hb2 : b ^ 2 < 1 := by nlinarith [hb_lt.1, hb_lt.2]
  have hd : 0 < 1 + b ^ 2 := by positivity
  rw [div_lt_iff₀ hd]
  linarith

/-- Radial exponential scale `exp(c_b * (1 - u) / (1 + u))` of `Θ_b`. -/
def thetaExpFactor (b u : ℝ) : ℝ :=
  Real.exp (thetaSpinCoeff b * (1 - u) / (1 + u))

lemma thetaExpFactor_pos (b u : ℝ) : 0 < thetaExpFactor b u :=
  Real.exp_pos _

lemma thetaExpFactor_le_exp_half {b u : ℝ} (hb : |b| < 1) (hu : 0 ≤ u) :
    thetaExpFactor b u ≤ Real.exp (1 / 2) := by
  unfold thetaExpFactor
  apply Real.exp_le_exp.mpr
  have hc0 : 0 ≤ thetaSpinCoeff b := thetaSpinCoeff_nonneg b
  have hc : thetaSpinCoeff b < 1 / 2 := thetaSpinCoeff_lt_half hb
  have hd : 0 < 1 + u := by linarith
  have h1 : (1 - u) / (1 + u) ≤ 1 := by
    rw [div_le_iff₀ hd]; linarith
  calc thetaSpinCoeff b * (1 - u) / (1 + u)
      = thetaSpinCoeff b * ((1 - u) / (1 + u)) := mul_div_assoc _ _ _
    _ ≤ thetaSpinCoeff b * 1 := mul_le_mul_of_nonneg_left h1 hc0
    _ ≤ 1 / 2 := by linarith

/-- Squared-radius map `Ψ_b(u) = u * (thetaExpFactor b u)²` on `(-1/2, ∞)`. -/
def thetaRadialPsi (b u : ℝ) : ℝ :=
  u * (thetaExpFactor b u) ^ 2

lemma thetaRadialPsi_eq_exp (b u : ℝ) :
    thetaRadialPsi b u = u * Real.exp (2 * thetaSpinCoeff b * (1 - u) / (1 + u)) := by
  unfold thetaRadialPsi thetaExpFactor
  rw [sq, ← Real.exp_add]
  congr 2; ring

lemma contDiffOn_thetaRadialPsi (b : ℝ) {S : Set ℝ} (hS : ∀ u ∈ S, 1 + u ≠ 0) :
    ContDiffOn ℝ smoothOrder (thetaRadialPsi b) S := by
  have hfn : thetaRadialPsi b = fun u =>
      u * Real.exp (2 * thetaSpinCoeff b * (1 - u) / (1 + u)) :=
    funext (thetaRadialPsi_eq_exp b)
  rw [hfn]
  refine contDiffOn_id.mul (Real.contDiff_exp.comp_contDiffOn ?_)
  exact ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div
    (contDiffOn_const.add contDiffOn_id) hS)

/-- Explicit derivative of `thetaRadialPsi b` for `1 + u ≠ 0`. -/
def thetaRadialPsiDeriv (b u : ℝ) : ℝ :=
  Real.exp (2 * thetaSpinCoeff b * (1 - u) / (1 + u)) *
    ((1 + u) ^ 2 - 4 * thetaSpinCoeff b * u) / (1 + u) ^ 2

lemma hasDerivAt_thetaRadialPsi (b : ℝ) {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt (thetaRadialPsi b) (thetaRadialPsiDeriv b u) u := by
  have hfn : thetaRadialPsi b = fun x =>
      x * Real.exp ((2 * thetaSpinCoeff b) * ((1 - x) / (1 + x))) := by
    ext x; rw [thetaRadialPsi_eq_exp]; congr 2; ring
  rw [hfn]
  have hq : HasDerivAt (fun x : ℝ => (1 - x) / (1 + x)) (-2 / (1 + u) ^ 2) u := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have h2 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
    convert h1.div h2 hu using 1
    ring
  have hexp : HasDerivAt
      (fun x : ℝ => Real.exp ((2 * thetaSpinCoeff b) * ((1 - x) / (1 + x))))
      (Real.exp ((2 * thetaSpinCoeff b) * ((1 - u) / (1 + u))) *
        ((2 * thetaSpinCoeff b) * (-2 / (1 + u) ^ 2))) u := by
    exact (hq.const_mul (2 * thetaSpinCoeff b)).exp
  refine ((hasDerivAt_id u).fun_mul hexp).congr_deriv ?_
  dsimp [thetaRadialPsiDeriv]
  have he : (2 * thetaSpinCoeff b) * ((1 - u) / (1 + u)) =
      2 * thetaSpinCoeff b * (1 - u) / (1 + u) := (mul_div_assoc _ _ _).symm
  rw [he]
  field_simp [hu]; ring

lemma thetaRadialPsiDeriv_pos {b u : ℝ} (hb : |b| < 1) (hu : -1 / 2 < u) :
    0 < thetaRadialPsiDeriv b u := by
  unfold thetaRadialPsiDeriv
  have hc0 : 0 ≤ thetaSpinCoeff b := thetaSpinCoeff_nonneg b
  have hc : thetaSpinCoeff b < 1 / 2 := thetaSpinCoeff_lt_half hb
  have h1u : 0 < 1 + u := by linarith
  have hnum : 0 < (1 + u) ^ 2 - 4 * thetaSpinCoeff b * u := by
    have hid : (1 + u) ^ 2 - 4 * thetaSpinCoeff b * u =
        (1 - 2 * thetaSpinCoeff b) * (1 + 2 * u) + 2 * thetaSpinCoeff b + u ^ 2 := by ring
    rw [hid]
    have hfac : 0 < (1 - 2 * thetaSpinCoeff b) * (1 + 2 * u) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg u]
  positivity

lemma strictMonoOn_thetaRadialPsi {b : ℝ} (hb : |b| < 1) :
    StrictMonoOn (thetaRadialPsi b) (Ioi (-1 / 2 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (-1 / 2 : ℝ)) ?_ fun u hu => ?_
  · exact (contDiffOn_thetaRadialPsi b fun x hx => by
      have : -1 / 2 < x := hx; linarith).continuousOn
  · rw [interior_Ioi] at hu
    have hlt : -1 / 2 < u := hu
    rw [(hasDerivAt_thetaRadialPsi b (by linarith)).deriv]
    exact thetaRadialPsiDeriv_pos hb hlt

lemma thetaRadialPsi_zero (b : ℝ) : thetaRadialPsi b 0 = 0 := by
  simp [thetaRadialPsi]

lemma thetaRadialPsi_neg_quarter_lt_zero (b : ℝ) :
    thetaRadialPsi b (-1 / 4) < 0 := by
  unfold thetaRadialPsi
  have hp : 0 < (thetaExpFactor b (-1 / 4)) ^ 2 := sq_pos_of_pos (thetaExpFactor_pos b _)
  nlinarith

lemma exists_thetaRadialPsi_eq {b w : ℝ} (_hb : |b| < 1)
    (hw : thetaRadialPsi b (-1 / 4) < w) :
    ∃ u : ℝ, -1 / 4 < u ∧ thetaRadialPsi b u = w := by
  let c_b := thetaSpinCoeff b
  have hc0 : 0 ≤ c_b := thetaSpinCoeff_nonneg b
  let u_hi : ℝ := max 0 w * Real.exp (2 * c_b) + 1
  have hu_hi_pos : 0 < u_hi := by positivity
  have hpsi_hi : w < thetaRadialPsi b u_hi := by
    rw [thetaRadialPsi_eq_exp]
    have hd : 0 < 1 + u_hi := by linarith
    have hge_neg1 : (-1 : ℝ) ≤ (1 - u_hi) / (1 + u_hi) := by
      rw [le_div_iff₀ hd]; linarith
    have hexp_ge : Real.exp (-2 * c_b) ≤
        Real.exp (2 * c_b * (1 - u_hi) / (1 + u_hi)) := by
      apply Real.exp_le_exp.mpr
      calc -2 * c_b = (2 * c_b) * (-1) := by ring
        _ ≤ (2 * c_b) * ((1 - u_hi) / (1 + u_hi)) :=
          mul_le_mul_of_nonneg_left hge_neg1 (by linarith)
        _ = 2 * c_b * (1 - u_hi) / (1 + u_hi) := (mul_div_assoc _ _ _).symm
    have hprod : w + Real.exp (-2 * c_b) ≤
        u_hi * Real.exp (2 * c_b * (1 - u_hi) / (1 + u_hi)) := by
      calc w + Real.exp (-2 * c_b)
          ≤ max 0 w + Real.exp (-2 * c_b) := by linarith [le_max_right 0 w]
        _ = (max 0 w * Real.exp (2 * c_b) + 1) * Real.exp (-2 * c_b) := by
            rw [add_mul, one_mul, mul_assoc, ← Real.exp_add]
            simp
        _ ≤ u_hi * Real.exp (2 * c_b * (1 - u_hi) / (1 + u_hi)) :=
            mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hu_hi_pos)
    linarith [Real.exp_pos (-2 * c_b)]
  have hle_ends : (-1 / 4 : ℝ) ≤ u_hi := by linarith
  have hcont_icc : ContinuousOn (thetaRadialPsi b) (Icc (-1 / 4 : ℝ) u_hi) :=
    (contDiffOn_thetaRadialPsi b fun x hx => by linarith [hx.1]).continuousOn
  have hw_mem : w ∈ Icc (thetaRadialPsi b (-1 / 4)) (thetaRadialPsi b u_hi) :=
    ⟨le_of_lt hw, le_of_lt hpsi_hi⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hle_ends hcont_icc hw_mem
  refine ⟨u, lt_of_le_of_ne hu_mem.1 ?_, hu_eq⟩
  intro heq
  rw [← heq] at hu_eq
  linarith

/-- Inverse `Ψ_b⁻¹(w)` of `thetaRadialPsi b` on `(Ψ_b(-1/4), ∞) ⊇ [0, ∞)` for `|b| < 1`. -/
def thetaRadialInv (b w : ℝ) : ℝ :=
  by
    classical
    exact if h : |b| < 1 ∧ thetaRadialPsi b (-1 / 4) < w then
      (exists_thetaRadialPsi_eq h.1 h.2).choose
    else 0

lemma thetaRadialInv_spec {b w : ℝ} (hb : |b| < 1)
    (hw : thetaRadialPsi b (-1 / 4) < w) :
    -1 / 4 < thetaRadialInv b w ∧ thetaRadialPsi b (thetaRadialInv b w) = w := by
  have h : |b| < 1 ∧ thetaRadialPsi b (-1 / 4) < w := ⟨hb, hw⟩
  unfold thetaRadialInv
  simp only [h, and_self, ↓reduceDIte]
  exact (exists_thetaRadialPsi_eq hb hw).choose_spec

lemma thetaRadialInv_apply_psi {b u : ℝ} (hb : |b| < 1) (hu : -1 / 4 < u) :
    thetaRadialInv b (thetaRadialPsi b u) = u := by
  have hmono := strictMonoOn_thetaRadialPsi hb
  have hw : thetaRadialPsi b (-1 / 4) < thetaRadialPsi b u :=
    hmono (by norm_num : (-1 / 2 : ℝ) < -1 / 4) (by linarith : (-1 / 2 : ℝ) < u) hu
  obtain ⟨hu', heq⟩ := thetaRadialInv_spec hb hw
  exact hmono.injOn (by linarith : (-1 / 2 : ℝ) < thetaRadialInv b (thetaRadialPsi b u))
    (by linarith : (-1 / 2 : ℝ) < u) heq

lemma thetaRadialInv_nonneg {b w : ℝ} (hb : |b| < 1) (hw : 0 ≤ w) :
    0 ≤ thetaRadialInv b w := by
  have hw' : thetaRadialPsi b (-1 / 4) < w :=
    lt_of_lt_of_le (thetaRadialPsi_neg_quarter_lt_zero b) hw
  obtain ⟨hu_gt, heq⟩ := thetaRadialInv_spec hb hw'
  by_contra hlt
  have hneg : thetaRadialInv b w < 0 := not_le.mp hlt
  have hpsi_lt : thetaRadialPsi b (thetaRadialInv b w) < thetaRadialPsi b 0 :=
    (strictMonoOn_thetaRadialPsi hb) (by linarith : (-1 / 2 : ℝ) < thetaRadialInv b w)
      (by norm_num : (-1 / 2 : ℝ) < 0) hneg
  rw [heq, thetaRadialPsi_zero] at hpsi_lt
  linarith

lemma contDiffOn_thetaRadialInv {b : ℝ} (hb : |b| < 1) :
    ContDiffOn ℝ smoothOrder (thetaRadialInv b) (Ioi (thetaRadialPsi b (-1 / 4))) := by
  have hopen_src : IsOpen (Ioi (-1 / 2 : ℝ)) := isOpen_Ioi
  have hopen_q : IsOpen (Ioi (-1 / 4 : ℝ)) := isOpen_Ioi
  have hopen_tgt : IsOpen (Ioi (thetaRadialPsi b (-1 / 4))) := isOpen_Ioi
  intro w₀ hw₀
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hu₀_q, hpsi_u₀⟩ := thetaRadialInv_spec hb hw₀
  let u₀ : ℝ := thetaRadialInv b w₀
  have hu₀_half : (-1 / 2 : ℝ) < u₀ := by dsimp [u₀]; linarith
  have hf_cd : ContDiffAt ℝ smoothOrder (thetaRadialPsi b) u₀ :=
    (contDiffOn_thetaRadialPsi b (S := Ioi (-1 / 2 : ℝ)) fun x hx => by
      have : -1 / 2 < x := hx; linarith).contDiffAt (hopen_src.mem_nhds hu₀_half)
  let d₀ : ℝ := thetaRadialPsiDeriv b u₀
  have hd₀_pos : 0 < d₀ := thetaRadialPsiDeriv_pos hb hu₀_half
  have hd₀_ne : d₀ ≠ 0 := ne_of_gt hd₀_pos
  let f'_equiv : ℝ ≃L[ℝ] ℝ :=
    smulContinuousLinearEquiv d₀ hd₀_ne (ContinuousLinearEquiv.refl ℝ ℝ)
  have hf' : HasFDerivAt (thetaRadialPsi b) (f'_equiv : ℝ →L[ℝ] ℝ) u₀ := by
    have h1 := (hasDerivAt_thetaRadialPsi b (u := u₀) (by linarith)).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [f'_equiv, smulContinuousLinearEquiv, d₀, mul_comm]
  have hsm_ne : (smoothOrder : WithTop ℕ∞) ≠ 0 := by simp [smoothOrder]
  let e := hf_cd.toOpenPartialHomeomorph (thetaRadialPsi b) hf' hsm_ne
  have hu₀_esrc : u₀ ∈ e.source :=
    hf_cd.mem_toOpenPartialHomeomorph_source hf' hsm_ne
  have hw₀_etgt : thetaRadialPsi b u₀ ∈ e.target :=
    hf_cd.image_mem_toOpenPartialHomeomorph_target hf' hsm_ne
  have he_symm_u₀ : e.symm w₀ = u₀ := by
    have hpsi_eq : thetaRadialPsi b u₀ = w₀ := hpsi_u₀
    conv_lhs => rw [← hpsi_eq]
    exact e.left_inv hu₀_esrc
  have hloc_cd : ContDiffAt ℝ smoothOrder (hf_cd.localInverse hf' hsm_ne) w₀ := by
    have h1 := hf_cd.to_localInverse hf' hsm_ne
    dsimp [u₀] at h1
    rwa [hpsi_u₀] at h1
  refine hloc_cd.congr_of_eventuallyEq ?_
  have hetgt_nhds : e.target ∈ 𝓝 w₀ := by
    have hmem : w₀ ∈ e.target := by dsimp [u₀] at hw₀_etgt; rwa [hpsi_u₀] at hw₀_etgt
    exact e.open_target.mem_nhds hmem
  have hsymm_cont : ContinuousAt e.symm w₀ :=
    e.continuousOn_invFun.continuousAt hetgt_nhds
  have hpre_nhds : e.symm ⁻¹' Ioi (-1 / 4 : ℝ) ∈ 𝓝 w₀ :=
    hsymm_cont.preimage_mem_nhds (hopen_q.mem_nhds (by rw [he_symm_u₀]; exact hu₀_q))
  filter_upwards [hopen_tgt.mem_nhds hw₀, hetgt_nhds, hpre_nhds] with w hw_t hw_e hw_pre
  have hpsi_e : thetaRadialPsi b (e.symm w) = w := e.right_inv hw_e
  have he_gt : -1 / 4 < e.symm w := hw_pre
  have hinv_eq : thetaRadialInv b w = e.symm w := by
    conv_lhs => rw [← hpsi_e]
    exact thetaRadialInv_apply_psi hb he_gt
  exact hinv_eq

/-- Inverse radial scale `(thetaExpFactor b (thetaRadialInv b w))⁻¹` of `Θ_b⁻¹`. -/
def thetaInvScale (b w : ℝ) : ℝ :=
  (thetaExpFactor b (thetaRadialInv b w))⁻¹

lemma thetaInvScale_pos (b w : ℝ) : 0 < thetaInvScale b w :=
  inv_pos.mpr (thetaExpFactor_pos b _)

lemma contDiff_normSq2_smooth : ContDiff ℝ smoothOrder normSq2 :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)

/-- Forward global uniformization map `Θ_b(X, Y) = exp(c_b (1 - r²)/(1 + r²)) (X, Y)` on `Pt2`. -/
def thetaFwd (b : ℝ) (p : Pt2) : Pt2 :=
  (thetaExpFactor b (normSq2 p) * p.1, thetaExpFactor b (normSq2 p) * p.2)

/-- Inverse global uniformization map `Θ_b⁻¹` on `Pt2`. -/
def thetaInv (b : ℝ) (q : Pt2) : Pt2 :=
  (thetaInvScale b (normSq2 q) * q.1, thetaInvScale b (normSq2 q) * q.2)

lemma contDiff_thetaFwd (b : ℝ) : ContDiff ℝ smoothOrder (thetaFwd b) := by
  have hexp : ContDiff ℝ smoothOrder (fun p : Pt2 => thetaExpFactor b (normSq2 p)) := by
    unfold thetaExpFactor
    exact Real.contDiff_exp.comp
      (((contDiff_const.mul (contDiff_const.sub contDiff_normSq2_smooth)).div
        (contDiff_const.add contDiff_normSq2_smooth)
        fun p => one_add_normSq2_ne_zero p))
  exact (hexp.mul contDiff_fst).prodMk (hexp.mul contDiff_snd)

lemma contDiff_thetaInv {b : ℝ} (hb : |b| < 1) : ContDiff ℝ smoothOrder (thetaInv b) := by
  let U : Set ℝ := Ioi (thetaRadialPsi b (-1 / 4))
  have hmaps : MapsTo normSq2 Set.univ U := fun q _ =>
    lt_of_lt_of_le (thetaRadialPsi_neg_quarter_lt_zero b) (normSq2_nonneg q)
  have hu_cd : ContDiff ℝ smoothOrder (fun q : Pt2 => thetaRadialInv b (normSq2 q)) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_thetaRadialInv hb).comp contDiff_normSq2_smooth.contDiffOn hmaps
  have h1u_ne : ∀ q : Pt2, 1 + thetaRadialInv b (normSq2 q) ≠ 0 := fun q => by
    have hnn := thetaRadialInv_nonneg hb (normSq2_nonneg q)
    linarith
  have hscale : ContDiff ℝ smoothOrder (fun q : Pt2 => thetaInvScale b (normSq2 q)) := by
    have hfn : (fun q : Pt2 => thetaInvScale b (normSq2 q)) = fun q =>
        Real.exp (-(thetaSpinCoeff b * (1 - thetaRadialInv b (normSq2 q)) /
          (1 + thetaRadialInv b (normSq2 q)))) := by
      ext q; unfold thetaInvScale thetaExpFactor; rw [Real.exp_neg]
    rw [hfn]
    exact Real.contDiff_exp.comp
      (((contDiff_const.mul (contDiff_const.sub hu_cd)).div
        (contDiff_const.add hu_cd) h1u_ne).neg)
  exact (hscale.mul contDiff_fst).prodMk (hscale.mul contDiff_snd)

lemma normSq2_thetaFwd (b : ℝ) (p : Pt2) :
    normSq2 (thetaFwd b p) = thetaRadialPsi b (normSq2 p) := by
  unfold thetaFwd thetaRadialPsi normSq2
  dsimp; ring

lemma normSq2_thetaInv {b : ℝ} (hb : |b| < 1) (q : Pt2) :
    normSq2 (thetaInv b q) = thetaRadialInv b (normSq2 q) := by
  have hw : thetaRadialPsi b (-1 / 4) < normSq2 q :=
    lt_of_lt_of_le (thetaRadialPsi_neg_quarter_lt_zero b) (normSq2_nonneg q)
  obtain ⟨_, hpsi⟩ := thetaRadialInv_spec hb hw
  set u := thetaRadialInv b (normSq2 q) with hu_def
  have hne : thetaExpFactor b u ≠ 0 := ne_of_gt (thetaExpFactor_pos b u)
  change normSq2 ((thetaExpFactor b u)⁻¹ * q.1, (thetaExpFactor b u)⁻¹ * q.2) = u
  have h1 : normSq2 ((thetaExpFactor b u)⁻¹ * q.1, (thetaExpFactor b u)⁻¹ * q.2) =
      (thetaExpFactor b u)⁻¹ ^ 2 * normSq2 q := by
    unfold normSq2; dsimp; ring
  have hpsi_u : normSq2 q = u * (thetaExpFactor b u) ^ 2 := hpsi.symm
  rw [h1, hpsi_u]
  field_simp [hne]

lemma thetaInv_thetaFwd {b : ℝ} (hb : |b| < 1) (p : Pt2) :
    thetaInv b (thetaFwd b p) = p := by
  have hu : -1 / 4 < normSq2 p := lt_of_lt_of_le (by norm_num) (normSq2_nonneg p)
  have hinv_u : thetaRadialInv b (normSq2 (thetaFwd b p)) = normSq2 p := by
    rw [normSq2_thetaFwd]; exact thetaRadialInv_apply_psi hb hu
  have hne : thetaExpFactor b (normSq2 p) ≠ 0 := ne_of_gt (thetaExpFactor_pos b _)
  unfold thetaInv thetaInvScale
  rw [hinv_u]
  unfold thetaFwd
  ext <;> dsimp <;> field_simp [hne]

lemma thetaFwd_thetaInv {b : ℝ} (hb : |b| < 1) (q : Pt2) :
    thetaFwd b (thetaInv b q) = q := by
  have hnorm := normSq2_thetaInv hb q
  have hne : thetaExpFactor b (thetaRadialInv b (normSq2 q)) ≠ 0 :=
    ne_of_gt (thetaExpFactor_pos b _)
  unfold thetaFwd
  rw [hnorm]
  dsimp [thetaInv, thetaInvScale]
  ext <;> dsimp <;> field_simp [hne]

lemma thetaFwd_halfTurn2 (b : ℝ) (p : Pt2) :
    thetaFwd b (halfTurn2 p) = halfTurn2 (thetaFwd b p) := by
  have hn : normSq2 (halfTurn2 p) = normSq2 p := by
    unfold halfTurn2 normSq2; dsimp; ring
  unfold thetaFwd
  rw [hn]
  unfold halfTurn2
  ext <;> dsimp <;> ring

lemma thetaInv_halfTurn2 {b : ℝ} (hb : |b| < 1) (q : Pt2) :
    thetaInv b (halfTurn2 q) = halfTurn2 (thetaInv b q) := by
  apply (Equiv.ofBijective (thetaFwd b)
    ⟨fun x y h => by rw [← thetaInv_thetaFwd hb x, h, thetaInv_thetaFwd hb y],
     fun y => ⟨thetaInv b y, thetaFwd_thetaInv hb y⟩⟩).injective
  change thetaFwd b (thetaInv b (halfTurn2 q)) = thetaFwd b (halfTurn2 (thetaInv b q))
  rw [thetaFwd_thetaInv hb, thetaFwd_halfTurn2, thetaFwd_thetaInv hb]

lemma thetaFwd_stereoTransition2 (b : ℝ) {p : Pt2} (hp : normSq2 p ≠ 0) :
    thetaFwd b (stereoTransition2 p) = stereoTransition2 (thetaFwd b p) := by
  have he_ne : thetaExpFactor b (normSq2 p) ≠ 0 := ne_of_gt (thetaExpFactor_pos b _)
  have hexp_inv : thetaExpFactor b (normSq2 (stereoTransition2 p)) =
      (thetaExpFactor b (normSq2 p))⁻¹ := by
    rw [normSq2_stereoTransition2 hp]
    unfold thetaExpFactor
    rw [← Real.exp_neg]
    congr 1
    have h1 : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
    have h2 : 1 + 1 / normSq2 p ≠ 0 := by
      have hp_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp)
      positivity
    rw [div_eq_iff h2]
    apply eq_of_sub_eq_zero
    field_simp [hp, h1]
    ring
  have hnorm_th : normSq2 (thetaFwd b p) = (thetaExpFactor b (normSq2 p)) ^ 2 * normSq2 p := by
    unfold thetaFwd normSq2; dsimp; ring
  have h1 : thetaFwd b (stereoTransition2 p) =
      ((thetaExpFactor b (normSq2 p))⁻¹ * (p.1 / normSq2 p),
       (thetaExpFactor b (normSq2 p))⁻¹ * (p.2 / normSq2 p)) := by
    unfold thetaFwd
    rw [hexp_inv]
    rfl
  have h2 : stereoTransition2 (thetaFwd b p) =
      ((thetaExpFactor b (normSq2 p) * p.1) / ((thetaExpFactor b (normSq2 p)) ^ 2 * normSq2 p),
       (thetaExpFactor b (normSq2 p) * p.2) / ((thetaExpFactor b (normSq2 p)) ^ 2 * normSq2 p)) := by
    unfold stereoTransition2
    rw [hnorm_th]
    rfl
  rw [h1, h2]
  ext <;> dsimp <;> field_simp [hp, he_ne]

lemma thetaInv_stereoTransition2 {b : ℝ} (hb : |b| < 1) {q : Pt2} (hq : normSq2 q ≠ 0) :
    thetaInv b (stereoTransition2 q) = stereoTransition2 (thetaInv b q) := by
  have hne_inv : normSq2 (thetaInv b q) ≠ 0 := by
    intro h0
    have h1 : thetaFwd b (thetaInv b q) = thetaFwd b (0, 0) := by
      have hq0 : thetaInv b q = (0, 0) := by
        rcases hpair : thetaInv b q with ⟨x, y⟩
        rw [hpair] at h0
        unfold normSq2 at h0; dsimp at h0
        ext <;> dsimp <;> nlinarith [sq_nonneg x, sq_nonneg y]
      rw [hq0]
    rw [thetaFwd_thetaInv hb] at h1
    have hq_zero : normSq2 q = 0 := by
      rw [h1]; simp [thetaFwd, normSq2]
    exact hq hq_zero
  apply (Function.LeftInverse.injective (thetaInv_thetaFwd hb))
  rw [thetaFwd_thetaInv hb, thetaFwd_stereoTransition2 b hne_inv, thetaFwd_thetaInv hb]

private lemma exp_one_lt_three_aux : Real.exp 1 < 3 := by
  have h16 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    have h := Real.add_one_le_exp (-1 / 6 : ℝ)
    linarith
  have hle : Real.exp (1 / 6) ≤ 6 / 5 := by
    have hmul := mul_le_mul_of_nonneg_right h16 (le_of_lt (Real.exp_pos (1 / 6)))
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have hpow : (Real.exp (1 / 6)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 6
  have hexp1 : (Real.exp (1 / 6)) ^ 6 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp1] at hpow
  linarith [show ((6 / 5 : ℝ) ^ 6) < 3 by norm_num]

lemma thetaFwd_maps_disk3_to_box3 {b : ℝ} (hb : |b| < 1) {p : Pt2} (hp : normSq2 p < 3) :
    thetaFwd b p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := by
  have hexp_lt3 : Real.exp 1 < 3 := exp_one_lt_three_aux
  have he_le : (thetaExpFactor b (normSq2 p)) ^ 2 ≤ Real.exp 1 := by
    have h1 := thetaExpFactor_le_exp_half hb (normSq2_nonneg p)
    calc (thetaExpFactor b (normSq2 p)) ^ 2
        ≤ (Real.exp (1 / 2)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (thetaExpFactor_pos b _)) h1 2
      _ = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hnorm_lt9 : normSq2 (thetaFwd b p) < 9 := by
    rw [normSq2_thetaFwd]
    unfold thetaRadialPsi
    nlinarith [normSq2_nonneg p, sq_nonneg (thetaExpFactor b (normSq2 p))]
  rcases hpair : thetaFwd b p with ⟨x, y⟩
  rw [hpair] at hnorm_lt9
  unfold normSq2 at hnorm_lt9
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]

lemma thetaInv_maps_disk3_to_box3 {b : ℝ} (hb : |b| < 1) {q : Pt2} (hq : normSq2 q < 3) :
    thetaInv b q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3 := by
  have hexp_lt3 : Real.exp 1 < 3 := exp_one_lt_three_aux
  let u := thetaRadialInv b (normSq2 q)
  have hu_nn : 0 ≤ u := thetaRadialInv_nonneg hb (normSq2_nonneg q)
  have hpsi_u : thetaRadialPsi b u = normSq2 q :=
    (thetaRadialInv_spec hb
      (lt_of_lt_of_le (thetaRadialPsi_neg_quarter_lt_zero b) (normSq2_nonneg q))).2
  have hexp_ge : Real.exp (-1) ≤ Real.exp (2 * thetaSpinCoeff b * (1 - u) / (1 + u)) := by
    apply Real.exp_le_exp.mpr
    have hc : thetaSpinCoeff b < 1 / 2 := thetaSpinCoeff_lt_half hb
    have hc0 : 0 ≤ thetaSpinCoeff b := thetaSpinCoeff_nonneg b
    have hd : 0 < 1 + u := by linarith
    rw [le_div_iff₀ hd]
    nlinarith
  have hu_lt9 : u < 9 := by
    rw [thetaRadialPsi_eq_exp] at hpsi_u
    have h1 : u * Real.exp (-1) ≤ normSq2 q := by
      rw [← hpsi_u]
      exact mul_le_mul_of_nonneg_left hexp_ge hu_nn
    have h2 : u ≤ normSq2 q * Real.exp 1 := by
      calc u = (u * Real.exp (-1)) * Real.exp 1 := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ normSq2 q * Real.exp 1 :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos 1))
    nlinarith [normSq2_nonneg q]
  have hn_inv : normSq2 (thetaInv b q) < 9 := by
    rw [normSq2_thetaInv hb q]; exact hu_lt9
  rcases hpair : thetaInv b q with ⟨x, y⟩
  rw [hpair] at hn_inv
  unfold normSq2 at hn_inv
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- Precomposition of `f : SmoothSphereFn` with a global `stereoTransition2`-commuting `C^∞` map
`Θ : Pt2 → Pt2` preserving nonvanishing `normSq2`. -/
def SmoothSphereFn.compStereoMap (Θ : Pt2 → Pt2) (hΘ : ContDiff ℝ smoothOrder Θ)
    (hΘ_ne : ∀ {p : Pt2}, normSq2 p ≠ 0 → normSq2 (Θ p) ≠ 0)
    (hΘ_tr : ∀ {p : Pt2}, normSq2 p ≠ 0 → Θ (stereoTransition2 p) = stereoTransition2 (Θ p))
    (f : SmoothSphereFn) : SmoothSphereFn where
  chart c p := f.chart c (Θ p)
  smooth c := (f.smooth c).comp hΘ
  transition p hp := by
    rw [hΘ_tr hp, f.transition (Θ p) (hΘ_ne hp)]

@[simp] lemma SmoothSphereFn.compStereoMap_chart (Θ : Pt2 → Pt2) (hΘ : ContDiff ℝ smoothOrder Θ)
    (hΘ_ne : ∀ {p : Pt2}, normSq2 p ≠ 0 → normSq2 (Θ p) ≠ 0)
    (hΘ_tr : ∀ {p : Pt2}, normSq2 p ≠ 0 → Θ (stereoTransition2 p) = stereoTransition2 (Θ p))
    (f : SmoothSphereFn) (c : Bool) (p : Pt2) :
    (SmoothSphereFn.compStereoMap Θ hΘ hΘ_ne hΘ_tr f).chart c p = f.chart c (Θ p) := rfl

/-- Linear map `f ↦ f ∘ Θ` on `SmoothSphereFn`. -/
def compStereoMapLM (Θ : Pt2 → Pt2) (hΘ : ContDiff ℝ smoothOrder Θ)
    (hΘ_ne : ∀ {p : Pt2}, normSq2 p ≠ 0 → normSq2 (Θ p) ≠ 0)
    (hΘ_tr : ∀ {p : Pt2}, normSq2 p ≠ 0 → Θ (stereoTransition2 p) = stereoTransition2 (Θ p)) :
    SmoothSphereFn →ₗ[ℝ] SmoothSphereFn where
  toFun := SmoothSphereFn.compStereoMap Θ hΘ hΘ_ne hΘ_tr
  map_add' _ _ := by ext c p; rfl
  map_smul' _ _ := by ext c p; rfl

/-- Sobolev `H^s(S²)` boundedness of `compStereoMapLM` for any `stereoTransition2`-commuting
global `C^∞` diffeomorphism `(Θ, Θ_inv)` on `Pt2` mapping `stereoDisk2 3` into `[-3, 3]²`. -/
lemma exists_sphereSobolevInner_compStereoMap_le
    (Θ Θ_inv : Pt2 → Pt2)
    (hΘ : ContDiff ℝ smoothOrder Θ)
    (hΘ_inv : ContDiff ℝ smoothOrder Θ_inv)
    (hleft : ∀ p : Pt2, Θ_inv (Θ p) = p)
    (hΘ_ne : ∀ {p : Pt2}, normSq2 p ≠ 0 → normSq2 (Θ p) ≠ 0)
    (hΘ_tr : ∀ {p : Pt2}, normSq2 p ≠ 0 → Θ (stereoTransition2 p) = stereoTransition2 (Θ p))
    (hΘ_box : ∀ {p : Pt2}, normSq2 p < 3 → Θ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3)
    (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SmoothSphereFn,
      sphereSobolevInner s (compStereoMapLM Θ hΘ hΘ_ne hΘ_tr f)
        (compStereoMapLM Θ hΘ hΘ_ne hΘ_tr f) ≤
        C * sphereSobolevInner s f f := by
  let L := compStereoMapLM Θ hΘ hΘ_ne hΘ_tr
  induction s with
  | zero =>
    let B3 : Set Pt2 := Icc (-3 : ℝ) 3 ×ˢ Icc (-3 : ℝ) 3
    let D3 : Set Pt2 := {p : Pt2 | normSq2 p < 3}
    have hD3_open : IsOpen D3 :=
      isOpen_lt differentiable_normSq2.continuous continuous_const
    have hB3_cpt : IsCompact B3 := isCompact_Icc.prod isCompact_Icc
    have hD3_sub_B3 : D3 ⊆ B3 := fun ⟨x, y⟩ hp => by
      change x ^ 2 + y ^ 2 < 3 at hp
      exact ⟨⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
             ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩
    have hΘ_diff : Differentiable ℝ Θ := hΘ.differentiable (by simp [smoothOrder])
    have hΘi_diff : Differentiable ℝ Θ_inv := hΘ_inv.differentiable (by simp [smoothOrder])
    have hmat_eq : ∀ M : Pt2 →L[ℝ] Pt2,
        M = mat2CLM (M (1, 0)).1 (M (0, 1)).1 (M (1, 0)).2 (M (0, 1)).2 := by
      intro M
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ => ?_
      have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hxy]
      rw [map_add, map_smul, map_smul]
      exact Prod.ext (by simp [mat2CLM]; ring) (by simp [mat2CLM]; ring)
    have hdet_formula : ∀ p : Pt2,
        LinearMap.det (fderiv ℝ Θ p).toLinearMap =
          (fderiv ℝ Θ p (1, 0)).1 * (fderiv ℝ Θ p (0, 1)).2 -
          (fderiv ℝ Θ p (0, 1)).1 * (fderiv ℝ Θ p (1, 0)).2 := fun p => by
      have hm := hmat_eq (fderiv ℝ Θ p)
      conv_lhs => rw [hm]
      exact det_mat2CLM _ _ _ _
    have hdet_pos : ∀ p : Pt2, 0 < |LinearMap.det (fderiv ℝ Θ p).toLinearMap| := by
      intro p
      have hcomp : (fderiv ℝ Θ_inv (Θ p)).comp (fderiv ℝ Θ p) = ContinuousLinearMap.id ℝ Pt2 := by
        have hid : HasFDerivAt (Θ_inv ∘ Θ) (ContinuousLinearMap.id ℝ Pt2) p := by
          have heq : Θ_inv ∘ Θ = fun x : Pt2 => x := funext hleft
          rw [heq]
          exact hasFDerivAt_id p
        exact ((hΘi_diff (Θ p)).hasFDerivAt.comp p (hΘ_diff p).hasFDerivAt).unique hid
      let A := fderiv ℝ Θ_inv (Θ p)
      let B := fderiv ℝ Θ p
      have he10 := congrArg (fun M : Pt2 →L[ℝ] Pt2 => M (1, 0)) hcomp
      have he01 := congrArg (fun M : Pt2 →L[ℝ] Pt2 => M (0, 1)) hcomp
      have hB10 : B (1, 0) = (B (1, 0)).1 • ((1 : ℝ), (0 : ℝ)) + (B (1, 0)).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      have hB01 : B (0, 1) = (B (0, 1)).1 • ((1 : ℝ), (0 : ℝ)) + (B (0, 1)).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      change A (B (1, 0)) = (1, 0) at he10
      change A (B (0, 1)) = (0, 1) at he01
      rw [hB10, map_add, map_smul, map_smul] at he10
      rw [hB01, map_add, map_smul, map_smul] at he01
      have h11 : (B (1, 0)).1 * (A (1, 0)).1 + (B (1, 0)).2 * (A (0, 1)).1 = 1 :=
        congrArg Prod.fst he10
      have h21 : (B (1, 0)).1 * (A (1, 0)).2 + (B (1, 0)).2 * (A (0, 1)).2 = 0 :=
        congrArg Prod.snd he10
      have h12 : (B (0, 1)).1 * (A (1, 0)).1 + (B (0, 1)).2 * (A (0, 1)).1 = 0 :=
        congrArg Prod.fst he01
      have h22 : (B (0, 1)).1 * (A (1, 0)).2 + (B (0, 1)).2 * (A (0, 1)).2 = 1 :=
        congrArg Prod.snd he01
      have hmul : ((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2) *
          LinearMap.det (fderiv ℝ Θ p).toLinearMap = 1 := by
        rw [hdet_formula p]
        change ((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2) *
            ((B (1, 0)).1 * (B (0, 1)).2 - (B (0, 1)).1 * (B (1, 0)).2) = 1
        have hident :
            ((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2) *
              ((B (1, 0)).1 * (B (0, 1)).2 - (B (0, 1)).1 * (B (1, 0)).2) =
            ((B (1, 0)).1 * (A (1, 0)).1 + (B (1, 0)).2 * (A (0, 1)).1) *
              ((B (0, 1)).1 * (A (1, 0)).2 + (B (0, 1)).2 * (A (0, 1)).2) -
            ((B (0, 1)).1 * (A (1, 0)).1 + (B (0, 1)).2 * (A (0, 1)).1) *
              ((B (1, 0)).1 * (A (1, 0)).2 + (B (1, 0)).2 * (A (0, 1)).2) := by ring
        rw [hident, h11, h22, h12, h21]
        norm_num
      exact abs_pos.mpr (right_ne_zero_of_mul_eq_one hmul)
    have hdet_cont : Continuous (fun p : Pt2 => (|LinearMap.det (fderiv ℝ Θ p).toLinearMap|)⁻¹) := by
      have hfd_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ Θ) :=
        hΘ.fderiv_right (m := (⊤ : ℕ∞)) (by simp [smoothOrder])
      have hfd_c : Continuous (fderiv ℝ Θ) := hfd_cd.continuous
      have ha : Continuous (fun p : Pt2 => (fderiv ℝ Θ p (1, 0)).1) :=
        continuous_fst.comp ((ContinuousLinearMap.apply ℝ Pt2 (1, 0)).continuous.comp hfd_c)
      have hb : Continuous (fun p : Pt2 => (fderiv ℝ Θ p (0, 1)).1) :=
        continuous_fst.comp ((ContinuousLinearMap.apply ℝ Pt2 (0, 1)).continuous.comp hfd_c)
      have hc : Continuous (fun p : Pt2 => (fderiv ℝ Θ p (1, 0)).2) :=
        continuous_snd.comp ((ContinuousLinearMap.apply ℝ Pt2 (1, 0)).continuous.comp hfd_c)
      have hd : Continuous (fun p : Pt2 => (fderiv ℝ Θ p (0, 1)).2) :=
        continuous_snd.comp ((ContinuousLinearMap.apply ℝ Pt2 (0, 1)).continuous.comp hfd_c)
      have hfn : (fun p : Pt2 => (|LinearMap.det (fderiv ℝ Θ p).toLinearMap|)⁻¹) =
          fun p : Pt2 => (|(fderiv ℝ Θ p (1, 0)).1 * (fderiv ℝ Θ p (0, 1)).2 -
            (fderiv ℝ Θ p (0, 1)).1 * (fderiv ℝ Θ p (1, 0)).2|)⁻¹ := by
        ext p; rw [hdet_formula p]
      rw [hfn]
      exact (continuous_abs.comp ((ha.mul hd).sub (hb.mul hc))).inv₀
        fun p => by dsimp; rw [← hdet_formula p]; exact ne_of_gt (hdet_pos p)
    obtain ⟨M_inv, hM_inv⟩ := hB3_cpt.exists_bound_of_continuousOn hdet_cont.continuousOn
    let K_jac : ℝ := max 1 M_inv
    have hK_pos : 0 < K_jac := lt_of_lt_of_le zero_lt_one (le_max_left 1 M_inv)
    refine ⟨800 * K_jac, by positivity, fun f => ?_⟩
    let μ : Measure Pt2 := (volume : Measure ℝ).prod (volume : Measure ℝ)
    have : μ.IsAddHaarMeasure := inferInstance
    have hinj : Set.InjOn Θ D3 := fun x _ y _ hxy => by rw [← hleft x, hxy, hleft y]
    have h_each_chart : ∀ c : Bool,
        (∫ p : Pt2, psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p ∂μ) ≤
        400 * K_jac * sphereSobolevInner 0 f f := by
      intro c
      have hsupp : (∫ p : Pt2, psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p ∂μ) =
          ∫ p in D3, psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p ∂μ := by
        symm
        refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
        have hge3 : 3 ≤ normSq2 p := not_lt.mp hp
        rw [psiStereo2_eq_zero_of_ge (by linarith), zero_mul, zero_mul]
      rw [hsupp]
      have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
        (μ := μ) hD3_open.measurableSet (f := Θ) (f' := fderiv ℝ Θ)
        (fun p _ => (hΘ_diff p).hasFDerivAt.hasFDerivWithinAt)
        hinj (fun q => (f.chart c q) ^ 2)
      have hpt_le : ∀ p ∈ D3,
          psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p ≤
          (4 * K_jac) * (|LinearMap.det (fderiv ℝ Θ p).toLinearMap| * (f.chart c (Θ p)) ^ 2) := by
        intro p hp
        have hpsi : psiStereo2 p ≤ 1 := psiStereo2_le_one p
        have hrw : roundAreaWeight2 p ≤ 4 := by
          unfold roundAreaWeight2
          have hd : 1 ≤ (1 + normSq2 p) ^ 2 := by nlinarith [normSq2_nonneg p]
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hinv_le : (|LinearMap.det (fderiv ℝ Θ p).toLinearMap|)⁻¹ ≤ K_jac := by
          have h1 := hM_inv p (hD3_sub_B3 hp)
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hdet_pos p))] at h1
          exact h1.trans (le_max_right 1 M_inv)
        have h1_le_kd : 1 ≤ K_jac * |LinearMap.det (fderiv ℝ Θ p).toLinearMap| := by
          have hd := hdet_pos p
          have hm := mul_le_mul_of_nonneg_right hinv_le (le_of_lt hd)
          rwa [inv_mul_cancel₀ (ne_of_gt hd)] at hm
        have hprod_le : psiStereo2 p * roundAreaWeight2 p ≤ 4 := by
          nlinarith [psiStereo2_nonneg p, roundAreaWeight2_pos p]
        change psiStereo2 p * (f.chart c (Θ p) * f.chart c (Θ p)) * roundAreaWeight2 p ≤ _
        rw [← sq]
        nlinarith [sq_nonneg (f.chart c (Θ p))]
      have hint_lhs : IntegrableOn
          (fun p => psiStereo2 p * ((L f) * (L f)).chart c p * roundAreaWeight2 p) D3 μ :=
        (integrable_psiStereo2_chart ((L f) * (L f)) c).integrableOn
      have hjac_cont : Continuous (fun p : Pt2 =>
          (4 * K_jac) * (|LinearMap.det (fderiv ℝ Θ p).toLinearMap| * (f.chart c (Θ p)) ^ 2)) := by
        have habs_c : Continuous (fun p : Pt2 => |LinearMap.det (fderiv ℝ Θ p).toLinearMap|) := by
          have hinv_inv : (fun p : Pt2 => |LinearMap.det (fderiv ℝ Θ p).toLinearMap|) =
              fun p => ((|LinearMap.det (fderiv ℝ Θ p).toLinearMap|)⁻¹)⁻¹ := by
            ext p; exact (inv_inv _).symm
          rw [hinv_inv]
          exact hdet_cont.inv₀ fun p => inv_ne_zero (ne_of_gt (hdet_pos p))
        exact continuous_const.mul (habs_c.mul (((f.continuous_chart c).comp hΘ.continuous).pow 2))
      have hint_rhs : IntegrableOn
          (fun p => (4 * K_jac) * (|LinearMap.det (fderiv ℝ Θ p).toLinearMap| * (f.chart c (Θ p)) ^ 2))
          D3 μ :=
        (hjac_cont.continuousOn.integrableOn_compact hB3_cpt).mono_set hD3_sub_B3
      have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs hD3_open.measurableSet hpt_le
      rw [MeasureTheory.integral_const_mul] at hmono
      have hsmul_eq :
          (∫ p in D3, |LinearMap.det (fderiv ℝ Θ p).toLinearMap| * (f.chart c (Θ p)) ^ 2 ∂μ) =
          ∫ q in Θ '' D3, (f.chart c q) ^ 2 ∂μ := by
        rw [hjac]; rfl
      rw [hsmul_eq] at hmono
      have himg_sub : Θ '' D3 ⊆ B3 := by
        rintro _ ⟨p, hp, rfl⟩; exact hΘ_box hp
      have hint_B3 : IntegrableOn (fun q => (f.chart c q) ^ 2) B3 μ :=
        ((f.continuous_chart c).pow 2).continuousOn.integrableOn_compact hB3_cpt
      have hsub_le : (∫ q in Θ '' D3, (f.chart c q) ^ 2 ∂μ) ≤ ∫ q in B3, (f.chart c q) ^ 2 ∂μ :=
        MeasureTheory.setIntegral_mono_set hint_B3
          (Filter.Eventually.of_forall fun q => sq_nonneg (f.chart c q))
          (Filter.Eventually.of_forall himg_sub)
      have hbox := integral_box3_chart_sq_le c f
      nlinarith
    have h0 : sphereSobolevInner 0 (L f) (L f) =
        (∫ p : Pt2, psiStereo2 p * ((L f) * (L f)).chart true p * roundAreaWeight2 p ∂μ) +
        (∫ p : Pt2, psiStereo2 p * ((L f) * (L f)).chart false p * roundAreaWeight2 p ∂μ) := by
      unfold sphereSobolevInner sphereIntegral
      rw [Fintype.sum_bool]
      dsimp [μ]
      rfl
    rw [h0]
    linarith [h_each_chart true, h_each_chart false]
  | succ s ih =>
    obtain ⟨C_s, hCs_nn, hCs⟩ := ih
    let dΘ11 : Bool → Pt2 → ℝ := fun _ p => pderivX (fun q => (Θ q).1) p
    let dΘ12 : Bool → Pt2 → ℝ := fun _ p => pderivY (fun q => (Θ q).1) p
    let dΘ21 : Bool → Pt2 → ℝ := fun _ p => pderivX (fun q => (Θ q).2) p
    let dΘ22 : Bool → Pt2 → ℝ := fun _ p => pderivY (fun q => (Θ q).2) p
    have hd11 : ContDiff ℝ smoothOrder (pderivX (fun q => (Θ q).1)) :=
      contDiff_smooth_pderivX (contDiff_fst.comp hΘ)
    have hd12 : ContDiff ℝ smoothOrder (pderivY (fun q => (Θ q).1)) :=
      contDiff_smooth_pderivY (contDiff_fst.comp hΘ)
    have hd21 : ContDiff ℝ smoothOrder (pderivX (fun q => (Θ q).2)) :=
      contDiff_smooth_pderivX (contDiff_snd.comp hΘ)
    have hd22 : ContDiff ℝ smoothOrder (pderivY (fun q => (Θ q).2)) :=
      contDiff_smooth_pderivY (contDiff_snd.comp hΘ)
    let coeff_raw : Fin 3 → Bool → Fin 3 → Pt2 → ℝ := fun j c k p =>
      (killVecX c j p * dΘ11 c p + killVecY c j p * dΘ12 c p) * killInvCoeff true c k (Θ p) +
      (killVecX c j p * dΘ21 c p + killVecY c j p * dΘ22 c p) * killInvCoeff false c k (Θ p)
    have hcoeff_cd : ∀ (j : Fin 3) (c : Bool) (k : Fin 3),
        ContDiffOn ℝ smoothOrder (coeff_raw j c k) (stereoDisk2 4) := fun j c k =>
      ((((contDiff_killVecX c j).mul hd11).add ((contDiff_killVecY c j).mul hd12)).mul
        ((contDiff_killInvCoeff true c k).comp hΘ) |>.add
       ((((contDiff_killVecX c j).mul hd21).add ((contDiff_killVecY c j).mul hd22)).mul
        ((contDiff_killInvCoeff false c k).comp hΘ))).contDiffOn
    let A_fn : Fin 3 → Bool → Fin 3 → SmoothSphereFn := fun j c k =>
      mulPsiLift c (coeff_raw j c k) (hcoeff_cd j c k)
    have hchain_killL : ∀ (j : Fin 3) (f : SmoothSphereFn),
        killL j (L f) = ∑ c : Bool, ∑ k : Fin 3, A_fn j c k * L (killL k f) := by
      intro j f
      have hloc : ∀ (c : Bool) (p : Pt2),
          (killL j (L f)).chart c p =
            ∑ k : Fin 3, coeff_raw j c k p * (L (killL k f)).chart c p := by
        intro c p
        have hdf_Θ : DifferentiableAt ℝ (f.chart c) (Θ p) :=
          (f.smooth c).differentiable (by simp [smoothOrder]) (Θ p)
        have hdΘ : DifferentiableAt ℝ Θ p :=
          hΘ.differentiable (by simp [smoothOrder]) p
        have hpx : pderivX (fun q => f.chart c (Θ q)) p =
            dΘ11 c p * pderivX (f.chart c) (Θ p) + dΘ21 c p * pderivY (f.chart c) (Θ p) := by
          dsimp [dΘ11, dΘ21]
          unfold pderivX pderivY
          have hc_fd := (hdf_Θ.hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
          change (fderiv ℝ (f.chart c ∘ Θ) p) (1, 0) = _
          rw [hc_fd, ContinuousLinearMap.comp_apply]
          have hd1 : fderiv ℝ (fun q => (Θ q).1) p (1, 0) = (fderiv ℝ Θ p (1, 0)).1 := by
            have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
            exact congrArg (fun M => M (1, 0)) h1
          have hd2 : fderiv ℝ (fun q => (Θ q).2) p (1, 0) = (fderiv ℝ Θ p (1, 0)).2 := by
            have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
            exact congrArg (fun M => M (1, 0)) h2
          have hv : fderiv ℝ Θ p (1, 0) =
              (fderiv ℝ (fun q => (Θ q).1) p (1, 0)) • ((1 : ℝ), (0 : ℝ)) +
              (fderiv ℝ (fun q => (Θ q).2) p (1, 0)) • ((0 : ℝ), (1 : ℝ)) := by
            rw [hd1, hd2]; ext <;> simp
          rw [hv, map_add, map_smul, map_smul]
          simp [mul_comm]
        have hpy : pderivY (fun q => f.chart c (Θ q)) p =
            dΘ12 c p * pderivX (f.chart c) (Θ p) + dΘ22 c p * pderivY (f.chart c) (Θ p) := by
          dsimp [dΘ12, dΘ22]
          unfold pderivX pderivY
          have hc_fd := (hdf_Θ.hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
          change (fderiv ℝ (f.chart c ∘ Θ) p) (0, 1) = _
          rw [hc_fd, ContinuousLinearMap.comp_apply]
          have hd1 : fderiv ℝ (fun q => (Θ q).1) p (0, 1) = (fderiv ℝ Θ p (0, 1)).1 := by
            have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
            exact congrArg (fun M => M (0, 1)) h1
          have hd2 : fderiv ℝ (fun q => (Θ q).2) p (0, 1) = (fderiv ℝ Θ p (0, 1)).2 := by
            have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hdΘ.hasFDerivAt).fderiv
            exact congrArg (fun M => M (0, 1)) h2
          have hv : fderiv ℝ Θ p (0, 1) =
              (fderiv ℝ (fun q => (Θ q).1) p (0, 1)) • ((1 : ℝ), (0 : ℝ)) +
              (fderiv ℝ (fun q => (Θ q).2) p (0, 1)) • ((0 : ℝ), (1 : ℝ)) := by
            rw [hd1, hd2]; ext <;> simp
          rw [hv, map_add, map_smul, map_smul]
          simp [mul_comm]
        have hkx := pderivDir_chart_eq_sum_killL true c f (Θ p)
        have hky := pderivDir_chart_eq_sum_killL false c f (Θ p)
        dsimp [pderivDir] at hkx hky
        change killVecX c j p * pderivX (fun q => f.chart c (Θ q)) p +
            killVecY c j p * pderivY (fun q => f.chart c (Θ q)) p = _
        rw [hpx, hpy, hkx, hky]
        dsimp [coeff_raw, L, compStereoMapLM, SmoothSphereFn.compStereoMap]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      ext c₀ p
      rw [SmoothSphereFn.sum_chart, Fintype.sum_bool,
          SmoothSphereFn.sum_chart, SmoothSphereFn.sum_chart]
      have hsame : ∀ c : Bool,
          (∑ k : Fin 3, (A_fn j c k * L (killL k f)).chart c p) =
          psiStereo2 p * (killL j (L f)).chart c p := by
        intro c
        rw [hloc c p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [SmoothSphereFn.mul_chart, A_fn, mulPsiLift_chart_same]
        ring
      have hopp_false :
          (∑ k : Fin 3, (A_fn j true k * L (killL k f)).chart false p) =
          (if (1 / 3 : ℝ) < normSq2 p then psiStereo2 (stereoTransition2 p) else 0) *
            (killL j (L f)).chart false p := by
        by_cases h13 : (1 / 3 : ℝ) < normSq2 p
        · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
          simp only [h13, ↓reduceIte]
          rw [← (killL j (L f)).transition_symm hne, hloc true (stereoTransition2 p),
              Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (mulPsiLift true (coeff_raw j true k) (hcoeff_cd j true k)).chart (!true) p *
              (L (killL k f)).chart false p = _
          rw [mulPsiLift_chart_opp]
          simp only [h13, ↓reduceIte, ← (L (killL k f)).transition_symm hne]
          ring
        · simp only [h13, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun k _ => ?_
          change (mulPsiLift true (coeff_raw j true k) (hcoeff_cd j true k)).chart (!true) p *
              (L (killL k f)).chart false p = 0
          rw [mulPsiLift_chart_opp]
          simp only [h13, ↓reduceIte, zero_mul]
      have hopp_true :
          (∑ k : Fin 3, (A_fn j false k * L (killL k f)).chart true p) =
          (if (1 / 3 : ℝ) < normSq2 p then psiStereo2 (stereoTransition2 p) else 0) *
            (killL j (L f)).chart true p := by
        by_cases h13 : (1 / 3 : ℝ) < normSq2 p
        · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
          simp only [h13, ↓reduceIte]
          rw [← (killL j (L f)).transition p hne, hloc false (stereoTransition2 p),
              Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change (mulPsiLift false (coeff_raw j false k) (hcoeff_cd j false k)).chart (!false) p *
              (L (killL k f)).chart true p = _
          rw [mulPsiLift_chart_opp]
          simp only [h13, ↓reduceIte, ← (L (killL k f)).transition p hne]
          ring
        · simp only [h13, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun k _ => ?_
          change (mulPsiLift false (coeff_raw j false k) (hcoeff_cd j false k)).chart (!false) p *
              (L (killL k f)).chart true p = 0
          rw [mulPsiLift_chart_opp]
          simp only [h13, ↓reduceIte, zero_mul]
      cases c₀
      · rw [hopp_false, hsame false]
        by_cases h13 : (1 / 3 : ℝ) < normSq2 p
        · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
          simp only [h13, ↓reduceIte]
          linear_combination -((killL j (L f)).chart false p) * (psiStereo2_partition hne)
        · simp only [h13, ↓reduceIte, zero_mul, zero_add]
          rw [psiStereo2_eq_one_of_le (by linarith [not_lt.mp h13]), one_mul]
      · rw [hsame true, hopp_true]
        by_cases h13 : (1 / 3 : ℝ) < normSq2 p
        · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
          simp only [h13, ↓reduceIte]
          linear_combination -((killL j (L f)).chart true p) * (psiStereo2_partition hne)
        · simp only [h13, ↓reduceIte, zero_mul, add_zero]
          rw [psiStereo2_eq_one_of_le (by linarith [not_lt.mp h13]), one_mul]
    choose M_mul hM_mul_nn hM_mul using fun (j : Fin 3) (c : Bool) (k : Fin 3) =>
      exists_sphereSobolevInner_mul_smooth_le s (A_fn j c k)
    let M_sum : ℝ := ∑ j : Fin 3, ∑ c : Bool, ∑ k : Fin 3, M_mul j c k
    have hM_sum_nn : 0 ≤ M_sum :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun c _ =>
        Finset.sum_nonneg fun k _ => hM_mul_nn j c k
    refine ⟨C_s + 6 * M_sum * C_s, by positivity, fun f => ?_⟩
    have hrec : sphereSobolevInner (s + 1) (L f) (L f) =
        sphereSobolevInner s (L f) (L f) +
        ∑ j : Fin 3, sphereSobolevInner s (killL j (L f)) (killL j (L f)) := rfl
    have hrec_f : sphereSobolevInner (s + 1) f f =
        sphereSobolevInner s f f + ∑ k : Fin 3, sphereSobolevInner s (killL k f) (killL k f) := rfl
    have hs_le_f : sphereSobolevInner s f f ≤ sphereSobolevInner (s + 1) f f := by
      rw [hrec_f]
      have hsum_nn : 0 ≤ ∑ k : Fin 3, sphereSobolevInner s (killL k f) (killL k f) :=
        Finset.sum_nonneg fun k _ => sphereSobolevInner_self_nonneg s (killL k f)
      linarith
    have h0_le : sphereSobolevInner s (L f) (L f) ≤ C_s * sphereSobolevInner (s + 1) f f :=
      (hCs f).trans (mul_le_mul_of_nonneg_left hs_le_f hCs_nn)
    have hj_le : ∀ j : Fin 3,
        sphereSobolevInner s (killL j (L f)) (killL j (L f)) ≤
        6 * (∑ c : Bool, ∑ k : Fin 3, M_mul j c k) * C_s *
          sphereSobolevInner (s + 1) f f := by
      intro j
      rw [hchain_killL j f]
      let gck : Bool → Fin 3 → SmoothSphereFn := fun c k => A_fn j c k * L (killL k f)
      have hcs6 : ‖smoothToSphereH s (∑ c : Bool, ∑ k : Fin 3, gck c k)‖ ^ 2 ≤
          6 * ∑ c : Bool, ∑ k : Fin 3, ‖smoothToSphereH s (gck c k)‖ ^ 2 := by
        have htri : ‖smoothToSphereH s (∑ c : Bool, ∑ k : Fin 3, gck c k)‖ ≤
            ∑ c : Bool, ∑ k : Fin 3, ‖smoothToSphereH s (gck c k)‖ := by
          change ‖smoothToSphereHLM s (∑ c : Bool, ∑ k : Fin 3, gck c k)‖ ≤ _
          rw [map_sum]
          refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun c _ => ?_)
          change ‖smoothToSphereHLM s (∑ k : Fin 3, gck c k)‖ ≤ _
          rw [map_sum]
          exact norm_sum_le Finset.univ _
        have hsq1 : ‖smoothToSphereH s (∑ c : Bool, ∑ k : Fin 3, gck c k)‖ ^ 2 ≤
            (∑ c : Bool, ∑ k : Fin 3, ‖smoothToSphereH s (gck c k)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        refine hsq1.trans ?_
        simp only [Fintype.sum_bool, Fin.sum_univ_three]
        nlinarith [sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck true 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck true 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck false 0)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck false 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 0)‖ - ‖smoothToSphereH s (gck false 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 1)‖ - ‖smoothToSphereH s (gck true 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 1)‖ - ‖smoothToSphereH s (gck false 0)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 1)‖ - ‖smoothToSphereH s (gck false 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 1)‖ - ‖smoothToSphereH s (gck false 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 2)‖ - ‖smoothToSphereH s (gck false 0)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 2)‖ - ‖smoothToSphereH s (gck false 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck true 2)‖ - ‖smoothToSphereH s (gck false 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck false 0)‖ - ‖smoothToSphereH s (gck false 1)‖),
                   sq_nonneg (‖smoothToSphereH s (gck false 0)‖ - ‖smoothToSphereH s (gck false 2)‖),
                   sq_nonneg (‖smoothToSphereH s (gck false 1)‖ - ‖smoothToSphereH s (gck false 2)‖)]
      simp only [norm_sq_smoothToSphereH, gck] at hcs6
      have hterm_le : ∀ (c : Bool) (k : Fin 3),
          sphereSobolevInner s (A_fn j c k * L (killL k f)) (A_fn j c k * L (killL k f)) ≤
          M_mul j c k * (C_s * sphereSobolevInner (s + 1) f f) := by
        intro c k
        have h1 := hM_mul j c k (L (killL k f))
        have h2 := hCs (killL k f)
        have h3 : sphereSobolevInner s (killL k f) (killL k f) ≤ sphereSobolevInner (s + 1) f f := by
          rw [hrec_f]
          have hs_nn : 0 ≤ sphereSobolevInner s f f := sphereSobolevInner_self_nonneg s f
          have hsum_le : sphereSobolevInner s (killL k f) (killL k f) ≤
              ∑ m : Fin 3, sphereSobolevInner s (killL m f) (killL m f) :=
            Finset.single_le_sum (fun m _ => sphereSobolevInner_self_nonneg s (killL m f))
              (Finset.mem_univ k)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 hCs_nn)) (hM_mul_nn j c k))
      have hsum_ck :
          (∑ c : Bool, ∑ k : Fin 3,
            sphereSobolevInner s (A_fn j c k * L (killL k f)) (A_fn j c k * L (killL k f))) ≤
          (∑ c : Bool, ∑ k : Fin 3, M_mul j c k) * (C_s * sphereSobolevInner (s + 1) f f) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => hterm_le c k
      have h6 := mul_le_mul_of_nonneg_left hsum_ck (by norm_num : (0 : ℝ) ≤ 6)
      linarith
    have hsum_j :
        (∑ j : Fin 3, sphereSobolevInner s (killL j (L f)) (killL j (L f))) ≤
        6 * M_sum * C_s * sphereSobolevInner (s + 1) f f := by
      calc (∑ j : Fin 3, sphereSobolevInner s (killL j (L f)) (killL j (L f)))
          ≤ ∑ j : Fin 3, (6 * (∑ c : Bool, ∑ k : Fin 3, M_mul j c k) * C_s *
              sphereSobolevInner (s + 1) f f) :=
            Finset.sum_le_sum fun j _ => hj_le j
        _ = 6 * M_sum * C_s * sphereSobolevInner (s + 1) f f := by
            dsimp [M_sum]
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hrec]
    linarith

lemma normSq2_thetaFwd_ne_zero (b : ℝ) {p : Pt2} (hp : normSq2 p ≠ 0) :
    normSq2 (thetaFwd b p) ≠ 0 := by
  rw [normSq2_thetaFwd]
  unfold thetaRadialPsi
  exact mul_ne_zero hp (pow_ne_zero 2 (ne_of_gt (thetaExpFactor_pos b _)))

lemma normSq2_thetaInv_ne_zero {b : ℝ} (hb : |b| < 1) {q : Pt2} (hq : normSq2 q ≠ 0) :
    normSq2 (thetaInv b q) ≠ 0 := by
  intro h0
  have hxy : thetaInv b q = (0, 0) := by
    rcases hpair : thetaInv b q with ⟨x, y⟩
    rw [hpair] at h0
    unfold normSq2 at h0; dsimp at h0
    ext <;> dsimp <;> nlinarith [sq_nonneg x, sq_nonneg y]
  have hq0 : q = thetaFwd b (0, 0) := by
    conv_lhs => rw [← thetaFwd_thetaInv hb q]
    rw [hxy]
  rw [hq0] at hq
  apply hq
  simp [thetaFwd, normSq2]

/-- Pullback `u ↦ u ∘ Θ_b` on `SphereH s` (`|b| < 1`). -/
def thetaPullbackCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  let h := exists_sphereSobolevInner_compStereoMap_le
    (thetaFwd b) (thetaInv b) (contDiff_thetaFwd b) (contDiff_thetaInv hb)
    (thetaInv_thetaFwd hb) (normSq2_thetaFwd_ne_zero b) (thetaFwd_stereoTransition2 b)
    (thetaFwd_maps_disk3_to_box3 hb) s
  extendSmoothCLM s s
    (compStereoMapLM (thetaFwd b) (contDiff_thetaFwd b)
      (normSq2_thetaFwd_ne_zero b) (thetaFwd_stereoTransition2 b))
    (Real.sqrt h.choose) (Real.sqrt_nonneg _)
    fun f => by rw [Real.sq_sqrt h.choose_spec.1]; exact h.choose_spec.2 f

/-- Pushforward `u ↦ u ∘ Θ_b⁻¹` on `SphereH s` (`|b| < 1`). -/
def thetaPushforwardCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) : SphereH s →L[ℝ] SphereH s :=
  let h := exists_sphereSobolevInner_compStereoMap_le
    (thetaInv b) (thetaFwd b) (contDiff_thetaInv hb) (contDiff_thetaFwd b)
    (thetaFwd_thetaInv hb) (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb)
    (thetaInv_maps_disk3_to_box3 hb) s
  extendSmoothCLM s s
    (compStereoMapLM (thetaInv b) (contDiff_thetaInv hb)
      (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb))
    (Real.sqrt h.choose) (Real.sqrt_nonneg _)
    fun f => by rw [Real.sq_sqrt h.choose_spec.1]; exact h.choose_spec.2 f

@[simp] lemma thetaPullbackCLM_smooth (b : ℝ) (hb : |b| < 1) (s : ℕ) (f : SmoothSphereFn) :
    thetaPullbackCLM b hb s (smoothToSphereH s f) =
      smoothToSphereH s
        (SmoothSphereFn.compStereoMap (thetaFwd b) (contDiff_thetaFwd b)
          (normSq2_thetaFwd_ne_zero b) (thetaFwd_stereoTransition2 b) f) := by
  unfold thetaPullbackCLM
  exact extendSmoothCLM_smooth s s _ _ _ _ f

@[simp] lemma thetaPushforwardCLM_smooth (b : ℝ) (hb : |b| < 1) (s : ℕ) (f : SmoothSphereFn) :
    thetaPushforwardCLM b hb s (smoothToSphereH s f) =
      smoothToSphereH s
        (SmoothSphereFn.compStereoMap (thetaInv b) (contDiff_thetaInv hb)
          (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb) f) := by
  unfold thetaPushforwardCLM
  exact extendSmoothCLM_smooth s s _ _ _ _ f

/-- Global uniformization isomorphism `Θ_b^* : SphereH s ≃L[ℝ] SphereH s` for every `|b| < 1`
and every `s ∈ ℕ`. -/
def thetaPullbackSphereEquiv (b : ℝ) (hb : |b| < 1) (s : ℕ) : SphereH s ≃L[ℝ] SphereH s :=
  ContinuousLinearEquiv.equivOfInverse
    (thetaPullbackCLM b hb s)
    (thetaPushforwardCLM b hb s)
    (fun u => congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (thetaPushforwardCLM b hb s).comp (thetaPullbackCLM b hb s))
      (L₂ := ContinuousLinearMap.id ℝ (SphereH s)) fun f => by
        dsimp
        rw [thetaPullbackCLM_smooth, thetaPushforwardCLM_smooth]
        congr 1; ext c p
        change f.chart c (thetaFwd b (thetaInv b p)) = f.chart c p
        rw [thetaFwd_thetaInv hb])) u)
    (fun u => congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (thetaPullbackCLM b hb s).comp (thetaPushforwardCLM b hb s))
      (L₂ := ContinuousLinearMap.id ℝ (SphereH s)) fun f => by
        dsimp
        rw [thetaPushforwardCLM_smooth, thetaPullbackCLM_smooth]
        congr 1; ext c p
        change f.chart c (thetaInv b (thetaFwd b p)) = f.chart c p
        rw [thetaInv_thetaFwd hb])) u)

lemma halfTurnCLM_thetaPullback (b : ℝ) (hb : |b| < 1) (s : ℕ) (u : SphereH s) :
    halfTurnCLM s (thetaPullbackCLM b hb s u) = thetaPullbackCLM b hb s (halfTurnCLM s u) := by
  refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
    (L₁ := (halfTurnCLM s).comp (thetaPullbackCLM b hb s))
    (L₂ := (thetaPullbackCLM b hb s).comp (halfTurnCLM s)) fun f => ?_)) u
  dsimp
  rw [thetaPullbackCLM_smooth, halfTurnCLM_smooth, halfTurnCLM_smooth, thetaPullbackCLM_smooth]
  congr 1; ext c p
  change f.chart c (thetaFwd b (halfTurn2 p)) = f.chart c (halfTurn2 (thetaFwd b p))
  rw [thetaFwd_halfTurn2]

/-- **`R_π`-Even Global Uniformization Isomorphism `thetaPullbackEquiv`**:
`Θ_b^* : SphereEvenH s ≃L[ℝ] SphereEvenH s` for every `|b| < 1` and every `s ∈ ℕ`. -/
def thetaPullbackEquiv (b : ℝ) (hb : |b| < 1) (s : ℕ) : SphereEvenH s ≃L[ℝ] SphereEvenH s :=
  restrictSphereEvenEquiv (thetaPullbackSphereEquiv b hb s) (halfTurnCLM_thetaPullback b hb s)

lemma evalChartH_thetaPullbackCLM {s : ℕ} (hs : 2 ≤ s) (b : ℝ) (hb : |b| < 1)
    (u : SphereH s) (c : Bool) (p : Pt2) :
    evalChartH s hs (thetaPullbackCLM b hb s u) c p =
      evalChartH s hs u c (thetaFwd b p) := by
  have hcont_eval : ∀ (c' : Bool) (q : Pt2), Continuous (fun w : SphereH s => evalChartH s hs w c' q) := by
    intro c' q
    unfold evalChartH
    split_ifs with hq
    · exact (evalIterPDerivCLM s [] hs c' q hq).continuous
    · exact (evalIterPDerivCLM s [] hs (!c') (stereoTransition2 q) _).continuous
  refine congrFun (eq_of_smoothToSphereH_eq
    ((hcont_eval c p).comp (thetaPullbackCLM b hb s).continuous)
    (hcont_eval c (thetaFwd b p)) fun f => ?_) u
  dsimp
  rw [thetaPullbackCLM_smooth, evalChartH_smooth, evalChartH_smooth]
  rfl

end TruthMines.SubextremalKerrHorizonGluing
