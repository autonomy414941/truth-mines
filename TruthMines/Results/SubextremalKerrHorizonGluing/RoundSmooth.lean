module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KernelRegularity

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! # The round spin-two synthesis and injectivity on smooth tensors -/

lemma killHalfTurnSign_eq_halfTurnKillSign (j : Fin 3) :
    killHalfTurnSign j = halfTurnKillSign j := by
  fin_cases j <;> norm_num [killHalfTurnSign, halfTurnKillSign]

lemma killHalfTurnSign_sq (j : Fin 3) : (killHalfTurnSign j) ^ 2 = 1 := by
  rw [killHalfTurnSign_eq_halfTurnKillSign]; exact halfTurnKillSign_sq j

lemma halfTurnLinear_sphereOmega (j : Fin 3) :
    SmoothSphereFn.halfTurnLinear (SmoothSphereFn.sphereOmega j) =
      killHalfTurnSign j • SmoothSphereFn.sphereOmega j := by
  ext c p
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      SmoothSphereFn.halfTurnLinear_chart, SmoothSphereFn.smul_chart,
      SmoothSphereFn.sphereOmega, killHalfTurnSign, halfTurn2, normSq2]
     ring)

lemma halfTurnLinear_tangentialGradL (j : Fin 3) (f : SmoothSphereFn) :
    tangentialGradL j (SmoothSphereFn.halfTurnLinear f) =
      killHalfTurnSign j • SmoothSphereFn.halfTurnLinear (tangentialGradL j f) := by
  have hk : ∀ i : Fin 3, killL i (SmoothSphereFn.halfTurnLinear f) =
      killHalfTurnSign i • SmoothSphereFn.halfTurnLinear (killL i f) := fun i => by
    rw [halfTurnLinear_killL, killHalfTurnSign_eq_halfTurnKillSign]
  have ho : ∀ i : Fin 3, SmoothSphereFn.sphereOmega i =
      killHalfTurnSign i • SmoothSphereFn.halfTurnLinear (SmoothSphereFn.sphereOmega i) := fun i => by
    rw [halfTurnLinear_sphereOmega, smul_smul, ← sq, killHalfTurnSign_sq, one_smul]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, tangentialGradL_0, hk 2, hk 1]
    nth_rw 1 [ho 1, ho 2]
    ext c p
    simp only [killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      map_sub, SmoothSphereFn.halfTurnLinear_mul]; ring
  · simp only [Fin.mk_one, Fin.isValue, tangentialGradL_1, hk 0, hk 2]
    nth_rw 1 [ho 2, ho 0]
    ext c p
    simp only [killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      map_sub, SmoothSphereFn.halfTurnLinear_mul]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, tangentialGradL_2, hk 1, hk 0]
    nth_rw 1 [ho 0, ho 1]
    ext c p
    simp only [killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      map_sub, SmoothSphereFn.halfTurnLinear_mul]; ring

/-- Automatic `R_π`-evenness and `L²`-orthogonality to `{1, ω₂}` of `divDivKillingL S` and
`curlDivKillingL S` for any `R_π`-covariant symmetric, tangential, `γ₀`-tracefree `S`. -/
lemma divDiv_curlDiv_even_and_l2_orthog (S : Sym2KillingL)
    (hsym : ∀ a d : Fin 3, S a d = S d a)
    (htan : ∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * S a d = 0)
    (htr : ∑ a : Fin 3, S a a = 0)
    (hht : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (S a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • S a d) :
    SmoothSphereFn.halfTurnLinear (divDivKillingL S) = divDivKillingL S ∧
    SmoothSphereFn.halfTurnLinear (curlDivKillingL S) = curlDivKillingL S ∧
    sphereIntegral (divDivKillingL S) = 0 ∧
    sphereIntegral (curlDivKillingL S) = 0 ∧
    sphereIntegral (SmoothSphereFn.sphereOmega 2 * divDivKillingL S) = 0 ∧
    sphereIntegral (SmoothSphereFn.sphereOmega 2 * curlDivKillingL S) = 0 := by
  have hk_comm : ∀ (i : Fin 3) (g : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear (killL i g) =
        killHalfTurnSign i • killL i (SmoothSphereFn.halfTurnLinear g) := fun i g => by
    rw [halfTurnLinear_killL, ← killHalfTurnSign_eq_halfTurnKillSign, smul_smul,
        ← sq, killHalfTurnSign_sq, one_smul]
  have hd_comm : ∀ (i : Fin 3) (g : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear (tangentialGradL i g) =
        killHalfTurnSign i • tangentialGradL i (SmoothSphereFn.halfTurnLinear g) := fun i g => by
    rw [halfTurnLinear_tangentialGradL, smul_smul, ← sq, killHalfTurnSign_sq, one_smul]
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ := killL_sphereOmega
  let V : Fin 3 → SmoothSphereFn := fun a => ∑ d : Fin 3, killL d (S a d)
  have hV_tan : ∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a = 0 :=
    sum_sphereOmega_div_symm_tangential S hsym htan
  have hV_ht : ∀ a : Fin 3, SmoothSphereFn.halfTurnLinear (V a) =
      killHalfTurnSign a • V a := fun a => by
    dsimp only [V]; rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hk_comm d (S a d), hht a d, map_smul, smul_smul]
    congr 1
    have hsq := killHalfTurnSign_sq d
    linear_combination (killHalfTurnSign a) * hsq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change SmoothSphereFn.halfTurnLinear (∑ a : Fin 3, killL a (V a)) = ∑ a : Fin 3, killL a (V a)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hk_comm a (V a), hV_ht a, map_smul, smul_smul, ← sq, killHalfTurnSign_sq, one_smul]
  · change SmoothSphereFn.halfTurnLinear (-∑ a : Fin 3, tangentialGradL a (V a)) =
      -∑ a : Fin 3, tangentialGradL a (V a)
    rw [map_neg, neg_inj, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hd_comm a (V a), hV_ht a, map_smul, smul_smul, ← sq, killHalfTurnSign_sq, one_smul]
  · change sphereIntegralLM (∑ a : Fin 3, killL a (V a)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun a _ => sphereIntegral_killL_eq_zero a (V a)
  · have hcurl_id : curlDivKillingL S =
        -((killL 2 (SmoothSphereFn.sphereOmega 1 * V 0) -
           killL 1 (SmoothSphereFn.sphereOmega 2 * V 0)) +
          (killL 0 (SmoothSphereFn.sphereOmega 2 * V 1) -
           killL 2 (SmoothSphereFn.sphereOmega 0 * V 1)) +
          (killL 1 (SmoothSphereFn.sphereOmega 0 * V 2) -
           killL 0 (SmoothSphereFn.sphereOmega 1 * V 2)) -
          (2 : ℝ) • (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a)) := by
      unfold curlDivKillingL
      change -(∑ a : Fin 3, tangentialGradL a (V a)) = _
      simp only [Fin.sum_univ_three, tangentialGradL_0, tangentialGradL_1, tangentialGradL_2,
        killL_mul, k01, k02, k10, k12, k20, k21]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart]
      ring
    rw [hcurl_id, hV_tan, smul_zero, sub_zero]
    change sphereIntegralLM _ = 0
    simp only [map_neg, map_add, map_sub, sphereIntegralLM_apply,
      sphereIntegral_killL_eq_zero]
    ring
  · -- `∫ ω₂ * divDivKillingL S = 0`:
    have hibp1 :
        sphereIntegral (SmoothSphereFn.sphereOmega 2 * divDivKillingL S) =
          sphereIntegral (SmoothSphereFn.sphereOmega 0 * V 1 -
            SmoothSphereFn.sphereOmega 1 * V 0) := by
      have hexp : SmoothSphereFn.sphereOmega 2 * divDivKillingL S =
          SmoothSphereFn.sphereOmega 2 * killL 0 (V 0) +
          SmoothSphereFn.sphereOmega 2 * killL 1 (V 1) +
          SmoothSphereFn.sphereOmega 2 * killL 2 (V 2) := by
        change SmoothSphereFn.sphereOmega 2 * (∑ a : Fin 3, killL a (V a)) = _
        simp only [Fin.sum_univ_three]; ring
      have e0 := sphereIntegral_killL_mul 0 (V 0) (SmoothSphereFn.sphereOmega 2)
      have e1 := sphereIntegral_killL_mul 1 (V 1) (SmoothSphereFn.sphereOmega 2)
      have e2 := sphereIntegral_killL_mul 2 (V 2) (SmoothSphereFn.sphereOmega 2)
      rw [k02] at e0; rw [k12] at e1
      rw [k22, mul_zero] at e2
      have h0_int : sphereIntegral (0 : SmoothSphereFn) = 0 := map_zero sphereIntegralLM
      rw [h0_int, neg_zero] at e2
      rw [mul_comm (killL 0 (V 0)), mul_comm (V 0)] at e0
      rw [mul_comm (killL 1 (V 1)), mul_comm (V 1), neg_mul] at e1
      rw [mul_comm (killL 2 (V 2))] at e2
      have hlin1 := map_add sphereIntegralLM
        (SmoothSphereFn.sphereOmega 2 * killL 0 (V 0) +
          SmoothSphereFn.sphereOmega 2 * killL 1 (V 1))
        (SmoothSphereFn.sphereOmega 2 * killL 2 (V 2))
      have hlin2 := map_add sphereIntegralLM
        (SmoothSphereFn.sphereOmega 2 * killL 0 (V 0))
        (SmoothSphereFn.sphereOmega 2 * killL 1 (V 1))
      have hlin3 := map_sub sphereIntegralLM
        (SmoothSphereFn.sphereOmega 0 * V 1) (SmoothSphereFn.sphereOmega 1 * V 0)
      have hneg := map_neg sphereIntegralLM (SmoothSphereFn.sphereOmega 0 * V 1)
      simp only [sphereIntegralLM_apply] at hlin1 hlin2 hlin3 hneg
      rw [hexp]; linarith
    rw [hibp1]
    have hexp2 :
        SmoothSphereFn.sphereOmega 0 * V 1 - SmoothSphereFn.sphereOmega 1 * V 0 =
        (killL 0 (SmoothSphereFn.sphereOmega 0 * S 1 0) +
         killL 1 (SmoothSphereFn.sphereOmega 0 * S 1 1) +
         killL 2 (SmoothSphereFn.sphereOmega 0 * S 1 2)) -
        (killL 0 (SmoothSphereFn.sphereOmega 1 * S 0 0) +
         killL 1 (SmoothSphereFn.sphereOmega 1 * S 0 1) +
         killL 2 (SmoothSphereFn.sphereOmega 1 * S 0 2)) -
        (SmoothSphereFn.sphereOmega 2 * (∑ a : Fin 3, S a a) -
         (∑ d : Fin 3, SmoothSphereFn.sphereOmega d * S 2 d)) := by
      dsimp only [V]
      simp only [Fin.sum_univ_three, killL_mul, k00, k10, k20, k01, k11, k21,
        hsym 1 0, hsym 2 0, hsym 2 1]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart]
      ring
    rw [hexp2, htr, htan 2, mul_zero, sub_self, sub_zero]
    change sphereIntegralLM _ = 0
    simp only [map_sub, map_add, sphereIntegralLM_apply, sphereIntegral_killL_eq_zero]
    ring
  · -- `∫ ω₂ * curlDivKillingL S = 0`:
    have hexp_c :
        SmoothSphereFn.sphereOmega 2 * curlDivKillingL S =
        -(killL 2 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 1 * V 0) -
          killL 1 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 2 * V 0) +
          killL 0 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 2 * V 1) -
          killL 2 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 0 * V 1) +
          killL 1 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 0 * V 2) -
          killL 0 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 1 * V 2)) +
        ((3 : ℝ) • SmoothSphereFn.sphereOmega 2 *
          (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a) -
         (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega a) * V 2) := by
      unfold curlDivKillingL
      change SmoothSphereFn.sphereOmega 2 * -(∑ a : Fin 3, tangentialGradL a (V a)) = _
      simp only [Fin.sum_univ_three, tangentialGradL_0, tangentialGradL_1, tangentialGradL_2,
        killL_mul, k00, k01, k02, k10, k11, k12, k20, k21, k22]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.zero_chart]
      ring
    rw [hexp_c, hV_tan, sum_sphereOmega_sq_eq_one, mul_zero, one_mul, zero_sub]
    dsimp only [V]
    change sphereIntegralLM _ = 0
    simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, sphereIntegralLM_apply,
      sphereIntegral_killL_eq_zero]
    ring

lemma eq_zero_of_retractEvenL2_smooth {g : SmoothSphereFn}
    (hev : SmoothSphereFn.halfTurnLinear g = g)
    (h1 : sphereIntegral g = 0)
    (h2 : sphereIntegral (SmoothSphereFn.sphereOmega 2 * g) = 0)
    (h0 : retractEvenL2CLM 0 (evenRetractCLM 0 (smoothToSphereH 0 g)) = 0) :
    g = 0 := by
  let ue : SphereEvenH 0 := ⟨smoothToSphereH 0 g,
    (mem_sphereEvenSubmodule_iff 0 _).mpr (by rw [halfTurnCLM_smooth, hev])⟩
  have heq1 : evenRetractCLM 0 (smoothToSphereH 0 g) = ue := evenRetractCLM_subtype ue
  let ul : SphereEvenL2H 0 := ⟨ue, (mem_sphereEvenL2Submodule_iff 0 ue).mpr
    ⟨by change l2PairOneCLM 0 (smoothToSphereH 0 g) = 0; rw [l2PairOneCLM_smooth]; exact h1,
     by change l2PairOmega2CLM 0 (smoothToSphereH 0 g) = 0; rw [l2PairOmega2CLM_smooth]; exact h2⟩⟩
  have heq2 : retractEvenL2CLM 0 ue = ul := retractEvenL2CLM_subtype ul
  rw [heq1, heq2] at h0
  exact smoothToSphereH_injective 0 (congrArg (fun z : SphereEvenL2H 0 => z.1.1) h0)

/-- Any `R_π`-covariant symmetric, tangential, `γ₀`-tracefree `S : Sym2KillingL` whose projected
`divDivKillingH 0` and `curlDivKillingH 0` outputs vanish in `SphereEvenL2H 0` is identically zero. -/
lemma eq_zero_of_retractEvenL2_divDiv_curlDiv_eq_zero (S : Sym2KillingL)
    (hsym : ∀ a d : Fin 3, S a d = S d a)
    (htan : ∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * S a d = 0)
    (htr : ∑ a : Fin 3, S a a = 0)
    (hht : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (S a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • S a d)
    (hdiv : retractEvenL2CLM 0 (evenRetractCLM 0
      (divDivKillingH 0 (smoothToSym2KillingH (0 + 2) S))) = 0)
    (hcurl : retractEvenL2CLM 0 (evenRetractCLM 0
      (curlDivKillingH 0 (smoothToSym2KillingH (0 + 2) S))) = 0) :
    ∀ a d : Fin 3, S a d = 0 := by
  obtain ⟨hev1, hev2, hi1, hc1, hi2, hc2⟩ :=
    divDiv_curlDiv_even_and_l2_orthog S hsym htan htr hht
  have hd_sm : divDivKillingH 0 (smoothToSym2KillingH (0 + 2) S) = smoothToSphereH 0 (divDivKillingL S) :=
    divDivKillingH_smooth 0 S
  have hc_sm : curlDivKillingH 0 (smoothToSym2KillingH (0 + 2) S) = smoothToSphereH 0 (curlDivKillingL S) :=
    curlDivKillingH_smooth 0 S
  rw [hd_sm] at hdiv
  rw [hc_sm] at hcurl
  exact eq_zero_of_divDiv_curlDiv_eq_zero S hsym htan htr
    (eq_zero_of_retractEvenL2_smooth hev1 hi1 hi2 hdiv)
    (eq_zero_of_retractEvenL2_smooth hev2 hc1 hc2 hcurl)

/-- Smooth round-`S²` spin-2 synthesis `(f₁, f₂) ↦ S(f₁) + (*S)(f₂)`. -/
def roundSpin2SynthSmooth (f₁ f₂ : SmoothSphereFn) : Sym2KillingL :=
  fun a d => tracefreeHessL a d f₁ + dualTracefreeHessL a d f₂

lemma roundSpin2SynthH_smooth (r : ℕ) (f₁ f₂ : SmoothSphereFn) :
    roundSpin2SynthH r (smoothToSphereH (r + 2) f₁, smoothToSphereH (r + 2) f₂) =
      smoothToSym2KillingH r (roundSpin2SynthSmooth f₁ f₂) := by
  ext a d
  simp [roundSpin2SynthH, roundSpin2SynthSmooth, smoothToSym2KillingH, smoothToSphereH_add]

lemma roundSpin2SynthSmooth_props (f₁ f₂ : SmoothSphereFn)
    (hf₁ : SmoothSphereFn.halfTurnLinear f₁ = f₁)
    (hf₂ : SmoothSphereFn.halfTurnLinear f₂ = f₂) :
    let W₀ := roundSpin2SynthSmooth f₁ f₂
    (∀ a d : Fin 3, W₀ a d = W₀ d a) ∧
    (∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * W₀ a d = 0) ∧
    (∑ a : Fin 3, W₀ a a = 0) ∧
    (∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (W₀ a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • W₀ a d) ∧
    (∀ (c : Bool) (d e : Fin 3) (q : Pt2),
      let W22 := fun q' => (1 / 2 : ℝ) *
        (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
         planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
      let W23 := planar23OfKilling c (fun a m => (W₀ a m).chart c)
      (W₀ d e).chart c q =
        killingChartOfPlanar c W22 W23 (fun q' => -W22 q') d e q) := by
  intro W₀
  have hsym : ∀ a d : Fin 3, W₀ a d = W₀ d a := fun a d => by
    dsimp [W₀, roundSpin2SynthSmooth]
    rw [tracefreeHessL_symm a d f₁, dualTracefreeHessL_symm a d f₂]
  have htan : ∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * W₀ a d = 0 := fun a => by
    have hrew : (∑ d : Fin 3, SmoothSphereFn.sphereOmega d * W₀ a d) =
        (∑ d : Fin 3, SmoothSphereFn.sphereOmega d * tracefreeHessL d a f₁) +
        (∑ d : Fin 3, SmoothSphereFn.sphereOmega d * dualTracefreeHessL d a f₂) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp [W₀, roundSpin2SynthSmooth]
      rw [tracefreeHessL_symm a d f₁, dualTracefreeHessL_symm a d f₂, mul_add]
    rw [hrew, sum_sphereOmega_tracefreeHessL a f₁, sum_sphereOmega_dualTracefreeHessL a f₂, add_zero]
  have htr : ∑ a : Fin 3, W₀ a a = 0 := by
    dsimp [W₀, roundSpin2SynthSmooth]
    rw [Finset.sum_add_distrib, sum_tracefreeHessL_diag f₁, sum_dualTracefreeHessL_diag f₂, add_zero]
  have hk_comm : ∀ (i : Fin 3) (g : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear (killL i g) =
        killHalfTurnSign i • killL i (SmoothSphereFn.halfTurnLinear g) := fun i g => by
    rw [halfTurnLinear_killL, ← killHalfTurnSign_eq_halfTurnKillSign, smul_smul,
        ← sq, killHalfTurnSign_sq, one_smul]
  have hth_ht : ∀ (g : SmoothSphereFn), SmoothSphereFn.halfTurnLinear g = g →
      ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (tracefreeHessL a d g) =
        (killHalfTurnSign a * killHalfTurnSign d) • tracefreeHessL a d g := by
    intro g hg a d
    have hlap : SmoothSphereFn.halfTurnLinear (sphereLap g) = sphereLap g := by
      rw [← halfTurnLinear_sphereLap, hg]
    have h1 : SmoothSphereFn.halfTurnLinear (killL a (killL d g)) =
        (killHalfTurnSign a * killHalfTurnSign d) • killL a (killL d g) := by
      rw [hk_comm a _, hk_comm d g, hg, map_smul, smul_smul]
    have h2 : SmoothSphereFn.halfTurnLinear (killL d (killL a g)) =
        (killHalfTurnSign a * killHalfTurnSign d) • killL d (killL a g) := by
      rw [hk_comm d _, hk_comm a g, hg, map_smul, smul_smul, mul_comm (killHalfTurnSign d)]
    have htg : ∀ i : Fin 3, SmoothSphereFn.halfTurnLinear (tangentialGradL i g) =
        killHalfTurnSign i • tangentialGradL i g := fun i => by
      have h := halfTurnLinear_tangentialGradL i g
      rw [hg] at h
      have h' : killHalfTurnSign i • tangentialGradL i g =
          killHalfTurnSign i • (killHalfTurnSign i •
            SmoothSphereFn.halfTurnLinear (tangentialGradL i g)) :=
        congrArg (fun z => killHalfTurnSign i • z) h
      rw [smul_smul, ← sq, killHalfTurnSign_sq, one_smul] at h'
      exact h'.symm
    have h1_ht : SmoothSphereFn.halfTurnLinear (1 : SmoothSphereFn) = 1 := by
      ext c p; rfl
    have hexp : tracefreeHessL a d g =
        (1 / 2 : ℝ) • (killL a (killL d g) + killL d (killL a g)) -
          (1 / 2 : ℝ) • (((if a = d then (1 : SmoothSphereFn) else 0) -
            SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega d) * sphereLap g) +
          (1 / 2 : ℝ) • (SmoothSphereFn.sphereOmega a * tangentialGradL d g +
            SmoothSphereFn.sphereOmega d * tangentialGradL a g) := by
      unfold tracefreeHessL
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hexp]
    simp only [map_add, map_sub, map_smul, SmoothSphereFn.halfTurnLinear_mul,
      halfTurnLinear_sphereOmega, h1, h2, hlap, htg a, htg d]
    by_cases had : a = d
    · subst had
      have ha : killHalfTurnSign a = -1 ∨ killHalfTurnSign a = 1 := by
        fin_cases a <;> simp [killHalfTurnSign]
      simp only [↓reduceIte, h1_ht]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.one_chart]
      rcases ha with ha | ha <;> (rw [ha]; ring)
    · simp only [had, ↓reduceIte, map_zero]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.zero_chart]
      ring
  have hdth_ht : ∀ (g : SmoothSphereFn), SmoothSphereFn.halfTurnLinear g = g →
      ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (dualTracefreeHessL a d g) =
        (killHalfTurnSign a * killHalfTurnSign d) • dualTracefreeHessL a d g := by
    intro g hg a d
    have ht := hth_ht g hg
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl
    · rw [dualTracefreeHessL_0, map_sub, SmoothSphereFn.halfTurnLinear_mul,
          SmoothSphereFn.halfTurnLinear_mul, halfTurnLinear_sphereOmega, halfTurnLinear_sphereOmega,
          ht 1 d, ht 2 d]
      ext c p
      simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
        killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    · rw [dualTracefreeHessL_1, map_sub, SmoothSphereFn.halfTurnLinear_mul,
          SmoothSphereFn.halfTurnLinear_mul, halfTurnLinear_sphereOmega, halfTurnLinear_sphereOmega,
          ht 2 d, ht 0 d]
      ext c p
      simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
        killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    · rw [dualTracefreeHessL_2, map_sub, SmoothSphereFn.halfTurnLinear_mul,
          SmoothSphereFn.halfTurnLinear_mul, halfTurnLinear_sphereOmega, halfTurnLinear_sphereOmega,
          ht 0 d, ht 1 d]
      ext c p
      simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
        killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  refine ⟨hsym, htan, htr, fun a d => ?_, fun c d e q => ?_⟩
  · dsimp [W₀, roundSpin2SynthSmooth]
    rw [map_add, hth_ht f₁ hf₁ a d, hdth_ht f₂ hf₂ a d, ← smul_add]
  · have hfix := congrFun (congrArg DFunLike.coe (roundTanTracefreeCLM_comp_roundSpin2SynthH 0))
      (smoothToSphereH 2 f₁, smoothToSphereH 2 f₂)
    dsimp only [ContinuousLinearMap.comp_apply] at hfix
    rw [roundSpin2SynthH_smooth 0 f₁ f₂] at hfix
    have hfix_d := congrFun hfix d
    have hfix_de := congrFun hfix_d e
    simp only [roundTanTracefreeCLM, mkSym2KillingCLM_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, projKillingMatCLM_apply, smoothToSym2KillingH,
      mulSmoothCLM_smooth] at hfix_de
    have hsum_sm : (∑ a : Fin 3, ∑ m : Fin 3,
        smoothToSphereH 0 (roundTanTracefreeWeight d e a m * W₀ a m)) =
        smoothToSphereH 0 (∑ a : Fin 3, ∑ m : Fin 3, roundTanTracefreeWeight d e a m * W₀ a m) := by
      change (∑ a : Fin 3, ∑ m : Fin 3, smoothToSphereHLM 0 _) = smoothToSphereHLM 0 _
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ => (map_sum (smoothToSphereHLM 0) _ _).symm
    rw [hsum_sm] at hfix_de
    have hfn := smoothToSphereH_injective 0 hfix_de
    have hq := congrFun (congrArg (fun g => g.chart c) hfn) q
    rw [← hq, SmoothSphereFn.sum_chart]
    simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, roundTanTracefreeWeight_chart_eq]
    obtain ⟨es0, es1, es2⟩ := sym2KillingL_eq_sum_single W₀ c q
    unfold killingChartOfPlanar slotTf22 slotTf23
    dsimp only
    rw [es0, es1, es2]
    simp only [Fin.sum_univ_three]; ring

end TruthMines.SubextremalKerrHorizonGluing
